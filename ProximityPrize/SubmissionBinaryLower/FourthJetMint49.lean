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
local notation (priority:=high) "X" => Polynomial.X
abbrev Ext(L:Type) [Field L]:=AlgebraicClosure (FractionRing L[X])
def emb(L:Type) [Field L]:L[X] →+* Ext L:=
 (algebraMap (FractionRing L[X]) (Ext L)).comp (algebraMap L[X] (FractionRing L[X]))
structure Measure (L:Type) [Field L] where
 val:Ext L->ℝ
 prod: ∀ {u v:Ext L},u≠0->v≠0->val (u*v)=val u+val v
 add: ∀ {u v:Ext L}{s:ℝ},(u=0\/s<=val u)->(v=0\/s<=val v) ->
  (u+v=0\/s<=val (u+v))
 pol: ∀ {p:L[X]},p≠0->val (emb L p)=(p.rootMultiplicity 0:ℝ)
private lemma emb_inj(L:Type) [Field L]:Function.Injective (emb L):=
 (algebraMap (FractionRing L[X]) (Ext L)).injective.comp
  (IsFractionRing.injective L[X] (FractionRing L[X]))
private lemma uD0q(L:Type) [Field L]:
  ∃ B:ValuationSubring (Ext L),B.valuation (emb L X)<1 /\
   ∀ p:L[X],B.valuation (emb L p)<=1:=by
 let f:=(emb L).rangeRestrict
 have a: ¬ IsUnit (f X):=by
  intro h;obtain ⟨y,hy⟩:=isUnit_iff_exists_inv.mp h;obtain ⟨p,rfl⟩:=(emb L).rangeRestrict_surjective y;apply not_isUnit_X (R:=L);refine isUnit_iff_exists_inv.mpr ⟨p,emb_inj L ?_⟩;rw[map_mul,map_one];exact congrArg Subtype.val hy
 let I:=Ideal.span ({f X}:Set (emb L).range);obtain ⟨B,hA,hB⟩:=I.image_subset_nonunits_valuationSubring (Ideal.span_singleton_ne_top a);refine ⟨B,(B.mem_nonunits_iff).mp (hB ⟨f X,Ideal.subset_span (by simp),rfl⟩),?_⟩
 exact fun p=> (B.valuation_le_one_iff _).mpr (hA ⟨p,rfl⟩)
section
variable {L:Type} [Field L]{Γ:Type*} [LinearOrderedCommGroupWithZero Γ]
variable (v:Valuation (Ext L) Γ)
private lemma uAnK(h:v (emb L X)<1)(a: ∀ p:L[X],v (emb L p)<=1)(p:L[X])(d:p≠0):
  v (emb L p)=v (emb L X)^p.rootMultiplicity 0:=by
 obtain ⟨q,e,nd⟩:=p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd d 0
 rw[map_zero,sub_zero] at e nd
 have c:q.coeff 0≠0:=mt X_dvd_iff.mpr nd
 have b:v (emb L (C (q.coeff 0)))=1:=by
  refine le_antisymm (a _) ?_
  have f:=mul_le_mul_of_nonneg_left (a (C (q.coeff 0)⁻¹))
   (show 0<=v (emb L (C (q.coeff 0))) from zero_le)
  rw[<- map_mul,<- map_mul,<- map_mul,mul_inv_cancel₀ c,
   map_one,map_one,map_one,mul_one] at f
  exact f
 have g:v (emb L q)=1:=by
  apply Eq.trans _ b
  apply v.map_eq_of_sub_lt
  rw[b,<- map_sub]
  obtain ⟨r,hr⟩:=X_dvd_sub_C (p:=q)
  rw[hr,map_mul,map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (a r)) h
 calc
  v (emb L p)
  _=v (emb L (X^(p.rootMultiplicity 0)*q)):=congrArg (fun p=> v (emb L p)) e
  _=_:=by rw[map_mul,map_pow,map_mul,map_pow,g,mul_one]
end
private def Represents{Γ:Type*} [LinearOrderedCommGroupWithZero Γ](g u:Γ)(r:ℝ):Prop:=
 ∃ (m:ℕ)(z:ℤ),0 < m/\u^m=g^z/\r*m=z
section
variable {Γ:Type*} [LinearOrderedCommGroupWithZero Γ]
variable {g u v:Γ}{r s:ℝ}
private lemma Represents.compare(c:0<g)(e:g<1)(a:Represents g u r)(b:Represents g v s)(h:u<=v):s<=r:=by
 obtain ⟨m,z,hm,a,hr⟩:=a;obtain ⟨n,w,hn,b,hs⟩:=b
 have d:g^(z*n)<=g^(w*m):=by
  rw[zpow_mul,zpow_mul,zpow_natCast,zpow_natCast,<- a,<- b,
   <- pow_mul,<- pow_mul,Nat.mul_comm n m]
  exact pow_le_pow_left₀ zero_le h _
 have f:(w:ℝ)*m<=(z:ℝ)*n:=by
  exact_mod_cast (zpow_le_zpow_iff_right_of_lt_one₀ c e).mp d
 apply le_of_mul_le_mul_right _ (show (0:ℝ) < m*(n:ℝ) by positivity)
 rw[<- hs,<- hr] at f;linarith
private lemma Represents.product(c:0<g)(a:Represents g u r)(b:Represents g v s):Represents g (u*v) (r+s):=by
 obtain ⟨m,z,hm,a,hr⟩:=a;obtain ⟨n,w,hn,b,hs⟩:=b;refine ⟨m*n,z*n+w*m,Nat.mul_pos hm hn,?_,?_⟩
 .rw[mul_pow,zpow_add₀ c.ne',zpow_mul,zpow_mul,zpow_natCast,
   zpow_natCast,<- a,<- b,<- pow_mul,<- pow_mul,Nat.mul_comm n m]
 .push_cast
  rw[<- hr,<- hs];ring
end
section
variable {L:Type} [Field L]{Γ:Type*} [LinearOrderedCommGroupWithZero Γ]
variable (v:Valuation (Ext L) Γ)
private lemma uD0p(h:v (emb L X)<1)(a: ∀ p:L[X],v (emb L p)<=1)(u:Ext L)(b:u≠0):
  ∃ r:ℝ,Represents (v (emb L X)) (v u) r:=by
 obtain ⟨m,t,hm,_,hv⟩:=v.exists_map_pow_eq_map_algebraMap_of_isAlgebraic
  (Algebra.IsAlgebraic.isAlgebraic (R:=FractionRing L[X]) u)
 obtain ⟨p,q,hq,rfl⟩:=IsFractionRing.div_surjective L[X] t
 have d:p≠0:=by
  rintro rfl;simp only[map_zero,zero_div] at hv;exact (pow_ne_zero m ((v.ne_zero_iff).mpr b)) hv
 have e:q≠0:=nonZeroDivisors.ne_zero hq;let z:ℤ:=(p.rootMultiplicity 0:ℤ)-q.rootMultiplicity 0;refine ⟨(z:ℝ)/m,m,z,hm,?_,div_mul_cancel₀ _ (by positivity)⟩
 rw[hv,map_div₀,map_div₀];change v (emb L p)/v (emb L q)=_^((p.rootMultiplicity 0:ℤ)-q.rootMultiplicity 0)
 rw[zpow_sub₀,zpow_natCast,zpow_natCast,uAnK v h a p d,
  uAnK v h a q e]
 apply (v.ne_zero_iff).mpr;intro c;exact X_ne_zero (emb_inj L (c.trans (map_zero _).symm))
end
lemma uCXF(L:Type) [Field L] [CharP L 2]:Nonempty (Measure L):=by
 classical
 obtain ⟨B,h,bd⟩:=uD0q L;let v:=B.valuation;let g:=v (emb L X)
 have b:0<g:=by
  refine pos_of_ne_zero ((v.ne_zero_iff).mpr ?_);intro i;exact X_ne_zero (emb_inj L (i.trans (map_zero _).symm))
 have f: ∀ u:Ext L,∃ r:ℝ,u≠0->Represents g (v u) r:=by
  intro u
  by_cases e:u≠0
  .obtain ⟨r,hr⟩:=uD0p v h bd u e
   exact ⟨r,fun _=> hr⟩
  .exact ⟨0,fun h=> False.elim (e h)⟩
 choose ord ho using f
 have uniq {u:Ext L}{a:ℝ}(hu:u≠0)(ha:Represents g (v u) a):ord u=a:=
  le_antisymm (Represents.compare b h ha (ho u hu) le_rfl)
   (Represents.compare b h (ho u hu) ha le_rfl)
 refine ⟨⟨ord,?_,?_,?_⟩⟩
 .intro u z hu hz
  refine uniq (mul_ne_zero hu hz) ?_;rw[map_mul];exact Represents.product b (ho u hu) (ho z hz)
 .intro u z s hu hz
  rcases hu with rfl | hu
  .simpa only [zero_add] using hz
  rcases hz with rfl | hz
  .simp only[add_zero]
   exact Or.inr hu
  by_cases d:z=0
  .rw[d,add_zero]
   exact Or.inr hu
  by_cases c:u=0
  .rw[c,zero_add]
   exact Or.inr hz
  by_cases he:u+z=0
  .exact Or.inl he
  right
  rcases v.map_add' u z with hw|hw
  .exact le_trans hu (Represents.compare b h (ho _ he) (ho _ c) hw)
  .exact le_trans hz (Represents.compare b h (ho _ he) (ho _ d) hw)
 .intro p hp
  apply uniq
  .intro he
   exact hp (emb_inj L (he.trans (map_zero _).symm))
  refine ⟨1,p.rootMultiplicity 0,one_pos,?_,?_⟩
  .rw[pow_one,zpow_natCast]
   exact uAnK v h bd p hp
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
local notation (priority:=high) "X" => Polynomial.X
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
def h:BiPoly L:=C g.a*X^4+C g.b*X^2+C g.c
def f:BiPoly L:=C g.a.derivative*X^5+C g.u*X^4+C g.b.derivative*X^3+
 C g.v*X^2+C g.c.derivative*X+C g.w
def E(p:L[X]):=g.u+(g.a*p).derivative
def D(p:L[X]):=g.v+(g.b*p).derivative
lemma h_add(p z:L[X]):
  g.h.eval (p+z)=g.h.eval p+g.a*z^4+g.b*z^2:=by
 simp only[h,eval_add,eval_mul,eval_pow,eval_X,eval_C,CharTwo.add_sq];rw[show (p+z)^4=p^4+z^4 from add_pow_char_pow p z 2 2];ring
lemma h_eval(p:L[X]):g.h.eval p=g.a*p^4+g.b*p^2+g.c:=by simp[h]
lemma f_eval(p:L[X]):g.f.eval p=g.a.derivative*p^5+g.u*p^4+g.b.derivative*p^3+
 g.v*p^2+g.c.derivative*p+g.w:=by simp[f]
lemma f_shift(p z:L[X])(j:g.f.eval p=g.h.eval p*p.derivative):
  g.f.eval (p+z)+g.h.eval (p+z)*p.derivative =
  (g.h.eval p).derivative*z+g.D p*z^2+g.b.derivative*z^3+g.E p*z^4+g.a.derivative*z^5:=by
 have c:(p+z)^2=p^2+z^2:=CharTwo.add_sq p z
 have d:(p+z)^4=p^4+z^4:=by
  rw[show 4=2*2 by decide,pow_mul,c,CharTwo.add_sq,<-pow_mul,<-pow_mul]
 have i:(p+z)^3=(p^2+z^2)*(p+z):=by rw[<-c];ring
 have e:(p+z)^5=(p^4+z^4)*(p+z):=by rw[<-d];ring
 have l:(p^2).derivative=0:=by simp[pow_two,CharTwo.add_self_eq_zero,mul_comm]
 have k:(p^4).derivative=0:=by rw[show 4=2*2 by decide,pow_mul];simp[pow_two,CharTwo.add_self_eq_zero,mul_comm]
 have h0:g.f.eval p+g.h.eval p*p.derivative=0:=by rw[j,CharTwo.add_self_eq_zero]
 rw[g.h_add,g.f_eval,e,d,i,c];rw[g.f_eval,g.h_eval] at h0;simp only[g.h_eval,derivative_add,derivative_mul,k,l,D,E];linear_combination h0
structure Sect (B:ℕ) where
 P:L[X]
 good:g.h.eval P≠0
 eq:g.f.eval P=g.h.eval P*P.derivative
 cap:rootMultiplicity 0 (g.h.eval P)<=B
end Curve
def ordB(B:ℕ)(p:L[X]):ℕ:=if p=0 then B else rootMultiplicity 0 p
def cut(p:L[X])(k:ℕ):=(X:L[X])^k∣p
lemma cut_ord{p:L[X]}{n:ℕ}(a:p≠0):cut p n<->n<=rootMultiplicity 0 p:=by rw[le_rootMultiplicity_iff a,C_0,sub_zero];rfl
lemma cut.toOrd{p:L[X]}{n B:ℕ}(h:cut p n)(a:n<=B):n<=ordB B p:=by
 unfold ordB;split_ifs with z
 .exact a
 exact (cut_ord z).mp h
lemma cut.down{p:L[X]}{n m:ℕ}(h:cut p n)(a:m<=n):cut p m:=
 dvd_trans (pow_dvd_pow _ a) h
lemma cutB(p:L[X])(B:ℕ):cut p (ordB B p):=by
 unfold ordB;split_ifs with z
 .rw[z];exact dvd_zero _
 exact (cut_ord z).mpr le_rfl
lemma cut.mul{p q:L[X]}{n m:ℕ}(h:cut p n)(k:cut q m):cut (p*q) (n+m):=by unfold cut;rw[pow_add];exact mul_dvd_mul h k
lemma cut.pow{p:L[X]}{n:ℕ}(h:cut p n)(m:ℕ):cut (p^m) (m*n):=by unfold cut;rw[Nat.mul_comm,pow_mul];exact pow_dvd_pow_of_dvd h m
lemma cut.add{p q:L[X]}{n:ℕ}(h:cut p n)(k:cut q n):cut (p+q) n:=dvd_add h k
lemma cut.deriv{p:L[X]}{n:ℕ}(h:cut p n):cut p.derivative (n-1):=by
 obtain ⟨q,rfl⟩:=h;rw[derivative_mul,derivative_X_pow];exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)
end
section
namespace Curve
variable {g:Curve L}{B:ℕ}
namespace Sect
section
def r(s:g.Sect B):ℕ:=rootMultiplicity 0 (g.h.eval s.P)
def a(g:Curve L)(B:ℕ):ℕ:=ordB B g.a
def b(g:Curve L)(B:ℕ):ℕ:=ordB B g.b
def d(s:g.Sect B):ℕ:=ordB B (g.D s.P)
def e(s:g.Sect B):ℕ:=ordB B (g.E s.P)
def M(s:g.Sect B)(j:ℕ):ℕ:=if j=0 then 0 else
 min s.r (min (a g B+4*j) (min (b g B+2*j) (min (s.e+3*j+1) (s.d+j+1))))
def m(s:g.Sect B)(j:ℕ):ℕ:=s.M (j+1)-s.M j
variable (s:g.Sect B)
@[simp] theorem zero:s.M 0=0:=by simp[M]
lemma rc:s.r<=B:=s.cap
lemma leR(j:ℕ):s.M j<=s.r:=by unfold M;split_ifs<;>omega
lemma ca(j:ℕ):s.M j<=a g B+4*j:=by unfold M;split_ifs<;>omega
lemma cb(j:ℕ):s.M j<=b g B+2*j:=by unfold M;split_ifs<;>omega
lemma ce(j:ℕ):s.M j<=s.e+3*j+1:=by unfold M;split_ifs<;>omega
lemma cd(j:ℕ):s.M j<=s.d+j+1:=by unfold M;split_ifs<;>omega
lemma mono(j:ℕ):s.M j<=s.M (j+1):=by
 simp only[M,Nat.succ_ne_zero,ite_false]
 split<;>omega
lemma step(j:ℕ):s.M j+s.m j=s.M (j+1):=Nat.add_sub_of_le (s.mono j)
lemma full:s.M B=s.r:=by have:=s.rc;unfold M;split_ifs<;>omega
lemma conc(j:ℕ)(f:0< j):s.m j<=s.m (j-1):=by
 have h:=s.step j;have c:=s.step (j-1);rw[Nat.sub_add_cancel f] at c;have r:=s.leR (j-1);have a:=s.ca (j-1);have b:=s.cb (j-1);have e:=s.ce (j-1);have d:=s.cd (j-1);have o:=s.leR (j+1);have i:=s.ca (j+1);have k:=s.cb (j+1);have n:=s.ce (j+1);have l:=s.cd (j+1);have h0:s.M j=min s.r (min (Sect.a g B+4*j) (min (Sect.b g B+2*j) (min (s.e+3*j+1) (s.d+j+1)))):=ite_eq_right (by omega)
 omega
lemma cutR:cut (g.h.eval s.P) s.r:=(cut_ord s.good).mpr le_rfl
lemma same_le(t:g.Sect B)(j:ℕ)(c:cut (s.P+t.P) j):s.M j<=t.M j:=by
 by_cases z:j=0
 .simp[z]
 have l:=s.ca j;have m:=s.cb j;have n:=s.leR j;have top:=s.rc;have v:=s.cd j;have w:=s.ce j;have i:cut g.a (a g B):=cutB _ _;have k:cut g.b (b g B):=cutB _ _;have T:=s.cutR.down n;have R:=((T.add ((i.mul (c.pow 4)).down l)).add ((k.mul (c.pow 2)).down m));rw[<-g.h_add,<-add_assoc,CharTwo.add_self_eq_zero,zero_add] at R;have q:s.M j<=t.r:=(cut_ord t.good).mp R
 have E:cut (g.E s.P+g.E t.P) (a g B+j-1):=by
  convert (i.mul c).deriv using 1
  unfold E;rw[add_add_add_comm,CharTwo.add_self_eq_zero,zero_add,<-derivative_add,<-mul_add]
 have D:cut (g.D s.P+g.D t.P) (b g B+j-1):=by
  convert (k.mul c).deriv using 1
  unfold D;rw[add_add_add_comm,CharTwo.add_self_eq_zero,zero_add,<-derivative_add,<-mul_add]
 have h:=((cutB _ B).down (show s.M j-(3*j+1)<=s.e by omega)).add (E.down (by omega))
 have f:=((cutB _ B).down (show s.M j-(j+1)<=s.d by omega)).add (D.down (by omega))
 rw[<-add_assoc,CharTwo.add_self_eq_zero,zero_add] at h f;have p:s.M j-(3*j+1)<=t.e:=h.toOrd (by omega)
 have o:s.M j-(j+1)<=t.d:=f.toOrd (by omega)
 conv_rhs=> unfold M;rw[ite_eq_right z]
 omega
lemma same(t:g.Sect B)(j:ℕ)(a:cut (s.P+t.P) j):s.M j=t.M j:=
 le_antisymm (s.same_le t j a) (t.same_le s j (by rwa[add_comm]))
end
section
variable (s:g.Sect B)
lemma shift_h:
  g.h.comp (C s.P+X)=C (g.h.eval s.P)+C g.a*X^4+C g.b*X^2:=by
 apply Polynomial.funext;intro z
 simp only[eval_comp,eval_add,eval_C,eval_X,eval_mul,eval_pow,g.h_add]
lemma shift_f:
  g.f.comp (C s.P+X)+g.h.comp (C s.P+X)*C s.P.derivative=
   C (g.h.eval s.P).derivative*X+C (g.D s.P)*X^2+C g.b.derivative*X^3+
   C (g.E s.P)*X^4+C g.a.derivative*X^5:=by
 apply Polynomial.funext;intro z
 simp only[eval_comp,eval_add,eval_C,eval_X,eval_mul,eval_pow];exact g.f_shift s.P z s.eq
private lemma residue_eq(p:BiPoly L)(y:L[X]):
  residue (p.comp (C y+X))=taylor (y.eval 0) (residue p):=by
 simp only[residue,Polynomial.map_comp,Polynomial.map_add,Polynomial.map_X,Polynomial.map_C,
  coe_evalRingHom,taylor_apply,add_comm]
private lemma at_zero{p:L[X]}{n j r:ℕ}(h:cut p n)(b:r<=n+j):
  (X:L[X])^r∣C (p.eval 0)*X^j:=by
 by_cases z:r<=j
 .exact dvd_mul_of_dvd_right (pow_dvd_pow _ z) _
 have q:cut p 1:=h.down (by omega)
 have e:p.eval 0=0:=by
  obtain ⟨a,h⟩:=q;rw[h,eval_mul,eval_pow,eval_X,pow_one,zero_mul]
 simp[e]
lemma first_h:(X-C (s.P.eval 0))^s.m 0∣residue g.h:=by
 have r:=s.leR 1;have c:=s.ca 1;have d:=s.cb 1
 have h0:s.m 0=s.M 1:=by simp[m]
 rw[h0,<-uqU,<-residue_eq,s.shift_h]
 simp only[residue,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
  Polynomial.map_X,Polynomial.map_C,coe_evalRingHom]
 refine dvd_add (dvd_add ?_ (at_zero (cutB _ B) (by change s.M 1<=a g B+4;omega)))
  (at_zero (cutB _ B) (by change s.M 1<=b g B+2;omega))
 simpa using at_zero (j:=0) s.cutR (by simpa using r)
lemma first_f:(X-C (s.P.eval 0))^s.m 0∣residue g.f:=by
 have r:=s.leR 1;have c:=s.ca 1;have i:=s.cb 1;have l:=s.ce 1;have k:=s.cd 1
 have h0:s.m 0=s.M 1:=by simp[m]
 have z:=s.first_h;rw[h0,<-uqU,<-residue_eq] at z ⊢
 suffices v:(X:L[X])^s.M 1∣residue (g.f.comp (C s.P+X)+g.h.comp (C s.P+X)*C s.P.derivative) by
  rw[residue,Polynomial.map_add,Polynomial.map_mul] at v;exact (dvd_add_left (dvd_mul_of_dvd_left z _)).mp v
 rw[s.shift_f]
 simp only[residue,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
  Polynomial.map_X,Polynomial.map_C,coe_evalRingHom]
 apply dvd_add
 .apply dvd_add
  .apply dvd_add
   .apply dvd_add
    .simpa only [pow_one] using at_zero (j:=1) (r:=s.M 1) s.cutR.deriv (by omega)
    .exact at_zero (cutB _ B) (by change s.M 1<=s.d+2;omega)
   .exact at_zero (cutB _ B).deriv (by change s.M 1<=b g B-1+3;omega)
  .exact at_zero (cutB _ B) (by change s.M 1<=s.e+4;omega)
 .exact at_zero (cutB _ B).deriv (by change s.M 1<=a g B-1+5;omega)
end
end Sect
end Curve
end
section
section
lemma cut.flip{p q:L[X]}{n:ℕ}(h:cut (p+q) n):cut p n<->cut q n:=by
 constructor
 .intro a
  simpa [<-add_assoc,CharTwo.add_self_eq_zero] using a.add h
 .intro b
  simpa [add_assoc,CharTwo.add_self_eq_zero] using h.add b
structure Exact (p:L[X])(k:ℕ):Prop where
 low:cut p k
 strict: ¬cut p (k+1)
lemma Exact.ne{p:L[X]}{k:ℕ}(h:Exact p k):p≠0:=by intro z;exact h.strict (z ▸ (dvd_zero ((X:L[X])^(k+1))))
lemma Exact.order{p:L[X]}{k:ℕ}(h:Exact p k):rootMultiplicity 0 p=k:=by
 have b:=(cut_ord h.ne).mp h.low;have a:=mt (cut_ord h.ne).mpr h.strict;omega
lemma Exact.lo{p q:L[X]}{j m k B:ℕ}(h:Exact p j)(c:cut (q*p^m) k)(a:k<=B+m*j):k<=ordB B q+m*j:=by
 by_cases z:q=0
 .simpa [ordB,z] using a
 have R:=(cut_ord (mul_ne_zero z (pow_ne_zero m h.ne))).mp c
 have b (l:ℕ):rootMultiplicity 0 (p^l)=l*j:=by
  induction l with
  | zero=>simp
  | succ n ih=>
   rw[pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n h.ne) h.ne),ih,h.order,Nat.succ_mul]
 rw[rootMultiplicity_mul (mul_ne_zero z (pow_ne_zero m h.ne)),b] at R;rwa [ordB,ite_eq_right z]
lemma Exact.crit{p q:L[X]}{j m k B:ℕ}(h:Exact p j)(a:k<=B+m*j):
  cut (q*p^m) k<->k<=ordB B q+m*j:=
 ⟨fun c=>h.lo c a,fun le=>((cutB q B).mul (h.low.pow m)).down le⟩
lemma Exact.branch{p q u v:L[X]}{j k B:ℕ}(h:Exact u j)(g:Exact v j)(e:Exact (u+v) j)(c:k<=B+2*j)(a:cut (p*u^4+q*u^2) k)(b:cut (p*v^4+q*v^2) k):k<=ordB B p+4*j:=by
 have d:cut (p*(u+v)^2) (k-2*j):=by
  have i:cut ((p*u^2+q)*u^2) k:=by convert a using 1;ring
  have m:cut ((p*v^2+q)*v^2) k:=by convert b using 1;ring
  have f:=(cutB (p*u^2+q) B).down (show k-2*j<=ordB B (p*u^2+q) by
   have:=h.lo i c;omega)
  have l:=(cutB (p*v^2+q) B).down (show k-2*j<=ordB B (p*v^2+q) by
   have:=g.lo m c;omega)
  rw[CharTwo.add_sq,mul_add];simpa [add_add_add_comm (p*u^2) q _ q,CharTwo.add_self_eq_zero] using f.add l
 have:=e.lo d (show k-2*j<=B+2*j by omega)
 omega
namespace Curve.Sect
variable {g:Curve L}{B:ℕ}
variable (s t:g.Sect B){j:ℕ}(same:Exact (s.P+t.P) j)(hs:0< s.m j)(ht:0< t.m j)
include same hs ht
lemma hsquare:cut (g.a*(s.P+t.P)^4+g.b*(s.P+t.P)^2) (s.M j+1):=by
 have H:s.M j=t.M j:=s.same t j same.low;have s0:=s.step j;have d:=t.step j;have c:=s.leR (j+1);have f:=t.leR (j+1)
 have e:=g.h_add s.P (s.P+t.P);rw[<-add_assoc s.P,CharTwo.add_self_eq_zero,zero_add,add_assoc] at e;have D:=s.cutR.down (show s.M j+1<=s.r by omega)
 exact (cut.flip (p:=g.h.eval s.P) (q:=g.a*(s.P+t.P)^4+g.b*(s.P+t.P)^2)
  (n:=s.M j+1) (e ▸ t.cutR.down (by omega))).mp D
lemma fsquare(f:s.M j< a g B+4*j)(i:s.M j< b g B+2*j):
  cut (g.E s.P*(s.P+t.P)^4+g.D s.P*(s.P+t.P)^2) (s.M j+j):=by
 let z:=s.P+t.P
 have H:s.M j=t.M j:=s.same t j same.low
 have s0:=s.step j;have l:=t.step j;have k:=s.leR (j+1);have m:=t.leR (j+1)
 have e:=g.f_shift s.P (s.P+t.P) s.eq
 rw[<-add_assoc s.P,CharTwo.add_self_eq_zero,zero_add,t.eq,<-mul_add,add_comm t.P.derivative,
  <-derivative_add] at e
 have zd:cut (g.h.eval t.P*z.derivative) (s.M j+j):=(t.cutR.mul same.low.deriv).down (by omega)
 have h0:cut ((g.h.eval s.P).derivative*z) (s.M j+j):=(s.cutR.deriv.mul same.low).down (by omega)
 have c:cut (g.a.derivative*z^5) (s.M j+j):=by
  have x:cut g.a (a g B):=cutB _ _
  exact (x.deriv.mul (same.low.pow 5)).down (by omega)
 have d:cut (g.b.derivative*z^3) (s.M j+j):=by
  have x:cut g.b (b g B):=cutB _ _
  exact (x.deriv.mul (same.low.pow 3)).down (by omega)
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
 exact eq.symm ▸ ((zd.add h0).add d).add c
end Curve.Sect
end
namespace Curve.Sect
variable {g:Curve L}{B:ℕ}
variable (s t:g.Sect B){j:ℕ}(jp:0< j)(same:Exact (s.P+t.P) j)(hs:0< s.m j)(ht:0< t.m j)
include jp same hs ht
lemma active:
  (s.M j=a g B+4*j/\s.M j=b g B+2*j) \/
  (s.M j< a g B+4*j/\s.M j< b g B+2*j/\s.M j=s.e+3*j+1/\s.M j=s.d+j+1):=by
 have r:=s.leR (j+1);have m:=s.step j;have rc:=s.rc;have k:=s.ca j;have l:=s.cb j
 have p:=s.hsquare t same hs ht;have h:=p.flip;rw[same.crit (B:=B) (by omega),same.crit (B:=B) (by omega)] at h
 change s.M j+1<=a g B+4*j<->s.M j+1<=b g B+2*j at h
 by_cases c:s.M j<a g B+4*j
 .have i:=h.mp c
  have f:=(s.fsquare t same hs ht c i).flip;rw[same.crit (B:=B) (by omega),same.crit (B:=B) (by omega)] at f
  change s.M j+j<=s.e+4*j<->s.M j+j<=s.d+2*j at f
  have h0:s.M j=min s.r (min (Sect.a g B+4*j) (min (Sect.b g B+2*j) (min (s.e+3*j+1) (s.d+j+1)))):=
   ite_eq_right jp.ne'
  right;omega
 left;omega
lemma fork:s.m j+t.m j<=s.m (j-1):=by
 have H:=s.same t j same.low;have f:=s.step j;have h:=t.step j;have low:=s.step (j-1)
 rw[Nat.sub_add_cancel jp] at low;rcases s.active t jp same hs ht with ⟨av,bv⟩|⟨av,bv,ev,dv⟩
 .have d:=s.ca (j-1);have b:=s.cb (j+1);have c:=t.cb (j+1)
  omega
 .have a:Exact (t.P+s.P) j:=by rwa [add_comm]
  have g:=t.active s jp a ht hs;have e:=s.ce (j-1);have ds:=s.cd (j+1);have dt:=t.cd (j+1)
  omega
lemma two(u:g.Sect B)(b:Exact (s.P+u.P) j)(f:Exact (t.P+u.P) j)(d:0< u.m j):False:=by
 have h:(s.P+t.P)+(s.P+u.P)=t.P+u.P:=by
  rw[add_add_add_comm,CharTwo.add_self_eq_zero,zero_add]
 have c:Exact ((s.P+t.P)+(s.P+u.P)) j:=h.symm ▸ f;have rc:=s.rc;have k:=s.leR j;have l:=s.step j;have i:=s.leR (j+1)
 rcases s.active t jp same hs ht with ⟨av,bv⟩|⟨av,bv,ev,dv⟩
 .have r:=same.branch b c (B:=B) (by omega) (s.hsquare t same hs ht) (s.hsquare u b hs d)
  change s.M j+1<=a g B+4*j at r;omega
 .have r:=same.branch b c (B:=B) (by omega) (s.fsquare t same hs ht av bv)
   (s.fsquare u b hs d av bv)
  change s.M j+j<=s.e+4*j at r;omega
end Curve.Sect
namespace Curve
section
variable {g:Curve L}{B:ℕ}
def Prim(g:Curve L):=residue g.f≠0\/residue g.h≠0
lemma small_a(g:Curve L):1<(rootMultiplicity 0 g.a)->g.a.derivative.eval 0=0:=by
 intro b;have c:g.a≠0:=by intro z;simp[z] at b
 have h:=((cut_ord c).mpr (show 2<=_ from b)).deriv;obtain ⟨q,hq⟩:=h;rw[hq,eval_mul,eval_pow,eval_X];simp
def firstCap(g:Curve L):ℕ:=if 1< rootMultiplicity 0 g.a then 4 else 5
lemma uAzo(g:Curve L)(a:g.Prim):
  ∃p:L[X],p≠0/\p.natDegree<=g.firstCap/\(p=residue g.f\/p=residue g.h)/\∀ {B:ℕ}(s:g.Sect B),(X-C (s.P.eval 0))^s.m 0∣p:=by
 rcases a with h|h
 .refine ⟨_,h,?_,Or.inl rfl,fun s=>s.first_f⟩
  simp only[firstCap,residue,f,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,
    Polynomial.map_C,Polynomial.map_X,coe_evalRingHom]
  split_ifs with high
  .simp only[g.small_a high,C_0,zero_mul,zero_add]
   compute_degree!
  .compute_degree!
 .refine ⟨_,h,?_,Or.inr rfl,fun s=>s.first_h⟩
  have d:(residue g.h).natDegree<=4:=by
   simp only[residue,Curve.h,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,
     Polynomial.map_C,Polynomial.map_X,coe_evalRingHom]
   compute_degree!
  exact d.trans (by unfold firstCap;split_ifs<;>decide)
lemma head_poly(g:Curve L)(a:g.Prim):
  ∃p:L[X],p≠0/\p.natDegree<=g.firstCap/\∀ {B:ℕ}(s:g.Sect B),(X-C (s.P.eval 0))^s.m 0∣p:=by
 obtain ⟨p,h,d,_,s⟩:=g.uAzo a;exact ⟨p,h,d,s⟩
namespace Sect
variable (s t:g.Sect B)
def key(s:g.Sect B)(j:ℕ):=List.ofFn (fun k:Fin (j+1)=>s.P.coeff k.val)
@[simp] theorem key_len (j:ℕ):(s.key j).length=j+1:=by simp[key]
lemma key0:s.key 0=[s.P.eval 0]:=by simp[key,List.ofFn_succ,coeff_zero_eq_eval_zero]
lemma keyeq(j:ℕ):s.key j=t.key j<->cut (s.P+t.P) (j+1):=by
 rw[cut,<-CharTwo.sub_eq_add,X_pow_dvd_iff];constructor
 .intro z k hk
  rw[coeff_sub,sub_eq_zero];have a:=congrArg (fun l:List L=>l[k]?) z
  simpa [-List.ofFn_succ,key,hk] using a
 intro h;apply congrArg List.ofFn;funext k;have e:=h k.val k.isLt;rwa [coeff_sub,sub_eq_zero] at e
lemma key_iff(j:ℕ):keyMatches (s.key j) t.P<->t.key j=s.key j:=by
 rw[t.keyeq,cut,<-CharTwo.sub_eq_add,X_pow_dvd_iff];constructor
 .intro h k hk
  rw[coeff_sub,sub_eq_zero];simpa [-List.ofFn_succ,key] using h ⟨k,by rw[key_len];exact hk⟩
 intro h i;have e:=h i.val (by simpa only [key_len] using i.isLt)
 rw[coeff_sub,sub_eq_zero] at e;exact e.trans (List.get_ofFn (fun k:Fin (j+1)=>s.P.coeff k.val) i).symm
lemma same_m{j:ℕ}(h:s.key j=t.key j):s.m j=t.m j:=by
 have v:=(s.keyeq t j).mp h;rw[m,m,s.same t (j+1) v,s.same t j (v.down (by omega))]
lemma head_sum(a:g.Prim)(S:Finset (g.Sect B))(c:Set.InjOn (fun s:g.Sect B=>s.key 0) ↑S):
  (∑s∈S,s.m 0)<=g.firstCap:=by
 obtain ⟨p,a,hc,h⟩:=g.head_poly a
 have b:(∏s∈S,(X-C (s.P.eval 0))^s.m 0)∣p:=by
  apply Finset.prod_dvd_of_coprime
  .intro i hi j hj ne
   refine (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
    (sub_ne_zero.mpr ?_))).pow
   intro e;exact ne (c hi hj (by simp[key0,e]))
  exact fun s _=>h s
 have d:=(natDegree_le_of_dvd b a).trans hc;rw[natDegree_prod _ _ (fun s _=>pow_ne_zero _ (X_sub_C_ne_zero _))] at d
 simpa only [natDegree_pow,natDegree_X_sub_C,mul_one] using d
lemma le_first(a:g.Prim):s.m 0<=5:=by
 have t:=head_sum a {s} (by simp)
 simp only[Finset.sum_singleton] at t;exact t.trans (by unfold firstCap;split_ifs<;>decide)
lemma growth(c:g.Prim)(j:ℕ):s.M j<=4*j+1:=by
 induction j with
 | zero=>simp
 | succ j ih=>
  by_cases z:j=0
  .have h:=s.le_first c
   rw[z,<-s.step,zero];omega
  have a:=s.ca (j+1);have b:=s.cb (j+1);have e:=s.ce (j+1)
  have d:=s.cd (j+1);have r:=s.leR (j+1)
  have h0:s.M j=min s.r (min (Sect.a g B+4*j) (min (Sect.b g B+2*j) (min (s.e+3*j+1) (s.d+j+1)))):=
   ite_eq_right z
  omega
end Sect
end
section
variable {g:Curve L}{B:ℕ}{j:ℕ}
structure Layer (g:Curve L)(B j:ℕ) where
 S:Finset (g.Sect B)
 pos:∀s∈S,0< s.m j
 inj:Set.InjOn (fun s:g.Sect B=>s.key j) ↑S
 cover:∀s:g.Sect B,0< s.m j->∃t∈S,t.key j=s.key j
namespace Layer
variable (p:Layer g B j)
def children(j:ℕ)(S:Finset (g.Sect B))(a:g.Sect B):=S.filter (fun s=>s.key j=a.key j)
lemma sibling(S:Finset (g.Sect B))(b:Set.InjOn (fun s:g.Sect B=>s.key (j+1)) ↑S)(a:g.Sect B)
  {s t:g.Sect B}(c:s∈children j S a)(d:t∈children j S a)(e:s≠t):
  Exact (s.P+t.P) (j+1):=by
 obtain ⟨sm,se⟩:=Finset.mem_filter.mp c;obtain ⟨tm,te⟩:=Finset.mem_filter.mp d;exact ⟨(s.keyeq t j).mp (se.trans te.symm),fun h=>e (b sm tm ((s.keyeq t _).mpr h))⟩
lemma childBound(S:Finset (g.Sect B))(i:∀s∈S,0< s.m (j+1))(c:Set.InjOn (fun s:g.Sect B=>s.key (j+1)) ↑S)(a:g.Sect B):
  (∑s∈children j S a,s.m (j+1))<=a.m j:=by
 let A:=children j S a;change (∑s∈A,s.m (j+1))<=_
 by_cases q:A.Nonempty
 .obtain ⟨s,hs⟩:=q
  have b (t:g.Sect B)(ht:t∈A):=i t (Finset.mem_of_mem_filter t ht);have h:s.m j=a.m j:=s.same_m a (Finset.mem_filter.mp hs).2;rw[<-h]
  by_cases v:∃t∈A,s≠t
  .obtain ⟨t,ht,st⟩:=v
   have ex:=sibling S c a hs ht st
   have f:A={s,t}:=by
    ext u;simp only[Finset.mem_insert,Finset.mem_singleton];constructor
    .intro d
     by_contra! e
     exact s.two t (Nat.succ_pos j) ex (b s hs) (b t ht) u
      (sibling S c a hs d e.1.symm) (sibling S c a ht d e.2.symm) (b u d)
    rintro (rfl|rfl)<;>assumption
   rw[f,Finset.sum_pair st];simpa using s.fork t (Nat.succ_pos j) ex (b s hs) (b t ht)
  push_neg at v
  have one:A={s}:=by
   ext t;rw[Finset.mem_singleton]
   exact ⟨fun ht=>(v t ht).symm,fun h=>h.symm ▸ hs⟩
  rw[one,Finset.sum_singleton];simpa using s.conc (j+1) (Nat.succ_pos j)
 simp[Finset.not_nonempty_iff_eq_empty.mp q]
lemma group{M:Type*} [AddCommMonoid M](S:Finset (g.Sect B))(c:∀s∈S,0< s.m (j+1))(F:g.Sect B-> M):
  (∑a∈p.S,∑s∈children j S a,F s)=∑s∈S,F s:=by
 have H:Set.MapsTo (fun s:g.Sect B=>s.key j) ↑S ↑(p.S.image (fun a=>a.key j)):=by
  intro s hs;have b:=s.conc (j+1) (Nat.succ_pos j);simp only[Nat.succ_sub_one] at b;exact Finset.mem_image.mpr (p.cover s (lt_of_lt_of_le (c s hs) b))
 have a:=Finset.sum_fiberwise_of_maps_to H F;rw[Finset.sum_image p.inj] at a;exact a
lemma next_bound(S:Finset (g.Sect B))(b:∀s∈S,0< s.m (j+1))(c:Set.InjOn (fun s:g.Sect B=>s.key (j+1)) ↑S):
  (∑s∈S,s.m (j+1))<=∑a∈p.S,a.m j:=by
 rw[<-p.group S b];exact Finset.sum_le_sum (fun a _=>childBound S b c a)
lemma build(cap:∀S:Finset (g.Sect B),(∀s∈S,0< s.m j)->
  Set.InjOn (fun s:g.Sect B=>s.key j) ↑S->(∑s∈S,s.m j)<=5):
  ∃p:Layer g B j,(∑s∈p.S,s.m j)<=5:=by
 let A:=(Finset.range 6).filter (fun n=>∃S:Finset (g.Sect B),(∀s∈S,0< s.m j)/\
  Set.InjOn (fun s:g.Sect B=>s.key j) ↑S/\S.card=n)
 have ex:A.Nonempty:=by
  refine ⟨0,Finset.mem_filter.mpr ⟨by decide,∅,?_⟩⟩
  simp
 obtain ⟨n,hn,hi⟩:=Finset.exists_max_image A id ex;obtain ⟨_,S,pos,inj,rfl⟩:=Finset.mem_filter.mp hn;refine ⟨⟨S,pos,inj,?_⟩,cap S pos inj⟩;intro s hs
 by_contra! h
 have e:s∉S:=fun sm=>h s sm rfl
 have c:∀t∈insert s S,0< t.m j:=by
  intro t ht;rcases Finset.mem_insert.mp ht with rfl|tm
  .exact hs
  exact pos _ tm
 have d:Set.InjOn (fun t:g.Sect B=>t.key j) ↑(insert s S):=by
  intro a ha b hb k;rcases Finset.mem_insert.mp ha with rfl|ha'<;>rcases Finset.mem_insert.mp hb with rfl|hb'
  .rfl
  .exact False.elim (h b hb' k.symm)
  .exact False.elim (h a ha' k)
  .exact inj ha' hb' k
 have le:(insert s S).card<=5:=by
  apply le_trans _ (cap _ c d)
  simpa using Finset.sum_le_sum (s:=insert s S) (f:=fun _=>1)
   (g:=fun t=>t.m j) (fun t ht=>c t ht)
 have upper:(insert s S).card<=S.card:=hi (insert s S).card (Finset.mem_filter.mpr
  ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le le),_,c,d,rfl⟩)
 rw[Finset.card_insert_of_notMem e] at upper;omega
lemma uCBl(g:Curve L)(a:g.Prim)(B j:ℕ):
  ∃p:Layer g B j,(∑s∈p.S,s.m j)<=5:=by
 induction j with
 | zero=> exact build (fun S _ inj=>(Sect.head_sum a S inj).trans (by unfold firstCap;split_ifs<;> decide))
 | succ j ih=>
  obtain ⟨p,a⟩:=ih;exact build (fun S pos inj=>(p.next_bound S pos inj).trans a)
end Layer
end
end Curve
section
def frac(j:ℕ)(u:ℝ):ℝ:=min ((j+1:ℕ):ℝ) u-min (j:ℝ) u
lemma frac_nn(j:ℕ)(u:ℝ):0<=frac j u:=by
 unfold frac;exact sub_nonneg.mpr (min_le_min (by norm_num) le_rfl)
lemma frac_eq{j:ℕ}{u:ℝ}(a:u<=j):frac j u=0:=by
 unfold frac;rw[min_eq_right a,min_eq_right (a.trans (by norm_num)),sub_self]
namespace Curve.Sect
variable {g:Curve L}{B:ℕ}(s:g.Sect B)
def fee(s:g.Sect B)(n:ℕ)(z:ℝ):ℝ:=∑j∈Finset.range n,(s.m j:ℝ)*frac j z
lemma fee_step(j:ℕ)(z:ℝ):
 s.fee (j+1) z=s.fee j z+s.m j*frac j z:=Finset.sum_range_succ _ _
lemma fee_eq{z:ℝ}{j:ℕ}(a:(j:ℝ)<=z):s.fee j z=s.M j:=by
 induction j with
 | zero=>simp[fee]
 | succ j ih=>
  have h:(j:ℝ)<=z:=le_trans (by norm_num) a
  rw[s.fee_step,ih h,frac,min_eq_left a,min_eq_left h,<-s.step,Nat.cast_succ,Nat.cast_add];ring
lemma affine(z:ℝ)(e:0<=z){a b:ℝ}(f:0<=b)(bound:∀j:ℕ,(s.M j:ℝ)<=a+b*j)(n:ℕ):s.fee n z<=a+b*min (n:ℝ) z:=by
 induction n with
 | zero=>
  simp only[fee,Finset.range_zero,Finset.sum_empty,Nat.cast_zero,min_eq_left e,mul_zero,add_zero];have h:=bound 0;simp only[zero,Nat.cast_zero,mul_zero,add_zero] at h;exact h
 | succ n ih=>
  rcases le_total z (n:ℝ) with lo|hi
  .have h:z<=((n+1:ℕ):ℝ):=lo.trans (by norm_num)
   rw[s.fee_step,frac_eq lo,mul_zero,add_zero,min_eq_right h];rwa [min_eq_right lo] at ih
  rcases le_total ((n+1:ℕ):ℝ) z with be|mid
  .rw[s.fee_eq be,min_eq_left be]
   exact bound _
  rw[s.fee_step,s.fee_eq hi,frac,min_eq_left hi,min_eq_right mid];have d:=bound n;have c:=bound (n+1);rw[<-s.step,Nat.cast_add,Nat.cast_succ] at c;have i:=mul_le_mul_of_nonneg_right d (sub_nonneg.mpr mid);have k:=mul_le_mul_of_nonneg_right c (sub_nonneg.mpr hi);rw[Nat.cast_succ] at i;linarith
lemma fee_le{z:ℝ}(d:0<=z){a b:ℝ}(c:0<=b)(bound:∀j:ℕ,(s.M j:ℝ)<=a+b*j):
  s.fee B z<=a+b*z:=
 (s.affine z d c bound B).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (min_le_right _ _) c))
lemma fee_zero:s.fee B 0=0:=by exact Finset.sum_eq_zero (fun j _=>by rw[frac_eq (show (0:ℝ)<=j by positivity),mul_zero])
lemma small(a:g.Prim){z:ℝ}(b:0<=z):s.fee B z<=1+4*z:=
 s.fee_le b (by norm_num) (fun j=>by rw[add_comm];exact_mod_cast s.growth a j)
lemma fee_r{z:ℝ}(c:0<=z):s.fee B z<=s.r:=by simpa using s.fee_le c (a:=s.r) (b:=0) le_rfl (fun j=>by simpa using s.leR j)
lemma fee_a{z:ℝ}(b:0<=z):s.fee B z<=a g B+4*z:=
 s.fee_le b (by norm_num) (fun j=>by exact_mod_cast s.ca j)
lemma fee_b{z:ℝ}(a:0<=z):s.fee B z<=b g B+2*z:=
 s.fee_le a (by norm_num) (fun j=>by exact_mod_cast s.cb j)
lemma fee_e{z:ℝ}(a:0<=z):s.fee B z<=s.e+1+3*z:=
 s.fee_le a (by norm_num) (fun j=>by rw[add_right_comm];exact_mod_cast s.ce j)
lemma fee_d{z:ℝ}(a:0<=z):s.fee B z<=s.d+1+1*z:=
 s.fee_le a (by norm_num) (fun j=>by rw[add_right_comm,one_mul];exact_mod_cast s.cd j)
end Curve.Sect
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
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
structure Factors (g:Curve L)(m:Measure L) where
 θ:Fin 4->Ext L
 V:ℝ
 zero:0<=V
 cap:V<=if g.a=0 then 0 else (g.a.rootMultiplicity 0:ℝ)
 root:∀ j,(g.h.map (emb L)).eval (θ j)=0
 fn:∀ j,(g.f.map (emb L)).eval (θ j)≠0
 many:((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ) =
  5*V + ∑ j,(m.val ((g.f.map (emb L)).eval (θ j))-5*min 0 (m.val (θ j)))
 val:∀ P:L[X],g.h.eval P≠0 ->
  ((g.h.eval P).rootMultiplicity 0:ℝ)=V + ∑ j,max 0 (m.val (emb L P+θ j))
omit [CharP L 2] in
private lemma emb_ne{p:L[X]}(a:p≠0):emb L p≠0:=by
 intro e;apply a;apply IsFractionRing.injective L[X] (FractionRing L[X]);apply (algebraMap (FractionRing L[X]) (Ext L)).injective;rw[map_zero,map_zero];exact e
lemma uqR(L:Type) [Field L] [CharP L 2]:∃ m:Measure L,m.val 0=0:=by
 obtain ⟨m⟩:=uCXF L;let v:Ext L -> ℝ:=fun u=>if u=0 then 0 else m.val u
 have a {u:Ext L}(h:u≠0):v u=m.val u:=ite_eq_right h;refine ⟨⟨v,?_,?_,?_⟩,ite_eq_left rfl⟩
 .intro u z hu hz
  rw[a (mul_ne_zero hu hz),a hu,a hz,m.prod hu hz]
 .intro u z s hu hz
  by_cases b:u+z=0
  .exact Or.inl b
  rw[a b];apply m.add
  .by_cases he:u=0
   .exact Or.inl he
   rwa [a he] at hu
  .by_cases he:z=0
   .exact Or.inl he
   rwa [a he] at hz
 .intro p hp
  rw[a (emb_ne hp),m.pol hp]
private lemma split4{K:Type} [Field K] [CharP K 2] [IsAlgClosed K](a b c:K)(e:a≠0) :
  ∃ x y:K,b=a*(x^2+y^2)/\c=a*x^2*y^2:=by
 let q:K[X]:=C a*X^4+(C b*X^2+C c)
 have f:q.natDegree=4:=by
  have d:(C a*X^4).natDegree=4:=by rw[natDegree_C_mul e,natDegree_X_pow]
  unfold q
  rw[natDegree_add_eq_left_of_natDegree_lt,d]
  rw[d]
  exact lt_of_le_of_lt (show (C b*X^2+C c).natDegree<=2 by compute_degree) (by decide)
 obtain ⟨x,hx⟩:=IsAlgClosed.exists_root q (by
  intro h
  have g:q.natDegree=0:=natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h)
  omega)
 change q.eval x=0 at hx
 simp only[q,eval_add,eval_mul,eval_C,eval_pow,eval_X] at hx
 obtain ⟨y,hy⟩:=IsAlgClosed.exists_pow_nat_eq (b/a+x^2) (n:=2) (by decide)
 refine ⟨x,y,?_,?_⟩
 .rw[hy,add_left_comm,CharTwo.add_self_eq_zero,add_zero,mul_div_cancel₀ _ e]
 .have zz:a*x^4+b*x^2=c:=by
   rw[<- add_assoc] at hx
   exact (add_eq_zero_iff_eq_neg.mp hx).trans (CharTwo.neg_eq _)
  rw[<- zz,hy]
  calc
   _=a*x^2*x^2+x^2*(a*(b/a)):=by rw[mul_div_cancel₀ _ e];ring
   _=_:=by ring
private lemma uCCm{K:Type} [Field K] [CharP K 2](a b c x y:K)(d:b=a*(x^2+y^2))(e:c=a*x^2*y^2) :
  C a*X^4+C b*X^2+C c=C a*((X-C x)^2*(X-C y)^2):=by
 rw[d,e,sub_eq_add_neg,sub_eq_add_neg,CharTwo.neg_eq,CharTwo.neg_eq,CharTwo.add_sq,CharTwo.add_sq];simp only[map_mul,map_add,map_pow];ring
private lemma res4{K:Type} [Field K](a x y:K)(F:K[X])(b:F.natDegree<=5) :
  resultant F (C a*((X-C x)^2*(X-C y)^2)) 5 4 =
   a^5*(F.eval x)^2*(F.eval y)^2:=by
 have he:=resultant_mul_right F ((X-C x)^2) ((X-C y)^2) 5 b;simp only[natDegree_pow,natDegree_X_sub_C,mul_one] at he
 rw[resultant_C_mul_right,he,resultant_X_sub_C_pow_right F x 5 2 b,
  resultant_X_sub_C_pow_right F y 5 2 b]
 ring
omit [CharP L 2] in
private lemma uATI(m:Measure L)(a:m.val 0=0)(p:L[X]) :
  0<=m.val (emb L p):=by
 by_cases z:p=0
 .rw[z,map_zero,a]
 rw[m.pol z];positivity
omit [CharP L 2] in
private lemma sq_m(m:Measure L){x:Ext L}(h:x≠0) :
 m.val (x^2)=2*m.val x:=by rw[sq,m.prod h h,two_mul]
private lemma five_m(m:Measure L){x:Ext L}(h:x≠0) :
  m.val (x^5)=5*m.val x:=by
 have h2:=pow_ne_zero 2 h;rw[show x^5=x^2*x^2*x by ring,m.prod (mul_ne_zero h2 h2) h,m.prod h2 h2,sq_m m h]
 ring
private lemma uBOY(m:Measure L)
  {x y:Ext L}(b:x≠0)(h:m.val x < m.val y) :
  x+y≠0/\m.val (x+y)=m.val x:=by
 have a:x+y≠0:=by
  intro he;have e:=add_eq_zero_iff_eq_neg.mp he;rw[CharTwo.neg_eq] at e;exact h.ne (congrArg m.val e)
 refine ⟨a,le_antisymm ?_ ((m.add (u:=x) (v:=y) (s:=m.val x) (Or.inr le_rfl) (Or.inr h.le)).resolve_left a)⟩
 by_contra! h'
 have d:=m.add (u:=x+y) (v:=y) (s:=min (m.val (x+y)) (m.val y))
  (Or.inr (min_le_left _ _)) (Or.inr (min_le_right _ _))
 rw[add_assoc,CharTwo.add_self_eq_zero,add_zero] at d;exact (not_le_of_gt (lt_min h' h)) (d.resolve_left b)
private lemma add_order(m:Measure L)(b:m.val 0=0)(p:L[X])(x:Ext L)(h:emb L p+x≠0) :
  m.val (emb L p+x)=min 0 (m.val x)+max 0 (m.val (emb L p+x)):=by
 have a:=uATI m b p;obtain hx|hx:=le_or_gt 0 (m.val x)
 .have u:=(m.add (u:=emb L p) (v:=x) (s:=0) (Or.inr a) (Or.inr hx)).resolve_left h
  rw[min_eq_left hx,max_eq_right u,zero_add]
 .have c:x≠0:=by
   intro he;rw[he,b] at hx;exact lt_irrefl _ hx
  rw[add_comm,(uBOY m c (hx.trans_le a)).2,min_eq_right hx.le,max_eq_left hx.le,add_zero]
private lemma uA9B(m:Measure L)(f:m.val 0=0)
  {a b:L[X]}{x y:Ext L}(g:a≠0)(h:emb L b=emb L a*(x^2+y^2))(c:m.val x<0)(i:0<=m.val y):0<=m.val (emb L a)+2*m.val x:=by
 have j:x≠0:=by
  intro he;rw[he,f] at c;exact (lt_irrefl _) c
 obtain ⟨n,d⟩:=uBOY m j (c.trans_le i);have e:=uATI m f b;rw[h,<- CharTwo.add_sq,m.prod (emb_ne g) (pow_ne_zero _ n),sq_m m n,d] at e;exact e
private lemma uDKT(m:Measure L)(d:m.val 0=0)
  {a b c:L[X]}{x y:Ext L}(e:a≠0)(f:emb L b=emb L a*(x^2+y^2))(i:emb L c=emb L a*x^2*y^2) :
  0<=m.val (emb L a)+2*min 0 (m.val x)+2*min 0 (m.val y):=by
 rcases le_or_gt 0 (m.val x) with hx|hx<;>obtain hy|hy:=le_or_gt 0 (m.val y)
 .rw[min_eq_left hx,min_eq_left hy,mul_zero,add_zero,add_zero]
  exact uATI m d a
 .rw[min_eq_left hx,min_eq_right hy.le,mul_zero,add_zero]
  rw[add_comm (x^2)] at f;exact uA9B m d e f hy hx
 .rw[min_eq_right hx.le,min_eq_left hy,mul_zero,add_zero]
  exact uA9B m d e f hx hy
 .have g:x≠0:=by
   intro he;rw[he,d] at hx;exact (lt_irrefl _) hx
  have yn:y≠0:=by
   intro he;rw[he,d] at hy;exact (lt_irrefl _) hy
  rw[min_eq_right hx.le,min_eq_right hy.le];have h:=uATI m d c
  rw[i,m.prod (mul_ne_zero (emb_ne e) (pow_ne_zero _ g)) (pow_ne_zero _ yn),
   m.prod (emb_ne e) (pow_ne_zero _ g),sq_m m g,sq_m m yn] at h
  exact h
lemma uAE7(g:Curve L)(m:Measure L)(q:m.val 0=0)(d:g.a≠0)(rn:resultant g.f g.h 5 4≠0):Nonempty (Factors g m):=by
 let a:=emb L g.a;let F:=g.f.map (emb L);have an:a≠0:=emb_ne d;obtain ⟨x,y,hb,hc⟩:=split4 a (emb L g.b) (emb L g.c) an
 have n:g.h.map (emb L)=C a*((X-C x)^2*(X-C y)^2):=by
  simp only[Curve.h,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
   Polynomial.map_C,Polynomial.map_X]
  exact uCCm _ _ _ _ _ hb hc
 have fd:F.natDegree<=5:=by
  apply natDegree_map_le.trans;unfold Curve.f
  compute_degree
 have w:emb L (resultant g.f g.h 5 4)=a^5*(F.eval x)^2*(F.eval y)^2:=by
  rw[<- resultant_map_map,n];exact res4 a x y F fd
 have r:=emb_ne rn;rw[w] at r;have l:F.eval x≠0:=by intro e;rw[e,zero_pow (by decide:2≠0),mul_zero,zero_mul] at r;contradiction
 have fy:F.eval y≠0:=by intro e;rw[e,zero_pow (by decide:2≠0),mul_zero] at r;contradiction
 let V:=m.val a+2*min 0 (m.val x)+2*min 0 (m.val y);let t:Fin 4->Ext L:=![x,x,y,y]
 have s (j:Fin 4):t j=x\/t j=y:=by
  fin_cases j<;>simp[t]
 have v (f:Ext L -> ℝ) : ∑ j,f (t j)=2*f x+2*f y:=by
  rw[Fin.sum_univ_four];change f x+f x+f y+f y=_;ring
 refine ⟨⟨t,V,uDKT m q d hb hc,?_,?_,?_,?_,?_⟩⟩
 .rw[ite_eq_right d,<- m.pol d]
  change V<=m.val a;unfold V;linarith [min_le_left (0:ℝ) (m.val x),min_le_left (0:ℝ) (m.val y)]
 .intro j
  rw[n];rcases s j with e|e<;>rw[e]<;>simp
 .intro j
  change F.eval (t j)≠0;rcases s j with e|e
  .rwa [e]
  .rwa [e]
 .rw[<- m.pol rn,w,m.prod (mul_ne_zero (pow_ne_zero _ an) (pow_ne_zero _ l)) (pow_ne_zero _ fy),
   m.prod (pow_ne_zero _ an) (pow_ne_zero _ l),five_m m an,sq_m m l,sq_m m fy,
   v (fun z=>m.val ((g.f.map (emb L)).eval z)-5*min 0 (m.val z))]
  unfold V F;ring
 .intro p hp
  have e:emb L (g.h.eval p)=a*((emb L p+x)^2*(emb L p+y)^2):=by
   rw[<- eval_map_apply,n];simp only[eval_mul,eval_C,eval_pow,eval_add,eval_X,sub_eq_add_neg,CharTwo.neg_eq]
  have o:=emb_ne hp;rw[e] at o;have i:emb L p+x≠0:=by intro z;simp[z] at o
  have k:emb L p+y≠0:=by intro z;simp[z] at o
  rw[<- m.pol hp,e,m.prod an (mul_ne_zero (pow_ne_zero _ i) (pow_ne_zero _ k)),
   m.prod (pow_ne_zero _ i) (pow_ne_zero _ k),sq_m m i,sq_m m k,
   v (fun z=>max 0 (m.val (emb L p+z)))]
  unfold V;linarith [add_order m q p x i,add_order m q p y k]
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
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
namespace Measure
variable (m:Measure L)
def low(m:Measure L)(x:Ext L)(r:ℝ):Prop:=x=0\/r<=m.val x
lemma injective:Function.Injective (emb L):=
 (algebraMap (FractionRing L[X]) (Ext L)).injective.comp
  (IsFractionRing.injective L[X] (FractionRing L[X]))
lemma low_poly{p:L[X]}{j:ℕ}(d:cut p j):m.low (emb L p) j:=by
 by_cases z:p=0
 .exact Or.inl (by rw[z,map_zero])
 right
 rw[m.pol z];exact_mod_cast (cut_ord z).mp d
variable {m:Measure L}{x y:Ext L}{a b:ℝ}
lemma low.weaken(h:m.low x a)(c:b<=a):m.low x b:=h.imp_right (c.trans ·)
lemma low.plus(h:m.low x a)(k:m.low y a):m.low (x+y) a:=m.add h k
lemma low.mul(h:m.low x a)(k:m.low y b):m.low (x*y) (a+b):=by
 by_cases u:x=0
 .exact Or.inl (by simp[u])
 by_cases v:y=0
 .exact Or.inl (by simp[v])
 right;rw[m.prod u v];exact add_le_add (h.resolve_left u) (k.resolve_left v)
lemma low.pow(h:m.low x a)(j:ℕ):m.low (x^j) (j*a):=by
 induction j with
 | zero=>
  rw[pow_zero,Nat.cast_zero,zero_mul];simpa using m.low_poly (p:=1) (j:=0) (by simp[cut])
 | succ j ih=>
  rw[pow_succ,Nat.cast_succ,add_mul,one_mul];exact ih.mul h
lemma low.bound(h:m.low x a)(n:x≠0):a<=m.val x:=h.resolve_left n
variable (m:Measure L)
def dist(m:Measure L)(p:L[X])(θ:Ext L):ℝ:=max 0 (m.val (emb L p+θ))
lemma dist_nn(p:L[X])(θ:Ext L):0<=m.dist p θ:=le_max_left _ _
lemma dist_symm{p q:L[X]}{j:ℕ}(d:cut (p+q) j)(θ:Ext L)(n:emb L p+θ≠0):
  min (j:ℝ) (m.dist q θ)<=m.dist p θ:=by
 by_cases z:m.val (emb L q+θ)<=0
 .simp only[dist,max_eq_left z]
  exact (min_le_right _ _).trans (le_max_left _ _)
 have h:m.low (emb L q+θ) (m.dist q θ):=Or.inr (max_le (by linarith) le_rfl)
 have l:=((m.low_poly d).weaken (min_le_left _ _)).plus (h.weaken (min_le_right (j:ℝ) _));rw[map_add,add_assoc,<-add_assoc (emb L q),CharTwo.add_self_eq_zero,zero_add] at l;exact (l.bound n).trans (le_max_right _ _)
lemma dist_share{p q:L[X]}{j:ℕ}{θ:Ext L}(a:(j:ℝ)< m.dist p θ)(b:(j:ℝ)< m.dist q θ):cut (p+q) (j+1):=by
 let t:=min (m.dist p θ) (m.dist q θ);have c:(j:ℝ)< t:=lt_min a b
 have P:m.low (emb L p+θ) t:=by
  have v:=(lt_max_iff.mp a).resolve_left (by exact not_lt.mpr (by positivity))
  right;exact (min_le_left _ _).trans (max_le (by exact le_trans (by positivity) v.le) le_rfl)
 have Q:m.low (emb L q+θ) t:=by
  have v:=(lt_max_iff.mp b).resolve_left (by exact not_lt.mpr (by positivity))
  right;exact (min_le_right _ _).trans (max_le (by exact le_trans (by positivity) v.le) le_rfl)
 have w:=P.plus Q;rw[add_add_add_comm,CharTwo.add_self_eq_zero,add_zero,<-map_add] at w
 by_cases z:p+q=0
 .exact z ▸ dvd_zero _
 have h:=c.trans_le (w.bound (fun h=>z (injective (by rwa [map_zero]))))
 rw[m.pol z] at h;exact (cut_ord z).mpr (Nat.succ_le_of_lt (by exact_mod_cast h))
lemma test{c:L}(a:c≠0)(j:ℕ):
  m.val (emb L (C c*X^j))=j:=by
 have n:C c≠(0:L[X]):=C_ne_zero.mpr a;rw[m.pol (mul_ne_zero n (pow_ne_zero _ X_ne_zero))]
 conv_lhs=> rw[<-sub_zero (X:L[X]),<-C_0]
 simp only[rootMultiplicity_mul_X_sub_C_pow n,rootMultiplicity_C,zero_add,add_zero]
lemma avoid[Infinite L](p:L[X])(j:ℕ)(H:BiPoly L)(l:H≠0)(θ:Fin 4-> Ext L):
  ∃q:L[X],cut (p+q) j/\H.eval q≠0/\∀i,m.dist q (θ i)<=j:=by
 let u:=fun c:L=>p+C c*X^j
 have f:Function.Injective u:=by
  intro a b h;exact C_injective (mul_right_cancel₀ (pow_ne_zero _ X_ne_zero) (add_left_cancel h))
 let W:=fun i:Fin 4=>{a:L| (j:ℝ)< m.dist (u a) (θ i)}
 have k (i:Fin 4):(W i).Subsingleton:=by
  intro a ha b hb;have d:=m.dist_share (p:=u a) (q:=u b) (j:=j) (θ:=θ i) ha hb
  by_contra v
  have h:a+b≠0:=by rwa [<-CharTwo.sub_eq_add,sub_ne_zero]
  have n:C (a+b)*X^j≠(0:L[X]):=mul_ne_zero (C_ne_zero.mpr h) (pow_ne_zero _ X_ne_zero);unfold u at d;rw[add_add_add_comm,CharTwo.add_self_eq_zero,zero_add,<-add_mul,<-map_add] at d;have g:=(m.low_poly d).bound (fun z=>n (injective (by rwa [map_zero])))
  rw[m.test h j,Nat.cast_succ] at g;linarith
 have e:=(Set.finite_iUnion (fun i=>(k i).finite)).union
  ((finite_setOfPred_isRoot l).preimage f.injOn)
 obtain ⟨a,ok⟩:=e.exists_notMem;refine ⟨u a,?_,fun h=>ok (Or.inr h),fun i=>le_of_not_gt (fun h=>ok (Or.inl (Set.mem_iUnion.mpr ⟨i,h⟩)))⟩
 unfold u;rw[<-add_assoc,CharTwo.add_self_eq_zero,zero_add];exact dvd_mul_left _ _
end Measure
namespace Factors
variable {g:Curve L}{m:Measure L}{B:ℕ}(f:Factors g m)(s:g.Sect B)
lemma away(i:Fin 4):emb L s.P+f.θ i≠0:=by
 intro z;have e:=eq_neg_of_add_eq_zero_left z;rw[CharTwo.neg_eq] at e
 have q:emb L (g.h.eval s.P)=0:=by
  rw[<-eval_map_apply,e,f.root]
 exact s.good (Measure.injective (by rwa [map_zero]))
def H(f:Factors g m)(s:g.Sect B)(j:ℕ):ℝ:=
 (if j=0 then 0 else f.V) + ∑i,min (j:ℝ) (m.dist s.P (f.θ i))
def gap(f:Factors g m)(s:g.Sect B)(j:ℕ):ℝ:=f.H s j-s.M j
lemma head:f.H s 0=0:=by
 unfold H;simp only[Nat.cast_zero,↓reduceIte,zero_add];exact Finset.sum_eq_zero (fun i _=>min_eq_left (m.dist_nn _ _))
@[simp] theorem start:f.gap s 0=0:=by rw[gap,f.head,s.zero,Nat.cast_zero,sub_zero]
lemma same{t:g.Sect B}{j:ℕ}(q:cut (s.P+t.P) j):f.gap s j=f.gap t j:=by
 rw[gap,gap,s.same t j q,H,H];congr 2;apply Finset.sum_congr rfl;intro i _
 exact le_antisymm (le_min (min_le_left _ _) (m.dist_symm (by rwa [add_comm]) _ (f.away t i)))
  (le_min (min_le_left _ _) (m.dist_symm q _ (f.away s i)))
lemma nonneg[Infinite L](j:ℕ):0<=f.gap s j:=by
 by_cases z:j=0
 .rw[z,f.start]
 have e:g.h≠0:=fun v=>s.good (by rw[v,eval_zero])
 obtain ⟨p,hp,pn,h⟩:=m.avoid s.P j g.h e f.θ;have A:cut g.a (Curve.Sect.a g B):=cutB _ _;have c:cut g.b (Curve.Sect.b g B):=cutB _ _
 have d:=((s.cutR.down (s.leR j)).add ((A.mul (hp.pow 4)).down (s.ca j))).add
  ((c.mul (hp.pow 2)).down (s.cb j))
 rw[<-g.h_add,<-add_assoc,CharTwo.add_self_eq_zero,zero_add] at d;have top:(s.M j:ℝ)<=((g.h.eval p).rootMultiplicity 0:ℝ):=by exact_mod_cast (cut_ord pn).mp d
 rw[gap,H,if_neg z];apply sub_nonneg.mpr;rw[f.val p pn] at top;apply top.trans;apply add_le_add le_rfl;refine Finset.sum_le_sum (fun i _=>le_min (h i) ?_)
 have w:=m.dist_symm hp (f.θ i) (f.away s i);rw[min_eq_right (h i)] at w;exact w
lemma plusV(b:g.Prim)(S:Finset (g.Sect B))(a:Set.InjOn (fun s:g.Sect B=>s.key 0) ↑S):
  (∑t∈S,(t.m 0:ℝ)*f.V)<=4*f.V+1:=by
 have h:(∑t∈S,(t.m 0:ℝ))<=(g.firstCap:ℝ):=by exact_mod_cast Curve.Sect.head_sum b S a
 rw[<-Finset.sum_mul];apply (mul_le_mul_of_nonneg_right h f.zero).trans;unfold Curve.firstCap;split_ifs with high
 .norm_num
 have upper:f.V<=1:=f.cap.trans (by
  split_ifs
  .norm_num
  exact_mod_cast le_of_not_gt high)
 norm_num;linarith
end Factors
section
variable {g:Curve L}{m:Measure L}{B:ℕ}
lemma Measure.low_deriv(m:Measure L){p:L[X]}{n:ℕ}(h:cut p n):
  m.low (emb L p.derivative) ((n:ℝ)-1):=by
 apply (m.low_poly h.deriv).weaken;have e:(n:ℝ)<=((n-1:ℕ):ℝ)+1:=by exact_mod_cast (show n<=n-1+1 by omega)
 linarith
lemma Measure.any(m:Measure L)(p:L[X]):m.low (emb L p) 0:=by simpa using m.low_poly (p:=p) (j:=0) (by simp[cut])
namespace Factors
variable (f:Factors g m)(s:g.Sect B)
def F(f:Factors g m)(i:Fin 4):ℝ:=m.val ((g.f.map (emb L)).eval (f.θ i))-5*min 0 (m.val (f.θ i))
lemma F_nn(i:Fin 4):0<=f.F i:=by
 let t:=min 0 (m.val (f.θ i));have a:t<=0:=min_le_left _ _;have x:m.low (f.θ i) t:=Or.inr (min_le_right _ _);rw[F,sub_nonneg];apply Measure.low.bound _ (f.fn i);change m.low _ (5*t)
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
lemma shift_eval(i:Fin 4)(z:Ext L)(e:z=emb L s.P+f.θ i):
  (g.f.map (emb L)).eval (f.θ i)=
  emb L (g.h.eval s.P).derivative*z+emb L (g.D s.P)*z^2+emb L g.b.derivative*z^3+
   emb L (g.E s.P)*z^4+emb L g.a.derivative*z^5:=by
 have h:=congrArg (fun p:BiPoly L=>(p.map (emb L)).eval z) s.shift_f
 simp only[Polynomial.map_mul,Polynomial.map_add,Polynomial.map_C,Polynomial.map_X,Polynomial.map_pow,
  Polynomial.map_comp,eval_comp,eval_mul,eval_add,eval_C,eval_X,eval_pow] at h
 have k:emb L s.P+z=f.θ i:=by rw[e,<-add_assoc,CharTwo.add_self_eq_zero,zero_add]
 rwa [k,f.root,zero_mul,add_zero] at h
lemma gain(i:Fin 4)(a:0< m.dist s.P (f.θ i)):
  s.fee B (m.dist s.P (f.θ i))+m.dist s.P (f.θ i)-1<=f.F i:=by
 let t:=m.dist s.P (f.θ i);let z:=emb L s.P+f.θ i
 have h:m.low z t:=by
  right;exact max_le ((lt_max_iff.mp a).resolve_left (lt_irrefl _)).le le_rfl
 have c:0<=t:=a.le;rw[F];apply le_trans (b:=m.val ((g.f.map (emb L)).eval (f.θ i))) _ (by linarith [min_le_left (0:ℝ) (m.val (f.θ i))])
 apply Measure.low.bound _ (f.fn i);rw[f.shift_eval s i z rfl];change m.low _ (s.fee B t+t-1);apply Measure.low.plus
 .apply Measure.low.plus
  .apply Measure.low.plus
   .apply Measure.low.plus
    .exact ((m.low_deriv s.cutR).mul h).weaken (by linarith [s.fee_r c])
    .have d:cut (g.D s.P) s.d:=cutB _ _
     exact ((m.low_poly d).mul (h.pow 2)).weaken (by norm_num;linarith [s.fee_d c])
   .have d:cut g.b (Curve.Sect.b g B):=cutB _ _
    exact ((m.low_deriv d).mul (h.pow 3)).weaken (by norm_num;linarith [s.fee_b c])
  .have d:cut (g.E s.P) s.e:=cutB _ _
   exact ((m.low_poly d).mul (h.pow 4)).weaken (by norm_num;linarith [s.fee_e c])
 .have d:cut g.a (Curve.Sect.a g B):=cutB _ _
  exact ((m.low_deriv d).mul (h.pow 5)).weaken (by norm_num;linarith [s.fee_a c])
lemma fee_cap(a:g.Prim)(i:Fin 4):
  5*s.fee B (m.dist s.P (f.θ i))<=4*f.F i+5:=by
 rcases (m.dist_nn s.P (f.θ i)).eq_or_lt with z|pos
 .rw[<-z,s.fee_zero];linarith [f.F_nn i]
 linarith [s.small a pos.le,f.gain s i pos]
end Factors
end
namespace Curve
structure Forest (g:Curve L)(B:ℕ) where
 row: ∀j,Layer g B j
 hp:g.Prim
def plant(g:Curve L)(B:ℕ)(a:g.Prim):Forest g B:=
 ⟨fun j=>(Layer.uCBl g a B j).choose,a⟩
namespace Forest
variable {g:Curve L}{m:Measure L}{B:ℕ}(p:Forest g B)(f:Factors g m)
def S(p:Forest g B)(j:ℕ):Finset (g.Sect B):=(p.row j).S
def carry(p:Forest g B)(f:Factors g m)(j:ℕ):ℝ:=
 ∑s∈p.S j,(s.m j:ℝ)*f.gap s j
lemma carry_next[Infinite L](j:ℕ):
  p.carry f (j+1)<=∑s∈p.S j,(s.m j:ℝ)*f.gap s (j+1):=by
 let a:=p.row j;let b:=p.row (j+1);unfold carry S;rw[<-a.group b.S b.pos];apply Finset.sum_le_sum;intro t _
 have bound:(∑s∈Layer.children j b.S t,(s.m (j+1):ℝ))<=t.m j:=by
  exact_mod_cast Layer.childBound b.S b.pos b.inj t
 apply le_trans _ (mul_le_mul_of_nonneg_right bound (f.nonneg t _));rw[Finset.sum_mul];apply Finset.sum_le_sum;intro s hs;have e:=(Finset.mem_filter.mp hs).2;exact le_of_eq (congrArg (fun r:ℝ=>(s.m (j+1):ℝ)*r) (f.same s ((s.keyeq t j).mp e)))
def E(p:Forest g B)(j:ℕ):ℝ:=∑s∈p.S j,(s.m j:ℝ)^2
def price(p:Forest g B)(f:Factors g m)(j:ℕ):ℝ:=
 ∑s∈p.S j,(s.m j:ℝ)*(f.H s (j+1)-f.H s j)
lemma local_eq(s:g.Sect B)(j:ℕ):
  (s.m j:ℝ)^2+(s.m j:ℝ)*f.gap s (j+1)=
  (s.m j:ℝ)*(f.H s (j+1)-f.H s j)+(s.m j:ℝ)*f.gap s j:=by
 rw[Factors.gap,Factors.gap,<-s.step,Nat.cast_add];ring
lemma move[Infinite L](j:ℕ):p.E j+p.carry f (j+1)<=p.price f j+p.carry f j:=by
 apply le_trans (add_le_add le_rfl (p.carry_next f j));rw[E,price,carry,<-Finset.sum_add_distrib,<-Finset.sum_add_distrib];exact le_of_eq (Finset.sum_congr rfl (fun s _=>local_eq f s j))
lemma total_le[Infinite L]:
  (∑j∈Finset.range B,p.E j)<=∑j∈Finset.range B,p.price f j:=by
 have z:p.carry f 0=0:=by simp[carry]
 have e (n:ℕ):(∑j∈Finset.range n,p.E j)+p.carry f n<=∑j∈Finset.range n,p.price f j:=by
  induction n with
  | zero=>simp[z]
  | succ j ih=>
   rw[Finset.sum_range_succ,Finset.sum_range_succ];linarith [p.move f j]
 have q:0<=p.carry f B:=Finset.sum_nonneg (fun s _=>mul_nonneg (by positivity) (f.nonneg s B))
 exact le_trans (le_add_of_nonneg_right q) (e B)
def root(p:Forest g B)(m:Measure L)(θ:Ext L)(j:ℕ):ℝ:=
 ∑s∈p.S j,(s.m j:ℝ)*frac j (m.dist s.P θ)
lemma sum_step(j:ℕ):
  p.price f j=(if j=0 then (∑s∈p.S 0,(s.m 0:ℝ)*f.V) else 0)+
   ∑i,p.root m (f.θ i) j:=by
 have a (s:g.Sect B):(s.m j:ℝ)*(f.H s (j+1)-f.H s j)=
  (if j=0 then (s.m j:ℝ)*f.V else 0)+∑i,(s.m j:ℝ)*frac j (m.dist s.P (f.θ i)):=by
   simp only[Factors.H,Nat.succ_ne_zero,ite_false,frac,<-Finset.mul_sum,Finset.sum_sub_distrib];split_ifs<;>ring
 unfold price
 rw[Finset.sum_congr (s₂:=p.S j) rfl (fun s _=>a s),Finset.sum_add_distrib,Finset.sum_comm
  (s:=p.S j) (t:=Finset.univ)]
 unfold root
 by_cases z:j=0<;>simp[z]
end Forest
end Curve
namespace Curve.Forest
variable {g:Curve L}{m:Measure L}{B:ℕ}(p:Forest g B)(f:Factors g m)
section
lemma one(m:Measure L)(θ:Ext L)(t:g.Sect B)(j:ℕ)(b:∀s∈p.S j,m.dist s.P θ<= m.dist t.P θ):
  p.root m θ j<=(t.m j:ℝ)*frac j (m.dist t.P θ):=by
 by_cases z:∃s∈p.S j,(j:ℝ)< m.dist s.P θ
 .obtain ⟨s,hs,pos⟩:=z
  have d:s.key j=t.key j:=(s.keyeq t j).mpr (m.dist_share pos (pos.trans_le (b s hs)));unfold root;rw[Finset.sum_eq_single_of_mem s hs]
  .rw[s.same_m t d]
   apply mul_le_mul_of_nonneg_left _ (by positivity)
   unfold frac;rw[min_eq_left pos.le,min_eq_left (pos.le.trans (b s hs))];exact sub_le_sub_right (min_le_min le_rfl (b s hs)) _
  intro a ha ne
  have l:m.dist a.P θ<= j:=by
   by_contra! h
   exact ne ((p.row j).inj ha hs ((a.keyeq s j).mpr (m.dist_share h pos)))
  rw[frac_eq l,mul_zero]
 push Not at z
 unfold root;rw[Finset.sum_eq_zero (fun s hs=>by rw[frac_eq (z s hs),mul_zero])]
 exact mul_nonneg (by positivity) (frac_nn _ _)
lemma root_le(i:Fin 4):
  5*(∑j∈Finset.range B,p.root m (f.θ i) j)<=4*f.F i+5:=by
 let A:=(Finset.range B).biUnion p.S
 by_cases z:A.Nonempty
 .obtain ⟨t,_,best⟩:=Finset.exists_max_image A (fun s=>m.dist s.P (f.θ i)) z
  apply le_trans _ (f.fee_cap t p.hp i);apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Finset.sum_le_sum (fun j hj=>p.one m _ t j (fun s hs=>best s
   (Finset.mem_biUnion.mpr ⟨j,hj,hs⟩)))
 have empty (j:ℕ)(hj:j∈Finset.range B):p.S j=∅:=by
  apply Finset.not_nonempty_iff_eq_empty.mp;rintro ⟨s,hs⟩;exact z ⟨s,Finset.mem_biUnion.mpr ⟨j,hj,hs⟩⟩
 rw[Finset.sum_eq_zero (fun j hj=>by simp[root,empty j hj])]
 linarith [f.F_nn i]
lemma uDjO:
  5*(∑j∈Finset.range B,∑i,p.root m (f.θ i) j)<=4*(∑i,f.F i)+20:=by
 rw[Finset.sum_comm,Finset.mul_sum (a:=4)];have z:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>p.root_le f i)
 rw[Finset.sum_add_distrib,<-Finset.mul_sum,Finset.sum_const] at z;norm_num at z;exact z
lemma uDjL:
  5*(∑j∈Finset.range B,p.price f j)<=4*((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ)+25:=by
 have t:=f.plusV p.hp (p.S 0) (p.row 0).inj
 have h:(∑j∈Finset.range B,if j=0 then (∑s∈p.S 0,(s.m 0:ℝ)*f.V) else 0)<=4*f.V+1:=by
  rw[Finset.sum_ite_eq'];split_ifs
  .exact t
  linarith [f.zero]
 rw[Finset.sum_congr (s₂:=Finset.range B) rfl (fun j _=>p.sum_step f j),Finset.sum_add_distrib,f.many]
 have u:=p.uDjO f;unfold Factors.F at u;linarith
include f in
lemma budget[Infinite L]:
  5*(∑j∈Finset.range B,∑s∈p.S j,(s.m j)^2)<=4*(resultant g.f g.h 5 4).rootMultiplicity 0+25:=by
 have h:=(mul_le_mul_of_nonneg_left (p.total_le f) (show (0:ℝ)<=5 by norm_num)).trans (p.uDjL f)
 unfold E at h;exact_mod_cast h
end
section
def keys(p:Forest g B)(j:ℕ):Finset (List L):=(p.S j).image (fun s=>s.key j)
def words(p:Forest g B):Finset (List L):=(Finset.range B).biUnion p.keys
def units(p:Forest g B)(k:List L):ℕ:=
 if h:∃s∈p.S (k.length-1),s.key (k.length-1)=k then h.choose.m (k.length-1) else 0
lemma units_eval(j:ℕ)(s:g.Sect B)(a:s∈p.S j):p.units (s.key j)=s.m j:=by
 unfold units;simp only[Sect.key_len,Nat.add_sub_cancel]
 have h:∃t∈p.S j,t.key j=s.key j:=⟨s,a,rfl⟩;rw[dif_pos h];exact h.choose.same_m s h.choose_spec.2
lemma mem{k:List L}(h:k∈p.words): ∃j,∃s∈p.S j,s.key j=k:=by
 obtain ⟨j,_,hj⟩:=Finset.mem_biUnion.mp h;exact ⟨j,Finset.mem_image.mp hj⟩
def deck(p:Forest g B):Deck L where
 keys:=p.words
 wt:=fun k=>10000*p.units k
 pos:=by
  intro k hk;obtain ⟨j,s,_,rfl⟩:=p.mem hk;intro h;have e:=congrArg List.length h;simp at e
 unit:=by
  intro k hk;obtain ⟨j,s,hs,rfl⟩:=p.mem hk;rw[p.units_eval _ _ hs];have:=(p.row j).pos s hs;exact ⟨by omega,⟨2000*s.m j,by ring⟩⟩
lemma sum(F:List L->ℕ):
  (∑k∈p.deck.keys,F k)=∑j∈Finset.range B,∑s∈p.S j,F (s.key j):=by
 have a:Set.PairwiseDisjoint ↑(Finset.range B) p.keys:=by
  intro i _ j _ ne;apply Finset.disjoint_left.mpr;intro k hk hl;obtain ⟨s,_,rfl⟩:=Finset.mem_image.mp hk;obtain ⟨t,_,e⟩:=Finset.mem_image.mp hl;exact ne (by simpa using (congrArg List.length e).symm)
 change (∑k∈p.words,F k)=_;rw[words,Finset.sum_biUnion a];exact Finset.sum_congr rfl (fun j _=>Finset.sum_image (p.row j).inj)
lemma weight(j:ℕ)(s:g.Sect B)(a:s∈p.S j):
 p.deck.wt (s.key j)=10000*s.m j:=congrArg (10000*·) (p.units_eval _ _ a)
lemma cost:
  p.deck.cost=10000^2*(∑j∈Finset.range B,∑s∈p.S j,(s.m j)^2):=by
 rw[Deck.cost,p.sum,Finset.mul_sum];apply Finset.sum_congr rfl;intro j _;rw[Finset.mul_sum];exact Finset.sum_congr rfl (fun s hs=>by rw[p.weight j s hs,mul_pow])
lemma reward_at(t:g.Sect B)(j:ℕ):
  (∑s∈p.S j,if keyMatches (s.key j) t.P then p.deck.wt (s.key j) else 0)=10000*t.m j:=by
 by_cases z:0< t.m j
 .obtain ⟨s,hs,e⟩:=(p.row j).cover t z
  change s∈p.S j at hs
  rw[Finset.sum_eq_single_of_mem s hs,if_pos ((s.key_iff t _).mpr e.symm),
   p.weight _ _ hs,s.same_m t e]
  intro u hu ne;refine if_neg (fun h=>ne ((p.row j).inj hu hs ?_))
  exact ((u.key_iff t j).mp h).symm.trans e.symm
 have h:t.m j=0:=by omega
 rw[h,mul_zero];apply Finset.sum_eq_zero;intro s hs;refine if_neg (fun a=>?_ )
 have e:=t.same_m s ((s.key_iff t j).mp a);exact z (e.symm ▸ (p.row j).pos s hs)
lemma reward(t:g.Sect B):p.deck.reward t.P=10000*t.r:=by
 have a (n:ℕ):(∑j∈Finset.range n,t.m j)=t.M n:=by
  induction n with
  | zero=>simp
  | succ j ih=>rw[Finset.sum_range_succ,ih,t.step]
 rw[Deck.reward,p.sum,<-t.full,<-a,Finset.mul_sum];exact Finset.sum_congr rfl (fun j _=>p.reward_at t j)
lemma count(t:g.Sect B):p.deck.count t.P<=t.r:=by
 suffices q:10000*p.deck.count t.P<=p.deck.reward t.P by rw[p.reward t] at q;omega
 rw[Deck.count,Deck.reward,Finset.mul_sum];apply Finset.sum_le_sum;intro k hk;split_ifs
 .obtain ⟨j,s,hs,rfl⟩:=p.mem hk
  rw[p.weight _ _ hs];have:=(p.row j).pos s hs;omega
 simp
end
end Curve.Forest
section
def bcut(q:BiPoly L)(n:ℕ):Prop:=C (X:L[X])^n∣q
lemma bcut.add{p q:BiPoly L}{n:ℕ}(a:bcut p n)(b:bcut q n):bcut (p+q) n:=dvd_add a b
lemma bcut.mul{p q:BiPoly L}{n j:ℕ}(a:bcut p n)(b:bcut q j):bcut (p*q) (n+j):=by unfold bcut;rw[pow_add];exact mul_dvd_mul a b
lemma bcut.pow{p:BiPoly L}{n:ℕ}(a:bcut p n)(k:ℕ):bcut (p^k) (k*n):=by unfold bcut;rw[Nat.mul_comm,pow_mul];exact pow_dvd_pow_of_dvd a k
lemma bcut.down{p:BiPoly L}{n j:ℕ}(a:bcut p n)(b:j<=n):bcut p j:=
 dvd_trans (pow_dvd_pow _ b) a
lemma cut.lift{p:L[X]}{n:ℕ}(q:cut p n):bcut (C p) n:=by unfold bcut;rw[<-map_pow];exact map_dvd C q
lemma bcut.comp{p:BiPoly L}{n:ℕ}(a:bcut p n)(q:BiPoly L):bcut (p.comp q) n:=by
 obtain ⟨r,h⟩:=a;rw[h,mul_comp,pow_comp,C_comp];exact dvd_mul_right _ _
lemma bcut.see{p:BiPoly L}{n:ℕ}(a:bcut p n)(j:ℕ):cut (p.coeff j) n:=by
 unfold bcut at a;rw[<-map_pow,C_dvd_iff_dvd_coeff] at a;exact a j
lemma bcut.ord{p:BiPoly L}{n:ℕ}(a:bcut (blow p) n):OrdinaryOrder p n:=by
 intro i j ij;have v:=a.see j;rw[blow_coeff] at v;have u:=X_pow_dvd_iff.mp v (i+j) (by omega)
 rwa [coeff_X_pow_mul] at u
lemma bcut.offset(p:BiPoly L)(r:L[X])(n:ℕ):
  bcut (p.comp (C (X*r)+C (X:L[X])*X)) n<->bcut (blow p) n:=by
 constructor
 .intro h
  have e:=h.comp (X-C r);rw[comp_assoc,add_comp,C_comp,mul_comp,C_comp,X_comp,map_mul] at e;rw[show C (X:L[X])*C r+C X*(X-C r)=C X*X by ring] at e
  exact e
 intro h;have e:=h.comp (X+C r);change bcut ((p.comp (C X*X)).comp _) _ at e;rw[comp_assoc,mul_comp,C_comp,X_comp] at e;rw[map_mul,<-show C (X:L[X])*(X+C r)=C X*C r+C X*X by ring]
 exact e
lemma xcut{P:L[X]}(f:P.eval 0=0):X∣P:=X_dvd_iff.mpr (by rw[coeff_zero_eq_eval_zero];exact f)
namespace Curve.Sect
variable {g:Curve L}{B:ℕ}(s:g.Sect B)
lemma h_j(j:ℕ)(c:BiPoly L)(d:bcut c j):
  bcut (g.h.comp (C s.P+c)) (s.M j):=by
 have h:=congrArg (fun p:BiPoly L=>p.comp c) s.shift_h
 simp only[comp_assoc,add_comp,mul_comp,pow_comp,C_comp,X_comp] at h;rw[h]
 exact ((s.cutR.lift.down (s.leR j)).add
  (((cutB g.a B).lift.mul (d.pow 4)).down (s.ca j))).add
   (((cutB g.b B).lift.mul (d.pow 2)).down (s.cb j))
lemma f_j(j:ℕ)(i:BiPoly L)(c:bcut i j):
  bcut (g.f.comp (C s.P+i)+g.h.comp (C s.P+i)*C s.P.derivative) (s.M j+j-1):=by
 have h:=congrArg (fun p:BiPoly L=>p.comp i) s.shift_f
 simp only[comp_assoc,add_comp,mul_comp,pow_comp,C_comp,X_comp] at h;rw[h];have l:=s.ca j;have m:=s.cb j;have q:=s.leR j;have n:=s.cd j;have o:=s.ce j
 have A:cut g.a (a g B):=cutB _ _;have k:cut g.b (b g B):=cutB _ _;have D:cut (g.D s.P) s.d:=cutB _ _;have E:cut (g.E s.P) s.e:=cutB _ _
 exact ((((s.cutR.deriv.lift.mul c).down (by omega) |>.add
  ((D.lift.mul (c.pow 2)).down (by omega))).add
  ((k.deriv.lift.mul (c.pow 3)).down (by omega))).add
  ((E.lift.mul (c.pow 4)).down (by omega))).add
  ((A.deriv.lift.mul (c.pow 5)).down (by omega))
lemma head_exact{n:ℕ}(i:s.P.eval 0=0)(ex:¬OrdinaryOrder g.f (n+1)\/¬OrdinaryOrder g.h (n+1)):s.m 0<=n:=by
 by_contra! h
 have k:s.m 0=s.M 1:=by simp[m]
 let a:BiPoly L:=C (X:L[X])*X;have d:bcut a 1:=by simp[bcut,a]
 have b:=(s.h_j 1 a d).down (show n+1<=s.M 1 by omega)
 have j:=(s.f_j 1 a d).down (show n+1<=s.M 1+1-1 by omega)
 have c:bcut (g.f.comp (C s.P+a)) (n+1):=(dvd_add_left (dvd_mul_of_dvd_left b _)).mp j;unfold a at b c;obtain ⟨r,e⟩:=xcut i;rw[e] at b c
 exact ex.elim (fun h=>h ((bcut.offset g.f r _).mp c).ord)
  (fun h=>h ((bcut.offset g.h r _).mp b).ord)
end Curve.Sect
end
section
lemma plain_root{p:BiPoly L}{n:ℕ}(h:OrdinaryOrder p n)(P:L[X])(f:P.eval 0=0):
  cut (p.eval P) n:=by
 obtain ⟨r,e⟩:=xcut f;obtain ⟨q,hq⟩:=upL p _ h;have v:=congrArg (fun u:BiPoly L=>u.eval r) hq
 simp only[blow,coe_compRingHom,eval_comp,eval_mul,eval_C,eval_X,eval_pow] at v;exact ⟨q.eval r,by rw[e];exact v⟩
lemma coef_ord{p:BiPoly L}{n:ℕ}(h:OrdinaryOrder p n)(j:ℕ):cut (p.coeff j) (n-j):=
 X_pow_dvd_iff.mpr (fun k hk=>h k j (by omega))
namespace Curve
lemma h_cuts{g:Curve L}{n:ℕ}(h:OrdinaryOrder g.h n):
  cut g.a (n-4)/\cut g.b (n-2)/\cut g.c n:=by
 refine ⟨?_,?_,?_⟩
 .simpa [Curve.h,coeff_add,coeff_C_mul_X_pow,coeff_C] using coef_ord h 4
 .simpa [Curve.h,coeff_add,coeff_C_mul_X_pow,coeff_C] using coef_ord h 2
 .simpa [Curve.h,coeff_add,coeff_C_mul_X_pow,coeff_C] using coef_ord h 0
lemma f_cuts{g:Curve L}{n:ℕ}(h:OrdinaryOrder g.f n):
  cut g.u (n-4)/\cut g.v (n-2)/\cut g.w n:=by
 refine ⟨?_,?_,?_⟩
 .simpa [Curve.f,coeff_add,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_C] using coef_ord h 4
 .simpa [Curve.f,coeff_add,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_C] using coef_ord h 2
 .simpa [Curve.f,coeff_add,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_C] using coef_ord h 0
lemma head_low{g:Curve L}{n B:ℕ}(p:OrdinaryOrder g.f n)(h:OrdinaryOrder g.h n)(s:g.Sect B)(i:s.P.eval 0=0):n<=s.m 0:=by
 have r:n<=s.r:=(cut_ord s.good).mp (plain_root h s.P i);have c:=s.rc;have P:cut s.P 1:=by rw[cut,pow_one];exact xcut i
 obtain ⟨a,b,_⟩:=h_cuts h;obtain ⟨u,v,_⟩:=f_cuts p;have A:n-4<=Sect.a g B:=a.toOrd (by omega)
 have j:n-2<=Sect.b g B:=b.toOrd (by omega)
 have E:n-4<=s.e:=(u.add ((a.mul P).deriv.down (by omega))).toOrd (by omega)
 have D:n-2<=s.d:=(v.add ((b.mul P).deriv.down (by omega))).toOrd (by omega)
 rw[Sect.m,s.zero,Nat.sub_zero,Sect.M,ite_eq_right (by decide)]
 omega
lemma from_pair(p q:BiPoly L)(l:p.natDegree<=5)(d:q.natDegree=4)(c:∀j,j%2=1-> q.coeff j=0)(b:∀j,p.coeff (2*j+1)=(q.coeff (2*j)).derivative):
  ∃g:Curve L,g.f=p/\g.h=q/\g.a≠0:=by
 let g:Curve L:=⟨q.coeff 4,q.coeff 2,q.coeff 0,p.coeff 4,p.coeff 2,p.coeff 0⟩;refine ⟨g,?_,?_,?_⟩
 .unfold g f
  apply Polynomial.ext;intro j
  rw[coeff_add,coeff_add,coeff_add,coeff_add,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,
    coeff_C_mul_X_pow,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_C]
  have e:p.coeff 1=(q.coeff 0).derivative:=b 0;have i:p.coeff 3=(q.coeff 2).derivative:=b 1;have k:p.coeff 5=(q.coeff 4).derivative:=b 2
  by_cases h5:j<=5
  .interval_cases j<;>norm_num[e,i,k]
  rw[coeff_eq_zero_of_natDegree_lt (by omega:p.natDegree< j)]
  simp[show 1≠j by omega,show j≠0 by omega,show j≠2 by omega,show j≠3 by omega,
   show j≠4 by omega,show j≠5 by omega]
 .unfold g h
  apply Polynomial.ext;intro j;rw[coeff_add,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,coeff_C]
  by_cases h4:j<=4
  .interval_cases j<;>norm_num[c 1 (by decide),c 3 (by decide)]
  rw[coeff_eq_zero_of_natDegree_lt (by omega:q.natDegree< j)]
  split_ifs<;>first | omega | simp
 .change q.coeff 4≠0
  rw[<-d];exact leadingCoeff_ne_zero.mpr (by intro z;simp[z] at d)
end Curve
end
namespace Measure
variable (m:Measure L)(θ:Ext L)
def depth(m:Measure L)(θ:Ext L):ℝ:=if θ=0 then 1 else min 1 (m.dist 0 θ)
lemma depth_hi:m.depth θ<=1:=by unfold depth;split_ifs<;>first |exact min_le_left _ _|exact le_rfl
lemma depth_lo:0<=m.depth θ:=by unfold depth;split_ifs<;>first |exact le_min (by norm_num) (m.dist_nn _ _)|norm_num
lemma depth_pos(v:0< m.depth θ):m.low θ (m.depth θ):=by
 by_cases z:θ=0
 .exact Or.inl z
 rw[depth,ite_eq_right z,dist,map_zero,zero_add] at v ⊢
 right
 exact (min_le_right _ _).trans (max_le
  ((lt_max_iff.mp (lt_min_iff.mp v).2).resolve_left (lt_irrefl _)).le le_rfl)
lemma depth_null(v:0< m.depth θ)(p:L[X])(h:p.eval 0≠0):m.dist p θ<=0:=by
 by_contra! a
 let t:=min (m.dist p θ) (m.depth θ)
 have f:m.low (emb L p+θ) t:=by
  right;exact (min_le_left _ _).trans (max_le
   ((lt_max_iff.mp a).resolve_left (lt_irrefl _)).le le_rfl)
 have p0:p≠0:=by intro z;simp[z] at h
 have n:emb L p≠0:=fun v=>p0 (injective (by rwa [map_zero]))
 have q:=f.plus ((m.depth_pos θ v).weaken (min_le_right _ _));rw[add_assoc,CharTwo.add_self_eq_zero,add_zero] at q;have w:=(show 0< t from lt_min a v).trans_le (q.bound n);rw[m.pol p0] at w;have z:0< rootMultiplicity 0 p:=by exact_mod_cast w
 have d:=(cut_ord p0).mpr z;exact h (by rw[cut,pow_one,X_dvd_iff,coeff_zero_eq_eval_zero] at d;exact d)
lemma uAS4{n:ℕ}(p:BiPoly L)(h:OrdinaryOrder p n)(v:0< m.depth θ):
  m.low ((p.map (emb L)).eval θ) (n*m.depth θ):=by
 rw[eval_eq_sum_range];apply Finset.sum_induction _ (fun y=>m.low y (n*m.depth θ))
 .intro a b ha hb;exact ha.plus hb
 .exact Or.inl rfl
 intro j hj;rw[coeff_map];apply ((m.low_poly (coef_ord h j)).mul ((m.depth_pos θ v).pow j)).weaken;have a:(n:ℝ)<=((n-j:ℕ):ℝ)+j:=by exact_mod_cast (show n<=n-j+j by omega)
 have b:=mul_le_mul_of_nonneg_right a v.le;have c:=mul_le_mul_of_nonneg_left (m.depth_hi θ) (show (0:ℝ)<=(n-j:ℕ) by positivity)
 linarith
end Measure
variable {g:Curve L}{m:Measure L}{B n:ℕ}
namespace Factors
variable (f:Factors g m)
lemma h_shadow[Infinite L](e:g.h≠0)(h:OrdinaryOrder g.h n):
  (n:ℝ)<=f.V+∑i,m.depth (f.θ i):=by
 obtain ⟨p,hp,pn,hp'⟩:=m.avoid 0 1 g.h e f.θ;have d:cut p 1:=by simpa using hp
 have z:p.eval 0=0:=by rw[cut,pow_one,X_dvd_iff,coeff_zero_eq_eval_zero] at d;exact d
 have a:(n:ℝ)<=((g.h.eval p).rootMultiplicity 0:ℝ):=by exact_mod_cast (cut_ord pn).mp (plain_root h p z)
 rw[f.val p pn] at a;apply a.trans;apply add_le_add le_rfl;apply Finset.sum_le_sum;intro i _;have c:m.dist p (f.θ i)<=1:=by simpa using hp' i
 rw[Measure.depth];split_ifs with b
 .exact c
 refine le_min c ?_;have t:=m.dist_symm hp (f.θ i) (by rwa [map_zero,zero_add])
 rw[Nat.cast_one,min_eq_right c] at t;exact t
lemma f_shadow(p:OrdinaryOrder g.f n)(t:n<=5)(i:Fin 4):
  5*(n*m.depth (f.θ i))<=4*f.F i+5:=by
 by_cases z:0< m.depth (f.θ i)
 .have c:=(m.uAS4 _ _ p z).bound (f.fn i)
  have u:(n:ℝ)<=5:=by exact_mod_cast t
  have v:=mul_le_mul_of_nonneg_left (m.depth_hi (f.θ i)) (show (0:ℝ)<=n by positivity)
  rw[F];linarith [min_le_left (0:ℝ) (m.val (f.θ i))]
 have e:m.depth (f.θ i)=0:=le_antisymm (le_of_not_gt z) (m.depth_lo _);rw[e,mul_zero,mul_zero];linarith [f.F_nn i]
end Factors
namespace Curve.Forest
variable {g:Curve L}{m:Measure L}{B n:ℕ}(p:Forest g B)(f:Factors g m)
def Empty(p:Forest g B):=∀s:g.Sect B,s.P.eval 0≠0
lemma head_aug(e:p.Empty)(k:OrdinaryOrder g.f n)(l:OrdinaryOrder g.h n):
  (∑s∈p.S 0,s.m 0)+n<=g.firstCap:=by
 obtain ⟨q,qn,hc,v,h⟩:=g.uAzo p.hp
 have a:(∏s∈p.S 0,(X-C (s.P.eval 0))^s.m 0)∣q:=by
  apply Finset.prod_dvd_of_coprime
  .intro i hi j hj ne
   refine (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
    (sub_ne_zero.mpr ?_))).pow
   intro u;exact ne ((p.row 0).inj hi hj (by simp[Sect.key0,u]))
  exact fun s _=>h s
 have x:X^n∣q:=by
  rcases v with v|v
  .rw[v,residue,X_pow_dvd_iff]
   intro j hj;rw[coeff_map,coe_evalRingHom,<-coeff_zero_eq_eval_zero];exact k 0 j (by omega)
  rw[v,residue,X_pow_dvd_iff];intro j hj;rw[coeff_map,coe_evalRingHom,<-coeff_zero_eq_eval_zero];exact l 0 j (by omega)
 have b:IsCoprime (∏s∈p.S 0,(X-C (s.P.eval 0))^s.m 0) (X^n):=by
  apply IsCoprime.prod_left;intro i _
  have c:=Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
   (sub_ne_zero.mpr (e i)))
  rw[C_0,sub_zero] at c;exact c.pow
 have d:=(natDegree_le_of_dvd (b.mul_dvd a x) qn).trans hc
 rw[natDegree_mul (Finset.prod_ne_zero_iff.mpr (fun _ _=>pow_ne_zero _ (X_sub_C_ne_zero _)))
  (pow_ne_zero _ X_ne_zero),natDegree_prod _ _ (fun s _=>pow_ne_zero _ (X_sub_C_ne_zero _))] at d
 simpa only [natDegree_pow,natDegree_X_sub_C,natDegree_X,mul_one] using d
lemma aug_vert(e:p.Empty)(a:OrdinaryOrder g.f n)(b:OrdinaryOrder g.h n):
  (∑s∈p.S 0,(s.m 0:ℝ)*f.V)+(n:ℝ)*f.V<=4*f.V+1:=by
 have h:(∑s∈p.S 0,(s.m 0:ℝ))+(n:ℝ)<=(g.firstCap:ℝ):=by exact_mod_cast p.head_aug e a b
 rw[<-Finset.sum_mul,<-add_mul];apply (mul_le_mul_of_nonneg_right h f.zero).trans;unfold Curve.firstCap;split_ifs with high
 .norm_num
 have upper:f.V<=1:=f.cap.trans (by
  split_ifs
  .norm_num
  exact_mod_cast le_of_not_gt high)
 norm_num;linarith
lemma aug_one(e:p.Empty)(a:OrdinaryOrder g.f n)(t:n<=5)(i:Fin 4):
  5*((∑j∈Finset.range B,p.root m (f.θ i) j)+n*m.depth (f.θ i))<=4*f.F i+5:=by
 rcases (m.depth_lo (f.θ i)).eq_or_lt with z|h
 .rw[<-z,mul_zero,add_zero];exact p.root_le f i
 have zero (j:ℕ):p.root m (f.θ i) j=0:=by
  apply Finset.sum_eq_zero;intro s _;rw[frac_eq ((m.depth_null _ h _ (e s)).trans (by positivity)),mul_zero]
 simp only[zero,Finset.sum_const_zero,zero_add];exact f.f_shadow a t i
lemma aug_total(e:p.Empty)(b:OrdinaryOrder g.f n)(t:n<=5):
  5*((∑j∈Finset.range B,∑i,p.root m (f.θ i) j)+n*∑i,m.depth (f.θ i))<=4*(∑i,f.F i)+20:=by
 rw[Finset.sum_comm,Finset.mul_sum (a:=4),Finset.mul_sum (a:=(n:ℝ)),<-Finset.sum_add_distrib];have z:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>p.aug_one f e b t i)
 rw[Finset.sum_add_distrib,<-Finset.mul_sum,Finset.sum_const] at z;norm_num at z;exact z
include f in
lemma uBWB[Infinite L](e:p.Empty)(i:g.h≠0)(b:OrdinaryOrder g.f n)(c:OrdinaryOrder g.h n)(t:n<=5):
  5*((∑j∈Finset.range B,∑s∈p.S j,(s.m j)^2)+n^2)<=4*(resultant g.f g.h 5 4).rootMultiplicity 0+25:=by
 have H:(5:ℝ)*((∑j∈Finset.range B,p.E j)+(n:ℝ)^2)<=4*((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ)+25:=by
  have d:=p.aug_vert f e b c
  have h:(∑j∈Finset.range B,if j=0 then (∑s∈p.S 0,(s.m 0:ℝ)*f.V) else 0)+n*f.V<=4*f.V+1:=by
   rw[Finset.sum_ite_eq'];split_ifs
   .exact d
   have z:0<=∑s∈p.S 0,(s.m 0:ℝ)*f.V:=Finset.sum_nonneg (fun s _=>mul_nonneg (by positivity) f.zero)
   linarith
  have a:=p.total_le f;rw[Finset.sum_congr (s₂:=Finset.range B) rfl (fun j _=>p.sum_step f j),Finset.sum_add_distrib] at a
  rw[f.many];have u:=p.aug_total f e b t;unfold Factors.F at u;have v:=mul_le_mul_of_nonneg_left (f.h_shadow i c) (show (0:ℝ)<=n by positivity)
  linarith
 unfold E at H;exact_mod_cast H
end Curve.Forest
namespace Curve
section
variable {g:Curve L}
lemma uBO4(p:OrdinaryOrder g.f 4)(q:OrdinaryOrder g.h 4)(ex:¬OrdinaryOrder g.f 5\/¬OrdinaryOrder g.h 5): ¬OrdinaryOrder (corrected g.f g.h) 6:=by
 intro o
 have k:(g.f.coeff 0).coeff 4=0:=by
  have r:=o 5 0 (by decide)
  rwa [corrected,coeff_add,coeff_C_mul,coeff_X_mul_zero,add_zero,coeff_X_mul] at r
 have c:(g.f.coeff 2).coeff 2=0:=by
  have r:=o 3 2 (by decide)
  have h:g.h.coeff 1=0:=by simp[h,coeff_add,coeff_C_mul_X_pow,coeff_C]
  rwa [corrected,coeff_add,coeff_C_mul,coeff_X_mul,h,add_zero,coeff_X_mul] at r
 have l:(g.f.coeff 4).coeff 0=0:=by
  have r:=o 1 4 (by decide)
  have h:g.h.coeff 3=0:=by simp[h,coeff_add,coeff_C_mul_X_pow,coeff_C]
  rwa [corrected,coeff_add,coeff_C_mul,coeff_X_mul,h,add_zero,coeff_X_mul] at r
 have a:(g.f.coeff 1).coeff 3=0:=by
  simp[f,coeff_add,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_C,coeff_derivative,
   show (3:L)+1=0 by rw[show (3:L)+1=2+2 by norm_num,CharTwo.two_eq_zero,zero_add]]
 have e:(g.f.coeff 3).coeff 1=0:=by
  simp[f,coeff_add,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_C,coeff_derivative,one_add_one_eq_two,CharTwo.two_eq_zero]
 have F:OrdinaryOrder g.f 5:=by
  intro i j ij
  by_cases v:i+j<4
  .exact p i j v
  have s:i+j=4:=by omega
  have m:j<=4:=by omega
  interval_cases j<;>norm_num at s<;>try subst i
  all_goals first|assumption| (have d:i=3:=by omega;rw[d];exact a) | (have d:i=2:=by omega;rw[d];exact c) | (have d:i=1:=by omega;rw[d];exact e)
 have H:OrdinaryOrder g.h 5:=by
  intro i j ij;have b:=o i (j+1) (by omega)
  rw[corrected,coeff_add,coeff_C_mul,coeff_X_mul,coeff_add] at b
  cases i with
  | zero=> simpa using b
  | succ i=> rw[coeff_X_mul,F i (j+1) (by omega),zero_add] at b;exact b
 exact ex.elim (fun h=>h F) (fun h=>h H)
variable {B:ℕ}(s:g.Sect B)
lemma uAsS(c:s.P.eval 0=0):
  bcut ((corrected g.f g.h).comp (C s.P+C (X:L[X])^2*X)) (s.M 2+2):=by
 let a:BiPoly L:=C (X:L[X])^2*X;have b:bcut a 2:=dvd_mul_right _ _;have j:=s.f_j 2 a b;have k:=s.h_j 2 a b;have d:bcut (C (X:L[X])) 1:=by simp[bcut]
 have yy:cut (s.P+X*s.P.derivative) 2:=by
  rw[cut,X_pow_dvd_iff];intro i hi
  interval_cases i
  .simp[coeff_add,coeff_zero_eq_eval_zero,c]
  .rw[coeff_add,coeff_X_mul,coeff_derivative];simp[CharTwo.add_self_eq_zero]
 have e:=((d.mul j).down (show s.M 2+2<=1+(s.M 2+2-1) by omega)).add (k.mul (yy.lift.add b))
 rw[corrected,add_comp,mul_comp,C_comp,mul_comp,X_comp]
 convert e using 1
 unfold a;rw[map_add,map_mul];have l:(2:BiPoly L)=0:=CharTwo.two_eq_zero;linear_combination (-C (X:L[X])*C s.P.derivative*g.h.comp (C s.P+C (X:L[X])^2*X)) *l
lemma uAB7(b:s.P.eval 0=0)(i:s.m 0=4)
  {w:BiPoly L}(d:blow (corrected g.f g.h)=C (X:L[X])^5*w):
  (X-C (s.P.coeff 1))^(s.m 1+1)∣residue w:=by
 obtain ⟨r,er⟩:=xcut b;have c:r.eval 0=s.P.coeff 1:=by rw[er,coeff_X_mul,coeff_zero_eq_eval_zero]
 have u:bcut (w.comp (C r+C X*X)) (s.m 1+1):=by
  have H:=uAsS s b
  have n:s.M 2+2=5+(s.m 1+1):=by
   have m:=s.step 1;change s.M 1+s.m 1=s.M 2 at m;have a:=s.step 0;rw[s.zero,i,zero_add] at a;change 4=s.M 1 at a;omega
  have h:=congrArg (fun z:BiPoly L=>z.comp (C r+C X*X)) d
  change ((corrected g.f g.h).comp (C X*X)).comp _= _ at h;rw[comp_assoc,mul_comp,C_comp,X_comp,mul_comp,pow_comp,C_comp] at h;rw[er,map_mul,show C (X:L[X])*C r+C X^2*X=C X*(C r+C X*X) by ring,h,n] at H
  rw[bcut,pow_add] at H;exact (mul_dvd_mul_iff_left (pow_ne_zero _ (C_ne_zero.mpr X_ne_zero))).mp H
 have j:r=C (s.P.coeff 1)+X*sectionTail r:=by rw[<-c];exact uABv r
 have t:bcut (blow (shiftBi 0 (s.P.coeff 1) w)) (s.m 1+1):=by
  have a:=u.comp (X-C (sectionTail r));rw[comp_assoc,add_comp,C_comp,mul_comp,C_comp,X_comp] at a
  have eq:C r+C X*(X-C (sectionTail r))=C (C (s.P.coeff 1))+C X*X:=by
   have z:=congrArg (C:L[X]→+*BiPoly L) j;rw[map_add,map_mul] at z;rw[z];ring
  rw[eq] at a;have e:compRingHom (C (0:L)+X)=RingHom.id L[X]:=by ext<;>simp
  unfold blow shiftBi;rw[e,Polynomial.map_id,coe_compRingHom];dsimp only;rw[comp_assoc,add_comp,C_comp,X_comp];exact a
 exact uAaj _ _ _ t.ord
end
section
structure Core (g:Curve L)(n:ℕ):Prop where
 pf:OrdinaryOrder g.f n
 ph:OrdinaryOrder g.h n
 ex:¬OrdinaryOrder g.f (n+1)\/¬OrdinaryOrder g.h (n+1)
 top:n<=5
namespace Core
variable {g:Curve L}{n B:ℕ}(a:Core g n)
include a in
lemma first(s:g.Sect B)(v:s.P.eval 0=0):s.m 0=n:=
 le_antisymm (s.head_exact v a.ex) (head_low a.pf a.ph s v)
include a in
lemma key_head(p:Forest g B)(h:[0]∈p.deck.keys):
  p.deck.wt [0]=10000*n:=by
 obtain ⟨j,s,hs,k⟩:=p.mem h;have z:j=0:=by simpa using congrArg List.length k
 subst j;have v:s.P.eval 0=0:=by simpa [Sect.key0] using k
 rw[<-k,p.weight _ _ hs,a.first s v]
include a in
lemma head_mem(p:Forest g B)(s:g.Sect B)(v:s.P.eval 0=0)(c:0< n):
  [0]∈p.deck.keys:=by
 obtain ⟨t,mt,k⟩:=(p.row 0).cover s (by rwa [a.first s v])
 have b:0< B:=by
  have q:=s.leR 1;have u:=s.rc;have l:=a.first s v
  rw[Sect.m,s.zero,Nat.sub_zero,zero_add] at l;omega
 exact Finset.mem_biUnion.mpr ⟨0,Finset.mem_range.mpr b,
  Finset.mem_image.mpr ⟨t,mt,k.trans (by rw[s.key0,v])⟩⟩
lemma single(P:L[X]):keyMatches [0] P<->P.eval 0=0:=by simp[keyMatches,coeff_zero_eq_eval_zero]
include a in
lemma head_count(p:Forest g B)(s:g.Sect B)(v:s.P.eval 0=0)(c:0< n):
  p.deck.count s.P+n<=s.r+1:=by
 have b:10000*p.deck.count s.P+10000*n<=p.deck.reward s.P+10000:=by
  rw[Deck.count,Deck.reward,Finset.mul_sum];have h:=a.head_mem p s v c
  rw[<-Finset.add_sum_erase _ _ h,<-Finset.add_sum_erase _ (fun k=>
   if keyMatches k s.P then p.deck.wt k else 0) h,ite_eq_left ((single _).mpr v),
   ite_eq_left ((single _).mpr v),a.key_head p h]
  have d:(∑k∈p.deck.keys.erase [0],10000*(if keyMatches k s.P then 1 else 0)) <=
    ∑k∈p.deck.keys.erase [0],if keyMatches k s.P then p.deck.wt k else 0:=by
   apply Finset.sum_le_sum;intro k hk;split_ifs
   .obtain ⟨j,t,ht,rfl⟩:=p.mem (Finset.mem_of_mem_erase hk)
    rw[p.weight _ _ ht];have:=(p.row j).pos t ht;omega
   simp
  omega
 rw[p.reward s] at b;omega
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
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
def uiW(R A B:ℕ):ℕ:=(2*R+20-(20*B+10*A))/3
def upW(x:L)(R:ℕ)(a b:L[X]):ℕ :=
 if b=0 then 0 else uiW R (a.rootMultiplicity x) (b.rootMultiplicity x)
def cash51(x:L)(a b:L[X])(R due:ℕ):ℕ :=
 (R-due)+(if due<=R then upW x R a b else 0)
lemma uBYA{x:L}{a b:L[X]}{R due c:ℕ}(h:c<=due) :
  cash51 x a b R due<=cash51 x a b R c:=by
 unfold cash51;split_ifs<;>omega
lemma uBX8{x:L}{a b:L[X]}{R due:ℕ} :
 R-due<=cash51 x a b R due:=Nat.le_add_right _ _
lemma uAD1{x:L}{a b:L[X]}{R due:ℕ} :
  cash51 x a b R due<=2*(R-due)+due+7/\(R<due->cash51 x a b R due=0):=by
 unfold cash51 upW uiW;split_ifs<;>omega
def uqw(x:L)(a b:L[X])(R due c:ℕ):ℕ :=
 min (cash51 x a b R due) ((R-due)+4*(R-due+34-c))
lemma uAzh{x:L}{a b:L[X]}{R due c:ℕ} :
 R-due<=uqw x a b R due c:=le_min uBX8 (Nat.le_add_right _ _)
lemma uAzi{x:L}{a b:L[X]}{R due d c:ℕ}(h:c<=due) :
  uqw x a b R due d<=cash51 x a b R c :=
 (min_le_left _ _).trans (uBYA h)
lemma uCNJ{x:L}{a b:L[X]}{R due g c fee:ℕ}(d:c<=g)(f:fee+34<=due+c)(e:fee<=R) :
  uqw x a b R due g-c+5*fee<=5*R:=by
 by_cases h:R<due
 .rw[uqw,(uAD1).2 h]
  omega
 unfold uqw;omega
end
section
open Polynomial ubi ucn
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
section
lemma uBFs{R A B U:ℕ}(h:5*U<=4*R+25)(u:3*U<=2*R+4*B+2*A+11):
 5*U+uiW R A B<=4*R+25:=by unfold uiW;omega
namespace Curve.Forest
variable {g:Curve L}{m:Measure L}{B n:ℕ}(p:Forest g B)(f:Factors g m)
lemma fee51(s:g.Sect B)(i:Fin 4):
  3*s.fee B (m.dist s.P (f.θ i))<=2*f.F i+((Sect.b g B:ℝ)+2):=by
 rcases (m.dist_nn s.P (f.θ i)).eq_or_lt with z|pos
 .rw[<-z,s.fee_zero];linarith [f.F_nn i,Nat.cast_nonneg (α:=ℝ) (Sect.b g B)]
 linarith [s.fee_b pos.le,f.gain s i pos]
lemma cap51:f.V<=(g.a.rootMultiplicity 0:ℝ):=by
 apply f.cap.trans;split_ifs<;>first |exact le_rfl|positivity
lemma uBE6(i:Fin 4):
  3*(∑j∈Finset.range B,p.root m (f.θ i) j)<=2*f.F i+((Sect.b g B:ℝ)+2):=by
 let A:=(Finset.range B).biUnion p.S
 by_cases z:A.Nonempty
 .obtain ⟨t,_,best⟩:=Finset.exists_max_image A (fun s=>m.dist s.P (f.θ i)) z
  apply le_trans _ (fee51 f t i);apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Finset.sum_le_sum (fun j hj=>p.one m _ t j (fun s hs=>best s
   (Finset.mem_biUnion.mpr ⟨j,hj,hs⟩)))
 have empty (j:ℕ)(hj:j∈Finset.range B):p.S j=∅:=by
  apply Finset.not_nonempty_iff_eq_empty.mp;rintro ⟨s,hs⟩;exact z ⟨s,Finset.mem_biUnion.mpr ⟨j,hj,hs⟩⟩
 rw[Finset.sum_eq_zero (fun j hj=>by simp[root,empty j hj])]
 linarith [f.F_nn i,Nat.cast_nonneg (α:=ℝ) (Sect.b g B)]
lemma uDjP:
  3*(∑j∈Finset.range B,∑i,p.root m (f.θ i) j)<=2*(∑i,f.F i)+4*(Sect.b g B:ℝ)+8:=by
 rw[Finset.sum_comm,Finset.mul_sum (a:=2)];have z:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>p.uBE6 f i)
 rw[Finset.sum_add_distrib,<-Finset.mul_sum,Finset.sum_const] at z;norm_num at z;linarith
lemma uDjM:
  3*(∑j∈Finset.range B,p.price f j)<=2*((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ)+4*(Sect.b g B:ℝ)+2*(g.a.rootMultiplicity 0:ℝ)+11:=by
 have t:=f.plusV p.hp (p.S 0) (p.row 0).inj
 have h:(∑j∈Finset.range B,if j=0 then (∑s∈p.S 0,(s.m 0:ℝ)*f.V) else 0)<=4*f.V+1:=by
  rw[Finset.sum_ite_eq'];split_ifs
  .exact t
  linarith [f.zero]
 rw[Finset.sum_congr (s₂:=Finset.range B) rfl (fun j _=>p.sum_step f j),Finset.sum_add_distrib,f.many]
 have u:=p.uDjP f;unfold Factors.F at u;linarith [cap51 f]
include f in
lemma uBV8[Infinite L]:
  5*(∑j∈Finset.range B,∑s∈p.S j,(s.m j)^2)+upW 0 ((resultant g.f g.h 5 4).rootMultiplicity 0) g.a g.b<=4*(resultant g.f g.h 5 4).rootMultiplicity 0+25:=by
 have c:=p.budget f;unfold upW;split_ifs with bn
 .simpa using c
 apply uBFs c;have d:Sect.b g B=g.b.rootMultiplicity 0:=by simp[Sect.b,ordB,bn]
 rw[<-d];have h:=(mul_le_mul_of_nonneg_left (p.total_le f) (show (0:ℝ)<=3 by norm_num)).trans (p.uDjM f)
 unfold E at h;exact_mod_cast h
lemma uBUF(e:p.Empty)(d:OrdinaryOrder g.f n)(a:n<=Sect.b g B+2)(i:Fin 4):
  3*((∑j∈Finset.range B,p.root m (f.θ i) j)+n*m.depth (f.θ i))<=2*f.F i+((Sect.b g B:ℝ)+2):=by
 rcases (m.depth_lo (f.θ i)).eq_or_lt with z|h
 .rw[<-z,mul_zero,add_zero];exact p.uBE6 f i
 have zero (j:ℕ):p.root m (f.θ i) j=0:=by
  apply Finset.sum_eq_zero;intro s _;rw[frac_eq ((m.depth_null _ h _ (e s)).trans (by positivity)),mul_zero]
 simp only[zero,Finset.sum_const_zero,zero_add]
 have h0:(n:ℝ)*m.depth (f.θ i)<=(Sect.b g B:ℝ)+2:=by
  exact (mul_le_of_le_one_right (by positivity) (m.depth_hi _)).trans (by exact_mod_cast a)
 have c:=(m.uAS4 _ _ d h).bound (f.fn i);unfold Factors.F;linarith [min_le_left (0:ℝ) (m.val (f.θ i))]
lemma uBUH(e:p.Empty)(d:OrdinaryOrder g.f n)(c:n<=Sect.b g B+2):
  3*((∑j∈Finset.range B,∑i,p.root m (f.θ i) j)+n*∑i,m.depth (f.θ i))<=2*(∑i,f.F i)+4*(Sect.b g B:ℝ)+8:=by
 rw[Finset.sum_comm,Finset.mul_sum (a:=2),Finset.mul_sum (a:=(n:ℝ)),<-Finset.sum_add_distrib];have z:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>p.uBUF f e d c i)
 rw[Finset.sum_add_distrib,<-Finset.mul_sum,Finset.sum_const] at z;norm_num at z;linarith [cap51 f]
include f in
lemma uBWC[Infinite L](e:p.Empty)(o:g.h≠0)(i:OrdinaryOrder g.f n)(c:OrdinaryOrder g.h n)(t:n<=5):
  5*((∑j∈Finset.range B,∑s∈p.S j,(s.m j)^2)+n^2)+upW 0 ((resultant g.f g.h 5 4).rootMultiplicity 0) g.a g.b<=4*(resultant g.f g.h 5 4).rootMultiplicity 0+25:=by
 have k:=p.uBWB f e o i c t;unfold upW;split_ifs with bn
 .simpa using k
 apply uBFs k;have q:Sect.b g B=g.b.rootMultiplicity 0:=by simp[Sect.b,ordB,bn]
 rw[<-q]
 have H:(3:ℝ)*((∑j∈Finset.range B,p.E j)+(n:ℝ)^2)<=2*((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ)+4*(Sect.b g B:ℝ)+2*(g.a.rootMultiplicity 0:ℝ)+11:=by
  have d:=p.aug_vert f e i c
  have h:(∑j∈Finset.range B,if j=0 then (∑s∈p.S 0,(s.m 0:ℝ)*f.V) else 0)+n*f.V<=4*f.V+1:=by
   rw[Finset.sum_ite_eq'];split_ifs
   .exact d
   have z:0<=∑s∈p.S 0,(s.m 0:ℝ)*f.V:=Finset.sum_nonneg (fun s _=>mul_nonneg (by positivity) f.zero)
   linarith
  have a:=p.total_le f;rw[Finset.sum_congr (s₂:=Finset.range B) rfl (fun j _=>p.sum_step f j),Finset.sum_add_distrib] at a
  rw[f.many];have l:=coef_ord c 2
  have he:g.h.coeff 2=g.b:=by
   simp only[Curve.h,coeff_add,coeff_C_mul,coeff_X_pow,coeff_C];norm_num
  rw[he] at l;have r:=(cut_ord bn).mp l;have u:=p.uBUH f e i (by omega)
  unfold Factors.F at u;have v:=mul_le_mul_of_nonneg_left (f.h_shadow o c) (show (0:ℝ)<=n by positivity)
  linarith [cap51 f]
 unfold E at H;exact_mod_cast H
end Curve.Forest
namespace Curve
def uct(g:Curve L)(B O:ℕ):Prop:=
 ∀s:g.Sect B,s.r<=O\/s.r+Sect.b g B<=2*O\/s.d<O
def uzP(g:Curve L):ℕ:=
 if g.b=0 then g.a.rootMultiplicity 0 else min (g.a.rootMultiplicity 0) (g.b.rootMultiplicity 0)
def Fit54(g:Curve L)(n B c:ℕ):Prop:=
 c<=upW 0 ((resultant g.f g.h 5 4).rootMultiplicity 0) g.a g.b \/
 (uct g B 0/\n<=2/\c<=4*(resultant g.f g.h 5 4).rootMultiplicity 0) \/
 ∃O:ℕ,n<=O+1/\uct g B O /\
 2*c+20*O+15*uzP g<=3*(resultant g.f g.h 5 4).rootMultiplicity 0+20+(if g.a.rootMultiplicity 0≠1 then 10 else 0)
namespace Forest
variable {g:Curve L}{m:Measure L}{B n bon O:ℕ}(p:Forest g B)(f:Factors g m)
variable (lit:uct g B O)
include lit
omit lit in
lemma uBAI(s:uct g B 0) :
  (∑j∈Finset.range B,∑t∈p.S j,(t.m j)^2)=0:=by
 apply Finset.sum_eq_zero;intro j _;apply Finset.sum_eq_zero;intro t _;have h:=s t;have a:=t.leR (j+1);have v:t.m j=0:=by unfold Sect.m;omega
 rw[v];decide
lemma fee54(s:g.Sect B)(i:Fin 4):
  2*s.fee B (m.dist s.P (f.θ i))<=f.F i+((O:ℝ)+1):=by
 rcases (m.dist_nn s.P (f.θ i)).eq_or_lt with z|pos
 .rw[<-z,s.fee_zero];linarith [f.F_nn i,Nat.cast_nonneg (α:=ℝ) O]
 have v:=f.gain s i pos;rcases lit s with h|h|h
 .linarith [s.fee_r pos.le,Nat.cast_le (α:=ℝ) |>.mpr h]
 .have k:(s.r:ℝ)+(Sect.b g B:ℝ)<=2*(O:ℝ):=by exact_mod_cast h
  linarith [s.fee_r pos.le,s.fee_b pos.le]
 .have k:(s.d:ℝ)+1<=(O:ℝ):=by exact_mod_cast Nat.succ_le_of_lt h
  linarith [s.fee_d pos.le]
lemma uBE7(i:Fin 4):
  2*(∑j∈Finset.range B,p.root m (f.θ i) j)<=f.F i+((O:ℝ)+1):=by
 let A:=(Finset.range B).biUnion p.S
 by_cases z:A.Nonempty
 .obtain ⟨t,_,best⟩:=Finset.exists_max_image A (fun s=>m.dist s.P (f.θ i)) z
  apply le_trans _ (fee54 f lit t i);apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Finset.sum_le_sum (fun j hj=>p.one m _ t j (fun s hs=>best s
   (Finset.mem_biUnion.mpr ⟨j,hj,hs⟩)))
 have empty (j:ℕ)(hj:j∈Finset.range B):p.S j=∅:=by
  apply Finset.not_nonempty_iff_eq_empty.mp;rintro ⟨s,hs⟩;exact z ⟨s,Finset.mem_biUnion.mpr ⟨j,hj,hs⟩⟩
 rw[Finset.sum_eq_zero (fun j hj=>by simp[root,empty j hj])]
 linarith [f.F_nn i,Nat.cast_nonneg (α:=ℝ) O]
lemma uBUG(e:p.Empty)(b:OrdinaryOrder g.f n)(a:n<=O+1)(i:Fin 4):
  2*((∑j∈Finset.range B,p.root m (f.θ i) j)+n*m.depth (f.θ i))<=f.F i+((O:ℝ)+1):=by
 rcases (m.depth_lo (f.θ i)).eq_or_lt with z|h
 .rw[<-z,mul_zero,add_zero];exact p.uBE7 f lit i
 have zero (j:ℕ):p.root m (f.θ i) j=0:=by
  apply Finset.sum_eq_zero;intro s _;rw[frac_eq ((m.depth_null _ h _ (e s)).trans (by positivity)),mul_zero]
 simp only[zero,Finset.sum_const_zero,zero_add]
 have h0:(n:ℝ)*m.depth (f.θ i)<=(O:ℝ)+1:=by
  exact (mul_le_of_le_one_right (by positivity) (m.depth_hi _)).trans (by exact_mod_cast a)
 have c:=(m.uAS4 _ _ b h).bound (f.fn i);unfold Factors.F;linarith [min_le_left (0:ℝ) (m.val (f.θ i))]
lemma uBUI(e:p.Empty)(c:OrdinaryOrder g.f n)(b:n<=O+1):
  2*((∑j∈Finset.range B,∑i,p.root m (f.θ i) j)+n*∑i,m.depth (f.θ i))<=(∑i,f.F i)+4*(O:ℝ)+4:=by
 rw[Finset.sum_comm,Finset.mul_sum (a:=(n:ℝ)),<-Finset.sum_add_distrib];have z:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>p.uBUG f lit e c b i)
 rw[Finset.sum_add_distrib,<-Finset.mul_sum,Finset.sum_const] at z;norm_num at z;linarith [cap51 f]
def uvt(g:Curve L):ℕ:=if g.a.rootMultiplicity 0≠1 then 0 else 1
include f
omit lit in
lemma uAea :
  (∑t∈p.S 0,(t.m 0:ℝ)*f.V)<=4*f.V+(uvt g:ℝ):=by
 unfold uvt;split_ifs with hnz
 .by_cases c:g.a.rootMultiplicity 0=0
  .have k:=cap51 f
   rw[c,Nat.cast_zero] at k;have d:=le_antisymm k f.zero;simp[d]
  have b:1<g.a.rootMultiplicity 0:=by omega
  have h:(∑t∈p.S 0,(t.m 0:ℝ))<=(g.firstCap:ℝ):=by
   exact_mod_cast Curve.Sect.head_sum p.hp (p.S 0) (p.row 0).inj
  rw[<-Finset.sum_mul];apply (mul_le_mul_of_nonneg_right h f.zero).trans;simp [Curve.firstCap,b]
 simpa using f.plusV p.hp (p.S 0) (p.row 0).inj
omit lit in
lemma aug64(e:p.Empty)(b:OrdinaryOrder g.f n)(c:OrdinaryOrder g.h n):
  (∑s∈p.S 0,(s.m 0:ℝ)*f.V)+(n:ℝ)*f.V<=4*f.V+(uvt g:ℝ):=by
 unfold uvt;split_ifs with hnz
 .by_cases i:g.a.rootMultiplicity 0=0
  .have k:=cap51 f
   rw[i,Nat.cast_zero] at k;have j:=le_antisymm k f.zero;simp[j]
  have d:1<g.a.rootMultiplicity 0:=by omega
  have h:(∑s∈p.S 0,(s.m 0:ℝ))+(n:ℝ)<=(g.firstCap:ℝ):=by exact_mod_cast p.head_aug e b c
  rw[<-Finset.sum_mul,<-add_mul];apply (mul_le_mul_of_nonneg_right h f.zero).trans;simp [Curve.firstCap,d]
 simpa using p.aug_vert f e b c
omit lit in
lemma capB72:f.V<=(uzP g:ℝ):=by
 have j:=cap51 f;unfold uzP;split_ifs with hb
 .exact j
 rw[Nat.cast_min];refine le_min j ?_
 by_contra! bad
 let n:=g.b.rootMultiplicity 0+1
 have m:cut g.a n:=by
  by_cases ha:g.a=0
  .rw[ha];exact dvd_zero _
  apply (cut_ord ha).mpr;exact Nat.succ_le_of_lt (by exact_mod_cast bad.trans_le j)
 have k (P:L[X]):cut (g.h.eval P) n:=by
  by_cases c:g.h.eval P=0
  .rw[c];exact dvd_zero _
  have l:(g.b.rootMultiplicity 0:ℝ)<((g.h.eval P).rootMultiplicity 0:ℝ):=by
   rw[f.val P c];exact bad.trans_le (le_add_of_nonneg_right (Finset.sum_nonneg (fun i _=>le_max_left _ _)))
  exact (cut_ord c).mpr (Nat.succ_le_of_lt (by exact_mod_cast l))
 have d:=k 1;have e:=k 0;rw[g.h_eval] at d e;simp only[one_pow,mul_one,zero_pow (by decide:4≠0),zero_pow (by decide:2≠0),mul_zero,zero_add] at d e
 have o:cut g.b n:=by
  unfold cut at *
  convert dvd_sub (dvd_sub d e) m using 1 <;> ring
 exact (Nat.not_succ_le_self _) ((cut_ord hb).mp o)
omit lit in
lemma uAp9[Infinite L](e:Fit54 g n B bon) :
  5*(∑j∈Finset.range B,∑s∈p.S j,(s.m j)^2)+bon<=4*(resultant g.f g.h 5 4).rootMultiplicity 0+25:=by
 rcases e with old|⟨a,b,c⟩|⟨O,no,lit,cost⟩
 .have:=p.uBV8 f;omega
 .rw[p.uBAI a];omega
 have d:2*(∑j∈Finset.range B,∑i,p.root m (f.θ i) j)<=(∑i,f.F i)+4*(O:ℝ)+4:=by
  rw[Finset.sum_comm];have z:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>p.uBE7 f lit i)
  rw[Finset.sum_add_distrib,<-Finset.mul_sum,Finset.sum_const] at z;norm_num at z;linarith
 have H:(2:ℝ)*(∑j∈Finset.range B,p.E j)<=((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ)+4*(O:ℝ)+3*(uzP g:ℝ)+4+2*(uvt g:ℝ):=by
  have z:=p.total_le f;rw[Finset.sum_congr (s₂:=Finset.range B) rfl (fun j _=>p.sum_step f j),Finset.sum_add_distrib] at z
  rw[f.many]
  have h:(∑j∈Finset.range B,if j=0 then (∑s∈p.S 0,(s.m 0:ℝ)*f.V) else 0)<=4*f.V+(uvt g:ℝ):=by
   rw[Finset.sum_ite_eq'];split_ifs
   .exact p.uAea f
   linarith [f.zero,Nat.cast_nonneg (α:=ℝ) (uvt g)]
  unfold Factors.F at d;linarith [capB72 f]
 unfold E at H;have bound:2*(∑j∈Finset.range B,∑s∈p.S j,(s.m j)^2)<=(resultant g.f g.h 5 4).rootMultiplicity 0+4*O+3*uzP g+4+2*uvt g:=by exact_mod_cast H
 unfold uvt at bound;split_ifs at bound cost<;>omega
omit lit in
lemma uBWD[Infinite L](e:p.Empty)(l:g.h≠0)(i:OrdinaryOrder g.f n)(k:OrdinaryOrder g.h n)(t:n<=5)(o:Fit54 g n B bon):
  5*((∑j∈Finset.range B,∑s∈p.S j,(s.m j)^2)+n^2)+bon<=4*(resultant g.f g.h 5 4).rootMultiplicity 0+25:=by
 rcases o with old|⟨a,b,c⟩|⟨O,no,lit,cost⟩
 .have:=p.uBWC f e l i k t;omega
 .rw[p.uBAI a];have:=Nat.pow_le_pow_left b 2;omega
 have H:(2:ℝ)*((∑j∈Finset.range B,p.E j)+(n:ℝ)^2)<=((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ)+4*(O:ℝ)+3*(uzP g:ℝ)+4+2*(uvt g:ℝ):=by
  have d:=p.aug64 f e i k
  have h:(∑j∈Finset.range B,if j=0 then (∑s∈p.S 0,(s.m 0:ℝ)*f.V) else 0)+n*f.V<=4*f.V+(uvt g:ℝ):=by
   rw[Finset.sum_ite_eq'];split_ifs
   .exact d
   have z:0<=∑s∈p.S 0,(s.m 0:ℝ)*f.V:=Finset.sum_nonneg (fun s _=>mul_nonneg (by positivity) f.zero)
   linarith
  have a:=p.total_le f;rw[Finset.sum_congr (s₂:=Finset.range B) rfl (fun j _=>p.sum_step f j),Finset.sum_add_distrib] at a
  rw[f.many];have u:=p.uBUI f lit e i no;unfold Factors.F at u;have v:=mul_le_mul_of_nonneg_left (f.h_shadow l k) (show (0:ℝ)<=n by positivity)
  linarith [capB72 f]
 unfold E at H;have bound:2*((∑j∈Finset.range B,∑s∈p.S j,(s.m j)^2)+n^2)<=(resultant g.f g.h 5 4).rootMultiplicity 0+4*O+3*uzP g+4+2*uvt g:=by exact_mod_cast H
 unfold uvt at bound;split_ifs at bound cost<;>omega
end Forest
end Curve
lemma raw51[Infinite L](g:Curve L)(i:g.Prim)(B:ℕ)(e:g.a≠0)(j:resultant g.f g.h 5 4≠0){b:ℕ}(c:Curve.Fit54 g 0 B b):
  ∃d:Deck L,5*d.cost+10000^2*b<=10000^2*(4*(resultant g.f g.h 5 4).rootMultiplicity 0+25) /\
   ∀s:g.Sect B,d.reward s.P=10000*s.r/\d.count s.P<=s.r:=by
 obtain ⟨m,mz⟩:=uqR L;obtain ⟨f⟩:=uAE7 g m mz e j;let p:=g.plant B i;refine ⟨p.deck,?_,fun s=>⟨p.reward s,p.count s⟩⟩
 rw[p.cost,mul_left_comm,<-Nat.mul_add];exact Nat.mul_le_mul_left _ (p.uAp9 f c)
end
section
def uoT(x:L)(R:ℕ)(a b v:L[X]):ℕ :=
 if 25<=R/\v≠0/\v.rootMultiplicity x+2<=b.rootMultiplicity x then
  (5*R-(20*v.rootMultiplicity x+15*a.rootMultiplicity x+50))/2 else 0
lemma uBjB(x:L)(R:ℕ)(a b v:L[X]):uoT x R a b v<=5*R:=by
 unfold uoT
 split<;>omega
namespace Curve.Forest
variable {g:Curve L}{m:Measure L}{B n:ℕ}(p:Forest g B)(f:Factors g m)
variable (vn:g.v≠0)(high:g.v.rootMultiplicity 0+2<=g.b.rootMultiplicity 0)
include vn high
lemma uC89(s:g.Sect B):s.d<=g.v.rootMultiplicity 0:=by
 let j:=g.v.rootMultiplicity 0
 have f:¬X^(j+1)∣g.v:=by
  simpa only [map_zero,sub_zero] using (rootMultiplicity_le_iff vn 0 j).mp le_rfl
 have h:X^(j+2)∣g.b*s.P:=by
  apply dvd_mul_of_dvd_left;simpa only [map_zero,sub_zero] using (pow_dvd_pow (X-C (0:L)) high).trans (pow_rootMultiplicity_dvd g.b 0)
 have i:X^(j+1)∣(g.b*s.P).derivative:=by
  obtain ⟨q,eq⟩:=h;rw[eq,derivative_mul,derivative_pow,derivative_X,mul_one];apply dvd_add
  .exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by simp) _) _
  .exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
 have e:¬X^(j+1)∣g.D s.P:=by
  intro a;apply f;simpa only [D,add_sub_cancel_right] using dvd_sub a i
 have c:g.D s.P≠0:=fun z=>e (by rw[z];exact dvd_zero _)
 rw[Sect.d,ordB,ite_eq_right c];apply (rootMultiplicity_le_iff c 0 j).mpr;simpa only [map_zero,sub_zero] using e
lemma feeD53(s:g.Sect B)(i:Fin 4):
  2*s.fee B (m.dist s.P (f.θ i))<=f.F i+((g.v.rootMultiplicity 0:ℝ)+2):=by
 rcases (m.dist_nn s.P (f.θ i)).eq_or_lt with z|pos
 .rw[<-z,s.fee_zero];linarith [f.F_nn i,Nat.cast_nonneg (α:=ℝ) (g.v.rootMultiplicity 0)]
 have h:(s.d:ℝ)<=g.v.rootMultiplicity 0:=by exact_mod_cast uC89 vn high s
 linarith [s.fee_d pos.le,f.gain s i pos]
lemma uDH7(i:Fin 4):
  2*(∑j∈Finset.range B,p.root m (f.θ i) j)<=f.F i+((g.v.rootMultiplicity 0:ℝ)+2):=by
 let A:=(Finset.range B).biUnion p.S
 by_cases z:A.Nonempty
 .obtain ⟨t,_,best⟩:=Finset.exists_max_image A (fun s=>m.dist s.P (f.θ i)) z
  apply le_trans _ (feeD53 f vn high t i);apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Finset.sum_le_sum (fun j hj=>p.one m _ t j (fun s hs=>best s
   (Finset.mem_biUnion.mpr ⟨j,hj,hs⟩)))
 have empty (j:ℕ)(hj:j∈Finset.range B):p.S j=∅:=by
  apply Finset.not_nonempty_iff_eq_empty.mp;rintro ⟨s,hs⟩;exact z ⟨s,Finset.mem_biUnion.mpr ⟨j,hj,hs⟩⟩
 rw[Finset.sum_eq_zero (fun j hj=>by simp[root,empty j hj])]
 linarith [f.F_nn i,Nat.cast_nonneg (α:=ℝ) (g.v.rootMultiplicity 0)]
lemma uDjK:
  2*(∑j∈Finset.range B,∑i,p.root m (f.θ i) j)<=(∑i,f.F i)+4*(g.v.rootMultiplicity 0:ℝ)+8:=by
 rw[Finset.sum_comm];have z:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>p.uDH7 f vn high i)
 rw[Finset.sum_add_distrib,<-Finset.mul_sum,Finset.sum_const] at z;norm_num at z;linarith
lemma uDjN:
  2*(∑j∈Finset.range B,p.price f j)<=((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ)
   +4*(g.v.rootMultiplicity 0:ℝ)+3*(g.a.rootMultiplicity 0:ℝ)+10:=by
 have t:=f.plusV p.hp (p.S 0) (p.row 0).inj
 have h:(∑j∈Finset.range B,if j=0 then (∑s∈p.S 0,(s.m 0:ℝ)*f.V) else 0)<=4*f.V+1:=by
  rw[Finset.sum_ite_eq'];split_ifs
  .exact t
  linarith [f.zero]
 rw[Finset.sum_congr (s₂:=Finset.range B) rfl (fun j _=>p.sum_step f j),Finset.sum_add_distrib,f.many]
 have u:=p.uDjK f vn high;unfold Factors.F at u;linarith [cap51 f]
omit vn high in
include f in
lemma uBWA[Infinite L](big:25<=(resultant g.f g.h 5 4).rootMultiplicity 0):
  5*(∑j∈Finset.range B,∑s∈p.S j,(s.m j)^2)+uoT 0 ((resultant g.f g.h 5 4).rootMultiplicity 0) g.a g.b g.v<=
   5*(resultant g.f g.h 5 4).rootMultiplicity 0:=by
 unfold uoT
 split
 .next valid =>
  have c:=(mul_le_mul_of_nonneg_left (p.total_le f) (show (0:ℝ)<=2 by norm_num)).trans
   (p.uDjN f valid.2.1 valid.2.2)
  unfold E at c
  have h:2*(∑j∈Finset.range B,∑s∈p.S j,(s.m j)^2)<=(resultant g.f g.h 5 4).rootMultiplicity 0+
    4*g.v.rootMultiplicity 0+3*g.a.rootMultiplicity 0+10:=by exact_mod_cast c
  have:=p.budget f;omega
 have:=p.budget f;omega
end Curve.Forest
lemma rawD53[Infinite L](g:Curve L)(e:g.Prim)(B:ℕ)(c:g.a≠0)(i:resultant g.f g.h 5 4≠0)(big:25<=(resultant g.f g.h 5 4).rootMultiplicity 0):
  ∃d:Deck L,d.cost+20000000*uoT 0 ((resultant g.f g.h 5 4).rootMultiplicity 0) g.a g.b g.v<=
    10000^2*(resultant g.f g.h 5 4).rootMultiplicity 0 /\
   ∀s:g.Sect B,d.reward s.P=10000*s.r/\d.count s.P<=s.r:=by
 obtain ⟨m,mz⟩:=uqR L;obtain ⟨f⟩:=uAE7 g m mz c i;let p:=g.plant B e;refine ⟨p.deck,?_,fun s=>⟨p.reward s,p.count s⟩⟩
 rw[p.cost,show (10000:ℕ)^2=20000000*5 from by decide]
 have:=p.uBWA f big;omega
end
namespace Curve
section
variable {g:Curve L}{n B:ℕ}(a:Core g n)(p:Forest g B)
def mark(p:Forest g B)(n w:ℕ):ℕ:=if [0]∈p.deck.keys then w else 10000*n+w
def singleton(L:Type) [Field L](v:ℕ)(h:10000<=v/\5∣v):Deck L:=
 ⟨{[0]},fun _=>v,by simp,fun _ _=>h⟩
private lemma mark_ok(p:Forest g B)(n w:ℕ)(a:10000<=w/\5∣w):10000<=mark p n w/\5∣mark p n w:=by
 unfold mark;split_ifs
 .exact a
 .exact ⟨by omega,dvd_add ⟨2000*n,by ring⟩ a.2⟩
def boost(p:Forest g B)(n w:ℕ)(a:10000<=w/\5∣w):Deck L:=
 p.deck.overlay (singleton L (mark p n w) (mark_ok p n w a))
variable (w:ℕ)(hw:10000<=w/\5∣w)
lemma boost_key:[0]∈(boost p n w hw).keys:=
 Finset.mem_union.mpr (Or.inr (Finset.mem_singleton_self _))
include a in
lemma boost_wt:(boost p n w hw).wt [0]=10000*n+w:=by
 by_cases z:[0]∈p.deck.keys
 .simp[boost,Deck.overlay,singleton,mark,z,a.key_head p z]
 simp[boost,Deck.overlay,singleton,mark,z]
lemma uBVy(z:L)(v:[0,z]∈(boost p n w hw).keys):
  [0,z]∈p.deck.keys/\(boost p n w hw).wt [0,z]=p.deck.wt [0,z]:=by
 have h:[0,z]∈p.deck.keys:=by simpa [boost,Deck.overlay,singleton] using v
 exact ⟨h,by simp[boost,Deck.overlay,singleton,h]⟩
include a in
lemma boost_earn(s:g.Sect B):
  (boost p n w hw).reward s.P=10000*s.r+(if s.P.eval 0=0 then w else 0) /\
  (boost p n w hw).count s.P+(if s.P.eval 0=0 then n else 0)<=
   s.r+(if s.P.eval 0=0 then 1 else 0):=by
 have k:=p.count s;constructor
 .rw[boost,Deck.u49,p.reward]
  simp only[singleton,Deck.reward,Finset.sum_singleton,Core.single];split_ifs with z
  .by_cases h:0< n
   .rw[mark,ite_eq_left (a.head_mem p s z h)]
   unfold mark;split_ifs<;> omega
  rfl
 by_cases v:s.P.eval 0=0
 .by_cases h:0< n
  .have eq:(boost p n w hw).keys=p.deck.keys:=by
    simp[boost,Deck.overlay,singleton,a.head_mem p s v h]
   rw[Deck.count,eq,ite_eq_left v,ite_eq_left v];exact a.head_count p s v h
  have q:=Deck.u48 p.deck (singleton L (mark p n w) (mark_ok p n w hw)) s.P;simp only[singleton,Deck.count,Finset.sum_singleton,Core.single] at q;rw[boost,ite_eq_left v,ite_eq_left v];simp only[Deck.count,singleton];rw[Deck.count] at k;rw[ite_eq_left v] at q;omega
 apply le_trans (Nat.add_le_add_right (Deck.u48 _ _ _) _);simp only[singleton,Deck.count,Finset.sum_singleton,Core.single,ite_eq_right v,add_zero];exact k
include a in
lemma boost_cost[Infinite L](i:g.h≠0)(m:Measure L)(f:Factors g m){d:ℕ}(c:Fit54 g n B d):
  5*(boost p n w hw).cost+10000^2*d <=
   10000^2*(4*(resultant g.f g.h 5 4).rootMultiplicity 0+25)+5*(w^2+2*(10000*n*w)):=by
 rw[boost,Deck.u7x,p.cost];have z:=p.uAp9 f c;simp only[singleton,Deck.cost,Finset.sum_singleton]
 by_cases h:[0]∈p.deck.keys
 .rw[ite_eq_left h,a.key_head p h,mark,ite_eq_left h]
  linarith
 rw[ite_eq_right h,mark,ite_eq_right h]
 by_cases b:n=0
 .rw[b];simp;linarith
 have e:p.Empty:=fun s k=>h (a.head_mem p s k (by omega))
 linarith [p.uBWD f e i a.pf a.ph a.top c]
end
section
variable {g:Curve L}{B:ℕ}(a:Core g 4)
include a in
lemma slope_poly:
  ∃q:L[X],q≠0/\q.natDegree<=5 /\
   ∀s:g.Sect B,s.P.eval 0=0->(X-C (s.P.coeff 1))^(s.m 1+1)∣q:=by
 have t:OrdinaryOrder (corrected g.f g.h) 5:=by
  intro i j ij;rw[corrected,coeff_add,coeff_C_mul,coeff_add]
  have w:(X*(g.f.coeff j)).coeff i=0:=by
   cases i with
   | zero=> simp
   | succ i=>rw[coeff_X_mul];exact a.pf i j (by omega)
  rw[w,zero_add]
  cases j with
  | zero=>simp
  | succ j=>rw[coeff_X_mul];exact a.ph i j (by omega)
 obtain ⟨w,h⟩:=upL _ _ t;have n:=uxE _ _ _ t (uBO4 a.pf a.ph a.ex) h;exact ⟨_,n,uzK _ _ _ h,fun s v=>uAB7 s v (a.first s v) h⟩
def twig(U:Finset L):Deck L:=⟨U.image (fun z=>[0,z]),fun _=>10000,by
 intro k hk;obtain ⟨z,_,rfl⟩:=Finset.mem_image.mp hk;simp,fun _ _=>⟨by decide,by decide⟩⟩
lemma twig_eq(P:L[X])(U:Finset L):
  (twig U).reward P=(if P.eval 0=0/\P.coeff 1∈U then 10000 else 0) /\
  (twig U).count P=(if P.eval 0=0/\P.coeff 1∈U then 1 else 0):=by
 have H (z:L):keyMatches [0,z] P<->P.eval 0=0/\P.coeff 1=z:=by
  rw[us6];simp only[keyMatches,List.length_singleton,Fin.forall_fin_one,Fin.val_zero,u2w,zero_add];simp[eq_comm]
 have F:(twig U).keys.filter (fun k=>keyMatches k P)=if P.eval 0=0/\P.coeff 1∈U then
  {[0,P.coeff 1]} else ∅:=by
  ext k;rw[Finset.mem_filter];constructor
  .rintro ⟨hk,matchk⟩
   obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hk;obtain ⟨eq,rfl⟩:=(H _).mp matchk;rw[ite_eq_left ⟨eq,hz⟩];exact Finset.mem_singleton_self _
  .split_ifs with h
   .intro hk
    obtain rfl:=Finset.mem_singleton.mp hk;exact ⟨Finset.mem_image_of_mem _ h.2,(H _).mpr ⟨h.1,rfl⟩⟩
   simp
 rw[Deck.reward,Deck.count,<-Finset.sum_filter,F,<-Finset.sum_filter,F];split_ifs<;>simp[twig]
lemma twig_cost(d:Deck L)(U:Finset L)(w:L->ℕ)(e:∀z∈U,(if [0,z]∈d.keys then d.wt [0,z] else 0)=10000*w z)(b:(∑z∈U,(w z+1))<=5):
  (d.overlay (twig U)).cost<=d.cost+10000^2*9:=by
 have a:Function.Injective (fun z:L=>[0,z]):=by simp[Function.Injective]
 have f:(twig U).cost=U.card*10000^2:=by
  simp only[Deck.cost,twig];rw[Finset.sum_const,Finset.card_image_of_injective U a,smul_eq_mul]
 have c:(∑k∈(twig U).keys,if k∈d.keys then d.wt k*(twig U).wt k else 0)=
  10000^2*∑z∈U,w z:=by
  rw[twig,Finset.sum_image a.injOn,Finset.mul_sum];apply Finset.sum_congr rfl;intro z hz;have h:=e z hz;change (if [0,z]∈d.keys then d.wt [0,z]*10000 else 0)=_;split_ifs at *<;>omega
 rw[Deck.u7x,f,c];rw[Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one] at b
 by_cases z:U=∅
 .simp[z]
 have:=Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr z);omega
variable (p:Forest g B)
include a in
lemma slope_add(d:Deck L)(b:∀z:L,[0,z]∈d.keys->
  [0,z]∈p.deck.keys/\d.wt [0,z]=p.deck.wt [0,z]):
  ∃U:Finset L,(∀s:g.Sect B,s.P.eval 0=0-> s.P.coeff 1∈U) /\
   (d.overlay (twig U)).cost<=d.cost+10000^2*9:=by
 obtain ⟨q,qn,hq,h⟩:=slope_poly (B:=B) a;let U:=q.roots.toFinset;let w:L->ℕ:=fun z=>if [0,z]∈d.keys then p.units [0,z] else 0
 have c (z:L)(v:z∈U):(X-C z)^(w z+1)∣q:=by
  unfold w;split_ifs with j
  .obtain ⟨l,s,hs,k⟩:=p.mem (b z j).1
   have u:l=1:=by simpa using congrArg List.length k
   subst l;rw[<-k,p.units_eval _ _ hs]
   have m:s.P.eval 0=0/\s.P.coeff 1=z:=by
    simpa [Sect.key,List.ofFn_succ,coeff_zero_eq_eval_zero] using k
   rw[<-m.2];exact h s m.1
  rw[zero_add,pow_one,dvd_iff_isRoot];exact (mem_roots qn).mp (Multiset.mem_toFinset.mp v)
 have f:(∏z∈U,(X-C z)^(w z+1))∣q:=by
  apply Finset.prod_dvd_of_coprime _ c;intro i _ j _ ne;exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ne))).pow
 have cap:=(natDegree_le_of_dvd f qn).trans hq;rw[natDegree_prod _ _ (fun z _=>pow_ne_zero _ (X_sub_C_ne_zero _))] at cap
 simp only[natDegree_pow,natDegree_X_sub_C,mul_one] at cap;refine ⟨U,?_,twig_cost d U w ?_ cap⟩
 .intro s e
  apply Multiset.mem_toFinset.mpr;rw[mem_roots qn,<-dvd_iff_isRoot];exact dvd_trans (dvd_pow_self _ (by omega)) (h s e)
 intro z _;unfold w;split_ifs with v
 .rw[(b z v).2];rfl
 simp
end
section
variable {g:Curve L}
lemma uDh0(p:OrdinaryOrder g.f 2)(q:OrdinaryOrder g.h 2)(ex:¬OrdinaryOrder g.f 3\/¬OrdinaryOrder g.h 3): ¬OrdinaryOrder (corrected g.f g.h) 4:=by
 intro o
 have c:(g.f.coeff 0).coeff 2=0:=by
  have r:=o 3 0 (by decide)
  rwa [corrected,coeff_add,coeff_C_mul,coeff_X_mul_zero,add_zero,coeff_X_mul] at r
 have e:(g.f.coeff 2).coeff 0=0:=by
  have r:=o 1 2 (by decide)
  have h:g.h.coeff 1=0:=by simp[h,coeff_add,coeff_C_mul_X_pow,coeff_C]
  rwa [corrected,coeff_add,coeff_C_mul,coeff_X_mul,h,add_zero,coeff_X_mul] at r
 have a:(g.f.coeff 1).coeff 1=0:=by
  simp[f,coeff_add,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_C,coeff_derivative,one_add_one_eq_two,CharTwo.two_eq_zero]
 have F:OrdinaryOrder g.f 3:=by
  intro i j ij
  by_cases v:i+j<2
  .exact p i j v
  have s:i+j=2:=by omega
  have k:j<=2:=by omega
  interval_cases j<;>norm_num at s<;>try subst i
  all_goals first|assumption| (have d:i=1:=by omega;rw[d];exact a)
 have H:OrdinaryOrder g.h 3:=by
  intro i j ij;have b:=o i (j+1) (by omega)
  rw[corrected,coeff_add,coeff_C_mul,coeff_X_mul,coeff_add] at b
  cases i with
  | zero=> simpa using b
  | succ i=> rw[coeff_X_mul,F i (j+1) (by omega),zero_add] at b;exact b
 exact ex.elim (fun h=>h F) (fun h=>h H)
variable {B:ℕ}(s:g.Sect B)
lemma uDbB(b:s.P.eval 0=0)(i:s.m 0=2)
  {w:BiPoly L}(d:blow (corrected g.f g.h)=C (X:L[X])^3*w):
  (X-C (s.P.coeff 1))^(s.m 1+1)∣residue w:=by
 obtain ⟨r,er⟩:=xcut b;have c:r.eval 0=s.P.coeff 1:=by rw[er,coeff_X_mul,coeff_zero_eq_eval_zero]
 have u:bcut (w.comp (C r+C X*X)) (s.m 1+1):=by
  have H:=uAsS s b
  have n:s.M 2+2=3+(s.m 1+1):=by
   have m:=s.step 1;change s.M 1+s.m 1=s.M 2 at m;have a:=s.step 0;rw[s.zero,i,zero_add] at a;change 2=s.M 1 at a;omega
  have h:=congrArg (fun z:BiPoly L=>z.comp (C r+C X*X)) d
  change ((corrected g.f g.h).comp (C X*X)).comp _= _ at h;rw[comp_assoc,mul_comp,C_comp,X_comp,mul_comp,pow_comp,C_comp] at h;rw[er,map_mul,show C (X:L[X])*C r+C X^2*X=C X*(C r+C X*X) by ring,h,n] at H
  rw[bcut,pow_add] at H;exact (mul_dvd_mul_iff_left (pow_ne_zero _ (C_ne_zero.mpr X_ne_zero))).mp H
 have j:r=C (s.P.coeff 1)+X*sectionTail r:=by rw[<-c];exact uABv r
 have t:bcut (blow (shiftBi 0 (s.P.coeff 1) w)) (s.m 1+1):=by
  have a:=u.comp (X-C (sectionTail r));rw[comp_assoc,add_comp,C_comp,mul_comp,C_comp,X_comp] at a
  have eq:C r+C X*(X-C (sectionTail r))=C (C (s.P.coeff 1))+C X*X:=by
   have z:=congrArg (C:L[X]→+*BiPoly L) j;rw[map_add,map_mul] at z;rw[z];ring
  rw[eq] at a;have e:compRingHom (C (0:L)+X)=RingHom.id L[X]:=by ext<;>simp
  unfold blow shiftBi;rw[e,Polynomial.map_id,coe_compRingHom];dsimp only;rw[comp_assoc,add_comp,C_comp,X_comp];exact a
 exact uAaj _ _ _ t.ord
variable (a:Core g 2)
include a in
lemma uDa5:
  ∃q:L[X],q≠0/\q.natDegree<=3 /\
   ∀s:g.Sect B,s.P.eval 0=0->(X-C (s.P.coeff 1))^(s.m 1+1)∣q:=by
 have t:OrdinaryOrder (corrected g.f g.h) 3:=by
  intro i j ij;rw[corrected,coeff_add,coeff_C_mul,coeff_add]
  have w:(X*(g.f.coeff j)).coeff i=0:=by
   cases i with
   | zero=> simp
   | succ i=>rw[coeff_X_mul];exact a.pf i j (by omega)
  rw[w,zero_add]
  cases j with
  | zero=>simp
  | succ j=>rw[coeff_X_mul];exact a.ph i j (by omega)
 obtain ⟨w,h⟩:=upL _ _ t;have n:=uxE _ _ _ t (uDh0 a.pf a.ph a.ex) h;refine ⟨_,n,?_,fun s v=>uDbB s v (a.first s v) h⟩
 exact uzK _ _ _ h
include a in
lemma uBNy(S:Finset (g.Sect B))(z:∀s∈S,s.P.eval 0=0)(b:Set.InjOn (fun s:g.Sect B=>s.key 1) ↑S):
  (∑s∈S,(s.m 1+1))<=3:=by
  obtain ⟨q,qn,hq,dvd⟩:=uDa5 (B:=B) a
  have c (s t:g.Sect B)(hs:s∈S)(ht:t∈S)(ne:s≠t):
    s.P.coeff 1≠t.P.coeff 1:=by
   intro d;apply ne;apply b hs ht;simp[Sect.key,List.ofFn_succ,coeff_zero_eq_eval_zero,z s hs,z t ht,d]
  have e:(∏s∈S,(X-C (s.P.coeff 1))^(s.m 1+1))∣q:=by
   apply Finset.prod_dvd_of_coprime _ (fun s hs=>dvd s (z s hs))
   intro i hi j hj ne
   exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
    (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (c i j hi hj ne)))).pow
  have cap:=(natDegree_le_of_dvd e qn).trans hq;rw[natDegree_prod _ _ (fun z _=>pow_ne_zero _ (X_sub_C_ne_zero _))] at cap
  simpa only [natDegree_pow,natDegree_X_sub_C,mul_one] using cap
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
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
namespace Curve
variable {g:Curve L}{B n:ℕ}(a:Core g n)(p:Forest g B)(w:ℕ)(hw:10000<=w/\5∣w)(m:Measure L)(f:Factors g m) [Infinite L]
def Ink(g:Curve L)(n B w a:ℕ):Prop:=
 ∃d:Deck L,5*d.cost+10000^2*a<=
  10000^2*(4*(resultant g.f g.h 5 4).rootMultiplicity 0+25)+5*(w^2+2*(10000*n*w)) /\
  [0]∈d.keys/\d.wt [0]=10000*n+w /\
  ∀s:g.Sect B,d.reward s.P=10000*s.r+(if s.P.eval 0=0 then w else 0) /\
   d.count s.P+(if s.P.eval 0=0 then n else 0)<=s.r+(if s.P.eval 0=0 then 1 else 0)
include a p hw f in
lemma ink(d:g.h≠0){b:ℕ}(c:Fit54 g n B b):Ink g n B w b:=
 ⟨boost p n w hw,boost_cost a p w hw d m f c,boost_key p w hw,boost_wt a p w hw,boost_earn a p w hw⟩
lemma ink4(t:Core g 4)(l:g.Prim)(B:ℕ)(j:g.h≠0)(m:Measure L)(f:Factors g m){a:ℕ}(i:Fit54 g 4 B a):
  ∃d:Deck L,5*d.cost+10000^2*a<=10000^2*(4*(resultant g.f g.h 5 4).rootMultiplicity 0+25)+
   5*(30500^2+2*(10000*4*30500))+5*(10000^2*9) /\
   [0]∈d.keys/\d.wt [0]=70500 /\
   ∀s:g.Sect B,d.reward s.P=10000*s.r+(if s.P.eval 0=0 then 40500 else 0) /\
    d.count s.P+(if s.P.eval 0=0 then 2 else 0)<=s.r:=by
 let p:=g.plant B l;let d:=boost p 4 30500 ⟨by decide,by decide⟩
 obtain ⟨U,cover,c⟩:=slope_add t p d (fun z hz=>uBVy p _ _ z hz)
 have e:[0]∈d.keys:=boost_key p _ _;have val:d.wt [0]=70500:=boost_wt t p _ _;refine ⟨d.overlay (twig U),?_,Finset.mem_union.mpr (Or.inl e),?_,?_⟩
 .have u:=boost_cost t p 30500 (by decide) j m f i
  unfold d at c ⊢;omega
 .simp[Deck.overlay,e,val,twig]
 intro s;have b:=boost_earn t p 30500 (by decide) s
 change d.reward _=_/\d.count _+_<=_ at b;have k:=Deck.u48 d (twig U) s.P;rw[Deck.u49,b.1,(twig_eq s.P U).1];rw[(twig_eq s.P U).2] at k
 by_cases v:s.P.eval 0=0
 .simp only[v,true_and,cover s v,ite_true] at b k ⊢
  omega
 simp[v] at b k ⊢;exact k.trans b.2
end Curve
def Rate(d:Deck L)(n r e:ℕ):Prop:=
 5*(d.cost+3050000000*(if n=0 then 1 else 0)+1420000000*(if n=1\/n=2 then 1 else 0))+10000^2*(e+(if n=3 then 8 else 0)) <=
 10000^2*(4*r+45+21*(if n<=2 then 1 else 0))+5*(3870250000+3229750000*(if n=5 then 1 else 0))
lemma inkN0{e:ℕ}(d:Deck L)(n r:ℕ)(a:n<=3)(b:5*d.cost+10000^2*e<=10000^2*(4*r+25)+5*(40500^2+2*(10000*n*40500))):Rate d n r e:=by
 interval_cases n<;>norm_num[Rate] at *<;>omega
lemma uCOV(b q y r:ℕ)(v:q^2+8*b*q+5*b^2=y):
 b^2*(4*r+25)+5*(q^2+2*(b*4*q))+5*(b^2*9)=
 b^2*(4*r+45)+5*y:=by rw[<-v];ring
lemma inkN4{e:ℕ}(d:Deck L)(r:ℕ)(b:5*d.cost+10000^2*e<=10000^2*(4*r+25)+5*(30500^2+2*(10000*4*30500))+5*(10000^2*9)):
  Rate d 4 r e:=by
 simp only[Rate,show ¬(4:ℕ)=3 by decide,show ¬(4:ℕ)=0 by decide,show ¬((4:ℕ)=1\/4=2) by decide,show ¬(4:ℕ)<=2 by decide,
  ite_false,mul_zero,add_zero]
 apply le_trans b;rw[ite_eq_right (by decide:(4:ℕ)≠5),mul_zero,add_zero]
 exact (uCOV 10000 30500 3870250000 r (by decide)).le
lemma inkN5{e:ℕ}(d:Deck L)(r:ℕ)(b:5*d.cost+10000^2*e<=10000^2*(4*r+25)+5*(50000^2+2*(10000*5*50000))):
  Rate d 5 r e:=by
 simp only[Rate,show ¬(5:ℕ)=0 by decide,show ¬((5:ℕ)=1\/5=2) by decide,show ¬(5:ℕ)<=2 by decide,
  ite_false,mul_zero,add_zero]
 apply le_trans b;apply le_of_eq;norm_num;ring
lemma inkT(n t r:ℕ)(v:Prop) [Decidable v](l:n<=3\/n=5)(b:t+(if v then n else 0)<=r+(if v then 1 else 0)):
  t+(if v then 2 else 0)<=r+(if n<=2 then 4 else 0):=by
 split_ifs at *<;> omega
lemma Curve.mint[Infinite L](g:Curve L)(n B:ℕ)(a:g.Core n)(q:g.Prim)(x:g.a≠0)(t:resultant g.f g.h 5 4≠0){o:ℕ}(b:Curve.Fit54 g n B o):
  ∃d:Deck L,Rate d n ((resultant g.f g.h 5 4).rootMultiplicity 0) (o) /\
   (3<=n-> n<=4-> [0]∈d.keys/\d.wt [0]=70500) /\
   (n=5-> [0]∈d.keys/\d.wt [0]=100000) /\
   (1<=n-> n<=2-> [0]∈d.keys/\40500<=d.wt [0]) /\
   ∀s:g.Sect B,d.reward s.P=10000*s.r+(if s.P.eval 0=0 then (if n=5 then 50000 else 40500) else 0) /\
    d.count s.P+(if s.P.eval 0=0 then 2 else 0)<=s.r+(if n<=2 then 4 else 0):=by
 obtain ⟨m,mz⟩:=uqR L;obtain ⟨f⟩:=uAE7 g m mz x t;have i:g.h≠0:=by intro z;apply t;rw[z,resultant_zero_right];simp
 let p:=g.plant B q
 by_cases e:n=4
 .subst n
  obtain ⟨d,c,k,w,j⟩:=ink4 a q B i m f b;refine ⟨d,?_,fun _ _=>⟨k,w⟩,fun h=>False.elim ((by decide:(4:ℕ)≠5) h),fun _ h=>False.elim ((by decide:¬(4:ℕ)<=2) h),?_⟩
  .exact inkN4 d _ c
  intro s;simpa using j s
 by_cases h:n=5
 .subst n
  obtain ⟨d,c,k,w,j⟩:=ink a p 50000 ⟨by decide,by decide⟩ m f i b
  refine ⟨d,?_,fun _ l=>False.elim ((by decide:¬(5:ℕ)<=4) l),fun _=>⟨k,w⟩,fun _ l=>False.elim ((by decide:¬(5:ℕ)<=2) l),?_⟩
  .exact inkN5 d _ c
  intro s;obtain ⟨v,u⟩:=j s;exact ⟨v,inkT 5 _ _ _ (Or.inr rfl) u⟩
 obtain ⟨d,c,k,w,j⟩:=ink a p 40500 ⟨by decide,by decide⟩ m f i b
 have top:=a.top;refine ⟨d,?_,?_,fun hn5=>False.elim (h hn5),fun _ _=>⟨k,by omega⟩,?_⟩
 .exact inkN0 d n _ (by omega) c
 .intro l hi
  have e:n=3:=by omega
  rw[e] at w;exact ⟨k,w⟩
 intro s;obtain ⟨v,u⟩:=j s;rw[ite_eq_right h];exact ⟨v,inkT _ _ _ _ (Or.inl (by omega)) u⟩
end ProximityPrize.SubmissionBinaryLower.ucD.Jet49
end
end UnitFourthJetMint49
