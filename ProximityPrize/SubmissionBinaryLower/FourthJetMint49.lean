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
namespace ProximityPrize.SubmissionBinaryLower.Ew.afk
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
 Bk: ∀ {p:L[X]},p≠0->val (emb L p)=(p.rootMultiplicity 0:ℝ)
private lemma dC4(L:Type) [Field L]:Function.Injective (emb L):=
 (algebraMap (FractionRing L[X]) (Ext L)).injective.comp
  (IsFractionRing.injective L[X] (FractionRing L[X]))
private lemma me8(L:Type) [Field L]:
  ∃ B:ValuationSubring (Ext L),B.valuation (emb L X)<1 /\
   ∀ p:L[X],B.valuation (emb L p)<=1:=by
 let f:=(emb L).rangeRestrict
 have a: ¬ IsUnit (f X):=by
  intro h
  obtain⟨y,hy⟩:=isUnit_iff_exists_inv.mp h
  obtain⟨p,rfl⟩:=(emb L).rangeRestrict_surjective y
  apply not_isUnit_X (R:=L)
  refine isUnit_iff_exists_inv.mpr ⟨p,dC4 L ?_⟩
  rw[map_mul,map_one]
  exact congrArg Subtype.val hy
 let I:=Ideal.span ({f X}:Set (emb L).range)
 obtain⟨B,hA,hB⟩:=I.image_subset_nonunits_valuationSubring (Ideal.span_singleton_ne_top a)
 refine⟨B,(B.mem_nonunits_iff).mp (hB ⟨f X,Ideal.subset_span (by simp),rfl⟩), ?_⟩
 exact fun p=>(B.valuation_le_one_iff _).mpr (hA ⟨p,rfl⟩)
section
variable {L:Type} [Field L]{Γ:Type*} [LinearOrderedCommGroupWithZero Γ]
variable (v:Valuation (Ext L) Γ)
private lemma fwI(h:v (emb L X)<1)
  (bd: ∀ p:L[X],v (emb L p)<=1)(p:L[X])(c:p≠0):
  v (emb L p)=v (emb L X)^p.rootMultiplicity 0:=by
 obtain⟨q,e,nd⟩:=p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd c 0
 rw[map_zero,sub_zero] at e nd
 have b:q.coeff 0≠0:=mt X_dvd_iff.mpr nd
 have a:v (emb L (C (q.coeff 0)))=1:=by
  refine le_antisymm (bd _) ?_
  have f:=mul_le_mul_of_nonneg_left (bd (C (q.coeff 0)⁻¹))
   (show 0<=v (emb L (C (q.coeff 0))) from zero_le)
  rw[<- map_mul,<- map_mul,<- map_mul,mul_inv_cancel₀ b,
   map_one,map_one,map_one,mul_one] at f
  exact f
 have d:v (emb L q)=1:=by
  apply Eq.trans _ a
  apply v.map_eq_of_sub_lt
  rw[a,<- map_sub]
  obtain⟨r,hr⟩:=X_dvd_sub_C (p:=q)
  rw[hr,map_mul,map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (bd r)) h
 calc
  v (emb L p)
  _=v (emb L (X^(p.rootMultiplicity 0)*q)):=congrArg (fun p=>v (emb L p)) e
  _=_:=by rw[map_mul,map_pow,map_mul,map_pow,d,mul_one]
end
private def Represents{Γ:Type*} [LinearOrderedCommGroupWithZero Γ](g u:Γ)(r:ℝ):Prop:=
 ∃ (m:ℕ)(z:ℤ),0 < m/\u^m=g^z/\r*m=z
section
variable {Γ:Type*} [LinearOrderedCommGroupWithZero Γ]
variable {g u v:Γ}{r s:ℝ}
private lemma Represents.compare(c:0<g)(e:g<1)
  (a:Represents g u r)(b:Represents g v s)(h:u<=v):s<=r:=by
 obtain⟨m,z,hm,a,hr⟩:=a
 obtain⟨n,w,hn,b,hs⟩:=b
 have d:g^(z*n)<=g^(w*m):=by
  rw[zpow_mul,zpow_mul,zpow_natCast,zpow_natCast,<- a,<- b,
   <- pow_mul,<- pow_mul,Nat.mul_comm n m]
  exact pow_le_pow_left₀ zero_le h _
 have f:(w:ℝ)*m<=(z:ℝ)*n:=by
  exact_mod_cast (zpow_le_zpow_iff_right_of_lt_one₀ c e).mp d
 apply le_of_mul_le_mul_right _ (show (0:ℝ) < m*(n:ℝ) by positivity)
 rw[<- hs,<- hr] at f
 linarith
private lemma Represents.product(c:0<g)
  (a:Represents g u r)(b:Represents g v s):Represents g (u*v) (r+s):=by
 obtain⟨m,z,hm,a,hr⟩:=a
 obtain⟨n,w,hn,b,hs⟩:=b
 refine⟨m*n,z*n+w*m,Nat.mul_pos hm hn,?_,?_⟩
 ·rw[mul_pow,zpow_add₀ c.ne',zpow_mul,zpow_mul,zpow_natCast,
   zpow_natCast,<- a,<- b,<- pow_mul,<- pow_mul,Nat.mul_comm n m]
 ·push_cast
  rw[<- hr,<- hs]
  ring
end
section
variable {L:Type} [Field L]{Γ:Type*} [LinearOrderedCommGroupWithZero Γ]
variable (v:Valuation (Ext L) Γ)
private lemma me7(h:v (emb L X)<1)
  (bd: ∀ p:L[X],v (emb L p)<=1)(u:Ext L)(a:u≠0):
  ∃ r:ℝ,Represents (v (emb L X)) (v u) r:=by
 obtain⟨m,t,hm,_,hv⟩:=v.exists_map_pow_eq_map_algebraMap_of_isAlgebraic
  (Algebra.IsAlgebraic.isAlgebraic (R:=FractionRing L[X]) u)
 obtain⟨p,q,hq,rfl⟩:=IsFractionRing.div_surjective L[X] t
 have c:p≠0:=by
  rintro rfl
  simp only[map_zero,zero_div] at hv
  exact(pow_ne_zero m ((v.ne_zero_iff).mpr a)) hv
 have d:q≠0:=nonZeroDivisors.ne_zero hq
 let z:ℤ:=(p.rootMultiplicity 0:ℤ)-q.rootMultiplicity 0
 refine⟨(z:ℝ)/m,m,z,hm, ?_,div_mul_cancel₀ _ (by positivity)⟩
 rw[hv,map_div₀,map_div₀]
 change v (emb L p)/v (emb L q)=_^((p.rootMultiplicity 0:ℤ)-q.rootMultiplicity 0)
 rw[zpow_sub₀,zpow_natCast,zpow_natCast,fwI v h bd p c,
  fwI v h bd q d]
 apply(v.ne_zero_iff).mpr
 intro b
 exact X_ne_zero (dC4 L (b.trans (map_zero _).symm))
end
lemma l2W(L:Type) [Field L] [CharP L 2]:Nonempty (Measure L):=by
 classical
 obtain⟨B,h,bd⟩:=me8 L
 let v:=B.valuation
 let g:=v (emb L X)
 have f:0<g:=by
  refine pos_of_ne_zero ((v.ne_zero_iff).mpr ?_)
  intro q
  exact X_ne_zero (dC4 L (q.trans (map_zero _).symm))
 have l: ∀ u:Ext L,∃ r:ℝ,u≠0->Represents g (v u) r:=by
  intro u
  by_cases n:u≠0
  ·obtain⟨r,hr⟩:=me7 v h bd u n
   exact⟨r,fun _=>hr⟩
  ·exact⟨0,fun h=>False.elim (n h)⟩
 choose ord ho using l
 have d {u:Ext L}{a:ℝ}(b:u≠0)(ha:Represents g (v u) a):ord u=a:=
  le_antisymm (Represents.compare f h ha (ho u b) le_rfl)
   (Represents.compare f h (ho u b) ha le_rfl)
 refine⟨⟨ord, ?_, ?_, ?_⟩⟩
 ·intro u z b c
  refine d (mul_ne_zero b c) ?_
  rw[map_mul]
  exact Represents.product f (ho u b) (ho z c)
 ·intro u z s b c
  rcases b with rfl | b
  ·simpa only[zero_add] using c
  rcases c with rfl | c
  ·simp only[add_zero]
   exact Or.inr b
  by_cases k:z=0
  ·rw[k,add_zero]
   exact Or.inr b
  by_cases j:u=0
  ·rw[j,zero_add]
   exact Or.inr c
  by_cases e:u+z=0
  ·exact Or.inl e
  right
  rcases v.map_add' u z with m|m
  ·exact le_trans b (Represents.compare f h (ho _ e) (ho _ j) m)
  ·exact le_trans c (Represents.compare f h (ho _ e) (ho _ k) m)
 ·intro p o
  apply d
  ·intro e
   exact o (dC4 L (e.trans (map_zero _).symm))
  refine⟨1,p.rootMultiplicity 0,one_pos,?_,?_⟩
  ·rw[pow_one,zpow_natCast]
   exact fwI v h bd p o
  ·simp
end ProximityPrize.SubmissionBinaryLower.Ew.afk
end
section
set_option maxHeartbeats 2800000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Ew.afk
open Polynomial ubi NQ
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
section
structure Nx (L:Type) [Field L] where
 a:L[X]
 b:L[X]
 c:L[X]
 u:L[X]
 v:L[X]
 w:L[X]
namespace Nx
variable (g:Nx L)
def h:BiPoly L:=C g.a*X^4+C g.b*X^2+C g.c
def f:BiPoly L:=C g.a.derivative*X^5+C g.u*X^4+C g.b.derivative*X^3+
 C g.v*X^2+C g.c.derivative*X+C g.w
def E(p:L[X]):=g.u+(g.a*p).derivative
def D(p:L[X]):=g.v+(g.b*p).derivative
lemma cha(p z:L[X]):
  g.h.eval (p+z)=g.h.eval p+g.a*z^4+g.b*z^2:=by
 simp only[h,eval_add,eval_mul,eval_pow,eval_X,eval_C,CharTwo.add_sq]
 rw[show (p+z)^4=p^4+z^4 from add_pow_char_pow p z 2 2];ring
lemma cxw(p:L[X]):g.h.eval p=g.a*p^4+g.b*p^2+g.c:=by simp[h]
lemma f9p(p:L[X]):g.f.eval p=g.a.derivative*p^5+g.u*p^4+g.b.derivative*p^3+
 g.v*p^2+g.c.derivative*p+g.w:=by simp[f]
lemma f1U(p z:L[X])(l:g.f.eval p=g.h.eval p*p.derivative):
  g.f.eval (p+z)+g.h.eval (p+z)*p.derivative =
  (g.h.eval p).derivative*z+g.D p*z^2+g.b.derivative*z^3+g.E p*z^4+g.a.derivative*z^5:=by
 have j:(p+z)^2=p^2+z^2:=CharTwo.add_sq p z
 have c:(p+z)^4=p^4+z^4:=by
  rw[show 4=2*2 by decide,pow_mul,j,CharTwo.add_sq,<-pow_mul,<-pow_mul]
 have e:(p+z)^3=(p^2+z^2)*(p+z):=by rw[<-j];ring
 have d:(p+z)^5=(p^4+z^4)*(p+z):=by rw[<-c];ring
 have n:(p^2).derivative=0:=by simp[pow_two,CharTwo.add_self_eq_zero,mul_comm]
 have m:(p^4).derivative=0:=by rw[show 4=2*2 by decide,pow_mul];simp[pow_two,CharTwo.add_self_eq_zero,mul_comm]
 have k:g.f.eval p+g.h.eval p*p.derivative=0:=by rw[l,CharTwo.add_self_eq_zero]
 rw[g.cha,g.f9p,d,c,e,j]
 rw[g.f9p,g.cxw] at k
 simp only[g.cxw,derivative_add,derivative_mul,m,n,D,E]
 linear_combination k
structure IS (B:ℕ) where
 P:L[X]
 good:g.h.eval P≠0
 eq:g.f.eval P=g.h.eval P*P.derivative
 cap:rootMultiplicity 0 (g.h.eval P)<=B
end Nx
def aKZ(B:ℕ)(p:L[X]):ℕ:=if p=0 then B else rootMultiplicity 0 p
def jS(p:L[X])(k:ℕ):=(X:L[X])^k∣p
lemma aNl{p:L[X]}{n:ℕ}(a:p≠0):jS p n↔n<=rootMultiplicity 0 p:=by
 rw[le_rootMultiplicity_iff a,C_0,sub_zero];rfl
lemma jS.toOrd{p:L[X]}{n B:ℕ}(h:jS p n)(a:n<=B):n<=aKZ B p:=by
 unfold aKZ
 split_ifs with z
 ·exact a
 exact(aNl z).mp h
lemma jS.down{p:L[X]}{n m:ℕ}(h:jS p n)(a:m<=n):jS p m:=
 dvd_trans (pow_dvd_pow _ a) h
lemma awE(p:L[X])(B:ℕ):jS p (aKZ B p):=by
 unfold aKZ;split_ifs with z
 ·rw[z];exact dvd_zero _
 exact(aNl z).mpr le_rfl
lemma jS.mul{p q:L[X]}{n m:ℕ}(h:jS p n)(k:jS q m):jS (p*q) (n+m):=by
 unfold jS;rw[pow_add];exact mul_dvd_mul h k
lemma jS.pow{p:L[X]}{n:ℕ}(h:jS p n)(m:ℕ):jS (p^m) (m*n):=by
 unfold jS;rw[Nat.mul_comm,pow_mul];exact pow_dvd_pow_of_dvd h m
lemma jS.add{p q:L[X]}{n:ℕ}(h:jS p n)(k:jS q n):jS (p+q) n:=dvd_add h k
lemma jS.deriv{p:L[X]}{n:ℕ}(h:jS p n):jS p.derivative (n-1):=by
 obtain⟨q,rfl⟩:=h
 rw[derivative_mul,derivative_X_pow]
 exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)
end
section
set_option linter.unusedSectionVars false
namespace Nx
variable {g:Nx L}{B:ℕ}
namespace IS
section
def r(s:g.IS B):ℕ:=rootMultiplicity 0 (g.h.eval s.P)
def a(g:Nx L)(B:ℕ):ℕ:=aKZ B g.a
def b(g:Nx L)(B:ℕ):ℕ:=aKZ B g.b
def d(s:g.IS B):ℕ:=aKZ B (g.D s.P)
def e(s:g.IS B):ℕ:=aKZ B (g.E s.P)
def M(s:g.IS B)(j:ℕ):ℕ:=if j=0 then 0 else
 min s.r (min (a g B+4*j) (min (b g B+2*j) (min (s.e+3*j+1) (s.d+j+1))))
def m(s:g.IS B)(j:ℕ):ℕ:=s.M (j+1)-s.M j
variable (s:g.IS B)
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
lemma full:s.M B=s.r:=by
 have:=s.rc;unfold M;split_ifs<;>omega
lemma bpp(j:ℕ)(f:0< j):s.m j<=s.m (j-1):=by
 have h:=s.step j
 have c:=s.step (j-1)
 rw[Nat.sub_add_cancel f] at c
 have r:=s.leR (j-1)
 have a:=s.ca (j-1)
 have b:=s.cb (j-1)
 have e:=s.ce (j-1)
 have d:=s.cd (j-1)
 have q:=s.leR (j+1)
 have k:=s.ca (j+1)
 have l:=s.cb (j+1)
 have o:=s.ce (j+1)
 have n:=s.cd (j+1)
 have p:s.M j=min s.r (min (IS.a g B+4*j) (min (IS.b g B+2*j) (min (s.e+3*j+1) (s.d+j+1)))):=ite_eq_right (by omega)
 omega
lemma aYf:jS (g.h.eval s.P) s.r:=(aNl s.good).mpr le_rfl
lemma f3n(t:g.IS B)(j:ℕ)(c:jS (s.P+t.P) j):s.M j<=t.M j:=by
 by_cases z:j=0
 ·simp[z]
 have m:=s.ca j
 have n:=s.cb j
 have o:=s.leR j
 have p:=s.rc
 have w:=s.cd j
 have x:=s.ce j
 have k:jS g.a (a g B):=awE _ _
 have l:jS g.b (b g B):=awE _ _
 have T:=s.aYf.down o
 have R:=((T.add ((k.mul (c.pow 4)).down m)).add ((l.mul (c.pow 2)).down n))
 rw[<-g.cha,<-add_assoc,CharTwo.add_self_eq_zero,zero_add] at R
 have v:s.M j<=t.r:=(aNl t.good).mp R
 have E:jS (g.E s.P+g.E t.P) (a g B+j-1):=by
  convert (k.mul c).deriv using 1
  unfold E;rw[add_add_add_comm,CharTwo.add_self_eq_zero,zero_add,<-derivative_add,<-mul_add]
 have D:jS (g.D s.P+g.D t.P) (b g B+j-1):=by
  convert (l.mul c).deriv using 1
  unfold D;rw[add_add_add_comm,CharTwo.add_self_eq_zero,zero_add,<-derivative_add,<-mul_add]
 have h:=((awE _ B).down (show s.M j-(3*j+1)<=s.e by omega)).add (E.down (by omega))
 have f:=((awE _ B).down (show s.M j-(j+1)<=s.d by omega)).add (D.down (by omega))
 rw[<-add_assoc,CharTwo.add_self_eq_zero,zero_add] at h f
 have u:s.M j-(3*j+1)<=t.e:=h.toOrd (by omega)
 have q:s.M j-(j+1)<=t.d:=f.toOrd (by omega)
 conv_rhs=>unfold M;rw[ite_eq_right z]
 omega
lemma abl(t:g.IS B)(j:ℕ)(a:jS (s.P+t.P) j):s.M j=t.M j:=
 le_antisymm (s.f3n t j a) (t.f3n s j (by rwa[add_comm]))
end
section
variable (s:g.IS B)
lemma dDL:
  g.h.comp (C s.P+X)=C (g.h.eval s.P)+C g.a*X^4+C g.b*X^2:=by
 apply Polynomial.funext;intro z
 simp only[eval_comp,eval_add,eval_C,eval_X,eval_mul,eval_pow,g.cha]
lemma ey1:
  g.f.comp (C s.P+X)+g.h.comp (C s.P+X)*C s.P.derivative=
   C (g.h.eval s.P).derivative*X+C (g.D s.P)*X^2+C g.b.derivative*X^3+
   C (g.E s.P)*X^4+C g.a.derivative*X^5:=by
 apply Polynomial.funext;intro z
 simp only[eval_comp,eval_add,eval_C,eval_X,eval_mul,eval_pow]
 exact g.f1U s.P z s.eq
private lemma fOU(p:BiPoly L)(y:L[X]):
  residue (p.comp (C y+X))=taylor (y.eval 0) (residue p):=by
 simp only[residue,Polynomial.map_comp,Polynomial.map_add,Polynomial.map_X,Polynomial.map_C,
  coe_evalRingHom,taylor_apply,add_comm]
private lemma at_zero{p:L[X]}{n j r:ℕ}(h:jS p n)(b:r<=n+j):
  (X:L[X])^r∣C (p.eval 0)*X^j:=by
 by_cases z:r<=j
 ·exact dvd_mul_of_dvd_right (pow_dvd_pow _ z) _
 have q:jS p 1:=h.down (by omega)
 have e:p.eval 0=0:=by
  obtain⟨a,h⟩:=q
  rw[h,eval_mul,eval_pow,eval_X,pow_one,zero_mul]
 simp[e]
lemma eyh:(X-C (s.P.eval 0))^s.m 0∣residue g.h:=by
 have r:=s.leR 1;have d:=s.ca 1;have e:=s.cb 1
 have c:s.m 0=s.M 1:=by simp[m]
 rw[c,<-uqU,<-fOU,s.dDL]
 simp only[residue,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
  Polynomial.map_X,Polynomial.map_C,coe_evalRingHom]
 refine dvd_add (dvd_add ?_ (at_zero (awE _ B) (by change s.M 1<=a g B+4;omega)))
  (at_zero (awE _ B) (by change s.M 1<=b g B+2;omega))
 simpa using at_zero (j:=0) s.aYf (by simpa using r)
lemma f1Y:(X-C (s.P.eval 0))^s.m 0∣residue g.f:=by
 have r:=s.leR 1;have k:=s.ca 1;have l:=s.cb 1;have o:=s.ce 1;have n:=s.cd 1
 have c:s.m 0=s.M 1:=by simp[m]
 have z:=s.eyh
 rw[c,<-uqU,<-fOU] at z ⊢
 suffices v:(X:L[X])^s.M 1∣residue (g.f.comp (C s.P+X)+g.h.comp (C s.P+X)*C s.P.derivative) by
  rw[residue,Polynomial.map_add,Polynomial.map_mul] at v
  exact(dvd_add_left (dvd_mul_of_dvd_left z _)).mp v
 rw[s.ey1]
 simp only[residue,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
  Polynomial.map_X,Polynomial.map_C,coe_evalRingHom]
 apply dvd_add
 ·apply dvd_add
  ·apply dvd_add
   ·apply dvd_add
    ·simpa only[pow_one] using at_zero (j:=1) (r:=s.M 1) s.aYf.deriv (by omega)
    ·exact at_zero (awE _ B) (by change s.M 1<=s.d+2;omega)
   ·exact at_zero (awE _ B).deriv (by change s.M 1<=b g B-1+3;omega)
  ·exact at_zero (awE _ B) (by change s.M 1<=s.e+4;omega)
 ·exact at_zero (awE _ B).deriv (by change s.M 1<=a g B-1+5;omega)
end
end IS
end Nx
end
section
set_option linter.unusedSectionVars false
section
lemma jS.flip{p q:L[X]}{n:ℕ}(h:jS (p+q) n):jS p n↔jS q n:=by
 constructor
 ·intro a
  simpa [<-add_assoc,CharTwo.add_self_eq_zero] using a.add h
 ·intro b
  simpa [add_assoc,CharTwo.add_self_eq_zero] using h.add b
structure Exact (p:L[X])(k:ℕ):Prop where
 low:jS p k
 strict: ¬jS p (k+1)
lemma Exact.ne{p:L[X]}{k:ℕ}(h:Exact p k):p≠0:=by
 intro z;exact h.strict (z ▸ (dvd_zero ((X:L[X])^(k+1))))
lemma Exact.order{p:L[X]}{k:ℕ}(h:Exact p k):rootMultiplicity 0 p=k:=by
 have b:=(aNl h.ne).mp h.low
 have a:=mt (aNl h.ne).mpr h.strict
 omega
lemma Exact.lo{p q:L[X]}{j m k B:ℕ}(h:Exact p j)(c:jS (q*p^m) k)
  (a:k<=B+m*j):k<=aKZ B q+m*j:=by
 by_cases z:q=0
 ·simpa [aKZ,z] using a
 have R:=(aNl (mul_ne_zero z (pow_ne_zero m h.ne))).mp c
 have b (l:ℕ):rootMultiplicity 0 (p^l)=l*j:=by
  induction l with
  | zero=>simp
  | succ n ih=>
   rw[pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n h.ne) h.ne),ih,h.order,Nat.succ_mul]
 rw[rootMultiplicity_mul (mul_ne_zero z (pow_ne_zero m h.ne)),b] at R
 rwa [aKZ,ite_eq_right z]
lemma Exact.b7c{p q:L[X]}{j m k B:ℕ}(h:Exact p j)(a:k<=B+m*j):
  jS (q*p^m) k↔k<=aKZ B q+m*j:=
 ⟨fun c=>h.lo c a,fun b=>((awE q B).mul (h.low.pow m)).down b⟩
lemma Exact.branch{p q u v:L[X]}{j k B:ℕ}(h:Exact u j)(g:Exact v j)
  (d:Exact (u+v) j)(e:k<=B+2*j)
  (a:jS (p*u^4+q*u^2) k)(b:jS (p*v^4+q*v^2) k):k<=aKZ B p+4*j:=by
 have c:jS (p*(u+v)^2) (k-2*j):=by
  have l:jS ((p*u^2+q)*u^2) k:=by convert a using 1;ring
  have n:jS ((p*v^2+q)*v^2) k:=by convert b using 1;ring
  have f:=(awE (p*u^2+q) B).down (show k-2*j<=aKZ B (p*u^2+q) by
   have:=h.lo l e;omega)
  have m:=(awE (p*v^2+q) B).down (show k-2*j<=aKZ B (p*v^2+q) by
   have:=g.lo n e;omega)
  rw[CharTwo.add_sq,mul_add]
  simpa [add_add_add_comm (p*u^2) q _ q,CharTwo.add_self_eq_zero] using f.add m
 have:=d.lo c (show k-2*j<=B+2*j by omega)
 omega
namespace Nx.IS
variable {g:Nx L}{B:ℕ}
variable (s t:g.IS B){j:ℕ}(abl:Exact (s.P+t.P) j)
 (hs:0< s.m j)(ht:0< t.m j)
include abl hs ht
lemma eyp:jS (g.a*(s.P+t.P)^4+g.b*(s.P+t.P)^2) (s.M j+1):=by
 have H:s.M j=t.M j:=s.abl t j abl.low
 have c:=s.step j;have f:=t.step j;have d:=s.leR (j+1);have k:=t.leR (j+1)
 have e:=g.cha s.P (s.P+t.P)
 rw[<-add_assoc s.P,CharTwo.add_self_eq_zero,zero_add,add_assoc] at e
 have D:=s.aYf.down (show s.M j+1<=s.r by omega)
 exact(jS.flip (p:=g.h.eval s.P) (q:=g.a*(s.P+t.P)^4+g.b*(s.P+t.P)^2)
  (n:=s.M j+1) (e ▸ t.aYf.down (by omega))).mp D
lemma eyk(l:s.M j< a g B+4*j)(m:s.M j< b g B+2*j):
  jS (g.E s.P*(s.P+t.P)^4+g.D s.P*(s.P+t.P)^2) (s.M j+j):=by
 let z:=s.P+t.P
 have H:s.M j=t.M j:=s.abl t j abl.low
 have n:=s.step j;have p:=t.step j;have o:=s.leR (j+1);have q:=t.leR (j+1)
 have e:=g.f1U s.P (s.P+t.P) s.eq
 rw[<-add_assoc s.P,CharTwo.add_self_eq_zero,zero_add,t.eq,<-mul_add,add_comm t.P.derivative,
  <-derivative_add] at e
 have k:jS (g.h.eval t.P*z.derivative) (s.M j+j):=(t.aYf.mul abl.low.deriv).down (by omega)
 have f:jS ((g.h.eval s.P).derivative*z) (s.M j+j):=(s.aYf.deriv.mul abl.low).down (by omega)
 have c:jS (g.a.derivative*z^5) (s.M j+j):=by
  have x:jS g.a (a g B):=awE _ _
  exact(x.deriv.mul (abl.low.pow 5)).down (by omega)
 have d:jS (g.b.derivative*z^3) (s.M j+j):=by
  have x:jS g.b (b g B):=awE _ _
  exact(x.deriv.mul (abl.low.pow 3)).down (by omega)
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
 exact eq.symm ▸ ((k.add f).add d).add c
end Nx.IS
end
namespace Nx.IS
variable {g:Nx L}{B:ℕ}
variable (s t:g.IS B){j:ℕ}(jp:0< j)
 (abl:Exact (s.P+t.P) j)(hs:0< s.m j)(ht:0< t.m j)
include jp abl hs ht
lemma active:
  (s.M j=a g B+4*j/\s.M j=b g B+2*j) \/
  (s.M j< a g B+4*j/\s.M j< b g B+2*j/\s.M j=s.e+3*j+1/\s.M j=s.d+j+1):=by
 have r:=s.leR (j+1)
 have o:=s.step j
 have rc:=s.rc
 have l:=s.ca j;have m:=s.cb j
 have p:=s.eyp t abl hs ht
 have h:=p.flip
 rw[abl.b7c (B:=B) (by omega),abl.b7c (B:=B) (by omega)] at h
 change s.M j+1<=a g B+4*j↔s.M j+1<=b g B+2*j at h
 by_cases c:s.M j<a g B+4*j
 ·have k:=h.mp c
  have f:=(s.eyk t abl hs ht c k).flip
  rw[abl.b7c (B:=B) (by omega),abl.b7c (B:=B) (by omega)] at f
  change s.M j+j<=s.e+4*j↔s.M j+j<=s.d+2*j at f
  have n:s.M j=min s.r (min (IS.a g B+4*j) (min (IS.b g B+2*j) (min (s.e+3*j+1) (s.d+j+1)))):=
   ite_eq_right jp.ne'
  right;omega
 left;omega
lemma fork:s.m j+t.m j<=s.m (j-1):=by
 have H:=s.abl t j abl.low
 have o:=s.step j;have q:=t.step j;have low:=s.step (j-1)
 rw[Nat.sub_add_cancel jp] at low
 rcases s.active t jp abl hs ht with ⟨a,b⟩|⟨a,b,k,h⟩
 ·have l:=s.ca (j-1);have d:=s.cb (j+1);have e:=t.cb (j+1)
  omega
 ·have c:Exact (t.P+s.P) j:=by rwa [add_comm]
  have p:=t.active s jp c ht hs
  have n:=s.ce (j-1);have f:=s.cd (j+1);have g:=t.cd (j+1)
  omega
lemma two(u:g.IS B)(c:Exact (s.P+u.P) j)(l:Exact (t.P+u.P) j)
  (k:0< u.m j):False:=by
 have h:(s.P+t.P)+(s.P+u.P)=t.P+u.P:=by
  rw[add_add_add_comm,CharTwo.add_self_eq_zero,zero_add]
 have b:Exact ((s.P+t.P)+(s.P+u.P)) j:=h.symm ▸ l
 have rc:=s.rc;have q:=s.leR j;have v:=s.step j;have p:=s.leR (j+1)
 rcases s.active t jp abl hs ht with ⟨d,f⟩|⟨d,f,o,n⟩
 ·have r:=abl.branch c b (B:=B) (by omega) (s.eyp t abl hs ht) (s.eyp u c hs k)
  change s.M j+1<=a g B+4*j at r
  omega
 ·have r:=abl.branch c b (B:=B) (by omega) (s.eyk t abl hs ht d f)
   (s.eyk u c hs k d f)
  change s.M j+j<=s.e+4*j at r
  omega
end Nx.IS
namespace Nx
section
variable {g:Nx L}{B:ℕ}
def asD(g:Nx L):=residue g.f≠0\/residue g.h≠0
lemma iYR(g:Nx L):1<(rootMultiplicity 0 g.a)->g.a.derivative.eval 0=0:=by
 intro b
 have c:g.a≠0:=by intro z;simp[z] at b
 have h:=((aNl c).mpr (show 2<=_ from b)).deriv
 obtain⟨q,hq⟩:=h
 rw[hq,eval_mul,eval_pow,eval_X];simp
def aUM(g:Nx L):ℕ:=if 1< rootMultiplicity 0 g.a then 4 else 5
lemma hNN(g:Nx L)(b:g.asD):
  ∃p:L[X],p≠0/\p.natDegree<=g.aUM/\(p=residue g.f\/p=residue g.h)/\∀ {B:ℕ}(s:g.IS B),(X-C (s.P.eval 0))^s.m 0∣p:=by
 rcases b with h|h
 ·refine⟨_,h,?_,Or.inl rfl,fun s=>s.f1Y⟩
  simp only[aUM,residue,f,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,
    Polynomial.map_C,Polynomial.map_X,coe_evalRingHom]
  split_ifs with a
  ·simp only[g.iYR a,C_0,zero_mul,zero_add]
   compute_degree!
  ·compute_degree!
 ·refine⟨_,h,?_,Or.inr rfl,fun s=>s.eyh⟩
  have d:(residue g.h).natDegree<=4:=by
   simp only[residue,Nx.h,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,
     Polynomial.map_C,Polynomial.map_X,coe_evalRingHom]
   compute_degree!
  exact d.trans (by unfold aUM;split_ifs<;>decide)
lemma iGf(g:Nx L)(a:g.asD):
  ∃p:L[X],p≠0/\p.natDegree<=g.aUM/\∀ {B:ℕ}(s:g.IS B),(X-C (s.P.eval 0))^s.m 0∣p:=by
 obtain⟨p,h,d,_,s⟩:=g.hNN a
 exact⟨p,h,d,s⟩
namespace IS
variable (s t:g.IS B)
def key(s:g.IS B)(j:ℕ):=List.ofFn (fun k:Fin (j+1)=>s.P.coeff k.val)
@[simp] theorem bPK (j:ℕ):(s.key j).length=j+1:=by simp[key]
lemma key0:s.key 0=[s.P.eval 0]:=by simp[key,List.ofFn_succ,coeff_zero_eq_eval_zero]
lemma aNN(j:ℕ):s.key j=t.key j↔jS (s.P+t.P) (j+1):=by
 rw[jS,<-CharTwo.sub_eq_add,X_pow_dvd_iff]
 constructor
 ·intro z k b
  rw[coeff_sub,sub_eq_zero]
  have a:=congrArg (fun l:List L=>l[k]?) z
  simpa [-List.ofFn_succ,key,b] using a
 intro h
 apply congrArg List.ofFn
 funext k
 have e:=h k.val k.isLt
 rwa [coeff_sub,sub_eq_zero] at e
lemma b1h(j:ℕ):aiG (s.key j) t.P↔t.key j=s.key j:=by
 rw[t.aNN,jS,<-CharTwo.sub_eq_add,X_pow_dvd_iff]
 constructor
 ·intro h k a
  rw[coeff_sub,sub_eq_zero]
  simpa [-List.ofFn_succ,key] using h ⟨k,by rw[bPK];exact a⟩
 intro h i
 have e:=h i.val (by simpa only[bPK] using i.isLt)
 rw[coeff_sub,sub_eq_zero] at e
 exact e.trans (List.get_ofFn (fun k:Fin (j+1)=>s.P.coeff k.val) i).symm
lemma biz{j:ℕ}(h:s.key j=t.key j):s.m j=t.m j:=by
 have v:=(s.aNN t j).mp h
 rw[m,m,s.abl t (j+1) v,s.abl t j (v.down (by omega))]
lemma bOX(b:g.asD)(S:Finset (g.IS B))
  (c:Set.InjOn (fun s:g.IS B=>s.key 0) ↑S):
  (∑s∈S,s.m 0)<=g.aUM:=by
 obtain⟨p,b,hc,h⟩:=g.iGf b
 have a:(∏s∈S,(X-C (s.P.eval 0))^s.m 0)∣p:=by
  apply Finset.prod_dvd_of_coprime
  ·intro i f j k l
   refine(Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
    (sub_ne_zero.mpr ?_))).pow
   intro e
   exact l (c f k (by simp[key0,e]))
  exact fun s _=>h s
 have d:=(natDegree_le_of_dvd a b).trans hc
 rw[natDegree_prod _ _ (fun s _=>pow_ne_zero _ (X_sub_C_ne_zero _))] at d
 simpa only[natDegree_pow,natDegree_X_sub_C,mul_one] using d
lemma dzR(a:g.asD):s.m 0<=5:=by
 have t:=bOX a {s} (by simp)
 simp only[Finset.sum_singleton] at t
 exact t.trans (by unfold aUM;split_ifs<;>decide)
lemma eBZ(c:g.asD)(j:ℕ):s.M j<=4*j+1:=by
 induction j with
 | zero=>simp
 | succ j ih=>
  by_cases z:j=0
  ·have h:=s.dzR c
   rw[z,<-s.step,zero];omega
  have a:=s.ca (j+1);have b:=s.cb (j+1);have e:=s.ce (j+1)
  have d:=s.cd (j+1);have r:=s.leR (j+1)
  have f:s.M j=min s.r (min (IS.a g B+4*j) (min (IS.b g B+2*j) (min (s.e+3*j+1) (s.d+j+1)))):=
   ite_eq_right z
  omega
end IS
end
section
variable {g:Nx L}{B:ℕ}{j:ℕ}
structure aCQ (g:Nx L)(B j:ℕ) where
 S:Finset (g.IS B)
 pos:∀s∈S,0< s.m j
 inj:Set.InjOn (fun s:g.IS B=>s.key j) ↑S
 cover:∀s:g.IS B,0< s.m j->∃t∈S,t.key j=s.key j
namespace aCQ
variable (p:aCQ g B j)
def children(j:ℕ)(S:Finset (g.IS B))(a:g.IS B):=S.filter (fun s=>s.key j=a.key j)
lemma cvT(S:Finset (g.IS B))
  (b:Set.InjOn (fun s:g.IS B=>s.key (j+1)) ↑S)(a:g.IS B)
  {s t:g.IS B}(c:s∈children j S a)(d:t∈children j S a)(e:s≠t):
  Exact (s.P+t.P) (j+1):=by
 obtain⟨sm,se⟩:=Finset.mem_filter.mp c
 obtain⟨tm,te⟩:=Finset.mem_filter.mp d
 exact⟨(s.aNN t j).mp (se.trans te.symm),fun h=>e (b sm tm ((s.aNN t _).mpr h))⟩
lemma fNO(S:Finset (g.IS B))
  (n:∀s∈S,0< s.m (j+1))
  (d:Set.InjOn (fun s:g.IS B=>s.key (j+1)) ↑S)(a:g.IS B):
  (∑s∈children j S a,s.m (j+1))<=a.m j:=by
 let A:=children j S a
 change (∑s∈A,s.m (j+1))<=_
 by_cases q:A.Nonempty
 ·obtain⟨s,hs⟩:=q
  have b (t:g.IS B)(c:t∈A):=n t (Finset.mem_of_mem_filter t c)
  have h:s.m j=a.m j:=s.biz a (Finset.mem_filter.mp hs).2
  rw[<-h]
  by_cases v:∃t∈A,s≠t
  ·obtain⟨t,c,st⟩:=v
   have o:=cvT S d a hs c st
   have f:A={s,t}:=by
    ext u
    simp only[Finset.mem_insert,Finset.mem_singleton]
    constructor
    ·intro k
     by_contra! e
     exact s.two t (Nat.succ_pos j) o (b s hs) (b t c) u
      (cvT S d a hs k e.1.symm) (cvT S d a c k e.2.symm) (b u k)
    rintro(rfl|rfl)<;>assumption
   rw[f,Finset.sum_pair st]
   simpa using s.fork t (Nat.succ_pos j) o (b s hs) (b t c)
  push_neg at v
  have l:A={s}:=by
   ext t;rw[Finset.mem_singleton]
   exact⟨fun c=>(v t c).symm,fun h=>h.symm ▸ hs⟩
  rw[l,Finset.sum_singleton]
  simpa using s.bpp (j+1) (Nat.succ_pos j)
 simp[Finset.not_nonempty_iff_eq_empty.mp q]
lemma group{M:Type*} [AddCommMonoid M](S:Finset (g.IS B))
  (b:∀s∈S,0< s.m (j+1))(F:g.IS B->M):
  (∑a∈p.S,∑s∈children j S a,F s)=∑s∈S,F s:=by
 have H:Set.MapsTo (fun s:g.IS B=>s.key j) ↑S ↑(p.S.image (fun a=>a.key j)):=by
  intro s d
  have c:=s.bpp (j+1) (Nat.succ_pos j)
  simp only[Nat.succ_sub_one] at c
  exact Finset.mem_image.mpr (p.cover s (lt_of_lt_of_le (b s d) c))
 have a:=Finset.sum_fiberwise_of_maps_to H F
 rw[Finset.sum_image p.inj] at a
 exact a
lemma iz3(S:Finset (g.IS B))(b:∀s∈S,0< s.m (j+1))
  (c:Set.InjOn (fun s:g.IS B=>s.key (j+1)) ↑S):
  (∑s∈S,s.m (j+1))<=∑a∈p.S,a.m j:=by
 rw[<-p.group S b]
 exact Finset.sum_le_sum (fun a _=>fNO S b c a)
lemma build(cap:∀S:Finset (g.IS B),(∀s∈S,0< s.m j)->
  Set.InjOn (fun s:g.IS B=>s.key j) ↑S->(∑s∈S,s.m j)<=5):
  ∃p:aCQ g B j,(∑s∈p.S,s.m j)<=5:=by
 let A:=(Finset.range 6).filter (fun n=>∃S:Finset (g.IS B),(∀s∈S,0< s.m j)/\
  Set.InjOn (fun s:g.IS B=>s.key j) ↑S/\S.card=n)
 have u:A.Nonempty:=by
  refine⟨0,Finset.mem_filter.mpr ⟨by decide,∅,?_⟩⟩
  simp
 obtain⟨n,hn,hi⟩:=Finset.exists_max_image A id u
 obtain⟨_,S,pos,inj,rfl⟩:=Finset.mem_filter.mp hn
 refine⟨⟨S,pos,inj,?_⟩,cap S pos inj⟩
 intro s x
 by_contra! h
 have c:s∉S:=fun z=>h s z rfl
 have q:∀t∈insert s S,0< t.m j:=by
  intro t o;rcases Finset.mem_insert.mp o with rfl|C
  ·exact x
  exact pos _ C
 have r:Set.InjOn (fun t:g.IS B=>t.key j) ↑(insert s S):=by
  intro a v b w k
  rcases Finset.mem_insert.mp v with rfl|e<;>rcases Finset.mem_insert.mp w with rfl|l
  ·rfl
  ·exact False.elim (h b l k.symm)
  ·exact False.elim (h a e k)
  ·exact inj e l k
 have y:(insert s S).card<=5:=by
  apply le_trans _ (cap _ q r)
  simpa using Finset.sum_le_sum (s:=insert s S) (f:=fun _=>1)
   (g:=fun t=>t.m j) (fun t o=>q t o)
 have d:(insert s S).card<=S.card:=hi (insert s S).card (Finset.mem_filter.mpr
  ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le y),_,q,r,rfl⟩)
 rw[Finset.card_insert_of_notMem c] at d
 omega
lemma lNu(g:Nx L)(b:g.asD)(B j:ℕ):
  ∃p:aCQ g B j,(∑s∈p.S,s.m j)<=5:=by
 induction j with
 | zero=>exact build (fun S _ a=>(IS.bOX b S a).trans (by unfold aUM;split_ifs<;>decide))
 | succ j ih=>
  obtain⟨p,b⟩:=ih
  exact build (fun S c a=>(p.iz3 S c a).trans b)
end aCQ
end
end Nx
section
def auY(j:ℕ)(u:ℝ):ℝ:=min ((j+1:ℕ):ℝ) u-min (j:ℝ) u
lemma cTB(j:ℕ)(u:ℝ):0<=auY j u:=by
 unfold auY
 exact sub_nonneg.mpr (min_le_min (by norm_num) le_rfl)
lemma bzZ{j:ℕ}{u:ℝ}(a:u<=j):auY j u=0:=by
 unfold auY
 rw[min_eq_right a,min_eq_right (a.trans (by norm_num)),sub_self]
namespace Nx.IS
variable {g:Nx L}{B:ℕ}(s:g.IS B)
def kO(s:g.IS B)(n:ℕ)(z:ℝ):ℝ:= ∑j∈Finset.range n,(s.m j:ℝ)*auY j z
lemma bsH(j:ℕ)(z:ℝ):
 s.kO (j+1) z=s.kO j z+s.m j*auY j z:=Finset.sum_range_succ _ _
lemma eBB{z:ℝ}{j:ℕ}(a:(j:ℝ)<=z):s.kO j z=s.M j:=by
 induction j with
 | zero=>simp[kO]
 | succ j ih=>
  have h:(j:ℝ)<=z:=le_trans (by norm_num) a
  rw[s.bsH,ih h,auY,min_eq_left a,min_eq_left h,<-s.step,Nat.cast_succ,Nat.cast_add];ring
lemma cxi(z:ℝ)(l:0<=z){a b:ℝ}(m:0<=b)(bound:∀j:ℕ,(s.M j:ℝ)<=a+b*j)
  (n:ℕ):s.kO n z<=a+b*min (n:ℝ) z:=by
 induction n with
 | zero=>
  simp only[kO,Finset.range_zero,Finset.sum_empty,Nat.cast_zero,min_eq_left l,mul_zero,add_zero]
  have h:=bound 0
  simp only[zero,Nat.cast_zero,mul_zero,add_zero] at h
  exact h
 | succ n ih=>
  rcases le_total z (n:ℝ) with f|e
  ·have h:z<=((n+1:ℕ):ℝ):=f.trans (by norm_num)
   rw[s.bsH,bzZ f,mul_zero,add_zero,min_eq_right h]
   rwa [min_eq_right f] at ih
  rcases le_total ((n+1:ℕ):ℝ) z with g|d
  ·rw[s.eBB g,min_eq_left g]
   exact bound _
  rw[s.bsH,s.eBB e,auY,min_eq_left e,min_eq_right d]
  have first:=bound n
  have c:=bound (n+1)
  rw[<-s.step,Nat.cast_add,Nat.cast_succ] at c
  have i:=mul_le_mul_of_nonneg_right first (sub_nonneg.mpr d)
  have k:=mul_le_mul_of_nonneg_right c (sub_nonneg.mpr e)
  rw[Nat.cast_succ] at i
  linarith
lemma ceB{z:ℝ}(d:0<=z){a b:ℝ}(c:0<=b)(bound:∀j:ℕ,(s.M j:ℝ)<=a+b*j):
  s.kO B z<=a+b*z:=
 (s.cxi z d c bound B).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (min_le_right _ _) c))
lemma dzL:s.kO B 0=0:=by
 exact Finset.sum_eq_zero (fun j _=>by rw[bzZ (show (0:ℝ)<=j by positivity),mul_zero])
lemma small(a:g.asD){z:ℝ}(b:0<=z):s.kO B z<=1+4*z:=
 s.ceB b (by norm_num) (fun j=>by rw[add_comm];exact_mod_cast s.eBZ a j)
lemma eKK{z:ℝ}(c:0<=z):s.kO B z<=s.r:=by
 simpa using s.ceB c (a:=s.r) (b:=0) le_rfl (fun j=>by simpa using s.leR j)
lemma jmn{z:ℝ}(b:0<=z):s.kO B z<=a g B+4*z:=
 s.ceB b (by norm_num) (fun j=>by exact_mod_cast s.ca j)
lemma eKI{z:ℝ}(a:0<=z):s.kO B z<=b g B+2*z:=
 s.ceB a (by norm_num) (fun j=>by exact_mod_cast s.cb j)
lemma jmo{z:ℝ}(a:0<=z):s.kO B z<=s.e+1+3*z:=
 s.ceB a (by norm_num) (fun j=>by rw[add_right_comm];exact_mod_cast s.ce j)
lemma eKJ{z:ℝ}(a:0<=z):s.kO B z<=s.d+1+1*z:=
 s.ceB a (by norm_num) (fun j=>by rw[add_right_comm,one_mul];exact_mod_cast s.cd j)
end Nx.IS
end
end
end ProximityPrize.SubmissionBinaryLower.Ew.afk
end
end
set_option maxHeartbeats 2300000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Ew.afk
open Polynomial
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
structure agj (g:Nx L)(m:Measure L) where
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
private lemma cey{p:L[X]}(a:p≠0):emb L p≠0:=by
 intro e
 apply a
 apply IsFractionRing.injective L[X] (FractionRing L[X])
 apply(algebraMap (FractionRing L[X]) (Ext L)).injective
 rw[map_zero,map_zero]
 exact e
lemma uqR(L:Type) [Field L] [CharP L 2]:∃ m:Measure L,m.val 0=0:=by
 obtain⟨m⟩:=l2W L
 let v:Ext L->ℝ:=fun u=>if u=0 then 0 else m.val u
 have a {u:Ext L}(h:u≠0):v u=m.val u:=ite_eq_right h
 refine⟨⟨v, ?_, ?_, ?_⟩,ite_eq_left rfl⟩
 ·intro u z c d
  rw[a (mul_ne_zero c d),a c,a d,m.prod c d]
 ·intro u z s c d
  by_cases e:u+z=0
  ·exact Or.inl e
  rw[a e]
  apply m.add
  ·by_cases b:u=0
   ·exact Or.inl b
   rwa [a b] at c
  ·by_cases b:z=0
   ·exact Or.inl b
   rwa [a b] at d
 ·intro p f
  rw[a (cey f),m.Bk f]
private lemma cxX{K:Type} [Field K] [CharP K 2] [IsAlgClosed K]
  (a b c:K)(e:a≠0):
  ∃ x y:K,b=a*(x^2+y^2)/\c=a*x^2*y^2:=by
 let q:K[X]:=C a*X^4+(C b*X^2+C c)
 have g:q.natDegree=4:=by
  have d:(C a*X^4).natDegree=4:=by rw[natDegree_C_mul e,natDegree_X_pow]
  unfold q
  rw[natDegree_add_eq_left_of_natDegree_lt,d]
  rw[d]
  exact lt_of_le_of_lt (show (C b*X^2+C c).natDegree<=2 by compute_degree) (by decide)
 obtain⟨x,hx⟩:=IsAlgClosed.exists_root q (by
  intro h
  have j:q.natDegree=0:=natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h)
  omega)
 change q.eval x=0 at hx
 simp only[q,eval_add,eval_mul,eval_C,eval_pow,eval_X] at hx
 obtain⟨y,hy⟩:=IsAlgClosed.exists_pow_nat_eq (b/a+x^2) (n:=2) (by decide)
 refine⟨x,y,?_,?_⟩
 ·rw[hy,add_left_comm,CharTwo.add_self_eq_zero,add_zero,mul_div_cancel₀ _ e]
 ·have f:a*x^4+b*x^2=c:=by
   rw[<- add_assoc] at hx
   exact(add_eq_zero_iff_eq_neg.mp hx).trans (CharTwo.neg_eq _)
  rw[<- f,hy]
  calc
   _=a*x^2*x^2+x^2*(a*(b/a)):=by rw[mul_div_cancel₀ _ e];ring
   _=_:=by ring
private lemma lOq{K:Type} [Field K] [CharP K 2](a b c x y:K)
  (d:b=a*(x^2+y^2))(e:c=a*x^2*y^2):
  C a*X^4+C b*X^2+C c=C a*((X-C x)^2*(X-C y)^2):=by
 rw[d,e,sub_eq_add_neg,sub_eq_add_neg,CharTwo.neg_eq,CharTwo.neg_eq,CharTwo.add_sq,CharTwo.add_sq]
 simp only[map_mul,map_add,map_pow]
 ring
private lemma k2S{K:Type} [Field K](a x y:K)
  (F:K[X])(b:F.natDegree<=5):
  resultant F (C a*((X-C x)^2*(X-C y)^2)) 5 4 =
   a^5*(F.eval x)^2*(F.eval y)^2:=by
 have c:=resultant_mul_right F ((X-C x)^2) ((X-C y)^2) 5 b
 simp only[natDegree_pow,natDegree_X_sub_C,mul_one] at c
 rw[resultant_C_mul_right,c,resultant_X_sub_C_pow_right F x 5 2 b,
  resultant_X_sub_C_pow_right F y 5 2 b]
 ring
omit [CharP L 2] in
private lemma eeF(m:Measure L)(a:m.val 0=0)(p:L[X]):
  0<=m.val (emb L p):=by
 by_cases z:p=0
 ·rw[z,map_zero,a]
 rw[m.Bk z]
 positivity
omit [CharP L 2] in
private lemma b9J(m:Measure L){x:Ext L}(h:x≠0):
 m.val (x^2)=2*m.val x:=by rw[sq,m.prod h h,two_mul]
private lemma i8j(m:Measure L){x:Ext L}(h:x≠0):
  m.val (x^5)=5*m.val x:=by
 have a:=pow_ne_zero 2 h
 rw[show x^5=x^2*x^2*x by ring,m.prod (mul_ne_zero a a) h,m.prod a a,b9J m h]
 ring
private lemma hS9(m:Measure L)
  {x y:Ext L}(f:x≠0)(h:m.val x < m.val y):
  x+y≠0/\m.val (x+y)=m.val x:=by
 have a:x+y≠0:=by
  intro c
  have e:=add_eq_zero_iff_eq_neg.mp c
  rw[CharTwo.neg_eq] at e
  exact h.ne (congrArg m.val e)
 refine⟨a,le_antisymm ?_ ((m.add (u:=x) (v:=y) (s:=m.val x) (Or.inr le_rfl) (Or.inr h.le)).resolve_left a)⟩
 by_contra! b
 have d:=m.add (u:=x+y) (v:=y) (s:=min (m.val (x+y)) (m.val y))
  (Or.inr (min_le_left _ _)) (Or.inr (min_le_right _ _))
 rw[add_assoc,CharTwo.add_self_eq_zero,add_zero] at d
 exact(not_le_of_gt (lt_min b h)) (d.resolve_left f)
private lemma fP8(m:Measure L)(c:m.val 0=0)(p:L[X])
  (x:Ext L)(h:emb L p+x≠0):
  m.val (emb L p+x)=min 0 (m.val x)+max 0 (m.val (emb L p+x)):=by
 have b:=eeF m c p
 obtain a|a:=le_or_gt 0 (m.val x)
 ·have u:=(m.add (u:=emb L p) (v:=x) (s:=0) (Or.inr b) (Or.inr a)).resolve_left h
  rw[min_eq_left a,max_eq_right u,zero_add]
 ·have e:x≠0:=by
   intro d
   rw[d,c] at a
   exact lt_irrefl _ a
  rw[add_comm,(hS9 m e (a.trans_le b)).2,min_eq_right a.le,max_eq_left a.le,add_zero]
private lemma hBw(m:Measure L)(f:m.val 0=0)
  {a b:L[X]}{x y:Ext L}
  (g:a≠0)(h:emb L b=emb L a*(x^2+y^2))
  (c:m.val x<0)(k:0<=m.val y):0<=m.val (emb L a)+2*m.val x:=by
 have l:x≠0:=by
  intro j
  rw[j,f] at c
  exact(lt_irrefl _) c
 obtain⟨n,d⟩:=hS9 m l (c.trans_le k)
 have e:=eeF m f b
 rw[h,<- CharTwo.add_sq,m.prod (cey g) (pow_ne_zero _ n),b9J m n,d] at e
 exact e
private lemma ml4(m:Measure L)(f:m.val 0=0)
  {a b c:L[X]}{x y:Ext L}
  (g:a≠0)(j:emb L b=emb L a*(x^2+y^2))
  (o:emb L c=emb L a*x^2*y^2):
  0<=m.val (emb L a)+2*min 0 (m.val x)+2*min 0 (m.val y):=by
 rcases le_or_gt 0 (m.val x) with d|d<;>obtain e|e:=le_or_gt 0 (m.val y)
 ·rw[min_eq_left d,min_eq_left e,mul_zero,add_zero,add_zero]
  exact eeF m f a
 ·rw[min_eq_left d,min_eq_right e.le,mul_zero,add_zero]
  rw[add_comm (x^2)] at j
  exact hBw m f g j e d
 ·rw[min_eq_right d.le,min_eq_left e,mul_zero,add_zero]
  exact hBw m f g j d e
 ·have l:x≠0:=by
   intro k
   rw[k,f] at d
   exact(lt_irrefl _) d
  have n:y≠0:=by
   intro k
   rw[k,f] at e
   exact(lt_irrefl _) e
  rw[min_eq_right d.le,min_eq_right e.le]
  have h:=eeF m f c
  rw[o,m.prod (mul_ne_zero (cey g) (pow_ne_zero _ l)) (pow_ne_zero _ n),
   m.prod (cey g) (pow_ne_zero _ l),b9J m l,b9J m n] at h
  exact h
lemma dhJ(g:Nx L)(m:Measure L)(u:m.val 0=0)
  (l:g.a≠0)(D:resultant g.f g.h 5 4≠0):Nonempty (agj g m):=by
 let a:=emb L g.a
 let F:=g.f.map (emb L)
 have k:a≠0:=cey l
 obtain⟨x,y,hb,hc⟩:=cxX a (emb L g.b) (emb L g.c) k
 have r:g.h.map (emb L)=C a*((X-C x)^2*(X-C y)^2):=by
  simp only[Nx.h,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
   Polynomial.map_C,Polynomial.map_X]
  exact lOq _ _ _ _ _ hb hc
 have E:F.natDegree<=5:=by
  apply natDegree_map_le.trans
  unfold Nx.f
  compute_degree
 have w:emb L (resultant g.f g.h 5 4)=a^5*(F.eval x)^2*(F.eval y)^2:=by
  rw[<- resultant_map_map,r]
  exact k2S a x y F E
 have v:=cey D
 rw[w] at v
 have q:F.eval x≠0:=by intro e;rw[e,zero_pow (by decide:2≠0),mul_zero,zero_mul] at v;contradiction
 have A:F.eval y≠0:=by intro e;rw[e,zero_pow (by decide:2≠0),mul_zero] at v;contradiction
 let V:=m.val a+2*min 0 (m.val x)+2*min 0 (m.val y)
 let t:Fin 4->Ext L:= ![x,x,y,y]
 have cases' (j:Fin 4):t j=x\/t j=y:=by
  fin_cases j<;>simp[t]
 have d (f:Ext L->ℝ): ∑ j,f (t j)=2*f x+2*f y:=by
  rw[Fin.sum_univ_four]
  change f x+f x+f y+f y=_
  ring
 refine⟨⟨t,V,ml4 m u l hb hc,?_,?_,?_,?_,?_⟩⟩
 ·rw[ite_eq_right l,<- m.Bk l]
  change V<=m.val a
  unfold V
  linarith[min_le_left (0:ℝ) (m.val x),min_le_left (0:ℝ) (m.val y)]
 ·intro j
  rw[r]
  rcases cases' j with e|e<;>rw[e]<;>simp
 ·intro j
  change F.eval (t j)≠0
  rcases cases' j with e|e
  ·rwa [e]
  ·rwa [e]
 ·rw[<- m.Bk D,w,m.prod (mul_ne_zero (pow_ne_zero _ k) (pow_ne_zero _ q)) (pow_ne_zero _ A),
   m.prod (pow_ne_zero _ k) (pow_ne_zero _ q),i8j m k,b9J m q,b9J m A,
   d (fun z=>m.val ((g.f.map (emb L)).eval z)-5*min 0 (m.val z))]
  unfold V F
  ring
 ·intro p B
  have e:emb L (g.h.eval p)=a*((emb L p+x)^2*(emb L p+y)^2):=by
   rw[<- eval_map_apply,r]
   simp only[eval_mul,eval_C,eval_pow,eval_add,eval_X,sub_eq_add_neg,CharTwo.neg_eq]
  have s:=cey B
  rw[e] at s
  have n:emb L p+x≠0:=by intro z;simp[z] at s
  have o:emb L p+y≠0:=by intro z;simp[z] at s
  rw[<- m.Bk B,e,m.prod k (mul_ne_zero (pow_ne_zero _ n) (pow_ne_zero _ o)),
   m.prod (pow_ne_zero _ n) (pow_ne_zero _ o),b9J m n,b9J m o,
   d (fun z=>max 0 (m.val (emb L p+z)))]
  unfold V
  linarith[fP8 m u p x n,fP8 m u p y o]
end ProximityPrize.SubmissionBinaryLower.Ew.afk
end
end UnitFourthFactors49
section UnitFourthJetMark49
set_option maxHeartbeats 2000000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Ew.afk
open Polynomial ubi NQ
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false
namespace Measure
variable (m:Measure L)
def low(m:Measure L)(x:Ext L)(r:ℝ):Prop:=x=0\/r<=m.val x
lemma injective:Function.Injective (emb L):=
 (algebraMap (FractionRing L[X]) (Ext L)).injective.comp
  (IsFractionRing.injective L[X] (FractionRing L[X]))
lemma aNb{p:L[X]}{j:ℕ}(d:jS p j):m.low (emb L p) j:=by
 by_cases z:p=0
 ·exact Or.inl (by rw[z,map_zero])
 right
 rw[m.Bk z]
 exact_mod_cast (aNl z).mp d
variable {m:Measure L}{x y:Ext L}{a b:ℝ}
lemma low.weaken(h:m.low x a)(c:b<=a):m.low x b:=h.imp_right (c.trans ·)
lemma low.plus(h:m.low x a)(k:m.low y a):m.low (x+y) a:=m.add h k
lemma low.mul(h:m.low x a)(k:m.low y b):m.low (x*y) (a+b):=by
 by_cases u:x=0
 ·exact Or.inl (by simp[u])
 by_cases v:y=0
 ·exact Or.inl (by simp[v])
 right;rw[m.prod u v];exact add_le_add (h.resolve_left u) (k.resolve_left v)
lemma low.pow(h:m.low x a)(j:ℕ):m.low (x^j) (j*a):=by
 induction j with
 | zero=>
  rw[pow_zero,Nat.cast_zero,zero_mul]
  simpa using m.aNb (p:=1) (j:=0) (by simp[jS])
 | succ j ih=>
  rw[pow_succ,Nat.cast_succ,add_mul,one_mul]
  exact ih.mul h
lemma low.bound(h:m.low x a)(n:x≠0):a<=m.val x:=h.resolve_left n
variable (m:Measure L)
def dist(m:Measure L)(p:L[X])(θ:Ext L):ℝ:=max 0 (m.val (emb L p+θ))
lemma bzX(p:L[X])(θ:Ext L):0<=m.dist p θ:=le_max_left _ _
lemma cb7{p q:L[X]}{j:ℕ}(d:jS (p+q) j)
  (θ:Ext L)(n:emb L p+θ≠0):
  min (j:ℝ) (m.dist q θ)<=m.dist p θ:=by
 by_cases z:m.val (emb L q+θ)<=0
 ·simp only[dist,max_eq_left z]
  exact(min_le_right _ _).trans (le_max_left _ _)
 have h:m.low (emb L q+θ) (m.dist q θ):=Or.inr (max_le (by linarith) le_rfl)
 have l:=((m.aNb d).weaken (min_le_left _ _)).plus (h.weaken (min_le_right (j:ℝ) _))
 rw[map_add,add_assoc,<-add_assoc (emb L q),CharTwo.add_self_eq_zero,zero_add] at l
 exact(l.bound n).trans (le_max_right _ _)
lemma ctF{p q:L[X]}{j:ℕ}{θ:Ext L}
  (a:(j:ℝ)< m.dist p θ)(b:(j:ℝ)< m.dist q θ):jS (p+q) (j+1):=by
 let t:=min (m.dist p θ) (m.dist q θ)
 have c:(j:ℝ)< t:=lt_min a b
 have P:m.low (emb L p+θ) t:=by
  have v:=(lt_max_iff.mp a).resolve_left (by exact not_lt.mpr (by positivity))
  right;exact(min_le_left _ _).trans (max_le (by exact le_trans (by positivity) v.le) le_rfl)
 have Q:m.low (emb L q+θ) t:=by
  have v:=(lt_max_iff.mp b).resolve_left (by exact not_lt.mpr (by positivity))
  right;exact(min_le_right _ _).trans (max_le (by exact le_trans (by positivity) v.le) le_rfl)
 have w:=P.plus Q
 rw[add_add_add_comm,CharTwo.add_self_eq_zero,add_zero,<-map_add] at w
 by_cases z:p+q=0
 ·exact z ▸ dvd_zero _
 have h:=c.trans_le (w.bound (fun h=>z (injective (by rwa [map_zero]))))
 rw[m.Bk z] at h
 exact(aNl z).mpr (Nat.succ_le_of_lt (by exact_mod_cast h))
lemma test{c:L}(a:c≠0)(j:ℕ):
  m.val (emb L (C c*X^j))=j:=by
 have n:C c≠(0:L[X]):=C_ne_zero.mpr a
 rw[m.Bk (mul_ne_zero n (pow_ne_zero _ X_ne_zero))]
 conv_lhs=>rw[<-sub_zero (X:L[X]),<-C_0]
 simp only[rootMultiplicity_mul_X_sub_C_pow n,rootMultiplicity_C,zero_add,add_zero]
lemma aGu[Infinite L](p:L[X])(j:ℕ)(H:BiPoly L)(r:H≠0)(θ:Fin 4->Ext L):
  ∃q:L[X],jS (p+q) j/\H.eval q≠0/\∀i,m.dist q (θ i)<=j:=by
 let u:=fun c:L=>p+C c*X^j
 have f:Function.Injective u:=by
  intro a b h
  exact C_injective (mul_right_cancel₀ (pow_ne_zero _ X_ne_zero) (add_left_cancel h))
 let W:=fun i:Fin 4=>{a:L| (j:ℝ)< m.dist (u a) (θ i)}
 have k (i:Fin 4):(W i).Subsingleton:=by
  intro a l b o
  have d:=m.ctF (p:=u a) (q:=u b) (j:=j) (θ:=θ i) l o
  by_contra v
  have h:a+b≠0:=by rwa [<-CharTwo.sub_eq_add,sub_ne_zero]
  have n:C (a+b)*X^j≠(0:L[X]):=mul_ne_zero (C_ne_zero.mpr h) (pow_ne_zero _ X_ne_zero)
  unfold u at d
  rw[add_add_add_comm,CharTwo.add_self_eq_zero,zero_add,<-add_mul,<-map_add] at d
  have g:=(m.aNb d).bound (fun z=>n (injective (by rwa [map_zero])))
  rw[m.test h j,Nat.cast_succ] at g
  linarith
 have e:=(Set.finite_iUnion (fun i=>(k i).finite)).union
  ((finite_setOfPred_isRoot r).preimage f.injOn)
 obtain⟨a,ok⟩:=e.exists_notMem
 refine⟨u a,?_,fun h=>ok (Or.inr h),fun i=>le_of_not_gt (fun h=>ok (Or.inl (Set.mem_iUnion.mpr ⟨i,h⟩)))⟩
 unfold u;rw[<-add_assoc,CharTwo.add_self_eq_zero,zero_add];exact dvd_mul_left _ _
end Measure
namespace agj
variable {g:Nx L}{m:Measure L}{B:ℕ}(f:agj g m)(s:g.IS B)
lemma away(i:Fin 4):emb L s.P+f.θ i≠0:=by
 intro z
 have e:=eq_neg_of_add_eq_zero_left z
 rw[CharTwo.neg_eq] at e
 have q:emb L (g.h.eval s.P)=0:=by
  rw[<-eval_map_apply,e,f.root]
 exact s.good (Measure.injective (by rwa [map_zero]))
def H(f:agj g m)(s:g.IS B)(j:ℕ):ℝ:=
 (if j=0 then 0 else f.V) + ∑i,min (j:ℝ) (m.dist s.P (f.θ i))
def gap(f:agj g m)(s:g.IS B)(j:ℕ):ℝ:=f.H s j-s.M j
lemma head:f.H s 0=0:=by
 unfold H
 simp only[Nat.cast_zero,↓reduceIte,zero_add]
 exact Finset.sum_eq_zero (fun i _=>min_eq_left (m.bzX _ _))
@[simp] theorem start:f.gap s 0=0:=by rw[gap,f.head,s.zero,Nat.cast_zero,sub_zero]
lemma abl{t:g.IS B}{j:ℕ}(q:jS (s.P+t.P) j):f.gap s j=f.gap t j:=by
 rw[gap,gap,s.abl t j q,H,H]
 congr 2
 apply Finset.sum_congr rfl
 intro i _
 exact le_antisymm (le_min (min_le_left _ _) (m.cb7 (by rwa [add_comm]) _ (f.away t i)))
  (le_min (min_le_left _ _) (m.cb7 q _ (f.away s i)))
lemma nonneg[Infinite L](j:ℕ):0<=f.gap s j:=by
 by_cases z:j=0
 ·rw[z,f.start]
 have k:g.h≠0:=fun v=>s.good (by rw[v,eval_zero])
 obtain⟨p,hp,pn,h⟩:=m.aGu s.P j g.h k f.θ
 have A:jS g.a (Nx.IS.a g B):=awE _ _
 have e:jS g.b (Nx.IS.b g B):=awE _ _
 have d:=((s.aYf.down (s.leR j)).add ((A.mul (hp.pow 4)).down (s.ca j))).add
  ((e.mul (hp.pow 2)).down (s.cb j))
 rw[<-g.cha,<-add_assoc,CharTwo.add_self_eq_zero,zero_add] at d
 have c:(s.M j:ℝ)<=((g.h.eval p).rootMultiplicity 0:ℝ):=by exact_mod_cast (aNl pn).mp d
 rw[gap,H,if_neg z]
 apply sub_nonneg.mpr
 rw[f.val p pn] at c
 apply c.trans
 apply add_le_add le_rfl
 refine Finset.sum_le_sum (fun i _=>le_min (h i) ?_)
 have w:=m.cb7 hp (f.θ i) (f.away s i)
 rw[min_eq_right (h i)] at w
 exact w
lemma dNH(d:g.asD)(S:Finset (g.IS B))
  (b:Set.InjOn (fun s:g.IS B=>s.key 0) ↑S):
  (∑t∈S,(t.m 0:ℝ)*f.V)<=4*f.V+1:=by
 have h:(∑t∈S,(t.m 0:ℝ))<=(g.aUM:ℝ):=by exact_mod_cast Nx.IS.bOX d S b
 rw[<-Finset.sum_mul]
 apply(mul_le_mul_of_nonneg_right h f.zero).trans
 unfold Nx.aUM
 split_ifs with a
 ·norm_num
 have c:f.V<=1:=f.cap.trans (by
  split_ifs
  ·norm_num
  exact_mod_cast le_of_not_gt a)
 norm_num;linarith
end agj
section
variable {g:Nx L}{m:Measure L}{B:ℕ}
lemma Measure.eqM(m:Measure L){p:L[X]}{n:ℕ}(h:jS p n):
  m.low (emb L p.derivative) ((n:ℝ)-1):=by
 apply(m.aNb h.deriv).weaken
 have e:(n:ℝ)<=((n-1:ℕ):ℝ)+1:=by exact_mod_cast (show n<=n-1+1 by omega)
 linarith
lemma Measure.any(m:Measure L)(p:L[X]):m.low (emb L p) 0:=by
 simpa using m.aNb (p:=p) (j:=0) (by simp[jS])
namespace agj
variable (f:agj g m)(s:g.IS B)
def F(f:agj g m)(i:Fin 4):ℝ:=m.val ((g.f.map (emb L)).eval (f.θ i))-5*min 0 (m.val (f.θ i))
lemma bve(i:Fin 4):0<=f.F i:=by
 let t:=min 0 (m.val (f.θ i))
 have a:t<=0:=min_le_left _ _
 have x:m.low (f.θ i) t:=Or.inr (min_le_right _ _)
 rw[F,sub_nonneg]
 apply Measure.low.bound _ (f.fn i)
 change m.low _ (5*t)
 simp only[Nx.f,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_C,Polynomial.map_X,Polynomial.map_pow,
  eval_mul,eval_add,eval_C,eval_X,eval_pow]
 apply Measure.low.plus
 ·apply Measure.low.plus
  ·apply Measure.low.plus
   ·apply Measure.low.plus
    ·apply Measure.low.plus
     ·exact((m.any _).mul (x.pow 5)).weaken (by norm_num)
     ·exact((m.any _).mul (x.pow 4)).weaken (by norm_num;linarith)
    ·exact((m.any _).mul (x.pow 3)).weaken (by norm_num;linarith)
   ·exact((m.any _).mul (x.pow 2)).weaken (by norm_num;linarith)
  ·exact((m.any _).mul x).weaken (by linarith)
 ·exact(m.any _).weaken (by linarith)
lemma epQ(i:Fin 4)(z:Ext L)(e:z=emb L s.P+f.θ i):
  (g.f.map (emb L)).eval (f.θ i)=
  emb L (g.h.eval s.P).derivative*z+emb L (g.D s.P)*z^2+emb L g.b.derivative*z^3+
   emb L (g.E s.P)*z^4+emb L g.a.derivative*z^5:=by
 have h:=congrArg (fun p:BiPoly L=>(p.map (emb L)).eval z) s.ey1
 simp only[Polynomial.map_mul,Polynomial.map_add,Polynomial.map_C,Polynomial.map_X,Polynomial.map_pow,
  Polynomial.map_comp,eval_comp,eval_mul,eval_add,eval_C,eval_X,eval_pow] at h
 have k:emb L s.P+z=f.θ i:=by rw[e,<-add_assoc,CharTwo.add_self_eq_zero,zero_add]
 rwa [k,f.root,zero_mul,add_zero] at h
lemma axe(i:Fin 4)(a:0< m.dist s.P (f.θ i)):
  s.kO B (m.dist s.P (f.θ i))+m.dist s.P (f.θ i)-1<=f.F i:=by
 let t:=m.dist s.P (f.θ i)
 let z:=emb L s.P+f.θ i
 have h:m.low z t:=by
  right;exact max_le ((lt_max_iff.mp a).resolve_left (lt_irrefl _)).le le_rfl
 have c:0<=t:=a.le
 rw[F]
 apply le_trans (b:=m.val ((g.f.map (emb L)).eval (f.θ i))) _ (by linarith[min_le_left (0:ℝ) (m.val (f.θ i))])
 apply Measure.low.bound _ (f.fn i)
 rw[f.epQ s i z rfl]
 change m.low _ (s.kO B t+t-1)
 apply Measure.low.plus
 ·apply Measure.low.plus
  ·apply Measure.low.plus
   ·apply Measure.low.plus
    ·exact((m.eqM s.aYf).mul h).weaken (by linarith[s.eKK c])
    ·have d:jS (g.D s.P) s.d:=awE _ _
     exact((m.aNb d).mul (h.pow 2)).weaken (by norm_num;linarith[s.eKJ c])
   ·have d:jS g.b (Nx.IS.b g B):=awE _ _
    exact((m.eqM d).mul (h.pow 3)).weaken (by norm_num;linarith[s.eKI c])
  ·have d:jS (g.E s.P) s.e:=awE _ _
   exact((m.aNb d).mul (h.pow 4)).weaken (by norm_num;linarith[s.jmo c])
 ·have d:jS g.a (Nx.IS.a g B):=awE _ _
  exact((m.eqM d).mul (h.pow 5)).weaken (by norm_num;linarith[s.jmn c])
lemma iWb(b:g.asD)(i:Fin 4):
  5*s.kO B (m.dist s.P (f.θ i))<=4*f.F i+5:=by
 rcases(m.bzX s.P (f.θ i)).eq_or_lt with z|a
 ·rw[<-z,s.dzL];linarith[f.bve i]
 linarith[s.small b a.le,f.axe s i a]
end agj
end
namespace Nx
structure ah4 (g:Nx L)(B:ℕ) where
 row: ∀j,aCQ g B j
 hp:g.asD
def cBE(g:Nx L)(B:ℕ)(a:g.asD):ah4 g B:=
 ⟨fun j=>(aCQ.lNu g a B j).choose,a⟩
namespace ah4
variable {g:Nx L}{m:Measure L}{B:ℕ}(p:ah4 g B)(f:agj g m)
def S(p:ah4 g B)(j:ℕ):Finset (g.IS B):=(p.row j).S
def carry(p:ah4 g B)(f:agj g m)(j:ℕ):ℝ:=
 ∑s∈p.S j,(s.m j:ℝ)*f.gap s j
lemma ixb[Infinite L](j:ℕ):
  p.carry f (j+1)<=∑s∈p.S j,(s.m j:ℝ)*f.gap s (j+1):=by
 let a:=p.row j
 let b:=p.row (j+1)
 unfold carry S
 rw[<-a.group b.S b.pos]
 apply Finset.sum_le_sum
 intro t _
 have c:(∑s∈aCQ.children j b.S t,(s.m (j+1):ℝ))<=t.m j:=by
  exact_mod_cast aCQ.fNO b.S b.pos b.inj t
 apply le_trans _ (mul_le_mul_of_nonneg_right c (f.nonneg t _))
 rw[Finset.sum_mul]
 apply Finset.sum_le_sum
 intro s d
 have e:=(Finset.mem_filter.mp d).2
 exact le_of_eq (congrArg (fun r:ℝ=>(s.m (j+1):ℝ)*r) (f.abl s ((s.aNN t j).mp e)))
def E(p:ah4 g B)(j:ℕ):ℝ:=∑s∈p.S j,(s.m j:ℝ)^2
def MS(p:ah4 g B)(f:agj g m)(j:ℕ):ℝ:=
 ∑s∈p.S j,(s.m j:ℝ)*(f.H s (j+1)-f.H s j)
lemma bGr(s:g.IS B)(j:ℕ):
  (s.m j:ℝ)^2+(s.m j:ℝ)*f.gap s (j+1)=
  (s.m j:ℝ)*(f.H s (j+1)-f.H s j)+(s.m j:ℝ)*f.gap s j:=by
 rw[agj.gap,agj.gap,<-s.step,Nat.cast_add];ring
lemma move[Infinite L](j:ℕ):p.E j+p.carry f (j+1)<=p.MS f j+p.carry f j:=by
 apply le_trans (add_le_add le_rfl (p.ixb f j))
 rw[E,MS,carry,<-Finset.sum_add_distrib,<-Finset.sum_add_distrib]
 exact le_of_eq (Finset.sum_congr rfl (fun s _=>bGr f s j))
lemma total_le[Infinite L]:
  (∑j∈Finset.range B,p.E j)<=∑j∈Finset.range B,p.MS f j:=by
 have z:p.carry f 0=0:=by simp[carry]
 have e (n:ℕ):(∑j∈Finset.range n,p.E j)+p.carry f n<=∑j∈Finset.range n,p.MS f j:=by
  induction n with
  | zero=>simp[z]
  | succ j ih=>
   rw[Finset.sum_range_succ,Finset.sum_range_succ]
   linarith[p.move f j]
 have q:0<=p.carry f B:=Finset.sum_nonneg (fun s _=>mul_nonneg (by positivity) (f.nonneg s B))
 exact le_trans (le_add_of_nonneg_right q) (e B)
def root(p:ah4 g B)(m:Measure L)(θ:Ext L)(j:ℕ):ℝ:=
 ∑s∈p.S j,(s.m j:ℝ)*auY j (m.dist s.P θ)
lemma b0u(j:ℕ):
  p.MS f j=(if j=0 then (∑s∈p.S 0,(s.m 0:ℝ)*f.V) else 0)+
   ∑i,p.root m (f.θ i) j:=by
 have a (s:g.IS B):(s.m j:ℝ)*(f.H s (j+1)-f.H s j)=
  (if j=0 then (s.m j:ℝ)*f.V else 0)+∑i,(s.m j:ℝ)*auY j (m.dist s.P (f.θ i)):=by
   simp only[agj.H,Nat.succ_ne_zero,ite_false,auY,<-Finset.mul_sum,Finset.sum_sub_distrib]
   split_ifs<;>ring
 unfold MS
 rw[Finset.sum_congr (s₂:=p.S j) rfl (fun s _=>a s),Finset.sum_add_distrib,Finset.sum_comm
  (s:=p.S j) (t:=Finset.univ)]
 unfold root
 by_cases z:j=0<;>simp[z]
end ah4
end Nx
namespace Nx.ah4
variable {g:Nx L}{m:Measure L}{B:ℕ}(p:ah4 g B)(f:agj g m)
section
lemma one(m:Measure L)(θ:Ext L)(t:g.IS B)(j:ℕ)
  (b:∀s∈p.S j,m.dist s.P θ<=m.dist t.P θ):
  p.root m θ j<=(t.m j:ℝ)*auY j (m.dist t.P θ):=by
 by_cases z:∃s∈p.S j,(j:ℝ)< m.dist s.P θ
 ·obtain⟨s,c,pos⟩:=z
  have d:s.key j=t.key j:=(s.aNN t j).mpr (m.ctF pos (pos.trans_le (b s c)))
  unfold root
  rw[Finset.sum_eq_single_of_mem s c]
  ·rw[s.biz t d]
   apply mul_le_mul_of_nonneg_left _ (by positivity)
   unfold auY
   rw[min_eq_left pos.le,min_eq_left (pos.le.trans (b s c))]
   exact sub_le_sub_right (min_le_min le_rfl (b s c)) _
  intro a e f
  have l:m.dist a.P θ<=j:=by
   by_contra! h
   exact f ((p.row j).inj e c ((a.aNN s j).mpr (m.ctF h pos)))
  rw[bzZ l,mul_zero]
 push Not at z
 unfold root
 rw[Finset.sum_eq_zero (fun s c=>by rw[bzZ (z s c),mul_zero])]
 exact mul_nonneg (by positivity) (cTB _ _)
lemma f3i(i:Fin 4):
  5*(∑j∈Finset.range B,p.root m (f.θ i) j)<=4*f.F i+5:=by
 let A:=(Finset.range B).biUnion p.S
 by_cases z:A.Nonempty
 ·obtain⟨t,_,best⟩:=Finset.exists_max_image A (fun s=>m.dist s.P (f.θ i)) z
  apply le_trans _ (f.iWb t p.hp i)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Finset.sum_le_sum (fun j b=>p.one m _ t j (fun s c=>best s
   (Finset.mem_biUnion.mpr ⟨j,b,c⟩)))
 have a (j:ℕ)(b:j∈Finset.range B):p.S j=∅:=by
  apply Finset.not_nonempty_iff_eq_empty.mp
  rintro⟨s,c⟩
  exact z ⟨s,Finset.mem_biUnion.mpr ⟨j,b,c⟩⟩
 rw[Finset.sum_eq_zero (fun j b=>by simp[root,a j b])]
 linarith[f.bve i]
lemma mMl:
  5*(∑j∈Finset.range B,∑i,p.root m (f.θ i) j)<=4*(∑i,f.F i)+20:=by
 rw[Finset.sum_comm,Finset.mul_sum (a:=4)]
 have z:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>p.f3i f i)
 rw[Finset.sum_add_distrib,<-Finset.mul_sum,Finset.sum_const] at z
 norm_num at z
 exact z
lemma mMi:
  5*(∑j∈Finset.range B,p.MS f j)<=4*((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ)+25:=by
 have t:=f.dNH p.hp (p.S 0) (p.row 0).inj
 have h:(∑j∈Finset.range B,if j=0 then (∑s∈p.S 0,(s.m 0:ℝ)*f.V) else 0)<=4*f.V+1:=by
  rw[Finset.sum_ite_eq']
  split_ifs
  ·exact t
  linarith[f.zero]
 rw[Finset.sum_congr (s₂:=Finset.range B) rfl (fun j _=>p.b0u f j),Finset.sum_add_distrib,f.many]
 have u:=p.mMl f
 unfold agj.F at u
 linarith
include f in
lemma budget[Infinite L]:
  5*(∑j∈Finset.range B,∑s∈p.S j,(s.m j)^2)<=4*(resultant g.f g.h 5 4).rootMultiplicity 0+25:=by
 have h:=(mul_le_mul_of_nonneg_left (p.total_le f) (show (0:ℝ)<=5 by norm_num)).trans (p.mMi f)
 unfold E at h
 exact_mod_cast h
end
section
def keys(p:ah4 g B)(j:ℕ):Finset (List L):=(p.S j).image (fun s=>s.key j)
def dN9(p:ah4 g B):Finset (List L):=(Finset.range B).biUnion p.keys
def units(p:ah4 g B)(k:List L):ℕ:=
 if h:∃s∈p.S (k.length-1),s.key (k.length-1)=k then h.choose.m (k.length-1) else 0
lemma ep4(j:ℕ)(s:g.IS B)(a:s∈p.S j):p.units (s.key j)=s.m j:=by
 unfold units;simp only[IS.bPK,Nat.add_sub_cancel]
 have h:∃t∈p.S j,t.key j=s.key j:=⟨s,a,rfl⟩
 rw[dif_pos h]
 exact h.choose.biz s h.choose_spec.2
lemma mem{k:List L}(h:k∈p.dN9): ∃j,∃s∈p.S j,s.key j=k:=by
 obtain⟨j,_,hj⟩:=Finset.mem_biUnion.mp h
 exact⟨j,Finset.mem_image.mp hj⟩
def aFJ(p:ah4 g B):VU L where
 keys:=p.dN9
 wt:=fun k=>10000*p.units k
 pos:=by
  intro k hk
  obtain⟨j,s,_,rfl⟩:=p.mem hk
  intro h
  have e:=congrArg List.length h
  simp at e
 unit:=by
  intro k hk
  obtain⟨j,s,hs,rfl⟩:=p.mem hk
  rw[p.ep4 _ _ hs]
  have:=(p.row j).pos s hs
  exact⟨by omega,⟨2000*s.m j,by ring⟩⟩
lemma sum(F:List L->ℕ):
  (∑k∈p.aFJ.keys,F k)=∑j∈Finset.range B,∑s∈p.S j,F (s.key j):=by
 have a:Set.PairwiseDisjoint ↑(Finset.range B) p.keys:=by
  intro i _ j _ d
  apply Finset.disjoint_left.mpr
  intro k b c
  obtain⟨s,_,rfl⟩:=Finset.mem_image.mp b
  obtain⟨t,_,e⟩:=Finset.mem_image.mp c
  exact d (by simpa using (congrArg List.length e).symm)
 change (∑k∈p.dN9,F k)=_
 rw[dN9,Finset.sum_biUnion a]
 exact Finset.sum_congr rfl (fun j _=>Finset.sum_image (p.row j).inj)
lemma weight(j:ℕ)(s:g.IS B)(a:s∈p.S j):
 p.aFJ.wt (s.key j)=10000*s.m j:=congrArg (10000*·) (p.ep4 _ _ a)
lemma cost:
  p.aFJ.cost=10000^2*(∑j∈Finset.range B,∑s∈p.S j,(s.m j)^2):=by
 rw[VU.cost,p.sum,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro j _
 rw[Finset.mul_sum]
 exact Finset.sum_congr rfl (fun s a=>by rw[p.weight j s a,mul_pow])
lemma iHQ(t:g.IS B)(j:ℕ):
  (∑s∈p.S j,if aiG (s.key j) t.P then p.aFJ.wt (s.key j) else 0)=10000*t.m j:=by
 by_cases z:0< t.m j
 ·obtain⟨s,b,e⟩:=(p.row j).cover t z
  change s∈p.S j at b
  rw[Finset.sum_eq_single_of_mem s b,if_pos ((s.b1h t _).mpr e.symm),
   p.weight _ _ b,s.biz t e]
  intro u c d
  refine if_neg (fun h=>d ((p.row j).inj c b ?_))
  exact((u.b1h t j).mp h).symm.trans e.symm
 have h:t.m j=0:=by omega
 rw[h,mul_zero]
 apply Finset.sum_eq_zero
 intro s b
 refine if_neg (fun a=>?_)
 have e:=t.biz s ((s.b1h t j).mp a)
 exact z (e.symm ▸ (p.row j).pos s b)
lemma acw(t:g.IS B):p.aFJ.acw t.P=10000*t.r:=by
 have a (n:ℕ):(∑j∈Finset.range n,t.m j)=t.M n:=by
  induction n with
  | zero=>simp
  | succ j ih=>rw[Finset.sum_range_succ,ih,t.step]
 rw[VU.acw,p.sum,<-t.full,<-a,Finset.mul_sum]
 exact Finset.sum_congr rfl (fun j _=>p.iHQ t j)
lemma count(t:g.IS B):p.aFJ.count t.P<=t.r:=by
 suffices q:10000*p.aFJ.count t.P<=p.aFJ.acw t.P by rw[p.acw t] at q;omega
 rw[VU.count,VU.acw,Finset.mul_sum]
 apply Finset.sum_le_sum
 intro k a
 split_ifs
 ·obtain⟨j,s,hs,rfl⟩:=p.mem a
  rw[p.weight _ _ hs]
  have:=(p.row j).pos s hs
  omega
 simp
end
end Nx.ah4
section
def alo(q:BiPoly L)(n:ℕ):Prop:=C (X:L[X])^n∣q
lemma alo.add{p q:BiPoly L}{n:ℕ}(a:alo p n)(b:alo q n):alo (p+q) n:=dvd_add a b
lemma alo.mul{p q:BiPoly L}{n j:ℕ}(a:alo p n)(b:alo q j):alo (p*q) (n+j):=by
 unfold alo;rw[pow_add];exact mul_dvd_mul a b
lemma alo.pow{p:BiPoly L}{n:ℕ}(a:alo p n)(k:ℕ):alo (p^k) (k*n):=by
 unfold alo;rw[Nat.mul_comm,pow_mul];exact pow_dvd_pow_of_dvd a k
lemma alo.down{p:BiPoly L}{n j:ℕ}(a:alo p n)(b:j<=n):alo p j:=
 dvd_trans (pow_dvd_pow _ b) a
lemma jS.lift{p:L[X]}{n:ℕ}(q:jS p n):alo (C p) n:=by
 unfold alo;rw[<-map_pow];exact map_dvd C q
lemma alo.comp{p:BiPoly L}{n:ℕ}(a:alo p n)(q:BiPoly L):alo (p.comp q) n:=by
 obtain⟨r,h⟩:=a
 rw[h,mul_comp,pow_comp,C_comp];exact dvd_mul_right _ _
lemma alo.see{p:BiPoly L}{n:ℕ}(a:alo p n)(j:ℕ):jS (p.coeff j) n:=by
 unfold alo at a
 rw[<-map_pow,C_dvd_iff_dvd_coeff] at a
 exact a j
lemma alo.ord{p:BiPoly L}{n:ℕ}(a:alo (afW p) n):Oi p n:=by
 intro i j b
 have v:=a.see j
 rw[aUF] at v
 have u:=X_pow_dvd_iff.mp v (i+j) (by omega)
 rwa [coeff_X_pow_mul] at u
lemma alo.offset(p:BiPoly L)(r:L[X])(n:ℕ):
  alo (p.comp (C (X*r)+C (X:L[X])*X)) n↔alo (afW p) n:=by
 constructor
 ·intro h
  have e:=h.comp (X-C r)
  rw[comp_assoc,add_comp,C_comp,mul_comp,C_comp,X_comp,map_mul] at e
  rw[show C (X:L[X])*C r+C X*(X-C r)=C X*X by ring] at e
  exact e
 intro h
 have e:=h.comp (X+C r)
 change alo ((p.comp (C X*X)).comp _) _ at e
 rw[comp_assoc,mul_comp,C_comp,X_comp] at e
 rw[map_mul,<-show C (X:L[X])*(X+C r)=C X*C r+C X*X by ring]
 exact e
lemma dtc{P:L[X]}(f:P.eval 0=0):X∣P:=X_dvd_iff.mpr (by rw[coeff_zero_eq_eval_zero];exact f)
namespace Nx.IS
variable {g:Nx L}{B:ℕ}(s:g.IS B)
lemma h_j(j:ℕ)(c:BiPoly L)(d:alo c j):
  alo (g.h.comp (C s.P+c)) (s.M j):=by
 have h:=congrArg (fun p:BiPoly L=>p.comp c) s.dDL
 simp only[comp_assoc,add_comp,mul_comp,pow_comp,C_comp,X_comp] at h
 rw[h]
 exact((s.aYf.lift.down (s.leR j)).add
  (((awE g.a B).lift.mul (d.pow 4)).down (s.ca j))).add
   (((awE g.b B).lift.mul (d.pow 2)).down (s.cb j))
lemma f_j(j:ℕ)(k:BiPoly L)(c:alo k j):
  alo (g.f.comp (C s.P+k)+g.h.comp (C s.P+k)*C s.P.derivative) (s.M j+j-1):=by
 have h:=congrArg (fun p:BiPoly L=>p.comp k) s.ey1
 simp only[comp_assoc,add_comp,mul_comp,pow_comp,C_comp,X_comp] at h
 rw[h]
 have m:=s.ca j;have n:=s.cb j;have r:=s.leR j;have o:=s.cd j;have q:=s.ce j
 have A:jS g.a (a g B):=awE _ _
 have l:jS g.b (b g B):=awE _ _
 have D:jS (g.D s.P) s.d:=awE _ _
 have E:jS (g.E s.P) s.e:=awE _ _
 exact((((s.aYf.deriv.lift.mul c).down (by omega) |>.add
  ((D.lift.mul (c.pow 2)).down (by omega))).add
  ((l.deriv.lift.mul (c.pow 3)).down (by omega))).add
  ((E.lift.mul (c.pow 4)).down (by omega))).add
  ((A.deriv.lift.mul (c.pow 5)).down (by omega))
lemma izw{n:ℕ}(d:s.P.eval 0=0)
  (k:¬Oi g.f (n+1)\/¬Oi g.h (n+1)):s.m 0<=n:=by
 by_contra! h
 have o:s.m 0=s.M 1:=by simp[m]
 let a:BiPoly L:=C (X:L[X])*X
 have j:alo a 1:=by simp[alo,a]
 have b:=(s.h_j 1 a j).down (show n+1<=s.M 1 by omega)
 have l:=(s.f_j 1 a j).down (show n+1<=s.M 1+1-1 by omega)
 have c:alo (g.f.comp (C s.P+a)) (n+1):=(dvd_add_left (dvd_mul_of_dvd_left b _)).mp l
 unfold a at b c
 obtain⟨r,e⟩:=dtc d
 rw[e] at b c
 exact k.elim (fun h=>h ((alo.offset g.f r _).mp c).ord)
  (fun h=>h ((alo.offset g.h r _).mp b).ord)
end Nx.IS
end
section
lemma fOv{p:BiPoly L}{n:ℕ}(h:Oi p n)(P:L[X])(f:P.eval 0=0):
  jS (p.eval P) n:=by
 obtain⟨r,e⟩:=dtc f
 obtain⟨q,hq⟩:=upL p _ h
 have v:=congrArg (fun u:BiPoly L=>u.eval r) hq
 simp only[afW,coe_compRingHom,eval_comp,eval_mul,eval_C,eval_X,eval_pow] at v
 exact⟨q.eval r,by rw[e];exact v⟩
lemma bGm{p:BiPoly L}{n:ℕ}(h:Oi p n)(j:ℕ):jS (p.coeff j) (n-j):=
 X_pow_dvd_iff.mpr (fun k a=>h k j (by omega))
namespace Nx
lemma eB0{g:Nx L}{n:ℕ}(h:Oi g.h n):
  jS g.a (n-4)/\jS g.b (n-2)/\jS g.c n:=by
 refine⟨?_,?_,?_⟩
 ·simpa [Nx.h,coeff_add,coeff_C_mul_X_pow,coeff_C] using bGm h 4
 ·simpa [Nx.h,coeff_add,coeff_C_mul_X_pow,coeff_C] using bGm h 2
 ·simpa [Nx.h,coeff_add,coeff_C_mul_X_pow,coeff_C] using bGm h 0
lemma i8c{g:Nx L}{n:ℕ}(h:Oi g.f n):
  jS g.u (n-4)/\jS g.v (n-2)/\jS g.w n:=by
 refine⟨?_,?_,?_⟩
 ·simpa [Nx.f,coeff_add,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_C] using bGm h 4
 ·simpa [Nx.f,coeff_add,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_C] using bGm h 2
 ·simpa [Nx.f,coeff_add,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_C] using bGm h 0
lemma iM2{g:Nx L}{n B:ℕ}(p:Oi g.f n)(h:Oi g.h n)
  (s:g.IS B)(j:s.P.eval 0=0):n<=s.m 0:=by
 have r:n<=s.r:=(aNl s.good).mp (fOv h s.P j)
 have c:=s.rc
 have P:jS s.P 1:=by rw[jS,pow_one];exact dtc j
 obtain⟨a,b,_⟩:=eB0 h
 obtain⟨u,v,_⟩:=i8c p
 have A:n-4<=IS.a g B:=a.toOrd (by omega)
 have k:n-2<=IS.b g B:=b.toOrd (by omega)
 have E:n-4<=s.e:=(u.add ((a.mul P).deriv.down (by omega))).toOrd (by omega)
 have D:n-2<=s.d:=(v.add ((b.mul P).deriv.down (by omega))).toOrd (by omega)
 rw[IS.m,s.zero,Nat.sub_zero,IS.M,ite_eq_right (by decide)]
 omega
lemma iF6(p q:BiPoly L)(o:p.natDegree<=5)(d:q.natDegree=4)
  (c:∀j,j%2=1->q.coeff j=0)
  (b:∀j,p.coeff (2*j+1)=(q.coeff (2*j)).derivative):
  ∃g:Nx L,g.f=p/\g.h=q/\g.a≠0:=by
 let g:Nx L:=⟨q.coeff 4,q.coeff 2,q.coeff 0,p.coeff 4,p.coeff 2,p.coeff 0⟩
 refine⟨g,?_,?_,?_⟩
 ·unfold g f
  apply Polynomial.ext
  intro j
  rw[coeff_add,coeff_add,coeff_add,coeff_add,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,
    coeff_C_mul_X_pow,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_C]
  have e:p.coeff 1=(q.coeff 0).derivative:=b 0
  have k:p.coeff 3=(q.coeff 2).derivative:=b 1
  have l:p.coeff 5=(q.coeff 4).derivative:=b 2
  by_cases n:j<=5
  ·interval_cases j<;>norm_num[e,k,l]
  rw[coeff_eq_zero_of_natDegree_lt (by omega:p.natDegree< j)]
  simp[show 1≠j by omega,show j≠0 by omega,show j≠2 by omega,show j≠3 by omega,
   show j≠4 by omega,show j≠5 by omega]
 ·unfold g h
  apply Polynomial.ext
  intro j
  rw[coeff_add,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,coeff_C]
  by_cases m:j<=4
  ·interval_cases j<;>norm_num[c 1 (by decide),c 3 (by decide)]
  rw[coeff_eq_zero_of_natDegree_lt (by omega:q.natDegree< j)]
  split_ifs<;>first | omega | simp
 ·change q.coeff 4≠0
  rw[<-d];exact leadingCoeff_ne_zero.mpr (by intro z;simp[z] at d)
end Nx
end
namespace Measure
variable (m:Measure L)(θ:Ext L)
def depth(m:Measure L)(θ:Ext L):ℝ:=if θ=0 then 1 else min 1 (m.dist 0 θ)
lemma cRF:m.depth θ<=1:=by unfold depth;split_ifs<;>first |exact min_le_left _ _|exact le_rfl
lemma dzF:0<=m.depth θ:=by unfold depth;split_ifs<;>first |exact le_min (by norm_num) (m.bzX _ _)|norm_num
lemma depth_pos(v:0< m.depth θ):m.low θ (m.depth θ):=by
 by_cases z:θ=0
 ·exact Or.inl z
 rw[depth,ite_eq_right z,dist,map_zero,zero_add] at v ⊢
 right
 exact(min_le_right _ _).trans (max_le
  ((lt_max_iff.mp (lt_min_iff.mp v).2).resolve_left (lt_irrefl _)).le le_rfl)
lemma epa(v:0< m.depth θ)(p:L[X])(h:p.eval 0≠0):m.dist p θ<=0:=by
 by_contra! a
 let t:=min (m.dist p θ) (m.depth θ)
 have f:m.low (emb L p+θ) t:=by
  right;exact(min_le_left _ _).trans (max_le
   ((lt_max_iff.mp a).resolve_left (lt_irrefl _)).le le_rfl)
 have b:p≠0:=by intro z;simp[z] at h
 have n:emb L p≠0:=fun v=>b (injective (by rwa [map_zero]))
 have q:=f.plus ((m.depth_pos θ v).weaken (min_le_right _ _))
 rw[add_assoc,CharTwo.add_self_eq_zero,add_zero] at q
 have w:=(show 0< t from lt_min a v).trans_le (q.bound n)
 rw[m.Bk b] at w
 have z:0< rootMultiplicity 0 p:=by exact_mod_cast w
 have d:=(aNl b).mpr z
 exact h (by rw[jS,pow_one,X_dvd_iff,coeff_zero_eq_eval_zero] at d;exact d)
lemma edQ{n:ℕ}(p:BiPoly L)(h:Oi p n)(v:0< m.depth θ):
  m.low ((p.map (emb L)).eval θ) (n*m.depth θ):=by
 rw[eval_eq_sum_range]
 apply Finset.sum_induction _ (fun y=>m.low y (n*m.depth θ))
 ·intro a b d e;exact d.plus e
 ·exact Or.inl rfl
 intro j f
 rw[coeff_map]
 apply((m.aNb (bGm h j)).mul ((m.depth_pos θ v).pow j)).weaken
 have a:(n:ℝ)<=((n-j:ℕ):ℝ)+j:=by exact_mod_cast (show n<=n-j+j by omega)
 have b:=mul_le_mul_of_nonneg_right a v.le
 have c:=mul_le_mul_of_nonneg_left (m.cRF θ) (show (0:ℝ)<=(n-j:ℕ) by positivity)
 linarith
end Measure
variable {g:Nx L}{m:Measure L}{B n:ℕ}
namespace agj
variable (f:agj g m)
lemma dzO[Infinite L](e:g.h≠0)(h:Oi g.h n):
  (n:ℝ)<=f.V+∑i,m.depth (f.θ i):=by
 obtain⟨p,hp,pn,hp'⟩:=m.aGu 0 1 g.h e f.θ
 have d:jS p 1:=by simpa using hp
 have z:p.eval 0=0:=by rw[jS,pow_one,X_dvd_iff,coeff_zero_eq_eval_zero] at d;exact d
 have a:(n:ℝ)<=((g.h.eval p).rootMultiplicity 0:ℝ):=by exact_mod_cast (aNl pn).mp (fOv h p z)
 rw[f.val p pn] at a
 apply a.trans
 apply add_le_add le_rfl
 apply Finset.sum_le_sum
 intro i _
 have c:m.dist p (f.θ i)<=1:=by simpa using hp' i
 rw[Measure.depth]
 split_ifs with b
 ·exact c
 refine le_min c ?_
 have t:=m.cb7 hp (f.θ i) (by rwa [map_zero,zero_add])
 rw[Nat.cast_one,min_eq_right c] at t
 exact t
lemma iMI(p:Oi g.f n)(t:n<=5)(i:Fin 4):
  5*(n*m.depth (f.θ i))<=4*f.F i+5:=by
 by_cases z:0< m.depth (f.θ i)
 ·have c:=(m.edQ _ _ p z).bound (f.fn i)
  have u:(n:ℝ)<=5:=by exact_mod_cast t
  have v:=mul_le_mul_of_nonneg_left (m.cRF (f.θ i)) (show (0:ℝ)<=n by positivity)
  rw[F]
  linarith[min_le_left (0:ℝ) (m.val (f.θ i))]
 have e:m.depth (f.θ i)=0:=le_antisymm (le_of_not_gt z) (m.dzF _)
 rw[e,mul_zero,mul_zero]
 linarith[f.bve i]
end agj
namespace Nx.ah4
variable {g:Nx L}{m:Measure L}{B n:ℕ}(p:ah4 g B)(f:agj g m)
def Empty(p:ah4 g B):= ∀s:g.IS B,s.P.eval 0≠0
lemma fTb(e:p.Empty)(r:Oi g.f n)(t:Oi g.h n):
  (∑s∈p.S 0,s.m 0)+n<=g.aUM:=by
 obtain⟨q,qn,hc,v,h⟩:=g.hNN p.hp
 have a:(∏s∈p.S 0,(X-C (s.P.eval 0))^s.m 0)∣q:=by
  apply Finset.prod_dvd_of_coprime
  ·intro i l j k o
   refine(Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
    (sub_ne_zero.mpr ?_))).pow
   intro u
   exact o ((p.row 0).inj l k (by simp[IS.key0,u]))
  exact fun s _=>h s
 have x:X^n∣q:=by
  rcases v with v|v
  ·rw[v,residue,X_pow_dvd_iff]
   intro j k
   rw[coeff_map,coe_evalRingHom,<-coeff_zero_eq_eval_zero]
   exact r 0 j (by omega)
  rw[v,residue,X_pow_dvd_iff]
  intro j k
  rw[coeff_map,coe_evalRingHom,<-coeff_zero_eq_eval_zero]
  exact t 0 j (by omega)
 have b:IsCoprime (∏s∈p.S 0,(X-C (s.P.eval 0))^s.m 0) (X^n):=by
  apply IsCoprime.prod_left
  intro i _
  have c:=Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
   (sub_ne_zero.mpr (e i)))
  rw[C_0,sub_zero] at c
  exact c.pow
 have d:=(natDegree_le_of_dvd (b.mul_dvd a x) qn).trans hc
 rw[natDegree_mul (Finset.prod_ne_zero_iff.mpr (fun _ _=>pow_ne_zero _ (X_sub_C_ne_zero _)))
  (pow_ne_zero _ X_ne_zero),natDegree_prod _ _ (fun s _=>pow_ne_zero _ (X_sub_C_ne_zero _))] at d
 simpa only[natDegree_pow,natDegree_X_sub_C,natDegree_X,mul_one] using d
lemma erS(e:p.Empty)(c:Oi g.f n)(d:Oi g.h n):
  (∑s∈p.S 0,(s.m 0:ℝ)*f.V)+(n:ℝ)*f.V<=4*f.V+1:=by
 have h:(∑s∈p.S 0,(s.m 0:ℝ))+(n:ℝ)<=(g.aUM:ℝ):=by exact_mod_cast p.fTb e c d
 rw[<-Finset.sum_mul,<-add_mul]
 apply(mul_le_mul_of_nonneg_right h f.zero).trans
 unfold Nx.aUM
 split_ifs with a
 ·norm_num
 have b:f.V<=1:=f.cap.trans (by
  split_ifs
  ·norm_num
  exact_mod_cast le_of_not_gt a)
 norm_num;linarith
lemma iUU(e:p.Empty)(a:Oi g.f n)(t:n<=5)(i:Fin 4):
  5*((∑j∈Finset.range B,p.root m (f.θ i) j)+n*m.depth (f.θ i))<=4*f.F i+5:=by
 rcases(m.dzF (f.θ i)).eq_or_lt with z|h
 ·rw[<-z,mul_zero,add_zero];exact p.f3i f i
 have zero (j:ℕ):p.root m (f.θ i) j=0:=by
  apply Finset.sum_eq_zero
  intro s _
  rw[bzZ ((m.epa _ h _ (e s)).trans (by positivity)),mul_zero]
 simp only[zero,Finset.sum_const_zero,zero_add]
 exact f.iMI a t i
lemma iDI(e:p.Empty)(b:Oi g.f n)(t:n<=5):
  5*((∑j∈Finset.range B,∑i,p.root m (f.θ i) j)+n*∑i,m.depth (f.θ i))<=4*(∑i,f.F i)+20:=by
 rw[Finset.sum_comm,Finset.mul_sum (a:=4),Finset.mul_sum (a:=(n:ℝ)),<-Finset.sum_add_distrib]
 have z:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>p.iUU f e b t i)
 rw[Finset.sum_add_distrib,<-Finset.mul_sum,Finset.sum_const] at z
 norm_num at z
 exact z
include f in
lemma ljy[Infinite L](e:p.Empty)(k:g.h≠0)(b:Oi g.f n)
  (c:Oi g.h n)(t:n<=5):
  5*((∑j∈Finset.range B,∑s∈p.S j,(s.m j)^2)+n^2)<=4*(resultant g.f g.h 5 4).rootMultiplicity 0+25:=by
 have H:(5:ℝ)*((∑j∈Finset.range B,p.E j)+(n:ℝ)^2)<=4*((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ)+25:=by
  have d:=p.erS f e b c
  have h:(∑j∈Finset.range B,if j=0 then (∑s∈p.S 0,(s.m 0:ℝ)*f.V) else 0)+n*f.V<=4*f.V+1:=by
   rw[Finset.sum_ite_eq']
   split_ifs
   ·exact d
   have z:0<=∑s∈p.S 0,(s.m 0:ℝ)*f.V:=Finset.sum_nonneg (fun s _=>mul_nonneg (by positivity) f.zero)
   linarith
  have a:=p.total_le f
  rw[Finset.sum_congr (s₂:=Finset.range B) rfl (fun j _=>p.b0u f j),Finset.sum_add_distrib] at a
  rw[f.many]
  have u:=p.iDI f e b t
  unfold agj.F at u
  have v:=mul_le_mul_of_nonneg_left (f.dzO k c) (show (0:ℝ)<=n by positivity)
  linarith
 unfold E at H
 exact_mod_cast H
end Nx.ah4
namespace Nx
section
variable {g:Nx L}
lemma hSN(p:Oi g.f 4)(q:Oi g.h 4)
  (k:¬Oi g.f 5\/¬Oi g.h 5): ¬Oi (aim g.f g.h) 6:=by
 intro o
 have m:(g.f.coeff 0).coeff 4=0:=by
  have r:=o 5 0 (by decide)
  rwa [aim,coeff_add,coeff_C_mul,coeff_X_mul_zero,add_zero,coeff_X_mul] at r
 have c:(g.f.coeff 2).coeff 2=0:=by
  have r:=o 3 2 (by decide)
  have h:g.h.coeff 1=0:=by simp[h,coeff_add,coeff_C_mul_X_pow,coeff_C]
  rwa [aim,coeff_add,coeff_C_mul,coeff_X_mul,h,add_zero,coeff_X_mul] at r
 have n:(g.f.coeff 4).coeff 0=0:=by
  have r:=o 1 4 (by decide)
  have h:g.h.coeff 3=0:=by simp[h,coeff_add,coeff_C_mul_X_pow,coeff_C]
  rwa [aim,coeff_add,coeff_C_mul,coeff_X_mul,h,add_zero,coeff_X_mul] at r
 have a:(g.f.coeff 1).coeff 3=0:=by
  simp[f,coeff_add,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_C,coeff_derivative,
   show (3:L)+1=0 by rw[show (3:L)+1=2+2 by norm_num,CharTwo.two_eq_zero,zero_add]]
 have e:(g.f.coeff 3).coeff 1=0:=by
  simp[f,coeff_add,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_C,coeff_derivative,one_add_one_eq_two,CharTwo.two_eq_zero]
 have F:Oi g.f 5:=by
  intro i j l
  by_cases v:i+j<4
  ·exact p i j v
  have s:i+j=4:=by omega
  have t:j<=4:=by omega
  interval_cases j<;>norm_num at s<;>try subst i
  all_goals first|assumption| (have d:i=3:=by omega;rw[d];exact a) | (have d:i=2:=by omega;rw[d];exact c) | (have d:i=1:=by omega;rw[d];exact e)
 have H:Oi g.h 5:=by
  intro i j l
  have b:=o i (j+1) (by omega)
  rw[aim,coeff_add,coeff_C_mul,coeff_X_mul,coeff_add] at b
  cases i with
  | zero=>simpa using b
  | succ i=>rw[coeff_X_mul,F i (j+1) (by omega),zero_add] at b;exact b
 exact k.elim (fun h=>h F) (fun h=>h H)
variable {B:ℕ}(s:g.IS B)
lemma hHN(b:s.P.eval 0=0):
  alo ((aim g.f g.h).comp (C s.P+C (X:L[X])^2*X)) (s.M 2+2):=by
 let a:BiPoly L:=C (X:L[X])^2*X
 have c:alo a 2:=dvd_mul_right _ _
 have j:=s.f_j 2 a c
 have k:=s.h_j 2 a c
 have d:alo (C (X:L[X])) 1:=by simp[alo]
 have m:jS (s.P+X*s.P.derivative) 2:=by
  rw[jS,X_pow_dvd_iff]
  intro i n
  interval_cases i
  ·simp[coeff_add,coeff_zero_eq_eval_zero,b]
  ·rw[coeff_add,coeff_X_mul,coeff_derivative];simp[CharTwo.add_self_eq_zero]
 have e:=((d.mul j).down (show s.M 2+2<=1+(s.M 2+2-1) by omega)).add (k.mul (m.lift.add c))
 rw[aim,add_comp,mul_comp,C_comp,mul_comp,X_comp]
 convert e using 1
 unfold a
 rw[map_add,map_mul]
 have l:(2:BiPoly L)=0:=CharTwo.two_eq_zero
 linear_combination (-C (X:L[X])*C s.P.derivative*g.h.comp (C s.P+C (X:L[X])^2*X))*l
lemma cLB(b:s.P.eval 0=0)(first:s.m 0=4)
  {w:BiPoly L}(d:afW (aim g.f g.h)=C (X:L[X])^5*w):
  (X-C (s.P.coeff 1))^(s.m 1+1)∣residue w:=by
 obtain⟨r,er⟩:=dtc b
 have c:r.eval 0=s.P.coeff 1:=by rw[er,coeff_X_mul,coeff_zero_eq_eval_zero]
 have u:alo (w.comp (C r+C X*X)) (s.m 1+1):=by
  have H:=hHN s b
  have n:s.M 2+2=5+(s.m 1+1):=by
   have m:=s.step 1
   change s.M 1+s.m 1=s.M 2 at m
   have a:=s.step 0
   rw[s.zero,first,zero_add] at a
   change 4=s.M 1 at a
   omega
  have h:=congrArg (fun z:BiPoly L=>z.comp (C r+C X*X)) d
  change ((aim g.f g.h).comp (C X*X)).comp _=_ at h
  rw[comp_assoc,mul_comp,C_comp,X_comp,mul_comp,pow_comp,C_comp] at h
  rw[er,map_mul,show C (X:L[X])*C r+C X^2*X=C X*(C r+C X*X) by ring,h,n] at H
  rw[alo,pow_add] at H
  exact(mul_dvd_mul_iff_left (pow_ne_zero _ (C_ne_zero.mpr X_ne_zero))).mp H
 have k:r=C (s.P.coeff 1)+X*aSP r:=by rw[<-c];exact cMa r
 have t:alo (afW (tU 0 (s.P.coeff 1) w)) (s.m 1+1):=by
  have a:=u.comp (X-C (aSP r))
  rw[comp_assoc,add_comp,C_comp,mul_comp,C_comp,X_comp] at a
  have j:C r+C X*(X-C (aSP r))=C (C (s.P.coeff 1))+C X*X:=by
   have z:=congrArg (C:L[X]→+*BiPoly L) k
   rw[map_add,map_mul] at z
   rw[z];ring
  rw[j] at a
  have e:compRingHom (C (0:L)+X)=RingHom.id L[X]:=by ext<;>simp
  unfold afW tU
  rw[e,Polynomial.map_id,coe_compRingHom]
  dsimp only
  rw[comp_assoc,add_comp,C_comp,X_comp]
  exact a
 exact fnM _ _ _ t.ord
end
section
structure Core (g:Nx L)(n:ℕ):Prop where
 pf:Oi g.f n
 ph:Oi g.h n
 ex:¬Oi g.f (n+1)\/¬Oi g.h (n+1)
 top:n<=5
namespace Core
variable {g:Nx L}{n B:ℕ}(a:Core g n)
include a in
lemma first(s:g.IS B)(v:s.P.eval 0=0):s.m 0=n:=
 le_antisymm (s.izw v a.ex) (iM2 a.pf a.ph s v)
include a in
lemma eso(p:ah4 g B)(h:[0]∈p.aFJ.keys):
  p.aFJ.wt [0]=10000*n:=by
 obtain⟨j,s,hs,k⟩:=p.mem h
 have z:j=0:=by simpa using congrArg List.length k
 subst j
 have v:s.P.eval 0=0:=by simpa [IS.key0] using k
 rw[<-k,p.weight _ _ hs,a.first s v]
include a in
lemma head_mem(p:ah4 g B)(s:g.IS B)(v:s.P.eval 0=0)(c:0< n):
  [0]∈p.aFJ.keys:=by
 obtain⟨t,mt,k⟩:=(p.row 0).cover s (by rwa [a.first s v])
 have b:0< B:=by
  have q:=s.leR 1;have u:=s.rc;have l:=a.first s v
  rw[IS.m,s.zero,Nat.sub_zero,zero_add] at l;omega
 exact Finset.mem_biUnion.mpr ⟨0,Finset.mem_range.mpr b,
  Finset.mem_image.mpr ⟨t,mt,k.trans (by rw[s.key0,v])⟩⟩
lemma single(P:L[X]):aiG [0] P↔P.eval 0=0:=by
 simp[aiG,coeff_zero_eq_eval_zero]
include a in
lemma izv(p:ah4 g B)(s:g.IS B)(v:s.P.eval 0=0)(e:0< n):
  p.aFJ.count s.P+n<=s.r+1:=by
 have b:10000*p.aFJ.count s.P+10000*n<=p.aFJ.acw s.P+10000:=by
  rw[VU.count,VU.acw,Finset.mul_sum]
  have h:=a.head_mem p s v e
  rw[<-Finset.add_sum_erase _ _ h,<-Finset.add_sum_erase _ (fun k=>
   if aiG k s.P then p.aFJ.wt k else 0) h,ite_eq_left ((single _).mpr v),
   ite_eq_left ((single _).mpr v),a.eso p h]
  have d:(∑k∈p.aFJ.keys.erase [0],10000*(if aiG k s.P then 1 else 0)) <=
    ∑k∈p.aFJ.keys.erase [0],if aiG k s.P then p.aFJ.wt k else 0:=by
   apply Finset.sum_le_sum
   intro k c
   split_ifs
   ·obtain⟨j,t,ht,rfl⟩:=p.mem (Finset.mem_of_mem_erase c)
    rw[p.weight _ _ ht]
    have:=(p.row j).pos t ht;omega
   simp
  omega
 rw[p.acw s] at b;omega
end Core
end
end Nx
end ProximityPrize.SubmissionBinaryLower.Ew.afk
end
end UnitFourthJetMark49
section UnitFourthJetMint49
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Ew.afk
section
open Polynomial
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false
def uiW(R A B:ℕ):ℕ:=(2*R+20-(20*B+10*A))/3
def upW(x:L)(R:ℕ)(a b:L[X]):ℕ:=
 if b=0 then 0 else uiW R (a.rootMultiplicity x) (b.rootMultiplicity x)
def aTa(x:L)(a b:L[X])(R GO:ℕ):ℕ:=
 (R-GO)+(if GO<=R then upW x R a b else 0)
lemma llb{x:L}{a b:L[X]}{R GO c:ℕ}(h:c<=GO):
  aTa x a b R GO<=aTa x a b R c:=by
 unfold aTa
 split_ifs<;>omega
lemma lkh{x:L}{a b:L[X]}{R GO:ℕ}:
 R-GO<=aTa x a b R GO:=Nat.le_add_right _ _
lemma cMI{x:L}{a b:L[X]}{R GO:ℕ}:
  aTa x a b R GO<=2*(R-GO)+GO+7/\(R<GO->aTa x a b R GO=0):=by
 unfold aTa upW uiW
 split_ifs<;>omega
def uqw(x:L)(a b:L[X])(R GO c:ℕ):ℕ:=
 min (aTa x a b R GO) ((R-GO)+4*(R-GO+34-c))
lemma k4n{x:L}{a b:L[X]}{R GO c:ℕ}:
 R-GO<=uqw x a b R GO c:=le_min lkh (Nat.le_add_right _ _)
lemma hNH{x:L}{a b:L[X]}{R GO d c:ℕ}(h:c<=GO):
  uqw x a b R GO d<=aTa x a b R c:=
 (min_le_left _ _).trans (llb h)
lemma lWU{x:L}{a b:L[X]}{R GO g c kO:ℕ}
  (d:c<=g)(f:kO+34<=GO+c)(e:kO<=R):
  uqw x a b R GO g-c+5*kO<=5*R:=by
 by_cases h:R<GO
 ·rw[uqw,(cMI).2 h]
  omega
 unfold uqw
 omega
end
section
open Polynomial ubi NQ
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false
section
lemma hSf{R A B U:ℕ}(h:5*U<=4*R+25)(u:3*U<=2*R+4*B+2*A+11):
 5*U+uiW R A B<=4*R+25:=by unfold uiW;omega
namespace Nx.ah4
variable {g:Nx L}{m:Measure L}{B n:ℕ}(p:ah4 g B)(f:agj g m)
lemma jml(s:g.IS B)(i:Fin 4):
  3*s.kO B (m.dist s.P (f.θ i))<=2*f.F i+((IS.b g B:ℝ)+2):=by
 rcases(m.bzX s.P (f.θ i)).eq_or_lt with z|a
 ·rw[<-z,s.dzL];linarith[f.bve i,Nat.cast_nonneg (α:=ℝ) (IS.b g B)]
 linarith[s.eKI a.le,f.axe s i a]
lemma b4h:f.V<=(g.a.rootMultiplicity 0:ℝ):=by
 apply f.cap.trans
 split_ifs<;>first |exact le_rfl|positivity
lemma hQl(i:Fin 4):
  3*(∑j∈Finset.range B,p.root m (f.θ i) j)<=2*f.F i+((IS.b g B:ℝ)+2):=by
 let A:=(Finset.range B).biUnion p.S
 by_cases z:A.Nonempty
 ·obtain⟨t,_,best⟩:=Finset.exists_max_image A (fun s=>m.dist s.P (f.θ i)) z
  apply le_trans _ (jml f t i)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Finset.sum_le_sum (fun j c=>p.one m _ t j (fun s d=>best s
   (Finset.mem_biUnion.mpr ⟨j,c,d⟩)))
 have a (j:ℕ)(c:j∈Finset.range B):p.S j=∅:=by
  apply Finset.not_nonempty_iff_eq_empty.mp
  rintro⟨s,d⟩
  exact z ⟨s,Finset.mem_biUnion.mpr ⟨j,c,d⟩⟩
 rw[Finset.sum_eq_zero (fun j c=>by simp[root,a j c])]
 linarith[f.bve i,Nat.cast_nonneg (α:=ℝ) (IS.b g B)]
lemma mMm:
  3*(∑j∈Finset.range B,∑i,p.root m (f.θ i) j)<=2*(∑i,f.F i)+4*(IS.b g B:ℝ)+8:=by
 rw[Finset.sum_comm,Finset.mul_sum (a:=2)]
 have z:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>p.hQl f i)
 rw[Finset.sum_add_distrib,<-Finset.mul_sum,Finset.sum_const] at z
 norm_num at z
 linarith
lemma mMj:
  3*(∑j∈Finset.range B,p.MS f j)<=2*((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ)+4*(IS.b g B:ℝ)+2*(g.a.rootMultiplicity 0:ℝ)+11:=by
 have t:=f.dNH p.hp (p.S 0) (p.row 0).inj
 have h:(∑j∈Finset.range B,if j=0 then (∑s∈p.S 0,(s.m 0:ℝ)*f.V) else 0)<=4*f.V+1:=by
  rw[Finset.sum_ite_eq']
  split_ifs
  ·exact t
  linarith[f.zero]
 rw[Finset.sum_congr (s₂:=Finset.range B) rfl (fun j _=>p.b0u f j),Finset.sum_add_distrib,f.many]
 have u:=p.mMm f
 unfold agj.F at u
 linarith[b4h f]
include f in
lemma liQ[Infinite L]:
  5*(∑j∈Finset.range B,∑s∈p.S j,(s.m j)^2)+upW 0 ((resultant g.f g.h 5 4).rootMultiplicity 0) g.a g.b<=4*(resultant g.f g.h 5 4).rootMultiplicity 0+25:=by
 have c:=p.budget f
 unfold upW
 split_ifs with d
 ·simpa using c
 apply hSf c
 have e:IS.b g B=g.b.rootMultiplicity 0:=by simp[IS.b,aKZ,d]
 rw[<-e]
 have h:=(mul_le_mul_of_nonneg_left (p.total_le f) (show (0:ℝ)<=3 by norm_num)).trans (p.mMj f)
 unfold E at h
 exact_mod_cast h
lemma lh9(e:p.Empty)(d:Oi g.f n)(a:n<=IS.b g B+2)(i:Fin 4):
  3*((∑j∈Finset.range B,p.root m (f.θ i) j)+n*m.depth (f.θ i))<=2*f.F i+((IS.b g B:ℝ)+2):=by
 rcases(m.dzF (f.θ i)).eq_or_lt with z|h
 ·rw[<-z,mul_zero,add_zero];exact p.hQl f i
 have zero (j:ℕ):p.root m (f.θ i) j=0:=by
  apply Finset.sum_eq_zero
  intro s _
  rw[bzZ ((m.epa _ h _ (e s)).trans (by positivity)),mul_zero]
 simp only[zero,Finset.sum_const_zero,zero_add]
 have k:(n:ℝ)*m.depth (f.θ i)<=(IS.b g B:ℝ)+2:=by
  exact(mul_le_of_le_one_right (by positivity) (m.cRF _)).trans (by exact_mod_cast a)
 have c:=(m.edQ _ _ d h).bound (f.fn i)
 unfold agj.F
 linarith[min_le_left (0:ℝ) (m.val (f.θ i))]
lemma lic(e:p.Empty)(d:Oi g.f n)(c:n<=IS.b g B+2):
  3*((∑j∈Finset.range B,∑i,p.root m (f.θ i) j)+n*∑i,m.depth (f.θ i))<=2*(∑i,f.F i)+4*(IS.b g B:ℝ)+8:=by
 rw[Finset.sum_comm,Finset.mul_sum (a:=2),Finset.mul_sum (a:=(n:ℝ)),<-Finset.sum_add_distrib]
 have z:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>p.lh9 f e d c i)
 rw[Finset.sum_add_distrib,<-Finset.mul_sum,Finset.sum_const] at z
 norm_num at z
 linarith[b4h f]
include f in
lemma ljz[Infinite L](e:p.Empty)(r:g.h≠0)(l:Oi g.f n)
  (k:Oi g.h n)(t:n<=5):
  5*((∑j∈Finset.range B,∑s∈p.S j,(s.m j)^2)+n^2)+upW 0 ((resultant g.f g.h 5 4).rootMultiplicity 0) g.a g.b<=4*(resultant g.f g.h 5 4).rootMultiplicity 0+25:=by
 have c:=p.ljy f e r l k t
 unfold upW
 split_ifs with o
 ·simpa using c
 apply hSf c
 have x:IS.b g B=g.b.rootMultiplicity 0:=by simp[IS.b,aKZ,o]
 rw[<-x]
 have H:(3:ℝ)*((∑j∈Finset.range B,p.E j)+(n:ℝ)^2)<=2*((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ)+4*(IS.b g B:ℝ)+2*(g.a.rootMultiplicity 0:ℝ)+11:=by
  have d:=p.erS f e l k
  have h:(∑j∈Finset.range B,if j=0 then (∑s∈p.S 0,(s.m 0:ℝ)*f.V) else 0)+n*f.V<=4*f.V+1:=by
   rw[Finset.sum_ite_eq']
   split_ifs
   ·exact d
   have z:0<=∑s∈p.S 0,(s.m 0:ℝ)*f.V:=Finset.sum_nonneg (fun s _=>mul_nonneg (by positivity) f.zero)
   linarith
  have a:=p.total_le f
  rw[Finset.sum_congr (s₂:=Finset.range B) rfl (fun j _=>p.b0u f j),Finset.sum_add_distrib] at a
  rw[f.many]
  have q:=bGm k 2
  have y:g.h.coeff 2=g.b:=by
   simp only[Nx.h,coeff_add,coeff_C_mul,coeff_X_pow,coeff_C]
   norm_num
  rw[y] at q
  have w:=(aNl o).mp q
  have u:=p.lic f e l (by omega)
  unfold agj.F at u
  have v:=mul_le_mul_of_nonneg_left (f.dzO r k) (show (0:ℝ)<=n by positivity)
  linarith[b4h f]
 unfold E at H
 exact_mod_cast H
end Nx.ah4
namespace Nx
def uct(g:Nx L)(B O:ℕ):Prop:=
 ∀s:g.IS B,s.r<=O\/s.r+IS.b g B<=2*O\/s.d<O
def uzP(g:Nx L):ℕ:=
 if g.b=0 then g.a.rootMultiplicity 0 else min (g.a.rootMultiplicity 0) (g.b.rootMultiplicity 0)
def b3l(g:Nx L)(n B c:ℕ):Prop:=
 c<=upW 0 ((resultant g.f g.h 5 4).rootMultiplicity 0) g.a g.b \/
 (uct g B 0/\n<=2/\c<=4*(resultant g.f g.h 5 4).rootMultiplicity 0) \/
 ∃O:ℕ,n<=O+1/\uct g B O /\
 2*c+20*O+15*uzP g<=3*(resultant g.f g.h 5 4).rootMultiplicity 0+20+(if g.a.rootMultiplicity 0≠1 then 10 else 0)
namespace ah4
variable {g:Nx L}{m:Measure L}{B n bon O:ℕ}(p:ah4 g B)(f:agj g m)
variable (lit:uct g B O)
include lit
omit lit in
lemma hN6(s:uct g B 0):
  (∑j∈Finset.range B,∑t∈p.S j,(t.m j)^2)=0:=by
 apply Finset.sum_eq_zero
 intro j _
 apply Finset.sum_eq_zero
 intro t _
 have h:=s t
 have a:=t.leR (j+1)
 have v:t.m j=0:=by unfold IS.m;omega
 rw[v];decide
lemma jmm(s:g.IS B)(i:Fin 4):
  2*s.kO B (m.dist s.P (f.θ i))<=f.F i+((O:ℝ)+1):=by
 rcases(m.bzX s.P (f.θ i)).eq_or_lt with z|a
 ·rw[<-z,s.dzL];linarith[f.bve i,Nat.cast_nonneg (α:=ℝ) O]
 have v:=f.axe s i a
 rcases lit s with h|h|h
 ·linarith[s.eKK a.le,Nat.cast_le (α:=ℝ) |>.mpr h]
 ·have k:(s.r:ℝ)+(IS.b g B:ℝ)<=2*(O:ℝ):=by exact_mod_cast h
  linarith[s.eKK a.le,s.eKI a.le]
 ·have k:(s.d:ℝ)+1<=(O:ℝ):=by exact_mod_cast Nat.succ_le_of_lt h
  linarith[s.eKJ a.le]
lemma hQm(i:Fin 4):
  2*(∑j∈Finset.range B,p.root m (f.θ i) j)<=f.F i+((O:ℝ)+1):=by
 let A:=(Finset.range B).biUnion p.S
 by_cases z:A.Nonempty
 ·obtain⟨t,_,best⟩:=Finset.exists_max_image A (fun s=>m.dist s.P (f.θ i)) z
  apply le_trans _ (jmm f lit t i)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Finset.sum_le_sum (fun j b=>p.one m _ t j (fun s c=>best s
   (Finset.mem_biUnion.mpr ⟨j,b,c⟩)))
 have a (j:ℕ)(b:j∈Finset.range B):p.S j=∅:=by
  apply Finset.not_nonempty_iff_eq_empty.mp
  rintro⟨s,c⟩
  exact z ⟨s,Finset.mem_biUnion.mpr ⟨j,b,c⟩⟩
 rw[Finset.sum_eq_zero (fun j b=>by simp[root,a j b])]
 linarith[f.bve i,Nat.cast_nonneg (α:=ℝ) O]
lemma lib(e:p.Empty)(b:Oi g.f n)(a:n<=O+1)(i:Fin 4):
  2*((∑j∈Finset.range B,p.root m (f.θ i) j)+n*m.depth (f.θ i))<=f.F i+((O:ℝ)+1):=by
 rcases(m.dzF (f.θ i)).eq_or_lt with z|h
 ·rw[<-z,mul_zero,add_zero];exact p.hQm f lit i
 have zero (j:ℕ):p.root m (f.θ i) j=0:=by
  apply Finset.sum_eq_zero
  intro s _
  rw[bzZ ((m.epa _ h _ (e s)).trans (by positivity)),mul_zero]
 simp only[zero,Finset.sum_const_zero,zero_add]
 have d:(n:ℝ)*m.depth (f.θ i)<=(O:ℝ)+1:=by
  exact(mul_le_of_le_one_right (by positivity) (m.cRF _)).trans (by exact_mod_cast a)
 have c:=(m.edQ _ _ b h).bound (f.fn i)
 unfold agj.F
 linarith[min_le_left (0:ℝ) (m.val (f.θ i))]
lemma lie(e:p.Empty)(c:Oi g.f n)(b:n<=O+1):
  2*((∑j∈Finset.range B,∑i,p.root m (f.θ i) j)+n*∑i,m.depth (f.θ i))<=(∑i,f.F i)+4*(O:ℝ)+4:=by
 rw[Finset.sum_comm,Finset.mul_sum (a:=(n:ℝ)),<-Finset.sum_add_distrib]
 have z:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>p.lib f lit e c b i)
 rw[Finset.sum_add_distrib,<-Finset.mul_sum,Finset.sum_const] at z
 norm_num at z
 linarith[b4h f]
def uvt(g:Nx L):ℕ:=if g.a.rootMultiplicity 0≠1 then 0 else 1
include f
omit lit in
lemma frd:
  (∑t∈p.S 0,(t.m 0:ℝ)*f.V)<=4*f.V+(uvt g:ℝ):=by
 unfold uvt
 split_ifs with d
 ·by_cases c:g.a.rootMultiplicity 0=0
  ·have k:=b4h f
   rw[c,Nat.cast_zero] at k
   have e:=le_antisymm k f.zero
   simp[e]
  have b:1<g.a.rootMultiplicity 0:=by omega
  have h:(∑t∈p.S 0,(t.m 0:ℝ))<=(g.aUM:ℝ):=by
   exact_mod_cast Nx.IS.bOX p.hp (p.S 0) (p.row 0).inj
  rw[<-Finset.sum_mul]
  apply(mul_le_mul_of_nonneg_right h f.zero).trans
  simp[Nx.aUM,b]
 simpa using f.dNH p.hp (p.S 0) (p.row 0).inj
omit lit in
lemma jju(e:p.Empty)(c:Oi g.f n)(d:Oi g.h n):
  (∑s∈p.S 0,(s.m 0:ℝ)*f.V)+(n:ℝ)*f.V<=4*f.V+(uvt g:ℝ):=by
 unfold uvt
 split_ifs with l
 ·by_cases j:g.a.rootMultiplicity 0=0
  ·have k:=b4h f
   rw[j,Nat.cast_zero] at k
   have o:=le_antisymm k f.zero
   simp[o]
  have b:1<g.a.rootMultiplicity 0:=by omega
  have h:(∑s∈p.S 0,(s.m 0:ℝ))+(n:ℝ)<=(g.aUM:ℝ):=by exact_mod_cast p.fTb e c d
  rw[<-Finset.sum_mul,<-add_mul]
  apply(mul_le_mul_of_nonneg_right h f.zero).trans
  simp[Nx.aUM,b]
 simpa using p.erS f e c d
omit lit in
lemma f8D:f.V<=(uzP g:ℝ):=by
 have m:=b4h f
 unfold uzP
 split_ifs with r
 ·exact m
 rw[Nat.cast_min]
 refine le_min m ?_
 by_contra! d
 let n:=g.b.rootMultiplicity 0+1
 have o:jS g.a n:=by
  by_cases p:g.a=0
  ·rw[p];exact dvd_zero _
  apply(aNl p).mpr
  exact Nat.succ_le_of_lt (by exact_mod_cast d.trans_le m)
 have c (P:L[X]):jS (g.h.eval P) n:=by
  by_cases j:g.h.eval P=0
  ·rw[j];exact dvd_zero _
  have e:(g.b.rootMultiplicity 0:ℝ)<((g.h.eval P).rootMultiplicity 0:ℝ):=by
   rw[f.val P j]
   exact d.trans_le (le_add_of_nonneg_right (Finset.sum_nonneg (fun i _=>le_max_left _ _)))
  exact(aNl j).mpr (Nat.succ_le_of_lt (by exact_mod_cast e))
 have k:=c 1
 have l:=c 0
 rw[g.cxw] at k l
 simp only[one_pow,mul_one,zero_pow (by decide:4≠0),zero_pow (by decide:2≠0),mul_zero,zero_add] at k l
 have q:jS g.b n:=by
  unfold jS at *
  convert dvd_sub (dvd_sub k l) o using 1<;>ring
 exact(Nat.not_succ_le_self _) ((aNl r).mp q)
omit lit in
theorem hEE[Infinite L](fit:b3l g n B bon) :
  5*(∑j∈Finset.range B,∑s∈p.S j,(s.m j)^2)+bon<=4*(resultant g.f g.h 5 4).rootMultiplicity 0+25:=by
 rcases fit with QZ|⟨a,b,c⟩|⟨O,no,lit,cost⟩
 ·have:=p.liQ f;omega
 ·rw[p.hN6 a];omega
 have total:2*(∑j∈Finset.range B,∑i,p.root m (f.θ i) j)<=(∑i,f.F i)+4*(O:ℝ)+4:=by
  rw[Finset.sum_comm]
  have z:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>p.hQm f lit i)
  rw[Finset.sum_add_distrib,<-Finset.mul_sum,Finset.sum_const] at z
  norm_num at z
  linarith
 have H:(2:ℝ)*(∑j∈Finset.range B,p.E j)<=((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ)+4*(O:ℝ)+3*(uzP g:ℝ)+4+2*(uvt g:ℝ):=by
  have z:=p.total_le f
  rw[Finset.sum_congr (s₂:=Finset.range B) rfl (fun j _=>p.b0u f j),Finset.sum_add_distrib] at z
  rw[f.many]
  have h:(∑j∈Finset.range B,if j=0 then (∑s∈p.S 0,(s.m 0:ℝ)*f.V) else 0)<=4*f.V+(uvt g:ℝ):=by
   rw[Finset.sum_ite_eq']
   split_ifs
   ·exact p.frd f
   linarith [f.zero,Nat.cast_nonneg (α:=ℝ) (uvt g)]
  unfold agj.F at total
  linarith [f8D f]
 unfold E at H
 have bound:2*(∑j∈Finset.range B,∑s∈p.S j,(s.m j)^2)<=(resultant g.f g.h 5 4).rootMultiplicity 0+4*O+3*uzP g+4+2*uvt g:=by exact_mod_cast H
 unfold uvt at bound
 split_ifs at bound cost<;>omega
omit lit in
lemma ljA[Infinite L](e:p.Empty)(x:g.h≠0)(r:Oi g.f n)
  (w:Oi g.h n)(t:n<=5)(o:b3l g n B bon):
  5*((∑j∈Finset.range B,∑s∈p.S j,(s.m j)^2)+n^2)+bon<=4*(resultant g.f g.h 5 4).rootMultiplicity 0+25:=by
 rcases o with A|⟨a,b,c⟩|⟨O,y,q,l⟩
 ·have:=p.ljz f e x r w t;omega
 ·rw[p.hN6 a];have:=Nat.pow_le_pow_left b 2;omega
 have H:(2:ℝ)*((∑j∈Finset.range B,p.E j)+(n:ℝ)^2)<=((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ)+4*(O:ℝ)+3*(uzP g:ℝ)+4+2*(uvt g:ℝ):=by
  have d:=p.jju f e r w
  have h:(∑j∈Finset.range B,if j=0 then (∑s∈p.S 0,(s.m 0:ℝ)*f.V) else 0)+n*f.V<=4*f.V+(uvt g:ℝ):=by
   rw[Finset.sum_ite_eq']
   split_ifs
   ·exact d
   have z:0<=∑s∈p.S 0,(s.m 0:ℝ)*f.V:=Finset.sum_nonneg (fun s _=>mul_nonneg (by positivity) f.zero)
   linarith
  have a:=p.total_le f
  rw[Finset.sum_congr (s₂:=Finset.range B) rfl (fun j _=>p.b0u f j),Finset.sum_add_distrib] at a
  rw[f.many]
  have u:=p.lie f q e r y
  unfold agj.F at u
  have v:=mul_le_mul_of_nonneg_left (f.dzO x w) (show (0:ℝ)<=n by positivity)
  linarith[f8D f]
 unfold E at H
 have k:2*((∑j∈Finset.range B,∑s∈p.S j,(s.m j)^2)+n^2)<=(resultant g.f g.h 5 4).rootMultiplicity 0+4*O+3*uzP g+4+2*uvt g:=by exact_mod_cast H
 unfold uvt at k
 split_ifs at k l<;>omega
end ah4
end Nx
lemma jT7[Infinite L](g:Nx L)(j:g.asD)(B:ℕ)
  (e:g.a≠0)(k:resultant g.f g.h 5 4≠0){b:ℕ}(c:Nx.b3l g 0 B b):
  ∃d:VU L,5*d.cost+10000^2*b<=10000^2*(4*(resultant g.f g.h 5 4).rootMultiplicity 0+25) /\
   ∀s:g.IS B,d.acw s.P=10000*s.r/\d.count s.P<=s.r:=by
 obtain⟨m,mz⟩:=uqR L
 obtain⟨f⟩:=dhJ g m mz e k
 let p:=g.cBE B j
 refine⟨p.aFJ,?_,fun s=>⟨p.acw s,p.count s⟩⟩
 rw[p.cost,mul_left_comm,<-Nat.mul_add]
 exact Nat.mul_le_mul_left _ (p.hEE f c)
end
section
def uoT(x:L)(R:ℕ)(a b v:L[X]):ℕ:=
 if 25<=R/\v≠0/\v.rootMultiplicity x+2<=b.rootMultiplicity x then
  (5*R-(20*v.rootMultiplicity x+15*a.rootMultiplicity x+50))/2 else 0
lemma ltq(x:L)(R:ℕ)(a b v:L[X]):uoT x R a b v<=5*R:=by
 unfold uoT
 split<;>omega
namespace Nx.ah4
variable {g:Nx L}{m:Measure L}{B n:ℕ}(p:ah4 g B)(f:agj g m)
variable (vn:g.v≠0)(high:g.v.rootMultiplicity 0+2<=g.b.rootMultiplicity 0)
include vn high
lemma lKi(s:g.IS B):s.d<=g.v.rootMultiplicity 0:=by
 let j:=g.v.rootMultiplicity 0
 have c:¬X^(j+1)∣g.v:=by
  simpa only[map_zero,sub_zero] using (rootMultiplicity_le_iff vn 0 j).mp le_rfl
 have h:X^(j+2)∣g.b*s.P:=by
  apply dvd_mul_of_dvd_left
  simpa only[map_zero,sub_zero] using (pow_dvd_pow (X-C (0:L)) high).trans (pow_rootMultiplicity_dvd g.b 0)
 have k:X^(j+1)∣(g.b*s.P).derivative:=by
  obtain⟨q,eq⟩:=h
  rw[eq,derivative_mul,derivative_pow,derivative_X,mul_one]
  apply dvd_add
  ·exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by simp) _) _
  ·exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
 have f:¬X^(j+1)∣g.D s.P:=by
  intro a
  apply c
  simpa only[D,add_sub_cancel_right] using dvd_sub a k
 have e:g.D s.P≠0:=fun z=>f (by rw[z];exact dvd_zero _)
 rw[IS.d,aKZ,ite_eq_right e]
 apply(rootMultiplicity_le_iff e 0 j).mpr
 simpa only[map_zero,sub_zero] using f
lemma i8e(s:g.IS B)(i:Fin 4):
  2*s.kO B (m.dist s.P (f.θ i))<=f.F i+((g.v.rootMultiplicity 0:ℝ)+2):=by
 rcases(m.bzX s.P (f.θ i)).eq_or_lt with z|a
 ·rw[<-z,s.dzL];linarith[f.bve i,Nat.cast_nonneg (α:=ℝ) (g.v.rootMultiplicity 0)]
 have h:(s.d:ℝ)<=g.v.rootMultiplicity 0:=by exact_mod_cast lKi vn high s
 linarith[s.eKJ a.le,f.axe s i a]
lemma mj7(i:Fin 4):
  2*(∑j∈Finset.range B,p.root m (f.θ i) j)<=f.F i+((g.v.rootMultiplicity 0:ℝ)+2):=by
 let A:=(Finset.range B).biUnion p.S
 by_cases z:A.Nonempty
 ·obtain⟨t,_,best⟩:=Finset.exists_max_image A (fun s=>m.dist s.P (f.θ i)) z
  apply le_trans _ (i8e f vn high t i)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Finset.sum_le_sum (fun j b=>p.one m _ t j (fun s c=>best s
   (Finset.mem_biUnion.mpr ⟨j,b,c⟩)))
 have a (j:ℕ)(b:j∈Finset.range B):p.S j=∅:=by
  apply Finset.not_nonempty_iff_eq_empty.mp
  rintro⟨s,c⟩
  exact z ⟨s,Finset.mem_biUnion.mpr ⟨j,b,c⟩⟩
 rw[Finset.sum_eq_zero (fun j b=>by simp[root,a j b])]
 linarith[f.bve i,Nat.cast_nonneg (α:=ℝ) (g.v.rootMultiplicity 0)]
lemma mMh:
  2*(∑j∈Finset.range B,∑i,p.root m (f.θ i) j)<=(∑i,f.F i)+4*(g.v.rootMultiplicity 0:ℝ)+8:=by
 rw[Finset.sum_comm]
 have z:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>p.mj7 f vn high i)
 rw[Finset.sum_add_distrib,<-Finset.mul_sum,Finset.sum_const] at z
 norm_num at z
 linarith
lemma mMk:
  2*(∑j∈Finset.range B,p.MS f j)<=((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ)
   +4*(g.v.rootMultiplicity 0:ℝ)+3*(g.a.rootMultiplicity 0:ℝ)+10:=by
 have t:=f.dNH p.hp (p.S 0) (p.row 0).inj
 have h:(∑j∈Finset.range B,if j=0 then (∑s∈p.S 0,(s.m 0:ℝ)*f.V) else 0)<=4*f.V+1:=by
  rw[Finset.sum_ite_eq']
  split_ifs
  ·exact t
  linarith[f.zero]
 rw[Finset.sum_congr (s₂:=Finset.range B) rfl (fun j _=>p.b0u f j),Finset.sum_add_distrib,f.many]
 have u:=p.mMh f vn high
 unfold agj.F at u
 linarith[b4h f]
omit vn high in
include f in
lemma ljx[Infinite L](EV:25<=(resultant g.f g.h 5 4).rootMultiplicity 0):
  5*(∑j∈Finset.range B,∑s∈p.S j,(s.m j)^2)+uoT 0 ((resultant g.f g.h 5 4).rootMultiplicity 0) g.a g.b g.v<=
   5*(resultant g.f g.h 5 4).rootMultiplicity 0:=by
 unfold uoT
 split
 ·next valid =>
  have c:=(mul_le_mul_of_nonneg_left (p.total_le f) (show (0:ℝ)<=2 by norm_num)).trans
   (p.mMk f valid.2.1 valid.2.2)
  unfold E at c
  have h:2*(∑j∈Finset.range B,∑s∈p.S j,(s.m j)^2)<=(resultant g.f g.h 5 4).rootMultiplicity 0+
    4*g.v.rootMultiplicity 0+3*g.a.rootMultiplicity 0+10:=by exact_mod_cast c
  have:=p.budget f
  omega
 have:=p.budget f
 omega
end Nx.ah4
lemma jbz[Infinite L](g:Nx L)(e:g.asD)(B:ℕ)
  (c:g.a≠0)(j:resultant g.f g.h 5 4≠0)(EV:25<=(resultant g.f g.h 5 4).rootMultiplicity 0):
  ∃d:VU L,d.cost+20000000*uoT 0 ((resultant g.f g.h 5 4).rootMultiplicity 0) g.a g.b g.v<=
    10000^2*(resultant g.f g.h 5 4).rootMultiplicity 0 /\
   ∀s:g.IS B,d.acw s.P=10000*s.r/\d.count s.P<=s.r:=by
 obtain⟨m,mz⟩:=uqR L
 obtain⟨f⟩:=dhJ g m mz c j
 let p:=g.cBE B e
 refine⟨p.aFJ,?_,fun s=>⟨p.acw s,p.count s⟩⟩
 rw[p.cost,show (10000:ℕ)^2=20000000*5 from by decide]
 have:=p.ljx f EV
 omega
end
namespace Nx
section
variable {g:Nx L}{n B:ℕ}(a:Core g n)(p:ah4 g B)
def HO(p:ah4 g B)(n w:ℕ):ℕ:=if [0]∈p.aFJ.keys then w else 10000*n+w
def singleton(L:Type) [Field L](v:ℕ)(h:10000<=v/\5∣v):VU L:=
 ⟨{[0]},fun _=>v,by simp,fun _ _=>h⟩
private lemma f2p(p:ah4 g B)(n w:ℕ)(a:10000<=w/\5∣w):10000<=HO p n w/\5∣HO p n w:=by
 unfold HO
 split_ifs
 ·exact a
 ·exact⟨by omega,dvd_add ⟨2000*n,by ring⟩ a.2⟩
def lI(p:ah4 g B)(n w:ℕ)(a:10000<=w/\5∣w):VU L:=
 p.aFJ.aBR (singleton L (HO p n w) (f2p p n w a))
variable (w:ℕ)(hw:10000<=w/\5∣w)
lemma fQd:[0]∈(lI p n w hw).keys:=
 Finset.mem_union.mpr (Or.inr (Finset.mem_singleton_self _))
include a in
lemma fSB:(lI p n w hw).wt [0]=10000*n+w:=by
 by_cases z:[0]∈p.aFJ.keys
 ·simp[lI,VU.aBR,singleton,HO,z,a.eso p z]
 simp[lI,VU.aBR,singleton,HO,z]
lemma ljp(z:L)(v:[0,z]∈(lI p n w hw).keys):
  [0,z]∈p.aFJ.keys/\(lI p n w hw).wt [0,z]=p.aFJ.wt [0,z]:=by
 have h:[0,z]∈p.aFJ.keys:=by simpa [lI,VU.aBR,singleton] using v
 exact⟨h,by simp[lI,VU.aBR,singleton,h]⟩
include a in
lemma fNK(s:g.IS B):
  (lI p n w hw).acw s.P=10000*s.r+(if s.P.eval 0=0 then w else 0) /\
  (lI p n w hw).count s.P+(if s.P.eval 0=0 then n else 0)<=
   s.r+(if s.P.eval 0=0 then 1 else 0):=by
 have k:=p.count s
 constructor
 ·rw[lI,VU.u49,p.acw]
  simp only[singleton,VU.acw,Finset.sum_singleton,Core.single]
  split_ifs with z
  ·by_cases h:0< n
   ·rw[HO,ite_eq_left (a.head_mem p s z h)]
   unfold HO;split_ifs<;>omega
  rfl
 by_cases v:s.P.eval 0=0
 ·by_cases h:0< n
  ·have b:(lI p n w hw).keys=p.aFJ.keys:=by
    simp[lI,VU.aBR,singleton,a.head_mem p s v h]
   rw[VU.count,b,ite_eq_left v,ite_eq_left v]
   exact a.izv p s v h
  have q:=VU.u48 p.aFJ (singleton L (HO p n w) (f2p p n w hw)) s.P
  simp only[singleton,VU.count,Finset.sum_singleton,Core.single] at q
  rw[lI,ite_eq_left v,ite_eq_left v]
  simp only[VU.count,singleton]
  rw[VU.count] at k
  rw[ite_eq_left v] at q
  omega
 apply le_trans (Nat.add_le_add_right (VU.u48 _ _ _) _)
 simp only[singleton,VU.count,Finset.sum_singleton,Core.single,ite_eq_right v,add_zero]
 exact k
include a in
theorem fNJ[Infinite L](hn:g.h≠0)(m:Measure L)(f:agj g m){bon:ℕ}(permit:b3l g n B bon):
  5*(lI p n w hw).cost+10000^2*bon <=
   10000^2*(4*(resultant g.f g.h 5 4).rootMultiplicity 0+25)+5*(w^2+2*(10000*n*w)):=by
 rw[lI,VU.u7x,p.cost]
 have z:=p.hEE f permit
 simp only[singleton,VU.cost,Finset.sum_singleton]
 by_cases h:[0]∈p.aFJ.keys
 ·rw[ite_eq_left h,a.eso p h,HO,ite_eq_left h]
  linarith
 rw[ite_eq_right h,HO,ite_eq_right h]
 by_cases b:n=0
 ·rw[b];simp;linarith
 have e:p.Empty:=fun s k=>h (a.head_mem p s k (by omega))
 linarith [p.ljA f e hn a.pf a.ph a.top permit]
end
section
variable {g:Nx L}{B:ℕ}(a:Core g 4)
include a in
lemma iBB:
  ∃q:L[X],q≠0/\q.natDegree<=5 /\
   ∀s:g.IS B,s.P.eval 0=0->(X-C (s.P.coeff 1))^(s.m 1+1)∣q:=by
 have t:Oi (aim g.f g.h) 5:=by
  intro i j b
  rw[aim,coeff_add,coeff_C_mul,coeff_add]
  have w:(X*(g.f.coeff j)).coeff i=0:=by
   cases i with
   | zero=>simp
   | succ i=>rw[coeff_X_mul];exact a.pf i j (by omega)
  rw[w,zero_add]
  cases j with
  | zero=>simp
  | succ j=>rw[coeff_X_mul];exact a.ph i j (by omega)
 obtain⟨w,h⟩:=upL _ _ t
 have n:=uxE _ _ _ t (hSN a.pf a.ph a.ex) h
 exact⟨_,n,uzK _ _ _ h,fun s v=>cLB s v (a.first s v) h⟩
def blw(U:Finset L):VU L:=⟨U.image (fun z=>[0,z]),fun _=>10000,by
 intro k a
 obtain⟨z,_,rfl⟩:=Finset.mem_image.mp a
 simp,fun _ _=>⟨by decide,by decide⟩⟩
lemma f3F(P:L[X])(U:Finset L):
  (blw U).acw P=(if P.eval 0=0/\P.coeff 1∈U then 10000 else 0) /\
  (blw U).count P=(if P.eval 0=0/\P.coeff 1∈U then 1 else 0):=by
 have H (z:L):aiG [0,z] P↔P.eval 0=0/\P.coeff 1=z:=by
  rw[us6]
  simp only[aiG,List.length_singleton,Fin.forall_fin_one,Fin.val_zero,u2w,zero_add]
  simp[eq_comm]
 have F:(blw U).keys.filter (fun k=>aiG k P)=if P.eval 0=0/\P.coeff 1∈U then
  {[0,P.coeff 1]} else ∅:=by
  ext k
  rw[Finset.mem_filter]
  constructor
  ·rintro⟨a,matchk⟩
   obtain⟨z,hz,rfl⟩:=Finset.mem_image.mp a
   obtain⟨eq,rfl⟩:=(H _).mp matchk
   rw[ite_eq_left ⟨eq,hz⟩]
   exact Finset.mem_singleton_self _
  ·split_ifs with h
   ·intro a
    obtain rfl:=Finset.mem_singleton.mp a
    exact⟨Finset.mem_image_of_mem _ h.2,(H _).mpr ⟨h.1,rfl⟩⟩
   simp
 rw[VU.acw,VU.count,<-Finset.sum_filter,F,<-Finset.sum_filter,F]
 split_ifs<;>simp[blw]
lemma iIE(d:VU L)(U:Finset L)(w:L->ℕ)
  (e:∀z∈U,(if [0,z]∈d.keys then d.wt [0,z] else 0)=10000*w z)
  (b:(∑z∈U,(w z+1))<=5):
  (d.aBR (blw U)).cost<=d.cost+10000^2*9:=by
 have c:Function.Injective (fun z:L=>[0,z]):=by simp[Function.Injective]
 have first:(blw U).cost=U.card*10000^2:=by
  simp only[VU.cost,blw]
  rw[Finset.sum_const,Finset.card_image_of_injective U c,smul_eq_mul]
 have a:(∑k∈(blw U).keys,if k∈d.keys then d.wt k*(blw U).wt k else 0)=
  10000^2*∑z∈U,w z:=by
  rw[blw,Finset.sum_image c.injOn,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z f
  have h:=e z f
  change (if [0,z]∈d.keys then d.wt [0,z]*10000 else 0)=_
  split_ifs at *<;>omega
 rw[VU.u7x,first,a]
 rw[Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one] at b
 by_cases z:U=∅
 ·simp[z]
 have:=Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr z)
 omega
variable (p:ah4 g B)
include a in
lemma iH7(d:VU L)(b:∀z:L,[0,z]∈d.keys->
  [0,z]∈p.aFJ.keys/\d.wt [0,z]=p.aFJ.wt [0,z]):
  ∃U:Finset L,(∀s:g.IS B,s.P.eval 0=0->s.P.coeff 1∈U) /\
   (d.aBR (blw U)).cost<=d.cost+10000^2*9:=by
 obtain⟨q,qn,hq,h⟩:=iBB (B:=B) a
 let U:=q.roots.toFinset
 let w:L->ℕ:=fun z=>if [0,z]∈d.keys then p.units [0,z] else 0
 have f (z:L)(v:z∈U):(X-C z)^(w z+1)∣q:=by
  unfold w
  split_ifs with j
  ·obtain⟨l,s,hs,k⟩:=p.mem (b z j).1
   have u:l=1:=by simpa using congrArg List.length k
   subst l
   rw[<-k,p.ep4 _ _ hs]
   have m:s.P.eval 0=0/\s.P.coeff 1=z:=by
    simpa [IS.key,List.ofFn_succ,coeff_zero_eq_eval_zero] using k
   rw[<-m.2]
   exact h s m.1
  rw[zero_add,pow_one,dvd_iff_isRoot]
  exact(mem_roots qn).mp (Multiset.mem_toFinset.mp v)
 have o:(∏z∈U,(X-C z)^(w z+1))∣q:=by
  apply Finset.prod_dvd_of_coprime _ f
  intro i _ j _ n
  exact(Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr n))).pow
 have c:=(natDegree_le_of_dvd o qn).trans hq
 rw[natDegree_prod _ _ (fun z _=>pow_ne_zero _ (X_sub_C_ne_zero _))] at c
 simp only[natDegree_pow,natDegree_X_sub_C,mul_one] at c
 refine⟨U,?_,iIE d U w ?_ c⟩
 ·intro s e
  apply Multiset.mem_toFinset.mpr
  rw[mem_roots qn,<-dvd_iff_isRoot]
  exact dvd_trans (dvd_pow_self _ (by omega)) (h s e)
 intro z _
 unfold w
 split_ifs with v
 ·rw[(b z v).2];rfl
 simp
end
section
variable {g:Nx L}
lemma mKk(p:Oi g.f 2)(q:Oi g.h 2)
  (c:¬Oi g.f 3\/¬Oi g.h 3): ¬Oi (aim g.f g.h) 4:=by
 intro o
 have k:(g.f.coeff 0).coeff 2=0:=by
  have r:=o 3 0 (by decide)
  rwa [aim,coeff_add,coeff_C_mul,coeff_X_mul_zero,add_zero,coeff_X_mul] at r
 have l:(g.f.coeff 2).coeff 0=0:=by
  have r:=o 1 2 (by decide)
  have h:g.h.coeff 1=0:=by simp[h,coeff_add,coeff_C_mul_X_pow,coeff_C]
  rwa [aim,coeff_add,coeff_C_mul,coeff_X_mul,h,add_zero,coeff_X_mul] at r
 have a:(g.f.coeff 1).coeff 1=0:=by
  simp[f,coeff_add,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_C,coeff_derivative,one_add_one_eq_two,CharTwo.two_eq_zero]
 have F:Oi g.f 3:=by
  intro i j e
  by_cases v:i+j<2
  ·exact p i j v
  have s:i+j=2:=by omega
  have m:j<=2:=by omega
  interval_cases j<;>norm_num at s<;>try subst i
  all_goals first|assumption| (have d:i=1:=by omega;rw[d];exact a)
 have H:Oi g.h 3:=by
  intro i j e
  have b:=o i (j+1) (by omega)
  rw[aim,coeff_add,coeff_C_mul,coeff_X_mul,coeff_add] at b
  cases i with
  | zero=>simpa using b
  | succ i=>rw[coeff_X_mul,F i (j+1) (by omega),zero_add] at b;exact b
 exact c.elim (fun h=>h F) (fun h=>h H)
variable {B:ℕ}(s:g.IS B)
lemma mF6(b:s.P.eval 0=0)(first:s.m 0=2)
  {w:BiPoly L}(d:afW (aim g.f g.h)=C (X:L[X])^3*w):
  (X-C (s.P.coeff 1))^(s.m 1+1)∣residue w:=by
 obtain⟨r,er⟩:=dtc b
 have c:r.eval 0=s.P.coeff 1:=by rw[er,coeff_X_mul,coeff_zero_eq_eval_zero]
 have u:alo (w.comp (C r+C X*X)) (s.m 1+1):=by
  have H:=hHN s b
  have n:s.M 2+2=3+(s.m 1+1):=by
   have m:=s.step 1
   change s.M 1+s.m 1=s.M 2 at m
   have a:=s.step 0
   rw[s.zero,first,zero_add] at a
   change 2=s.M 1 at a
   omega
  have h:=congrArg (fun z:BiPoly L=>z.comp (C r+C X*X)) d
  change ((aim g.f g.h).comp (C X*X)).comp _=_ at h
  rw[comp_assoc,mul_comp,C_comp,X_comp,mul_comp,pow_comp,C_comp] at h
  rw[er,map_mul,show C (X:L[X])*C r+C X^2*X=C X*(C r+C X*X) by ring,h,n] at H
  rw[alo,pow_add] at H
  exact(mul_dvd_mul_iff_left (pow_ne_zero _ (C_ne_zero.mpr X_ne_zero))).mp H
 have k:r=C (s.P.coeff 1)+X*aSP r:=by rw[<-c];exact cMa r
 have t:alo (afW (tU 0 (s.P.coeff 1) w)) (s.m 1+1):=by
  have a:=u.comp (X-C (aSP r))
  rw[comp_assoc,add_comp,C_comp,mul_comp,C_comp,X_comp] at a
  have j:C r+C X*(X-C (aSP r))=C (C (s.P.coeff 1))+C X*X:=by
   have z:=congrArg (C:L[X]→+*BiPoly L) k
   rw[map_add,map_mul] at z
   rw[z];ring
  rw[j] at a
  have e:compRingHom (C (0:L)+X)=RingHom.id L[X]:=by ext<;>simp
  unfold afW tU
  rw[e,Polynomial.map_id,coe_compRingHom]
  dsimp only
  rw[comp_assoc,add_comp,C_comp,X_comp]
  exact a
 exact fnM _ _ _ t.ord
variable (a:Core g 2)
include a in
lemma mE4:
  ∃q:L[X],q≠0/\q.natDegree<=3 /\
   ∀s:g.IS B,s.P.eval 0=0->(X-C (s.P.coeff 1))^(s.m 1+1)∣q:=by
 have t:Oi (aim g.f g.h) 3:=by
  intro i j b
  rw[aim,coeff_add,coeff_C_mul,coeff_add]
  have w:(X*(g.f.coeff j)).coeff i=0:=by
   cases i with
   | zero=>simp
   | succ i=>rw[coeff_X_mul];exact a.pf i j (by omega)
  rw[w,zero_add]
  cases j with
  | zero=>simp
  | succ j=>rw[coeff_X_mul];exact a.ph i j (by omega)
 obtain⟨w,h⟩:=upL _ _ t
 have n:=uxE _ _ _ t (mKk a.pf a.ph a.ex) h
 refine⟨_,n,?_,fun s v=>mF6 s v (a.first s v) h⟩
 exact uzK _ _ _ h
include a in
lemma hSI(S:Finset (g.IS B))(z:∀s∈S,s.P.eval 0=0)
  (d:Set.InjOn (fun s:g.IS B=>s.key 1) ↑S):
  (∑s∈S,(s.m 1+1))<=3:=by
  obtain⟨q,qn,hq,dvd⟩:=mE4 (B:=B) a
  have f (s t:g.IS B)(c:s∈S)(ht:t∈S)(e:s≠t):
    s.P.coeff 1≠t.P.coeff 1:=by
   intro h
   apply e
   apply d c ht
   simp[IS.key,List.ofFn_succ,coeff_zero_eq_eval_zero,z s c,z t ht,h]
  have n:(∏s∈S,(X-C (s.P.coeff 1))^(s.m 1+1))∣q:=by
   apply Finset.prod_dvd_of_coprime _ (fun s c=>dvd s (z s c))
   intro i k j l e
   exact(Polynomial.isCoprime_X_sub_C_of_isUnit_sub
    (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (f i j k l e)))).pow
  have b:=(natDegree_le_of_dvd n qn).trans hq
  rw[natDegree_prod _ _ (fun z _=>pow_ne_zero _ (X_sub_C_ne_zero _))] at b
  simpa only[natDegree_pow,natDegree_X_sub_C,mul_one] using b
end
end Nx
end
end ProximityPrize.SubmissionBinaryLower.Ew.afk
end
end
set_option maxHeartbeats 2000000
set_option maxRecDepth 14000
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Ew.afk
open Polynomial ubi NQ
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false
namespace Nx
variable {g:Nx L}{B n:ℕ}(a:Core g n)(p:ah4 g B)(w:ℕ)(hw:10000<=w/\5∣w)
 (m:Measure L)(f:agj g m) [Infinite L]
def Ink(g:Nx L)(n B w b:ℕ):Prop:=
 ∃d:VU L,5*d.cost+10000^2*b<=
  10000^2*(4*(resultant g.f g.h 5 4).rootMultiplicity 0+25)+5*(w^2+2*(10000*n*w)) /\
  [0]∈d.keys/\d.wt [0]=10000*n+w /\
  ∀s:g.IS B,d.acw s.P=10000*s.r+(if s.P.eval 0=0 then w else 0) /\
   d.count s.P+(if s.P.eval 0=0 then n else 0)<=s.r+(if s.P.eval 0=0 then 1 else 0)
include a p hw f in
lemma ink(d:g.h≠0){c:ℕ}(b:b3l g n B c):Ink g n B w c:=
 ⟨lI p n w hw,fNJ a p w hw d m f b,fQd p w hw,fSB a p w hw,fNK a p w hw⟩
lemma kkL(t:Core g 4)(o:g.asD)(B:ℕ)(n:g.h≠0)(m:Measure L)(f:agj g m){e:ℕ}(a:b3l g 4 B e):
  ∃d:VU L,5*d.cost+10000^2*e<=10000^2*(4*(resultant g.f g.h 5 4).rootMultiplicity 0+25)+
   5*(30500^2+2*(10000*4*30500))+5*(10000^2*9) /\
   [0]∈d.keys/\d.wt [0]=70500 /\
   ∀s:g.IS B,d.acw s.P=10000*s.r+(if s.P.eval 0=0 then 40500 else 0) /\
    d.count s.P+(if s.P.eval 0=0 then 2 else 0)<=s.r:=by
 let p:=g.cBE B o
 let d:=lI p 4 30500 ⟨by decide,by decide⟩
 obtain⟨U,cover,c⟩:=iH7 t p d (fun z q=>ljp p _ _ z q)
 have j:[0]∈d.keys:=fQd p _ _
 have l:d.wt [0]=70500:=fSB t p _ _
 refine⟨d.aBR (blw U),?_,Finset.mem_union.mpr (Or.inl j),?_,?_⟩
 ·have u:=fNJ t p 30500 (by decide) n m f a
  unfold d at c ⊢
  omega
 ·simp[VU.aBR,j,l,blw]
 intro s
 have b:=fNK t p 30500 (by decide) s
 change d.acw _=_/\d.count _+_<=_ at b
 have k:=VU.u48 d (blw U) s.P
 rw[VU.u49,b.1,(f3F s.P U).1]
 rw[(f3F s.P U).2] at k
 by_cases v:s.P.eval 0=0
 ·simp only[v,true_and,cover s v,ite_true] at b k ⊢
  omega
 simp[v] at b k ⊢
 exact k.trans b.2
end Nx
def tK(d:VU L)(n r e:ℕ):Prop:=
 5*(d.cost+3050000000*(if n=0 then 1 else 0)+1420000000*(if n=1\/n=2 then 1 else 0))+10000^2*(e+(if n=3 then 10 else 0)) <=
 10000^2*(4*r+45+21*(if n<=2 then 1 else 0))+5*(3870250000+3229750000*(if n=5 then 1 else 0))
lemma hZe{e:ℕ}(d:VU L)(n r:ℕ)(a:n<=3)
  (b:5*d.cost+10000^2*e<=10000^2*(4*r+25)+5*(40500^2+2*(10000*n*40500))):tK d n r e:=by
 interval_cases n<;>norm_num[tK] at *<;>omega
lemma lXT(b q y r:ℕ)(v:q^2+8*b*q+5*b^2=y):
 b^2*(4*r+25)+5*(q^2+2*(b*4*q))+5*(b^2*9)=
 b^2*(4*r+45)+5*y:=by rw[<-v];ring
lemma jmY{e:ℕ}(d:VU L)(r:ℕ)
  (b:5*d.cost+10000^2*e<=10000^2*(4*r+25)+5*(30500^2+2*(10000*4*30500))+5*(10000^2*9)):
  tK d 4 r e:=by
 simp only[tK,show ¬(4:ℕ)=3 by decide,show ¬(4:ℕ)=0 by decide,show ¬((4:ℕ)=1\/4=2) by decide,show ¬(4:ℕ)<=2 by decide,
  ite_false,mul_zero,add_zero]
 apply le_trans b
 rw[ite_eq_right (by decide:(4:ℕ)≠5),mul_zero,add_zero]
 exact(lXT 10000 30500 3870250000 r (by decide)).le
lemma jmZ{e:ℕ}(d:VU L)(r:ℕ)
  (b:5*d.cost+10000^2*e<=10000^2*(4*r+25)+5*(50000^2+2*(10000*5*50000))):
  tK d 5 r e:=by
 simp only[tK,show ¬(5:ℕ)=0 by decide,show ¬((5:ℕ)=1\/5=2) by decide,show ¬(5:ℕ)<=2 by decide,
  ite_false,mul_zero,add_zero]
 apply le_trans b
 apply le_of_eq
 norm_num
 ring
lemma gOt(n t r:ℕ)(v:Prop) [Decidable v](l:n<=3\/n=5)
  (b:t+(if v then n else 0)<=r+(if v then 1 else 0)):
  t+(if v then 2 else 0)<=r+(if n<=2 then 4 else 0):=by
 split_ifs at *<;>omega
lemma Nx.k2p[Infinite L](g:Nx L)(n B:ℕ)(a:g.Core n)(y:g.asD)(C:g.a≠0)
  (A:resultant g.f g.h 5 4≠0){o:ℕ}(b:Nx.b3l g n B o):
  ∃d:VU L,tK d n ((resultant g.f g.h 5 4).rootMultiplicity 0) (o) /\
   (3<=n->n<=4->[0]∈d.keys/\d.wt [0]=70500) /\
   (n=5->[0]∈d.keys/\d.wt [0]=100000) /\
   (1<=n->n<=2->[0]∈d.keys/\58000<=d.wt [0]) /\
   ∀s:g.IS B,d.acw s.P=10000*s.r+(if s.P.eval 0=0 then (if n=5 then 50000 else if n=1 then 48000 else 40500) else 0) /\
    d.count s.P+(if s.P.eval 0=0 then 2 else 0)<=s.r+(if n<=2 then 4 else 0):=by
 obtain⟨m,mz⟩:=uqR L
 obtain⟨f⟩:=dhJ g m mz C A
 have q:g.h≠0:=by intro z;apply A;rw[z,resultant_zero_right];simp
 let p:=g.cBE B y
 by_cases e:n=4
 ·subst n
  obtain⟨d,c,k,w,j⟩:=kkL a y B q m f b
  refine⟨d,?_,fun _ _=>⟨k,w⟩,fun h=>False.elim ((by decide:(4:ℕ)≠5) h),fun _ h=>False.elim ((by decide:¬(4:ℕ)<=2) h),?_⟩
  ·exact jmY d _ c
  intro s
  simpa using j s
 by_cases h:n=5
 ·subst n
  obtain⟨d,c,k,w,j⟩:=ink a p 50000 ⟨by decide,by decide⟩ m f q b
  refine⟨d,?_,fun _ l=>False.elim ((by decide:¬(5:ℕ)<=4) l),fun _=>⟨k,w⟩,fun _ l=>False.elim ((by decide:¬(5:ℕ)<=2) l),?_⟩
  ·exact jmZ d _ c
  intro s
  obtain⟨v,u⟩:=j s
  exact⟨v,gOt 5 _ _ _ (Or.inr rfl) u⟩
 by_cases h1:n=1
 ·subst n
  obtain⟨d,c,k,w,j⟩:=ink a p 48000 ⟨by decide,by decide⟩ m f q b
  refine⟨d,?_,by intro h;omega,by intro h;omega,fun _ _=>⟨k,by omega⟩,?_⟩
  ·norm_num [tK] at c ⊢
   omega
  intro s
  obtain⟨v,u⟩:=j s
  exact⟨v,gOt 1 _ _ _ (Or.inl (by omega)) u⟩
 obtain⟨d,c,k,w,j⟩:=ink a p 40500 ⟨by decide,by decide⟩ m f q b
 have top:=a.top
 refine⟨d,?_,?_,fun x=>False.elim (h x),fun t _=>⟨k,by omega⟩,?_⟩
 ·exact hZe d n _ (by omega) c
 ·intro l D
  have e:n=3:=by omega
  rw[e] at w
  exact⟨k,w⟩
 intro s
 obtain⟨v,u⟩:=j s
 rw[ite_eq_right h,ite_eq_right h1]
 exact⟨v,gOt _ _ _ _ (Or.inl (by omega)) u⟩
end ProximityPrize.SubmissionBinaryLower.Ew.afk
end
end UnitFourthJetMint49
