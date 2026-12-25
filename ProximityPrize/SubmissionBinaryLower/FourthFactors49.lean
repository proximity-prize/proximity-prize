import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.Algebraic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Basic.Real.Basic
import ProximityPrize.SubmissionBinaryLower.TipBranch60
import Mathlib.Tactic.ComputeDegree
set_option linter.all false










set_option Elab.async false
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
open Polynomial
local notation (priority := high) "X" => Polynomial.X
abbrev Ext (L:Type) [Field L]:=AlgebraicClosure (FractionRing L[X])
def emb (L:Type) [Field L]:L[X] →+* Ext L:=
 (algebraMap (FractionRing L[X]) (Ext L)).comp (algebraMap L[X] (FractionRing L[X]))
structure Measure (L:Type) [Field L] where
 val:Ext L→ℝ
 prod: ∀ {u v:Ext L},u≠0→v≠0→val (u*v)=val u+val v
 add: ∀ {u v:Ext L} {s:ℝ},(u=0∨s≤val u)→(v=0∨s≤val v) →
  (u+v=0∨s≤val (u+v))
 pol: ∀ {p:L[X]},p≠0→val (emb L p)=(p.rootMultiplicity 0:ℝ)
private theorem emb_inj (L:Type) [Field L]:Function.Injective (emb L):=
 (algebraMap (FractionRing L[X]) (Ext L)).injective.comp
  (IsFractionRing.injective L[X] (FractionRing L[X]))
private theorem valuation_of_X (L:Type) [Field L]:
  ∃ B:ValuationSubring (Ext L),B.valuation (emb L X)<1 ∧
   ∀ p:L[X],B.valuation (emb L p)≤1:=by
 let f:=(emb L).rangeRestrict
 have hn: ¬ IsUnit (f X):=by
  intro h
  obtain ⟨y,hy⟩:=isUnit_iff_exists_inv.mp h
  obtain ⟨p,rfl⟩:=(emb L).rangeRestrict_surjective y
  apply not_isUnit_X (R:=L)
  refine isUnit_iff_exists_inv.mpr ⟨p,emb_inj L ?_⟩
  rw[map_mul,map_one]
  exact congrArg Subtype.val hy
 let I:=Ideal.span ({f X}:Set (emb L).range)
 obtain ⟨B,hA,hB⟩:=I.image_subset_nonunits_valuationSubring (Ideal.span_singleton_ne_top hn)
 refine ⟨B,(B.mem_nonunits_iff).mp (hB ⟨f X,Ideal.subset_span (by simp),rfl⟩), ?_⟩
 exact fun p=> (B.valuation_le_one_iff _).mpr (hA ⟨p,rfl⟩)
section
variable {L:Type} [Field L] {Γ:Type*} [LinearOrderedCommGroupWithZero Γ]
variable (v:Valuation (Ext L) Γ)
private theorem valuation_of_poly (h:v (emb L X)<1)
  (bd: ∀ p:L[X],v (emb L p)≤1) (p:L[X]) (hp:p≠0):
  v (emb L p)=v (emb L X)^p.rootMultiplicity 0:=by
 obtain ⟨q,e,nd⟩:=p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp 0
 rw[map_zero,sub_zero] at e nd
 have hn:q.coeff 0≠0:=mt X_dvd_iff.mpr nd
 have hc:v (emb L (C (q.coeff 0)))=1:=by
  refine le_antisymm (bd _) ?_
  have f:=mul_le_mul_of_nonneg_left (bd (C (q.coeff 0)⁻¹))
   (show 0≤v (emb L (C (q.coeff 0))) from zero_le)
  rw[← map_mul,← map_mul,← map_mul,mul_inv_cancel₀ hn,
   map_one,map_one,map_one,mul_one] at f
  exact f
 have hq:v (emb L q)=1:=by
  apply Eq.trans _ hc
  apply v.map_eq_of_sub_lt
  rw[hc,← map_sub]
  obtain ⟨r,hr⟩:=X_dvd_sub_C (p:=q)
  rw[hr,map_mul,map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (bd r)) h
 calc
  v (emb L p)
  _=v (emb L (X^(p.rootMultiplicity 0)*q)):=congrArg (fun p=> v (emb L p)) e
  _=_:=by rw[map_mul,map_pow,map_mul,map_pow,hq,mul_one]
end
private def Represents {Γ:Type*} [LinearOrderedCommGroupWithZero Γ] (g u:Γ) (r:ℝ):Prop:=
 ∃ (m:ℕ) (z:ℤ),0 < m∧u^m=g^z∧r*m=z
section
variable {Γ:Type*} [LinearOrderedCommGroupWithZero Γ]
variable {g u v:Γ} {r s:ℝ}
private theorem Represents.compare (hg:0<g) (ht:g<1)
  (hu:Represents g u r) (hv:Represents g v s) (h:u≤v):s≤r:=by
 obtain ⟨m,z,hm,hu,hr⟩:=hu
 obtain ⟨n,w,hn,hv,hs⟩:=hv
 have hp:g^(z*n)≤g^(w*m):=by
  rw[zpow_mul,zpow_mul,zpow_natCast,zpow_natCast,← hu,← hv,
   ← pow_mul,← pow_mul,Nat.mul_comm n m]
  exact pow_le_pow_left₀ zero_le h _
 have hz:(w:ℝ)*m≤(z:ℝ)*n:=by
  exact_mod_cast (zpow_le_zpow_iff_right_of_lt_one₀ hg ht).mp hp
 apply le_of_mul_le_mul_right _ (show (0:ℝ) < m*(n:ℝ) by positivity)
 rw[← hs,← hr] at hz
 linarith
private theorem Represents.product (hg:0<g)
  (hu:Represents g u r) (hv:Represents g v s):Represents g (u*v) (r+s):=by
 obtain ⟨m,z,hm,hu,hr⟩:=hu
 obtain ⟨n,w,hn,hv,hs⟩:=hv
 refine ⟨m*n,z*n+w*m,Nat.mul_pos hm hn,?_,?_⟩
 ·rw[mul_pow,zpow_add₀ hg.ne',zpow_mul,zpow_mul,zpow_natCast,
   zpow_natCast,← hu,← hv,← pow_mul,← pow_mul,Nat.mul_comm n m]
 ·push_cast
  rw[← hr,← hs]
  ring
end
section
variable {L:Type} [Field L] {Γ:Type*} [LinearOrderedCommGroupWithZero Γ]
variable (v:Valuation (Ext L) Γ)
private theorem valuation_fraction (h:v (emb L X)<1)
  (bd: ∀ p:L[X],v (emb L p)≤1) (u:Ext L) (hu:u≠0):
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
 refine ⟨(z:ℝ)/m,m,z,hm, ?_,div_mul_cancel₀ _ (by positivity)⟩
 rw[hv,map_div₀,map_div₀]
 change v (emb L p)/v (emb L q)=_^((p.rootMultiplicity 0:ℤ)-q.rootMultiplicity 0)
 rw[zpow_sub₀,zpow_natCast,zpow_natCast,valuation_of_poly v h bd p pq,
  valuation_of_poly v h bd q qq]
 apply (v.ne_zero_iff).mpr
 intro hx
 exact X_ne_zero (emb_inj L (hx.trans (map_zero _).symm))
end
theorem measure_exists (L:Type) [Field L] [CharP L 2]:Nonempty (Measure L):=by
 classical
 obtain ⟨B,h,bd⟩:=valuation_of_X L
 let v:=B.valuation
 let g:=v (emb L X)
 have hg:0<g:=by
  refine pos_of_ne_zero ((v.ne_zero_iff).mpr ?_)
  intro hx
  exact X_ne_zero (emb_inj L (hx.trans (map_zero _).symm))
 have spec: ∀ u:Ext L,∃ r:ℝ,u≠0→Represents g (v u) r:=by
  intro u
  by_cases hn:u≠0
  ·obtain ⟨r,hr⟩:=valuation_fraction v h bd u hn
   exact ⟨r,fun _=> hr⟩
  ·exact ⟨0,fun h=> False.elim (hn h)⟩
 choose ord ho using spec
 have uniq {u:Ext L} {a:ℝ} (hu:u≠0) (ha:Represents g (v u) a):ord u=a:=
  le_antisymm (Represents.compare hg h ha (ho u hu) le_rfl)
   (Represents.compare hg h (ho u hu) ha le_rfl)
 refine ⟨⟨ord, ?_, ?_, ?_⟩⟩
 ·intro u z hu hz
  refine uniq (mul_ne_zero hu hz) ?_
  rw[map_mul]
  exact Represents.product hg (ho u hu) (ho z hz)
 ·intro u z s hu hz
  rcases hu with rfl | hu
  ·simpa only [zero_add] using hz
  rcases hz with rfl | hz
  ·simp only[add_zero]
   exact Or.inr hu
  by_cases hz0:z=0
  ·rw[hz0,add_zero]
   exact Or.inr hu
  by_cases hu0:u=0
  ·rw[hu0,zero_add]
   exact Or.inr hz
  by_cases he:u+z=0
  ·exact Or.inl he
  right
  rcases v.map_add' u z with hw|hw
  ·exact le_trans hu (Represents.compare hg h (ho _ he) (ho _ hu0) hw)
  ·exact le_trans hz (Represents.compare hg h (ho _ he) (ho _ hz0) hw)
 ·intro p hp
  apply uniq
  ·intro he
   exact hp (emb_inj L (he.trans (map_zero _).symm))
  refine ⟨1,p.rootMultiplicity 0,one_pos,?_,?_⟩
  ·rw[pow_one,zpow_natCast]
   exact valuation_of_poly v h bd p hp
  ·simp
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
end
section
set_option maxHeartbeats 2800000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
open Polynomial B6401ContactKerD B6401KerDOrders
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
def h:BiPoly L:=C g.a*X^4+C g.b*X^2+C g.c
def f:BiPoly L:=C g.a.derivative*X^5+C g.u*X^4+C g.b.derivative*X^3+
 C g.v*X^2+C g.c.derivative*X+C g.w
def E (p:L[X]):=g.u+(g.a*p).derivative
def D (p:L[X]):=g.v+(g.b*p).derivative
theorem h_add (p z:L[X]):
  g.h.eval (p+z)=g.h.eval p+g.a*z^4+g.b*z^2:=by
 simp only[h,eval_add,eval_mul,eval_pow,eval_X,eval_C,CharTwo.add_sq]
 rw[show (p+z)^4=p^4+z^4 from add_pow_char_pow p z 2 2];ring
theorem h_eval (p:L[X]):g.h.eval p=g.a*p^4+g.b*p^2+g.c:=by simp[h]
theorem f_eval (p:L[X]):g.f.eval p=g.a.derivative*p^5+g.u*p^4+g.b.derivative*p^3+
  g.v*p^2+g.c.derivative*p+g.w:=by simp[f]
theorem f_shift (p z:L[X]) (eq:g.f.eval p=g.h.eval p*p.derivative):
  g.f.eval (p+z)+g.h.eval (p+z)*p.derivative =
  (g.h.eval p).derivative*z+g.D p*z^2+g.b.derivative*z^3+g.E p*z^4+g.a.derivative*z^5:=by
 have two:(p+z)^2=p^2+z^2:=CharTwo.add_sq p z
 have four:(p+z)^4=p^4+z^4:=by
  rw[show 4=2*2 by decide,pow_mul,two,CharTwo.add_sq,←pow_mul,←pow_mul]
 have third:(p+z)^3=(p^2+z^2)*(p+z):=by rw[←two];ring
 have fifth:(p+z)^5=(p^4+z^4)*(p+z):=by rw[←four];ring
 have pp:(p^2).derivative=0:=by simp[pow_two,CharTwo.add_self_eq_zero,mul_comm]
 have p4:(p^4).derivative=0:=by rw[show 4=2*2 by decide,pow_mul];simp[pow_two,CharTwo.add_self_eq_zero,mul_comm]
 have h0:g.f.eval p+g.h.eval p*p.derivative=0:=by rw[eq,CharTwo.add_self_eq_zero]
 rw[g.h_add,g.f_eval,fifth,four,third,two]
 rw[g.f_eval,g.h_eval] at h0
 simp only[g.h_eval,derivative_add,derivative_mul,p4,pp,D,E]
 linear_combination h0
structure Sect (B:ℕ) where
 P:L[X]
 good:g.h.eval P≠0
 eq:g.f.eval P=g.h.eval P*P.derivative
 cap:rootMultiplicity 0 (g.h.eval P)≤ B
end Curve
def ordB (B:ℕ) (p:L[X]):ℕ:=if p=0 then B else rootMultiplicity 0 p
def cut (p:L[X]) (k:ℕ):=(X:L[X])^k∣p
theorem cut_ord {p:L[X]} {n:ℕ} (pn:p≠0):cut p n↔n≤ rootMultiplicity 0 p:=by
 rw[le_rootMultiplicity_iff pn,C_0,sub_zero];rfl
theorem cut.toOrd {p:L[X]} {n B:ℕ} (h:cut p n) (le:n≤ B):n≤ ordB B p:=by
 unfold ordB
 split_ifs with z
 ·exact le
 exact (cut_ord z).mp h
theorem cut.down {p:L[X]} {n m:ℕ} (h:cut p n) (le:m≤ n):cut p m:=
 dvd_trans (pow_dvd_pow _ le) h
theorem cutB (p:L[X]) (B:ℕ):cut p (ordB B p):=by
 unfold ordB;split_ifs with z
 ·rw[z];exact dvd_zero _
 exact (cut_ord z).mpr le_rfl
theorem cut.mul {p q:L[X]} {n m:ℕ} (h:cut p n) (k:cut q m):cut (p*q) (n+m):=by
 unfold cut;rw[pow_add];exact mul_dvd_mul h k
theorem cut.pow {p:L[X]} {n:ℕ} (h:cut p n) (m:ℕ):cut (p^m) (m*n):=by
 unfold cut;rw[Nat.mul_comm,pow_mul];exact pow_dvd_pow_of_dvd h m
theorem cut.add {p q:L[X]} {n:ℕ} (h:cut p n) (k:cut q n):cut (p+q) n:=dvd_add h k
theorem cut.deriv {p:L[X]} {n:ℕ} (h:cut p n):cut p.derivative (n-1):=by
 obtain ⟨q,rfl⟩:=h
 rw[derivative_mul,derivative_X_pow]
 exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)
end
section
set_option linter.unusedSectionVars false
namespace Curve
variable {g:Curve L} {B:ℕ}
namespace Sect
section
def r (s:g.Sect B):ℕ:=rootMultiplicity 0 (g.h.eval s.P)
def a (g:Curve L) (B:ℕ):ℕ:=ordB B g.a
def b (g:Curve L) (B:ℕ):ℕ:=ordB B g.b
def d (s:g.Sect B):ℕ:=ordB B (g.D s.P)
def e (s:g.Sect B):ℕ:=ordB B (g.E s.P)
def M (s:g.Sect B) (j:ℕ):ℕ:=if j=0 then 0 else
 min s.r (min (a g B+4*j) (min (b g B+2*j) (min (s.e+3*j+1) (s.d+j+1))))
def m (s:g.Sect B) (j:ℕ):ℕ:=s.M (j+1)-s.M j
variable (s:g.Sect B)
@[simp] theorem zero:s.M 0=0:=by simp[M]
theorem rc:s.r≤ B:=s.cap
theorem leR (j:ℕ):s.M j≤ s.r:=by unfold M;split_ifs<;>omega
theorem ca (j:ℕ):s.M j≤ a g B+4*j:=by unfold M;split_ifs<;>omega
theorem cb (j:ℕ):s.M j≤ b g B+2*j:=by unfold M;split_ifs<;>omega
theorem ce (j:ℕ):s.M j≤ s.e+3*j+1:=by unfold M;split_ifs<;>omega
theorem cd (j:ℕ):s.M j≤ s.d+j+1:=by unfold M;split_ifs<;>omega
theorem mono (j:ℕ):s.M j≤ s.M (j+1):=by
 simp only[M,Nat.succ_ne_zero,ite_false]
 split<;>omega
theorem step (j:ℕ):s.M j+s.m j=s.M (j+1):=Nat.add_sub_of_le (s.mono j)
theorem full:s.M B=s.r:=by
 have:=s.rc;unfold M;split_ifs<;>omega
theorem conc (j:ℕ) (jp:0< j):s.m j≤ s.m (j-1):=by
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
 have h0:s.M j=min s.r (min (Sect.a g B+4*j) (min (Sect.b g B+2*j) (min (s.e+3*j+1) (s.d+j+1)))):=ite_eq_right (by omega)
 omega
theorem cutR:cut (g.h.eval s.P) s.r:=(cut_ord s.good).mpr le_rfl
theorem same_le (t:g.Sect B) (j:ℕ) (share:cut (s.P+t.P) j):s.M j≤ t.M j:=by
 by_cases z:j=0
 ·simp[z]
 have aa:=s.ca j
 have bb:=s.cb j
 have rr:=s.leR j
 have top:=s.rc
 have dp:=s.cd j
 have ep:=s.ce j
 have a0:cut g.a (a g B):=cutB _ _
 have b0:cut g.b (b g B):=cutB _ _
 have T:=s.cutR.down rr
 have R:=((T.add ((a0.mul (share.pow 4)).down aa)).add ((b0.mul (share.pow 2)).down bb))
 rw[←g.h_add,←add_assoc,CharTwo.add_self_eq_zero,zero_add] at R
 have R0:s.M j≤ t.r:=(cut_ord t.good).mp R
 have E:cut (g.E s.P+g.E t.P) (a g B+j-1):=by
  convert (a0.mul share).deriv using 1
  unfold E;rw[add_add_add_comm,CharTwo.add_self_eq_zero,zero_add,←derivative_add,←mul_add]
 have D:cut (g.D s.P+g.D t.P) (b g B+j-1):=by
  convert (b0.mul share).deriv using 1
  unfold D;rw[add_add_add_comm,CharTwo.add_self_eq_zero,zero_add,←derivative_add,←mul_add]
 have EE:=((cutB _ B).down (show s.M j-(3*j+1)≤ s.e by omega)).add (E.down (by omega))
 have DD:=((cutB _ B).down (show s.M j-(j+1)≤ s.d by omega)).add (D.down (by omega))
 rw[←add_assoc,CharTwo.add_self_eq_zero,zero_add] at EE DD
 have E0:s.M j-(3*j+1)≤ t.e:=EE.toOrd (by omega)
 have D0:s.M j-(j+1)≤ t.d:=DD.toOrd (by omega)
 conv_rhs=> unfold M;rw[ite_eq_right z]
 omega
theorem same (t:g.Sect B) (j:ℕ) (share:cut (s.P+t.P) j):s.M j=t.M j:=
 le_antisymm (s.same_le t j share) (t.same_le s j (by rwa[add_comm]))
end
section
variable (s:g.Sect B)
theorem shift_h:
  g.h.comp (C s.P+X)=C (g.h.eval s.P)+C g.a*X^4+C g.b*X^2:=by
 apply Polynomial.funext;intro z
 simp only[eval_comp,eval_add,eval_C,eval_X,eval_mul,eval_pow,g.h_add]
theorem shift_f:
  g.f.comp (C s.P+X)+g.h.comp (C s.P+X)*C s.P.derivative=
   C (g.h.eval s.P).derivative*X+C (g.D s.P)*X^2+C g.b.derivative*X^3+
   C (g.E s.P)*X^4+C g.a.derivative*X^5:=by
 apply Polynomial.funext;intro z
 simp only[eval_comp,eval_add,eval_C,eval_X,eval_mul,eval_pow]
 exact g.f_shift s.P z s.eq
private theorem residue_eq (p:BiPoly L) (y:L[X]):
  residue (p.comp (C y+X))=taylor (y.eval 0) (residue p):=by
 simp only[residue,Polynomial.map_comp,Polynomial.map_add,Polynomial.map_X,Polynomial.map_C,
  coe_evalRingHom,taylor_apply,add_comm]
private theorem at_zero {p:L[X]} {n j r:ℕ} (h:cut p n) (le:r≤ n+j):
  (X:L[X])^r∣C (p.eval 0)*X^j:=by
 by_cases z:r≤ j
 ·exact dvd_mul_of_dvd_right (pow_dvd_pow _ z) _
 have q:cut p 1:=h.down (by omega)
 have e:p.eval 0=0:=by
  obtain ⟨a,h⟩:=q
  rw[h,eval_mul,eval_pow,eval_X,pow_one,zero_mul]
 simp[e]
theorem first_h:(X-C (s.P.eval 0))^s.m 0∣residue g.h:=by
 have r:=s.leR 1;have a0:=s.ca 1;have b0:=s.cb 1
 have h0:s.m 0=s.M 1:=by simp[m]
 rw[h0,←taylor_power_dvd,←residue_eq,s.shift_h]
 simp only[residue,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
  Polynomial.map_X,Polynomial.map_C,coe_evalRingHom]
 refine dvd_add (dvd_add ?_ (at_zero (cutB _ B) (by change s.M 1≤ a g B+4;omega)))
  (at_zero (cutB _ B) (by change s.M 1≤ b g B+2;omega))
 simpa using at_zero (j:=0) s.cutR (by simpa using r)
theorem first_f:(X-C (s.P.eval 0))^s.m 0∣residue g.f:=by
 have r:=s.leR 1;have a0:=s.ca 1;have b0:=s.cb 1;have e0:=s.ce 1;have d0:=s.cd 1
 have h0:s.m 0=s.M 1:=by simp[m]
 have z:=s.first_h
 rw[h0,←taylor_power_dvd,←residue_eq] at z ⊢
 suffices v:(X:L[X])^s.M 1∣residue (g.f.comp (C s.P+X)+g.h.comp (C s.P+X)*C s.P.derivative) by
  rw[residue,Polynomial.map_add,Polynomial.map_mul] at v
  exact (dvd_add_left (dvd_mul_of_dvd_left z _)).mp v
 rw[s.shift_f]
 simp only[residue,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
  Polynomial.map_X,Polynomial.map_C,coe_evalRingHom]
 apply dvd_add
 ·apply dvd_add
  ·apply dvd_add
   ·apply dvd_add
    ·simpa only [pow_one] using at_zero (j:=1) (r:=s.M 1) s.cutR.deriv (by omega)
    ·exact at_zero (cutB _ B) (by change s.M 1≤ s.d+2;omega)
   ·exact at_zero (cutB _ B).deriv (by change s.M 1≤ b g B-1+3;omega)
  ·exact at_zero (cutB _ B) (by change s.M 1≤ s.e+4;omega)
 ·exact at_zero (cutB _ B).deriv (by change s.M 1≤ a g B-1+5;omega)
end
end Sect
end Curve
end
section
set_option linter.unusedSectionVars false
section
theorem cut.flip {p q:L[X]} {n:ℕ} (h:cut (p+q) n):cut p n↔cut q n:=by
 constructor
 ·intro hp
  simpa [←add_assoc,CharTwo.add_self_eq_zero] using hp.add h
 ·intro hq
  simpa [add_assoc,CharTwo.add_self_eq_zero] using h.add hq
structure Exact (p:L[X]) (k:ℕ):Prop where
 low:cut p k
 strict: ¬cut p (k+1)
theorem Exact.ne {p:L[X]} {k:ℕ} (h:Exact p k):p≠0:=by
 intro z;exact h.strict (z ▸ (dvd_zero ((X:L[X])^(k+1))))
theorem Exact.order {p:L[X]} {k:ℕ} (h:Exact p k):rootMultiplicity 0 p=k:=by
 have lo:=(cut_ord h.ne).mp h.low
 have hi:=mt (cut_ord h.ne).mpr h.strict
 omega
theorem Exact.lo {p q:L[X]} {j m k B:ℕ} (h:Exact p j) (c:cut (q*p^m) k)
  (kb:k≤ B+m*j):k≤ ordB B q+m*j:=by
 by_cases z:q=0
 ·simpa [ordB,z] using kb
 have R:=(cut_ord (mul_ne_zero z (pow_ne_zero m h.ne))).mp c
 have pw (l:ℕ):rootMultiplicity 0 (p^l)=l*j:=by
  induction l with
  | zero=>simp
  | succ n ih=>
   rw[pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n h.ne) h.ne),ih,h.order,Nat.succ_mul]
 rw[rootMultiplicity_mul (mul_ne_zero z (pow_ne_zero m h.ne)),pw] at R
 rwa [ordB,ite_eq_right z]
theorem Exact.crit {p q:L[X]} {j m k B:ℕ} (h:Exact p j) (kb:k≤ B+m*j):
  cut (q*p^m) k↔k≤ ordB B q+m*j:=
 ⟨fun c=>h.lo c kb,fun le=>((cutB q B).mul (h.low.pow m)).down le⟩
theorem Exact.branch {p q u v:L[X]} {j k B:ℕ} (h:Exact u j) (g:Exact v j)
  (sum:Exact (u+v) j) (kb:k≤ B+2*j)
  (a:cut (p*u^4+q*u^2) k) (b:cut (p*v^4+q*v^2) k):k≤ ordB B p+4*j:=by
 have kill:cut (p*(u+v)^2) (k-2*j):=by
  have af:cut ((p*u^2+q)*u^2) k:=by convert a using 1;ring
  have bf:cut ((p*v^2+q)*v^2) k:=by convert b using 1;ring
  have aa:=(cutB (p*u^2+q) B).down (show k-2*j≤ ordB B (p*u^2+q) by
   have:=h.lo af kb;omega)
  have bb:=(cutB (p*v^2+q) B).down (show k-2*j≤ ordB B (p*v^2+q) by
   have:=g.lo bf kb;omega)
  rw[CharTwo.add_sq,mul_add]
  simpa [add_add_add_comm (p*u^2) q _ q,CharTwo.add_self_eq_zero] using aa.add bb
 have:=sum.lo kill (show k-2*j≤ B+2*j by omega)
 omega
namespace Curve.Sect
variable {g:Curve L} {B:ℕ}
variable (s t:g.Sect B) {j:ℕ} (same:Exact (s.P+t.P) j)
  (hs:0< s.m j) (ht:0< t.m j)
include same hs ht
theorem hsquare:cut (g.a*(s.P+t.P)^4+g.b*(s.P+t.P)^2) (s.M j+1):=by
 have H:s.M j=t.M j:=s.same t j same.low
 have s0:=s.step j;have t0:=t.step j;have s1:=s.leR (j+1);have t1:=t.leR (j+1)
 have e:=g.h_add s.P (s.P+t.P)
 rw[←add_assoc s.P,CharTwo.add_self_eq_zero,zero_add,add_assoc] at e
 have D:=s.cutR.down (show s.M j+1≤ s.r by omega)
 exact (cut.flip (p:=g.h.eval s.P) (q:=g.a*(s.P+t.P)^4+g.b*(s.P+t.P)^2)
  (n:=s.M j+1) (e ▸ t.cutR.down (by omega))).mp D
theorem fsquare (ha:s.M j< a g B+4*j) (hb:s.M j< b g B+2*j):
  cut (g.E s.P*(s.P+t.P)^4+g.D s.P*(s.P+t.P)^2) (s.M j+j):=by
 let z:=s.P+t.P
 have H:s.M j=t.M j:=s.same t j same.low
 have s0:=s.step j;have t0:=t.step j;have s1:=s.leR (j+1);have t1:=t.leR (j+1)
 have e:=g.f_shift s.P (s.P+t.P) s.eq
 rw[←add_assoc s.P,CharTwo.add_self_eq_zero,zero_add,t.eq,←mul_add,add_comm t.P.derivative,
  ←derivative_add] at e
 have zd:cut (g.h.eval t.P*z.derivative) (s.M j+j):=(t.cutR.mul same.low.deriv).down (by omega)
 have h0:cut ((g.h.eval s.P).derivative*z) (s.M j+j):=(s.cutR.deriv.mul same.low).down (by omega)
 have ac:cut (g.a.derivative*z^5) (s.M j+j):=by
  have x:cut g.a (a g B):=cutB _ _
  exact (x.deriv.mul (same.low.pow 5)).down (by omega)
 have bc:cut (g.b.derivative*z^3) (s.M j+j):=by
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
 exact eq.symm ▸ ((zd.add h0).add bc).add ac
end Curve.Sect
end
namespace Curve.Sect
variable {g:Curve L} {B:ℕ}
variable (s t:g.Sect B) {j:ℕ} (jp:0< j)
  (same:Exact (s.P+t.P) j) (hs:0< s.m j) (ht:0< t.m j)
include jp same hs ht
theorem active:
  (s.M j=a g B+4*j∧s.M j=b g B+2*j) ∨
  (s.M j< a g B+4*j∧s.M j< b g B+2*j∧s.M j=s.e+3*j+1∧s.M j=s.d+j+1):=by
 have r:=s.leR (j+1)
 have st:=s.step j
 have rc:=s.rc
 have a0:=s.ca j;have b0:=s.cb j
 have p:=s.hsquare t same hs ht
 have h:=p.flip
 rw[same.crit (B:=B) (by omega),same.crit (B:=B) (by omega)] at h
 change s.M j+1≤ a g B+4*j↔s.M j+1≤ b g B+2*j at h
 by_cases aa:s.M j<a g B+4*j
 ·have bb:=h.mp aa
  have pe:=(s.fsquare t same hs ht aa bb).flip
  rw[same.crit (B:=B) (by omega),same.crit (B:=B) (by omega)] at pe
  change s.M j+j≤ s.e+4*j↔s.M j+j≤ s.d+2*j at pe
  have h0:s.M j=min s.r (min (Sect.a g B+4*j) (min (Sect.b g B+2*j) (min (s.e+3*j+1) (s.d+j+1)))):=
   ite_eq_right jp.ne'
  right;omega
 left;omega
theorem fork:s.m j+t.m j≤ s.m (j-1):=by
 have H:=s.same t j same.low
 have ss:=s.step j;have tt:=t.step j;have low:=s.step (j-1)
 rw[Nat.sub_add_cancel jp] at low
 rcases s.active t jp same hs ht with ⟨av,bv⟩|⟨av,bv,ev,dv⟩
 ·have la:=s.ca (j-1);have bs:=s.cb (j+1);have bt:=t.cb (j+1)
  omega
 ·have sw:Exact (t.P+s.P) j:=by rwa [add_comm]
  have ta:=t.active s jp sw ht hs
  have le:=s.ce (j-1);have ds:=s.cd (j+1);have dt:=t.cd (j+1)
  omega
theorem two (u:g.Sect B) (su:Exact (s.P+u.P) j) (tu:Exact (t.P+u.P) j)
  (hu:0< u.m j):False:=by
 have h:(s.P+t.P)+(s.P+u.P)=t.P+u.P:=by
  rw[add_add_add_comm,CharTwo.add_self_eq_zero,zero_add]
 have third:Exact ((s.P+t.P)+(s.P+u.P)) j:=h.symm ▸ tu
 have rc:=s.rc;have sr:=s.leR j;have st:=s.step j;have sn:=s.leR (j+1)
 rcases s.active t jp same hs ht with ⟨av,bv⟩|⟨av,bv,ev,dv⟩
 ·have r:=same.branch su third (B:=B) (by omega) (s.hsquare t same hs ht) (s.hsquare u su hs hu)
  change s.M j+1≤ a g B+4*j at r
  omega
 ·have r:=same.branch su third (B:=B) (by omega) (s.fsquare t same hs ht av bv)
   (s.fsquare u su hs hu av bv)
  change s.M j+j≤ s.e+4*j at r
  omega
end Curve.Sect
namespace Curve
section
variable {g:Curve L} {B:ℕ}
def Prim (g:Curve L):=residue g.f≠0∨residue g.h≠0
theorem small_a (g:Curve L):1<(rootMultiplicity 0 g.a)→g.a.derivative.eval 0=0:=by
 intro hi
 have an:g.a≠0:=by intro z;simp[z] at hi
 have h:=((cut_ord an).mpr (show 2≤_ from hi)).deriv
 obtain ⟨q,hq⟩:=h
 rw[hq,eval_mul,eval_pow,eval_X];simp
def firstCap (g:Curve L):ℕ:=if 1< rootMultiplicity 0 g.a then 4 else 5
theorem head_poly_plus (g:Curve L) (hp:g.Prim):
  ∃p:L[X],p≠0∧p.natDegree≤ g.firstCap∧(p=residue g.f∨p=residue g.h)∧∀ {B:ℕ} (s:g.Sect B),(X-C (s.P.eval 0))^s.m 0∣p:=by
 rcases hp with h|h
 ·refine ⟨_,h,?_,Or.inl rfl,fun s=>s.first_f⟩
  simp only[firstCap,residue,f,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,
    Polynomial.map_C,Polynomial.map_X,coe_evalRingHom]
  split_ifs with high
  ·simp only[g.small_a high,C_0,zero_mul,zero_add]
   compute_degree!
  ·compute_degree!
 ·refine ⟨_,h,?_,Or.inr rfl,fun s=>s.first_h⟩
  have d:(residue g.h).natDegree≤4:=by
   simp only[residue,Curve.h,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,
     Polynomial.map_C,Polynomial.map_X,coe_evalRingHom]
   compute_degree!
  exact d.trans (by unfold firstCap;split_ifs<;>decide)
theorem head_poly (g:Curve L) (hp:g.Prim):
  ∃p:L[X],p≠0∧p.natDegree≤ g.firstCap∧∀ {B:ℕ} (s:g.Sect B),(X-C (s.P.eval 0))^s.m 0∣p:=by
 obtain ⟨p,h,d,_,s⟩:=g.head_poly_plus hp
 exact ⟨p,h,d,s⟩
namespace Sect
variable (s t:g.Sect B)
def key (s:g.Sect B) (j:ℕ):=List.ofFn (fun k:Fin (j+1)=>s.P.coeff k.val)
@[simp] theorem key_len (j:ℕ):(s.key j).length=j+1:=by simp[key]
theorem key0:s.key 0=[s.P.eval 0]:=by simp[key,List.ofFn_succ,coeff_zero_eq_eval_zero]
theorem keyeq (j:ℕ):s.key j=t.key j↔cut (s.P+t.P) (j+1):=by
 rw[cut,←CharTwo.sub_eq_add,X_pow_dvd_iff]
 constructor
 ·intro z k hk
  rw[coeff_sub,sub_eq_zero]
  have a:=congrArg (fun l:List L=>l[k]?) z
  simpa [-List.ofFn_succ,key,hk] using a
 intro h
 apply congrArg List.ofFn
 funext k
 have e:=h k.val k.isLt
 rwa [coeff_sub,sub_eq_zero] at e
theorem key_iff (j:ℕ):keyMatches (s.key j) t.P↔t.key j=s.key j:=by
 rw[t.keyeq,cut,←CharTwo.sub_eq_add,X_pow_dvd_iff]
 constructor
 ·intro h k hk
  rw[coeff_sub,sub_eq_zero]
  simpa [-List.ofFn_succ,key] using h ⟨k,by rw[key_len];exact hk⟩
 intro h i
 have e:=h i.val (by simpa only [key_len] using i.isLt)
 rw[coeff_sub,sub_eq_zero] at e
 exact e.trans (List.get_ofFn (fun k:Fin (j+1)=>s.P.coeff k.val) i).symm
theorem same_m {j:ℕ} (h:s.key j=t.key j):s.m j=t.m j:=by
 have v:=(s.keyeq t j).mp h
 rw[m,m,s.same t (j+1) v,s.same t j (v.down (by omega))]
theorem head_sum (hp:g.Prim) (S:Finset (g.Sect B))
  (inj:Set.InjOn (fun s:g.Sect B=>s.key 0) ↑S):
  (∑s∈S,s.m 0)≤ g.firstCap:=by
 obtain ⟨p,hp,hc,h⟩:=g.head_poly hp
 have dvd:(∏s∈S,(X-C (s.P.eval 0))^s.m 0)∣p:=by
  apply Finset.prod_dvd_of_coprime
  ·intro i hi j hj ne
   refine (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
    (sub_ne_zero.mpr ?_))).pow
   intro e
   exact ne (inj hi hj (by simp[key0,e]))
  exact fun s _=>h s
 have d:=(natDegree_le_of_dvd dvd hp).trans hc
 rw[natDegree_prod _ _ (fun s _=>pow_ne_zero _ (X_sub_C_ne_zero _))] at d
 simpa only [natDegree_pow,natDegree_X_sub_C,mul_one] using d
theorem le_first (hp:g.Prim):s.m 0 ≤5:=by
 have t:=head_sum hp {s} (by simp)
 simp only[Finset.sum_singleton] at t
 exact t.trans (by unfold firstCap;split_ifs<;>decide)
theorem growth (hp:g.Prim) (j:ℕ):s.M j≤4*j+1:=by
 induction j with
 | zero=>simp
 | succ j ih=>
  by_cases z:j=0
  ·have h:=s.le_first hp
   rw[z,←s.step,zero];omega
  have a:=s.ca (j+1);have b:=s.cb (j+1);have e:=s.ce (j+1)
  have d:=s.cd (j+1);have r:=s.leR (j+1)
  have h0:s.M j=min s.r (min (Sect.a g B+4*j) (min (Sect.b g B+2*j) (min (s.e+3*j+1) (s.d+j+1)))):=
   ite_eq_right z
  omega
end Sect
end
section
variable {g:Curve L} {B:ℕ} {j:ℕ}
structure Layer (g:Curve L) (B j:ℕ) where
 S:Finset (g.Sect B)
 pos:∀s∈S,0< s.m j
 inj:Set.InjOn (fun s:g.Sect B=>s.key j) ↑S
 cover:∀s:g.Sect B,0< s.m j→∃t∈S,t.key j=s.key j
namespace Layer
variable (p:Layer g B j)
def children (j:ℕ) (S:Finset (g.Sect B)) (a:g.Sect B):=S.filter (fun s=>s.key j=a.key j)
theorem sibling (S:Finset (g.Sect B))
  (inj:Set.InjOn (fun s:g.Sect B=>s.key (j+1)) ↑S) (a:g.Sect B)
  {s t:g.Sect B} (hs:s∈children j S a) (ht:t∈children j S a) (ne:s≠t):
  Exact (s.P+t.P) (j+1):=by
 obtain ⟨sm,se⟩:=Finset.mem_filter.mp hs
 obtain ⟨tm,te⟩:=Finset.mem_filter.mp ht
 exact ⟨(s.keyeq t j).mp (se.trans te.symm),fun h=>ne (inj sm tm ((s.keyeq t _).mpr h))⟩
theorem childBound (S:Finset (g.Sect B))
  (pos:∀s∈S,0< s.m (j+1))
  (inj:Set.InjOn (fun s:g.Sect B=>s.key (j+1)) ↑S) (a:g.Sect B):
  (∑s∈children j S a,s.m (j+1))≤ a.m j:=by
 let A:=children j S a
 change (∑s∈A,s.m (j+1))≤_
 by_cases q:A.Nonempty
 ·obtain ⟨s,hs⟩:=q
  have act (t:g.Sect B) (ht:t∈A):=pos t (Finset.mem_of_mem_filter t ht)
  have h:s.m j=a.m j:=s.same_m a (Finset.mem_filter.mp hs).2
  rw[←h]
  by_cases v:∃t∈A,s≠t
  ·obtain ⟨t,ht,st⟩:=v
   have ex:=sibling S inj a hs ht st
   have pair:A={s,t}:=by
    ext u
    simp only[Finset.mem_insert,Finset.mem_singleton]
    constructor
    ·intro hu
     by_contra! e
     exact s.two t (Nat.succ_pos j) ex (act s hs) (act t ht) u
      (sibling S inj a hs hu e.1.symm) (sibling S inj a ht hu e.2.symm) (act u hu)
    rintro (rfl|rfl)<;>assumption
   rw[pair,Finset.sum_pair st]
   simpa using s.fork t (Nat.succ_pos j) ex (act s hs) (act t ht)
  push_neg at v
  have one:A={s}:=by
   ext t;rw[Finset.mem_singleton]
   exact ⟨fun ht=>(v t ht).symm,fun h=>h.symm ▸ hs⟩
  rw[one,Finset.sum_singleton]
  simpa using s.conc (j+1) (Nat.succ_pos j)
 simp[Finset.not_nonempty_iff_eq_empty.mp q]
theorem group {M:Type*} [AddCommMonoid M] (S:Finset (g.Sect B))
  (pos:∀s∈S,0< s.m (j+1)) (F:g.Sect B→ M):
  (∑a∈p.S,∑s∈children j S a,F s)=∑s∈S,F s:=by
 have H:Set.MapsTo (fun s:g.Sect B=>s.key j) ↑S ↑(p.S.image (fun a=>a.key j)):=by
  intro s hs
  have ms:=s.conc (j+1) (Nat.succ_pos j)
  simp only[Nat.succ_sub_one] at ms
  exact Finset.mem_image.mpr (p.cover s (lt_of_lt_of_le (pos s hs) ms))
 have a:=Finset.sum_fiberwise_of_maps_to H F
 rw[Finset.sum_image p.inj] at a
 exact a
theorem next_bound (S:Finset (g.Sect B)) (pos:∀s∈S,0< s.m (j+1))
  (inj:Set.InjOn (fun s:g.Sect B=>s.key (j+1)) ↑S):
  (∑s∈S,s.m (j+1))≤∑a∈p.S,a.m j:=by
 rw[←p.group S pos]
 exact Finset.sum_le_sum (fun a _=>childBound S pos inj a)
theorem build (cap:∀S:Finset (g.Sect B),(∀s∈S,0< s.m j)→
  Set.InjOn (fun s:g.Sect B=>s.key j) ↑S→(∑s∈S,s.m j)≤5):
  ∃p:Layer g B j,(∑s∈p.S,s.m j)≤5:=by
 let A:=(Finset.range 6).filter (fun n=>∃S:Finset (g.Sect B),(∀s∈S,0< s.m j)∧
  Set.InjOn (fun s:g.Sect B=>s.key j) ↑S∧S.card=n)
 have ex:A.Nonempty:=by
  refine ⟨0,Finset.mem_filter.mpr ⟨by decide,∅,?_⟩⟩
  simp
 obtain ⟨n,hn,hi⟩:=Finset.exists_max_image A id ex
 obtain ⟨_,S,pos,inj,rfl⟩:=Finset.mem_filter.mp hn
 refine ⟨⟨S,pos,inj,?_⟩,cap S pos inj⟩
 intro s hs
 by_contra! h
 have fresh:s∉S:=fun sm=>h s sm rfl
 have jp:∀t∈insert s S,0< t.m j:=by
  intro t ht;rcases Finset.mem_insert.mp ht with rfl|tm
  ·exact hs
  exact pos _ tm
 have ji:Set.InjOn (fun t:g.Sect B=>t.key j) ↑(insert s S):=by
  intro a ha b hb k
  rcases Finset.mem_insert.mp ha with rfl|ha'<;>rcases Finset.mem_insert.mp hb with rfl|hb'
  ·rfl
  ·exact False.elim (h b hb' k.symm)
  ·exact False.elim (h a ha' k)
  ·exact inj ha' hb' k
 have le:(insert s S).card≤5:=by
  apply le_trans _ (cap _ jp ji)
  simpa using Finset.sum_le_sum (s:=insert s S) (f:=fun _=>1)
   (g:=fun t=>t.m j) (fun t ht=>jp t ht)
 have upper:(insert s S).card≤ S.card:=hi (insert s S).card (Finset.mem_filter.mpr
  ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le le),_,jp,ji,rfl⟩)
 rw[Finset.card_insert_of_notMem fresh] at upper
 omega
theorem exists_layer (g:Curve L) (hp:g.Prim) (B j:ℕ):
  ∃p:Layer g B j,(∑s∈p.S,s.m j)≤5:=by
 induction j with
 | zero=> exact build (fun S _ inj=>(Sect.head_sum hp S inj).trans (by unfold firstCap;split_ifs<;> decide))
 | succ j ih=>
  obtain ⟨p,hp⟩:=ih
  exact build (fun S pos inj=>(p.next_bound S pos inj).trans hp)
end Layer
end
end Curve
section
def frac (j:ℕ) (u:ℝ):ℝ:=min ((j+1:ℕ):ℝ) u-min (j:ℝ) u
theorem frac_nn (j:ℕ) (u:ℝ):0≤ frac j u:=by
 unfold frac
 exact sub_nonneg.mpr (min_le_min (by norm_num) le_rfl)
theorem frac_eq {j:ℕ} {u:ℝ} (low:u≤ j):frac j u=0:=by
 unfold frac
 rw[min_eq_right low,min_eq_right (low.trans (by norm_num)),sub_self]
namespace Curve.Sect
variable {g:Curve L} {B:ℕ} (s:g.Sect B)
def fee (s:g.Sect B) (n:ℕ) (z:ℝ):ℝ:= ∑j∈Finset.range n,(s.m j:ℝ)*frac j z
theorem fee_step (j:ℕ) (z:ℝ):
  s.fee (j+1) z=s.fee j z+s.m j*frac j z:=Finset.sum_range_succ _ _
theorem fee_eq {z:ℝ} {j:ℕ} (le:(j:ℝ)≤ z):s.fee j z=s.M j:=by
 induction j with
 | zero=>simp[fee]
 | succ j ih=>
  have h:(j:ℝ)≤ z:=le_trans (by norm_num) le
  rw[s.fee_step,ih h,frac,min_eq_left le,min_eq_left h,←s.step,Nat.cast_succ,Nat.cast_add];ring
theorem affine (z:ℝ) (zn:0≤ z) {a b:ℝ} (bn:0≤ b) (bound:∀j:ℕ,(s.M j:ℝ)≤ a+b*j)
  (n:ℕ):s.fee n z≤a+b*min (n:ℝ) z:=by
 induction n with
 | zero=>
  simp only[fee,Finset.range_zero,Finset.sum_empty,Nat.cast_zero,min_eq_left zn,mul_zero,add_zero]
  have h:=bound 0
  simp only[zero,Nat.cast_zero,mul_zero,add_zero] at h
  exact h
 | succ n ih=>
  rcases le_total z (n:ℝ) with lo|hi
  ·have h:z≤((n+1:ℕ):ℝ):=lo.trans (by norm_num)
   rw[s.fee_step,frac_eq lo,mul_zero,add_zero,min_eq_right h]
   rwa [min_eq_right lo] at ih
  rcases le_total ((n+1:ℕ):ℝ) z with be|mid
  ·rw[s.fee_eq be,min_eq_left be]
   exact bound _
  rw[s.fee_step,s.fee_eq hi,frac,min_eq_left hi,min_eq_right mid]
  have first:=bound n
  have second:=bound (n+1)
  rw[←s.step,Nat.cast_add,Nat.cast_succ] at second
  have i:=mul_le_mul_of_nonneg_right first (sub_nonneg.mpr mid)
  have k:=mul_le_mul_of_nonneg_right second (sub_nonneg.mpr hi)
  rw[Nat.cast_succ] at i
  linarith
theorem fee_le {z:ℝ} (zn:0≤ z) {a b:ℝ} (bn:0≤ b) (bound:∀j:ℕ,(s.M j:ℝ)≤ a+b*j):
  s.fee B z≤ a+b*z:=
 (s.affine z zn bn bound B).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (min_le_right _ _) bn))
theorem fee_zero:s.fee B 0=0:=by
 exact Finset.sum_eq_zero (fun j _=>by rw[frac_eq (show (0:ℝ)≤ j by positivity),mul_zero])
theorem small (hp:g.Prim) {z:ℝ} (zn:0≤ z):s.fee B z≤1+4*z:=
 s.fee_le zn (by norm_num) (fun j=>by rw[add_comm];exact_mod_cast s.growth hp j)
theorem fee_r {z:ℝ} (zn:0≤ z):s.fee B z≤ s.r:=by
 simpa using s.fee_le zn (a:=s.r) (b:=0) le_rfl (fun j=>by simpa using s.leR j)
theorem fee_a {z:ℝ} (zn:0≤ z):s.fee B z≤ a g B+4*z:=
 s.fee_le zn (by norm_num) (fun j=>by exact_mod_cast s.ca j)
theorem fee_b {z:ℝ} (zn:0≤ z):s.fee B z≤ b g B+2*z:=
 s.fee_le zn (by norm_num) (fun j=>by exact_mod_cast s.cb j)
theorem fee_e {z:ℝ} (zn:0≤ z):s.fee B z≤ s.e+1+3*z:=
 s.fee_le zn (by norm_num) (fun j=>by rw[add_right_comm];exact_mod_cast s.ce j)
theorem fee_d {z:ℝ} (zn:0≤ z):s.fee B z≤ s.d+1+1*z:=
 s.fee_le zn (by norm_num) (fun j=>by rw[add_right_comm,one_mul];exact_mod_cast s.cd j)
end Curve.Sect
end
end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
end
end
set_option maxHeartbeats 2300000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
open Polynomial
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
structure Factors (g:Curve L) (m:Measure L) where
 θ:Fin 4 → Ext L
 V:ℝ
 zero:0≤V
 cap:V ≤ if g.a=0 then 0 else (g.a.rootMultiplicity 0:ℝ)
 root:∀ j,(g.h.map (emb L)).eval (θ j)=0
 fn:∀ j,(g.f.map (emb L)).eval (θ j)≠0
 many:((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ) =
  5*V + ∑ j,(m.val ((g.f.map (emb L)).eval (θ j))-5*min 0 (m.val (θ j)))
 val:∀ P:L[X],g.h.eval P≠0 →
  ((g.h.eval P).rootMultiplicity 0:ℝ)=V + ∑ j,max 0 (m.val (emb L P+θ j))
omit [CharP L 2] in
private theorem emb_ne {p:L[X]} (hp:p≠0):emb L p≠0:=by
 intro e
 apply hp
 apply IsFractionRing.injective L[X] (FractionRing L[X])
 apply (algebraMap (FractionRing L[X]) (Ext L)).injective
 rw[map_zero,map_zero]
 exact e
theorem measure_zero_exists (L:Type) [Field L] [CharP L 2]:∃ m:Measure L,m.val 0=0:=by
 obtain ⟨m⟩:=measure_exists L
 let v:Ext L → ℝ:=fun u => if u=0 then 0 else m.val u
 have vn {u:Ext L} (h:u≠0):v u=m.val u:=ite_eq_right h
 refine ⟨⟨v, ?_, ?_, ?_⟩,ite_eq_left rfl⟩
 ·intro u z hu hz
  rw[vn (mul_ne_zero hu hz),vn hu,vn hz,m.prod hu hz]
 ·intro u z s hu hz
  by_cases hn:u+z=0
  ·exact Or.inl hn
  rw[vn hn]
  apply m.add
  ·by_cases he:u=0
   ·exact Or.inl he
   rwa [vn he] at hu
  ·by_cases he:z=0
   ·exact Or.inl he
   rwa [vn he] at hz
 ·intro p hp
  rw[vn (emb_ne hp),m.pol hp]
private theorem split4 {K:Type} [Field K] [CharP K 2] [IsAlgClosed K]
  (a b c:K) (ha:a≠0) :
  ∃ x y:K,b=a*(x^2+y^2)∧c=a*x^2*y^2:=by
 let q:K[X]:=C a*X^4+(C b*X^2+C c)
 have dn:q.natDegree=4:=by
  have d:(C a*X^4).natDegree=4:=by rw[natDegree_C_mul ha,natDegree_X_pow]
  unfold q
  rw[natDegree_add_eq_left_of_natDegree_lt,d]
  rw[d]
  exact lt_of_le_of_lt (show (C b*X^2+C c).natDegree≤2 by compute_degree) (by decide)
 obtain ⟨x,hx⟩:=IsAlgClosed.exists_root q (by
  intro h
  have hz:q.natDegree=0:=natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h)
  omega)
 change q.eval x=0 at hx
 simp only[q,eval_add,eval_mul,eval_C,eval_pow,eval_X] at hx
 obtain ⟨y,hy⟩:=IsAlgClosed.exists_pow_nat_eq (b/a+x^2) (n:=2) (by decide)
 refine ⟨x,y,?_,?_⟩
 ·rw[hy,add_left_comm,CharTwo.add_self_eq_zero,add_zero,mul_div_cancel₀ _ ha]
 ·have zz:a*x^4+b*x^2=c:=by
   rw[← add_assoc] at hx
   exact (add_eq_zero_iff_eq_neg.mp hx).trans (CharTwo.neg_eq _)
  rw[← zz,hy]
  calc
   _=a*x^2*x^2+x^2*(a*(b/a)):=by rw[mul_div_cancel₀ _ ha];ring
   _=_:=by ring
private theorem factor4 {K:Type} [Field K] [CharP K 2] (a b c x y:K)
  (hb:b=a*(x^2+y^2)) (hc:c=a*x^2*y^2) :
  C a*X^4+C b*X^2+C c=C a*((X-C x)^2*(X-C y)^2):=by
 rw[hb,hc,sub_eq_add_neg,sub_eq_add_neg,CharTwo.neg_eq,CharTwo.neg_eq,CharTwo.add_sq,CharTwo.add_sq]
 simp only[map_mul,map_add,map_pow]
 ring
private theorem res4 {K:Type} [Field K] (a x y:K)
  (F:K[X]) (hf:F.natDegree≤5) :
  resultant F (C a*((X-C x)^2*(X-C y)^2)) 5 4 =
   a^5*(F.eval x)^2*(F.eval y)^2:=by
 have he:=resultant_mul_right F ((X-C x)^2) ((X-C y)^2) 5 hf
 simp only[natDegree_pow,natDegree_X_sub_C,mul_one] at he
 rw[resultant_C_mul_right,he,resultant_X_sub_C_pow_right F x 5 2 hf,
  resultant_X_sub_C_pow_right F y 5 2 hf]
 ring
omit [CharP L 2] in
private theorem emb_nonnegative (m:Measure L) (mz:m.val 0=0) (p:L[X]) :
  0 ≤ m.val (emb L p):=by
 by_cases z:p=0
 ·rw[z,map_zero,mz]
 rw[m.pol z]
 positivity
omit [CharP L 2] in
private theorem sq_m (m:Measure L) {x:Ext L} (h:x≠0) :
  m.val (x^2)=2*m.val x:=by rw[sq,m.prod h h,two_mul]
private theorem five_m (m:Measure L) {x:Ext L} (h:x≠0) :
  m.val (x^5)=5*m.val x:=by
 have h2:=pow_ne_zero 2 h
 rw[show x^5=x^2*x^2*x by ring,m.prod (mul_ne_zero h2 h2) h,m.prod h2 h2,sq_m m h]
 ring
private theorem strict_add_m (m:Measure L)
  {x y:Ext L} (xn:x≠0) (h:m.val x < m.val y) :
  x+y≠0∧m.val (x+y)=m.val x:=by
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
private theorem add_order (m:Measure L) (mz:m.val 0=0) (p:L[X])
  (x:Ext L) (h:emb L p+x≠0) :
  m.val (emb L p+x)=min 0 (m.val x)+max 0 (m.val (emb L p+x)):=by
 have hp:=emb_nonnegative m mz p
 rcases le_or_gt 0 (m.val x) with hx|hx
 ·have u:=(m.add (u:=emb L p) (v:=x) (s:=0) (Or.inr hp) (Or.inr hx)).resolve_left h
  rw[min_eq_left hx,max_eq_right u,zero_add]
 ·have xn:x≠0:=by
   intro he
   rw[he,mz] at hx
   exact lt_irrefl _ hx
  rw[add_comm,(strict_add_m m xn (hx.trans_le hp)).2,min_eq_right hx.le,max_eq_left hx.le,add_zero]
private theorem mixed_nonnegative (m:Measure L) (mz:m.val 0=0)
  {a b:L[X]} {x y:Ext L}
  (ha:a≠0) (hb:emb L b=emb L a*(x^2+y^2))
  (hx:m.val x<0) (hy:0 ≤ m.val y):0 ≤ m.val (emb L a)+2*m.val x:=by
 have xn:x≠0:=by
  intro he
  rw[he,mz] at hx
  exact (lt_irrefl _) hx
 obtain ⟨n,d⟩:=strict_add_m m xn (hx.trans_le hy)
 have hc:=emb_nonnegative m mz b
 rw[hb,← CharTwo.add_sq,m.prod (emb_ne ha) (pow_ne_zero _ n),sq_m m n,d] at hc
 exact hc
private theorem scale_nonnegative (m:Measure L) (mz:m.val 0=0)
  {a b c:L[X]} {x y:Ext L}
  (ha:a≠0) (hb:emb L b=emb L a*(x^2+y^2))
  (hc:emb L c=emb L a*x^2*y^2) :
  0 ≤ m.val (emb L a)+2*min 0 (m.val x)+2*min 0 (m.val y):=by
 rcases le_or_gt 0 (m.val x) with hx|hx<;>rcases le_or_gt 0 (m.val y) with hy|hy
 ·rw[min_eq_left hx,min_eq_left hy,mul_zero,add_zero,add_zero]
  exact emb_nonnegative m mz a
 ·rw[min_eq_left hx,min_eq_right hy.le,mul_zero,add_zero]
  rw[add_comm (x^2)] at hb
  exact mixed_nonnegative m mz ha hb hy hx
 ·rw[min_eq_right hx.le,min_eq_left hy,mul_zero,add_zero]
  exact mixed_nonnegative m mz ha hb hx hy
 ·have xn:x≠0:=by
   intro he
   rw[he,mz] at hx
   exact (lt_irrefl _) hx
  have yn:y≠0:=by
   intro he
   rw[he,mz] at hy
   exact (lt_irrefl _) hy
  rw[min_eq_right hx.le,min_eq_right hy.le]
  have h:=emb_nonnegative m mz c
  rw[hc,m.prod (mul_ne_zero (emb_ne ha) (pow_ne_zero _ xn)) (pow_ne_zero _ yn),
   m.prod (emb_ne ha) (pow_ne_zero _ xn),sq_m m xn,sq_m m yn] at h
  exact h
theorem factors_exists (g:Curve L) (m:Measure L) (mz:m.val 0=0)
  (ha:g.a≠0) (rn:resultant g.f g.h 5 4≠0):Nonempty (Factors g m):=by
 let a:=emb L g.a
 let F:=g.f.map (emb L)
 have an:a≠0:=emb_ne ha
 obtain ⟨x,y,hb,hc⟩:=split4 a (emb L g.b) (emb L g.c) an
 have hh:g.h.map (emb L)=C a*((X-C x)^2*(X-C y)^2):=by
  simp only[Curve.h,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
   Polynomial.map_C,Polynomial.map_X]
  exact factor4 _ _ _ _ _ hb hc
 have fd:F.natDegree≤5:=by
  apply natDegree_map_le.trans
  unfold Curve.f
  compute_degree
 have er:emb L (resultant g.f g.h 5 4)=a^5*(F.eval x)^2*(F.eval y)^2:=by
  rw[← resultant_map_map,hh]
  exact res4 a x y F fd
 have nn:=emb_ne rn
 rw[er] at nn
 have fx:F.eval x≠0:=by intro e; rw[e,zero_pow (by decide:2≠0),mul_zero,zero_mul] at nn; contradiction
 have fy:F.eval y≠0:=by intro e; rw[e,zero_pow (by decide:2≠0),mul_zero] at nn; contradiction
 let V:=m.val a+2*min 0 (m.val x)+2*min 0 (m.val y)
 let t:Fin 4 → Ext L := ![x,x,y,y]
 have cases' (j:Fin 4):t j=x∨t j=y:=by
  fin_cases j<;>simp[t]
 have sumt (f:Ext L → ℝ) : ∑ j,f (t j)=2*f x+2*f y:=by
  rw[Fin.sum_univ_four]
  change f x+f x+f y+f y=_
  ring
 refine ⟨⟨t,V,scale_nonnegative m mz ha hb hc,?_,?_,?_,?_,?_⟩⟩
 ·rw[ite_eq_right ha,← m.pol ha]
  change V ≤ m.val a
  unfold V
  linarith [min_le_left (0:ℝ) (m.val x),min_le_left (0:ℝ) (m.val y)]
 ·intro j
  rw[hh]
  rcases cases' j with e|e<;>rw[e]<;>simp
 ·intro j
  change F.eval (t j)≠0
  rcases cases' j with e|e
  ·rwa [e]
  ·rwa [e]
 ·rw[← m.pol rn,er,m.prod (mul_ne_zero (pow_ne_zero _ an) (pow_ne_zero _ fx)) (pow_ne_zero _ fy),
   m.prod (pow_ne_zero _ an) (pow_ne_zero _ fx),five_m m an,sq_m m fx,sq_m m fy,
   sumt (fun z => m.val ((g.f.map (emb L)).eval z)-5*min 0 (m.val z))]
  unfold V F
  ring
 ·intro p hp
  have e:emb L (g.h.eval p)=a*((emb L p+x)^2*(emb L p+y)^2):=by
   rw[← eval_map_apply,hh]
   simp only[eval_mul,eval_C,eval_pow,eval_add,eval_X,sub_eq_add_neg,CharTwo.neg_eq]
  have hn:=emb_ne hp
  rw[e] at hn
  have nx:emb L p+x≠0:=by intro z; simp[z] at hn
  have ny:emb L p+y≠0:=by intro z; simp[z] at hn
  rw[← m.pol hp,e,m.prod an (mul_ne_zero (pow_ne_zero _ nx) (pow_ne_zero _ ny)),
   m.prod (pow_ne_zero _ nx) (pow_ne_zero _ ny),sq_m m nx,sq_m m ny,
   sumt (fun z => max 0 (m.val (emb L p+z)))]
  unfold V
  linarith [add_order m mz p x nx,add_order m mz p y ny]
