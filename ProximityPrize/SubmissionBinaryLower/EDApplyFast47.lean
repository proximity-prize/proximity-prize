import ProximityPrize.SubmissionBinaryLower.PDCNative47
import ProximityPrize.SubmissionBinaryLower.PackOfFourthMoveCharge47
import ProximityPrize.SubmissionBinaryLower.FarkasCheck
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fz0:FQC.R:=.lt (.add (.v 1) (.v 2)) (.add (.neg (.k 28)) (.mul 28 (.v 0)))
private noncomputable def fz1:FQC.R:=.le (.mul 14 (.add (.neg (.k 2)) (.mul 2 (.v 0)))) (.add (.v 1) (.v 2))
private noncomputable def fz2:FQC.R:=.lt (.sub (.mul 2 (.v 3)) (.sub (.v 4) (.v 5))) (.add (.sub (.mul 4 (.v 0)) (.mul 3 (.v 1))) (.v 2))
private noncomputable def fz3:FQC.R:=.le (.add (.sub (.mul 4 (.v 0)) (.mul 3 (.v 1))) (.v 2)) (.v 6)
private noncomputable def fz4:FQC.R:=.eq (.v 6) (.sub (.add (.v 7) (.v 5)) (.v 4))
private noncomputable def fz5:FQC.R:=.eq (.v 7) (.mul 2 (.v 3))
private noncomputable def fz6:FQC.R:=.lt (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 4))) (.v 0)
private noncomputable def fz7:FQC.R:=.eq (.v 0) (.mul 4 (.add (.sub (.add (.v 1) (.v 2)) (.v 3)) (.v 4)))
private noncomputable def fz8:FQC.R:=.eq (.v 1) (.k 0)
private noncomputable def fz9:FQC.R:=.lt (.v 0) (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 4)))
private noncomputable def fz10:FQC.R:=.lt (.sub (.v 1) (.v 2)) (.v 0)
private noncomputable def fz11:FQC.R:=.eq (.mulr (.v 3) 0) (.mul 4 (.add (.sub (.add (.k 0) (.v 0)) (.v 1)) (.v 2)))
private noncomputable def fz12:FQC.R:=.lt (.v 0) (.sub (.v 1) (.v 2))
@[reducible] private noncomputable def fzc0:List FQC.C:=[⟨[fz0,fz1],[1,1]⟩]
private theorem fzk0:FQC.allOk 3 fzc0=true:=by decide +kernel
@[reducible] private noncomputable def fzc1:List FQC.C:=[⟨[fz2,fz3,fz4,fz5],[1,1,1,1]⟩]
private theorem fzk1:FQC.allOk 8 fzc1=true:=by decide +kernel
@[reducible] private noncomputable def fzc2:List FQC.C:=[⟨[fz6,fz7,fz8],[1,1,4]⟩,⟨[fz9,fz7,fz8],[1,(-1),(-4)]⟩,⟨[fz6,fz8,fz7],[1,4,1]⟩,⟨[fz9,fz8,fz7],[1,(-4),(-1)]⟩]
private theorem fzk2:FQC.allOk 5 fzc2=true:=by decide +kernel
@[reducible] private noncomputable def fzc3:List FQC.C:=[⟨[fz10,fz11],[4,(-1)]⟩,⟨[fz12,fz11],[4,1]⟩]
private theorem fzk3:FQC.allOk 4 fzc3=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
set_option maxHeartbeats 2800000
set_option maxRecDepth 8000
noncomputable section
variable {F:Type*} [Field F] [CharP F 2]
variable (p:Place F)
private theorem subseven {x y:F} {n:ℤ} (a:p.lb (x+y) n) (b:p.lb y n):p.lb x n:=by
 simpa only [add_assoc,CharTwo.add_self_eq_zero,add_zero] using a.add b
private theorem sumseven (x0 x1 x2 x3 x4 x5 x6 x7 u:F) (hu:p.lb u 1)
  (h0:p.lb x0 0) (h1:p.lb x1 1) (h2:p.lb x2 (-6)) (h3:p.lb x3 (-5))
  (h4:p.lb x4 (-4)) (h5:p.lb x5 (-3)) (h6:p.lb x6 (-2)) (h7:p.lb x7 (-1))
  (tot: ¬ p.lb ((x1+x3+x5+x7+u)+(x0+x2+x4+x6)) (-5))
  (G:Gpoly x0 x1 x2 x3 x6 x7=0):
  p.lb (x6+x7) 4:=by
 have n2: ¬p.lb x2 (-5):=by
  intro hy
  exact tot ((((((h1.weaken (by decide)).add h3).add (h5.weaken (by decide))).add
   (h7.weaken (by decide))).add (hu.weaken (by decide))).add ((((h0.weaken
   (by decide)).add hy).add (h4.weaken (by decide))).add (h6.weaken (by decide))))
 have xn:x2≠0:=fun h=> n2 (Or.inl h)
 have xc:p.ord x2< -5:=lt_of_not_ge (fun h=> n2 (Or.inr h))
 rw[show Gpoly x0 x1 x2 x3 x6 x7=x2^2*(x6+x7)+(x0*x0*x0+x0*x0*x1+x0*x0*x2+x0*x0*x3+x0*x1*x1+x0*x2*x6+x0*x2*x7+x0*x3*x6+x0*x3*x7+x1*x1*x1+x1*x1*x6+x1*x1*x7+x1*x2*x6+x1*x2*x7+x1*x3*x6+x1*x3*x7+x2*x7*x7+x3*x7*x7) by unfold Gpoly;ring] at G
 have prod:=subseven p (n:=-8) (Or.inl G) (((((((((((((((((((((h0.mul h0).mul h0).weaken (m:=-8) (by decide)).add
  (((h0.mul h0).mul h1).weaken (m:=-8) (by decide))).add
  (((h0.mul h0).mul h2).weaken (m:=-8) (by decide))).add
  (((h0.mul h0).mul h3).weaken (m:=-8) (by decide))).add
  (((h0.mul h1).mul h1).weaken (m:=-8) (by decide))).add
  (((h0.mul h2).mul h6).weaken (m:=-8) (by decide))).add
  (((h0.mul h2).mul h7).weaken (m:=-8) (by decide))).add
  (((h0.mul h3).mul h6).weaken (m:=-8) (by decide))).add
  (((h0.mul h3).mul h7).weaken (m:=-8) (by decide))).add
  (((h1.mul h1).mul h1).weaken (m:=-8) (by decide))).add
  (((h1.mul h1).mul h6).weaken (m:=-8) (by decide))).add
  (((h1.mul h1).mul h7).weaken (m:=-8) (by decide))).add
  (((h1.mul h2).mul h6).weaken (m:=-8) (by decide))).add
  (((h1.mul h2).mul h7).weaken (m:=-8) (by decide))).add
  (((h1.mul h3).mul h6).weaken (m:=-8) (by decide))).add
  (((h1.mul h3).mul h7).weaken (m:=-8) (by decide))).add
  (((h2.mul h7).mul h7).weaken (m:=-8) (by decide))).add
  (((h3.mul h7).mul h7).weaken (m:=-8) (by decide))))
 by_cases zn:x6+x7=0
 ·exact Or.inl zn
 right
 have ll:=prod.resolve_left (mul_ne_zero (pow_ne_zero 2 xn) zn)
 rw[p.mul (pow_ne_zero 2 xn) zn,p.pow xn] at ll
 omega
variable (s:Coeff F) (u:F)
def sevenK:F:=pK45 (s.a^8) (u*(s.b+1)^8) (u^2*s.c^8) (u^3*s.d^8) 0 0
  (u^6*s.i^8) (u^7*s.j^8)
theorem klower47 {f:F} (hu:u≠0) (us:p.ord u=1) (hg:g s u≠0)
  (fn:f≠0) (hf:g s u=u/f) (unit:p.ord f=7)
  (hG:tri45 s u=0):p.lb (sevenK s u) (-5):=by
 have gp:p.ord (g s u)= -6:=by rw[hf,p.div hu fn,us,unit];omega
 have u1:p.lb u 1:=Or.inr us.ge
 have xx:p.lb (g (plusOne s) u) (-6):=by
  rw[shift_g]
  have gg:p.lb (g s u) (-6):=Or.inr gp.ge
  exact gg.add (u1.weaken (by decide))
 obtain ⟨a,b,c,d,e,t,i,j⟩:=p.weight_lower (plusOne s) u hu (Or.inl us) (-6) xx
 simp only[plusOne] at a b c d e t i j
 have tot: ¬ p.lb ((u*(s.b+1)^8+u^3*s.d^8+u^5*s.h^8+u^7*s.j^8+u)+
   (s.a^8+u^2*s.c^8+u^4*s.e^8+u^6*s.i^8)) (-5):=by
  have id:(u*(s.b+1)^8+u^3*s.d^8+u^5*s.h^8+u^7*s.j^8+u)+
    (s.a^8+u^2*s.c^8+u^4*s.e^8+u^6*s.i^8)=g s u:=by
   unfold g c0 c1 c2 c3
   rw[show (s.b+1)^8=s.b^8+1 by simpa using add_pow_char_pow s.b (1:F) 2 3]
   linear_combination u*CharTwo.two_eq_zero (R:=F)
  rw[id];intro h;have:=h.resolve_left hg;omega
 have h0:=improve p (b:=0) a (by omega)
 have h1:p.lb (u*(s.b+1)^8) 1:=
   (u1.mul (improve p (b:=0) b (by omega))).weaken (by decide)
 have h2:p.lb (u^2*s.c^8) (-6):=
   ((p.power_lb hu 2).mul (improve p (b:=-8) c (by omega))).weaken (by omega)
 have h3:p.lb (u^3*s.d^8) (-5):=
   ((p.power_lb hu 3).mul (improve p (b:=-8) d (by omega))).weaken (by omega)
 have h7:p.lb (u^7*s.j^8) (-1):=
   ((p.power_lb hu 7).mul (improve p (b:=-8) j (by omega))).weaken (by omega)
 have eq:=gpoly_expansion s u hu
 rw[hG,mul_zero] at eq
 have sm:=sumseven p _ _ _ _ _ _ _ _ u u1 h0 h1 h2 h3
  (((p.power_lb hu 4).mul (improve p (b:=-8) e (by omega))).weaken (by omega))
  (((p.power_lb hu 5).mul (improve p (b:=-8) t (by omega))).weaken (by omega))
  (((p.power_lb hu 6).mul (improve p (b:=-8) i (by omega))).weaken (by omega))
  h7 tot eq.symm
 have lo:=(subseven p (sm.weaken (by decide)) h7).div (pow_ne_zero 6 hu)
 rw[mul_comm,mul_div_cancel_right₀ _ (pow_ne_zero 6 hu),p.pow hu,us] at lo
 have h6:p.lb (u^6*s.i^8) 6:=
  ((p.power_lb hu 6).mul (improve p (b:=0) lo (by omega))).weaken (by omega)
 rw[add_comm] at sm
 have h7b:=subseven p sm (h6.weaken (by decide))
 exact ((((((h0.mul h3).weaken (m:=-5) (by decide)).add
  ((h0.mul h7b).weaken (by decide))).add ((h1.mul h2).weaken (by decide))).add
  ((h1.mul h6).weaken (by decide))).add ((h2.mul h7b).weaken (by decide))).add
  ((h3.mul h6).weaken (by decide))
private theorem kexp47 (x0 x1 x2 x3 x6 x7:F):
  pK45 x0 x1 x2 x3 0 0 x6 x7 =
   (x3+x7)*(x0+x1+x2+x3)+(x2+x3+x6+x7)*(x1+x3):=by
 unfold pK45
 linear_combination -CharTwo.two_eq_zero (R:=F)*(x1*x3+x1*x7+x2*x3+x3*x3+x3*x7)
theorem psi_dx47 (d:Rules F) {A e:F} (hu:u≠0) (hg:g s u≠0) (he:e≠0):
  d.dx (psiV s u A/e^6)=A^10*d.dx u*sevenK s u/(u^7*g s u^2*e^6):=by
 have raw':u^3*d.dx (raw s u)=d.dx u*sevenK s u:=by
  unfold sevenK
  rw[kexp47]
  unfold raw g2 g3 c2 c3 lowPart
  simp only[d.add,d.mul,d.three,d.sq,d.four,d.eight]
  rw[show (s.b+1)^8=s.b^8+1 by simpa using add_pow_char_pow s.b (1:F) 2 3]
  ring
 have e6:d.dx (e^6)=0:=by rw[show (6:ℕ)=3*2 by decide,pow_mul,d.sq]
 have A10:d.dx (A^10)=0:=by rw[show (10:ℕ)=5*2 by decide,pow_mul,d.sq]
 unfold psiV
 rw[d.div _ _ (pow_ne_zero 6 he),d.div _ _ (mul_ne_zero (pow_ne_zero 4 hu) (pow_ne_zero 2 hg)),
   d.mul (A^10) (raw s u),d.mul (u^4) (g s u^2),d.four,d.sq,e6,A10,mul_assoc (A^10) (d.dx u),←raw']
 field_simp
 ring
theorem seven47 (d:Rules F) {A e f:F} (hu:u≠0) (us:p.ord u=1) (hg:g s u≠0)
  (he:e≠0) (az:p.ord A=0) (ez:p.ord e=0) (du:p.lb (d.dx u) 0)
  (fn:f≠0) (hf:g s u=u/f) (unit:p.ord f=7)
  (hG:tri45 s u=0):p.lb (d.dx (psiV s u A/e^6)) 0:=by
 rw[psi_dx47 s u d hu hg he]
 have gp:p.ord (g s u)= -6:=by rw[hf,p.div hu fn,us,unit];omega
 have ko:=klower47 p s u hu us hg fn hf unit hG
 have alo:p.lb A 0:=Or.inr az.ge
 have z:=(((alo.power 10 (by decide)).mul du).mul ko).div
  (mul_ne_zero (mul_ne_zero (pow_ne_zero 7 hu) (pow_ne_zero 2 hg)) (pow_ne_zero 6 he))
 rw[p.mul (mul_ne_zero (pow_ne_zero 7 hu) (pow_ne_zero 2 hg)) (pow_ne_zero 6 he),
  p.mul (pow_ne_zero 7 hu) (pow_ne_zero 2 hg),p.pow hu,p.pow hg,p.pow he,us,gp,ez] at z
 exact z.weaken (by decide)
end
end ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
namespace ProximityPrize.SubmissionBinaryLower.FifthJet
open Polynomial B6407NativePlace Trial
set_option maxHeartbeats 1500000
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "φ" => algebraMap F[X] E
theorem Trial.native_certificateED47 (J e:F[X]) (hJ:J≠0) (he:e≠0)
  (ha:(J*e).derivative≠0)
  (cop:∀ x:F,(J.rootMultiplicity x:ℤ)=1 → (e.rootMultiplicity x:ℤ)=0)
  (f:E) (fn:f≠0) (f1:f+1≠0) (fd:rationalDerivative f≠0)
  (H Zarg Yarg:ℤ) (hh:0<H) (hz:Zarg=H*(e.natDegree:ℤ)) (hy:0≤Yarg)
  (cap:∀ i:ℕ,4*H*((e*hasseDeriv i J+J*hasseDeriv i e).natDegree:ℤ)≤8*Zarg+Yarg)
  (deg:e.natDegree≤J.natDegree) (zeros:ZeroE45 J e f) :
  ∃ (mode:Branch) (jet:E),jet≠0∧H*spatialDegree jet≤Price mode Zarg Yarg ∧
   (∀ x:F,FifthJet.Local mode (J.rootMultiplicity x:ℤ) (ord x f) (ord x (f+1))
    (ord x (rationalDerivative f/f)) (ord x jet)∧(1≤(e.rootMultiplicity x:ℤ) → 0≤ord x jet)) ∧
  ∃ (d:Trial) (w:E),w≠0 ∧
   2*H*spatialDegree w≤d.price42 Zarg Yarg
    (H*(spatialDegree f-4*((J.natDegree:ℤ)-(e.natDegree:ℤ)))) ∧
   (∀ x:F,Trial.HigherE45 d (J.rootMultiplicity x:ℤ) (ord x f) (ord x (f+1)) (ord x w) ∧
    (d=.psi → (J.rootMultiplicity x:ℤ)=0 → 0<(e.rootMultiplicity x:ℤ) → min 0 (ord x f)≤ord x w)) ∧
  (d=.psi → ∀ x:F,(J.rootMultiplicity x:ℤ)=1 → ord x f=7 →
   rationalDerivative w≠0 → 0≤ord x (rationalDerivative w)) ∧
  ∃ (r:E),r≠0∧4*H*spatialDegree r≤3*(8*Zarg+Yarg) ∧
   (d=.skip → ∃ s:Coeff E,g s (φ J/φ e)=(φ J/φ e)/f ∧
    raw s (φ J/φ e)=0∧alt s (φ J/φ e)=0):=by
 obtain ⟨mode,jet,jetNZ,jetCap,jetLocal⟩ :=
  native_certificate39 J e hJ he ha cop f fn fd H Zarg Yarg hh hz hy cap
 have one:spatialDegree (1:E)=0:=by
  have:=one_zero (infinity F)
  change -spatialDegree (1:E)=0 at this
  omega
 have trivialCap:4*H*spatialDegree (1:E)≤3*(8*Zarg+Yarg):=by rw[one,mul_zero,hz]; positivity
 obtain ⟨d,N⟩:=native_exists F
 have hx:∀ P:F[X],P≠0 → φ P≠0:=fun P hp =>
  (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr hp
 have ip (a:F[X]):(infinity F).ord (φ a) = -(a.natDegree:ℤ) :=
  congrArg Neg.neg (spatialDegree_algebraMap a)
 have ep (x:F) (a:F[X]):(finite x).ord (φ a)=(a.rootMultiplicity x:ℤ) :=
  ord_algebraMap x a
 let u:=φ J/φ e
 let A:=φ ((J*e).derivative)
 have hn:A≠0:=hx _ ha
 have un:u≠0:=div_ne_zero (hx J hJ) (hx e he)
 obtain ⟨du,ns⟩:=N.ratio_nonzero J e (hx e he) ha
 obtain ⟨s,gs,vg,vp⟩:=zeros
 have hs:u/f=g s u:=gs.symm
 have hG:tri45 s u=0:=by
  by_contra ht
  exact (div_ne_zero (mul_ne_zero (pow_ne_zero 21 hn) ht) (pow_ne_zero 3
   (show g s u≠0 by rw[←hs];exact div_ne_zero un fn))) vg
 have hP:rawP45 s u=0:=by
  by_contra ht
  exact (div_ne_zero (mul_ne_zero (pow_ne_zero 15 hn) ht) (mul_ne_zero (pow_ne_zero 9 un)
   (pow_ne_zero 5 (show g s u≠0 by rw[←hs];exact div_ne_zero un fn)))) vp
 have hg:g s u≠0:=by rw[← hs]; exact div_ne_zero un fn
 let P:=(8*Zarg+Yarg)/(4*H)
 have hp:2*(e.natDegree:ℤ)≤P:=by
  apply (Int.le_ediv_iff_mul_le (by omega:0<4*H)).mpr
  rw[hz]
  linarith
 have cap' (i:ℕ):((e*hasseDeriv i J+J*hasseDeriv i e).natDegree:ℤ)≤P:=by
  apply (Int.le_ediv_iff_mul_le (by omega:0<4*H)).mpr
  rw[mul_comm]
  exact cap i
 have cost:P*(4*H)≤8*Zarg+Yarg :=
  (Int.le_ediv_iff_mul_le (by omega:0<4*H)).mp (le_refl P)
 obtain ⟨q1,q2⟩:=N.global_jet39 (infinity F) rational_square_parity ip s J e
  (hx J hJ) (hx e he) hg P hp deg cap'
 have localcap (x:F):=N.finite_jet39 (finite x) rational_square_parity x (ep x)
  s J e (hx J hJ) (hx e he) hn du ns hg (fun t => by rw[ep]; rw[ep] at t; exact cop x t)
  f fn f1 hs.symm
 have multi42 (x:F):=N.finite_multiple42 (finite x) rational_square_parity x (ep x)
  s J e (hx J hJ) (hx e he) hn du ns hg (fun t => by rw[ep]; rw[ep] at t; exact cop x t)
  f fn f1 hs.symm
 have good (x:F) (hm:(finite x).ord (φ J)=1) :
   (finite x).ord A=0∧(finite x).ord u=1∧(finite x).ord (φ e)=0:=by
  have ep0:(finite x).ord (φ e)=0:=by rw[ep]; rw[ep] at hm; exact cop x hm
  obtain ⟨ao,us,_⟩:=(N.finite_jet_cap (finite x) rational_square_parity x (ep x)
   s J e (hx J hJ) (hx e he) hn hg).2.2.2.2.2.2 hm ep0
  exact ⟨ao,us,ep0⟩
 by_cases z:raw s u=0
 ·by_cases az:alt s u=0
  ·have skipInfo:2*H*spatialDegree (1:E)≤Trial.price42 .skip Zarg Yarg (H*(spatialDegree f -
     4*((J.natDegree:ℤ)-(e.natDegree:ℤ)))):=by rw[one,mul_zero]; exact le_refl _
   have skipLocal:∀ x:F,Trial.HigherE45 .skip (J.rootMultiplicity x:ℤ) (ord x f) (ord x (f+1))
     (ord x (1:E))∧(Trial.skip=Trial.psi → (J.rootMultiplicity x:ℤ)=0 →
      0<(e.rootMultiplicity x:ℤ) → min 0 (ord x f)≤ord x (1:E)):=by
    intro x
    rw[← ep x J]
    exact ⟨⟨⟨one_zero (finite x),(localcap x).2.2 az⟩,
     (fun h => by cases h),(fun h => by cases h),fun h => by cases h⟩,fun h => by cases h⟩
   exact ⟨mode,jet,jetNZ,jetCap,jetLocal,.skip,1,one_ne_zero,skipInfo,skipLocal,(fun h => by cases h),
    1,one_ne_zero,trivialCap,fun _=>⟨s,gs,z,az⟩⟩
  ·have wn:auxV s u A≠0:=div_ne_zero (mul_ne_zero (pow_ne_zero 6 hn) az)
    (mul_ne_zero (pow_ne_zero 2 un) (pow_ne_zero 2 hg))
   have nn:g2 s u≠0:=by
    intro null
    have null3:g3 s u=0:=by
     unfold raw at z
     rw[null,zero_mul,add_zero] at z
     exact sq_eq_zero_iff.mp ((mul_eq_zero.mp z).resolve_left (pow_ne_zero 4 un))
    apply az
    rw[alt_eq,null,null3]
    ring
   have tw:t2 s u A≠0:=div_ne_zero (mul_ne_zero (pow_ne_zero 3 hn) nn) hg
   refine ⟨mode,jet,jetNZ,jetCap,jetLocal,.aux,auxV s u A*t2 s u A,mul_ne_zero wn tw,
    ?_,?_,(fun h => by cases h),1,one_ne_zero,trivialCap,fun h => by cases h⟩
   ·have high : -6*P ≤ -spatialDegree (auxV s u A):=q2.resolve_left wn
    have hi : -3*P ≤ -spatialDegree (t2 s u A) :=
     (N.global_jet41 (infinity F) rational_square_parity ip s J e
      (hx J hJ) (hx e he) hg P hp deg cap').resolve_left tw
    change 2*H*spatialDegree (auxV s u A*t2 s u A)≤36*Zarg+5*Yarg
    rw[spatialDegree_mul wn tw]
    linarith only[mul_le_mul_of_nonneg_left high hh.le,mul_le_mul_of_nonneg_left hi hh.le,cost,hy]
   ·intro x
    rw[← ep x J]
    have two:=N.finite_two42 (finite x) rational_square_parity x (ep x)
     s J e (hx J hJ) (hx e he) hn du ns hg (fun t => by rw[ep]; rw[ep] at t; exact cop x t)
     f fn f1 hs.symm tw
    refine ⟨⟨⟨(finite x).ord (auxV s u A),(finite x).ord (t2 s u A),
     (finite x).mul wn tw,(localcap x).2.1 z wn,?_,two⟩,
     (fun h => by cases h),(fun h => by cases h),?_⟩,fun h => by cases h⟩
    ·intro hm _
     exact ((multi42 x hm).2.resolve_left wn)
    ·intro _ hm hb hv
     obtain ⟨ao,us,_⟩:=good x hm
     have stronger:=(improved_simple45 (finite x) s u un us hg hn ao fn f1 hs.symm hb).2 wn hv
     have gain:3≤(finite x).ord (t2 s u A):=((two.2.2 hm).2.2 hb).2 hv
     change 7≤(finite x).ord (auxV s u A*t2 s u A)
     rw[(finite x).mul wn tw]
     exact add_le_add stronger gain
 ·have wn:psiV s u A≠0:=div_ne_zero (mul_ne_zero (pow_ne_zero 10 hn) z)
   (mul_ne_zero (pow_ne_zero 4 un) (pow_ne_zero 2 hg))
  have den:=pow_ne_zero 6 (hx e he)
  refine ⟨mode,jet,jetNZ,jetCap,jetLocal,.psi,psiV s u A/(φ e)^6,div_ne_zero wn den,?_,?_,?_,1,one_ne_zero,trivialCap,fun h => by cases h⟩
  ·have high : -10*P+min 0 ((infinity F).ord (u/g s u)-4*(infinity F).ord u)
     ≤ -spatialDegree (psiV s u A):=q1.resolve_left wn
   have uf:u/g s u=f:=by rw[←hs]; exact div_div_cancel₀ un
   have us:(infinity F).ord u = -(J.natDegree:ℤ)+(e.natDegree:ℤ):=by
    unfold u
    rw[(infinity F).div (hx J hJ) (hx e he),ip,ip]; omega
   rw[uf,us] at high
   change -10*P+min 0 (-spatialDegree f-4*(-(J.natDegree:ℤ)+(e.natDegree:ℤ)))
    ≤ -spatialDegree (psiV s u A) at high
   have sub : -spatialDegree (psiV s u A/(φ e)^6)= -spatialDegree (psiV s u A)+6*(e.natDegree:ℤ):=by
    change (infinity F).ord (psiV s u A/(φ e)^6)= (infinity F).ord (psiV s u A)+6*(e.natDegree:ℤ)
    rw[(infinity F).div wn den,(infinity F).pow (hx e he),ip]
    norm_num
   simp only[Trial.price42]
   rcases le_total (0:ℤ) (-spatialDegree f-4*(-(J.natDegree:ℤ)+(e.natDegree:ℤ))) with v|v
   ·rw[min_eq_left v] at high
    linarith only[mul_le_mul_of_nonneg_left high hh.le,congrArg (H*·) sub,hz,cost,
     le_max_left (0:ℤ) (H*(spatialDegree f-4*((J.natDegree:ℤ)-(e.natDegree:ℤ))))]
   ·rw[min_eq_right v] at high
    linarith only[mul_le_mul_of_nonneg_left high hh.le,congrArg (H*·) sub,hz,cost,
     le_max_right (0:ℤ) (H*(spatialDegree f-4*((J.natDegree:ℤ)-(e.natDegree:ℤ))))]
  ·intro x
   rw[←ep x J]
   rw[←ep x e]
   change Trial.HigherE45 .psi _ _ _ ((finite x).ord _)∧(_ → _ → _ → _≤(finite x).ord _)
   rw[(finite x).div wn den,(finite x).pow (hx e he)]
   norm_num only [Nat.cast_ofNat]
   refine ⟨⟨⟨((localcap x).1 wn).1,?_⟩,?_,?_,fun h => by cases h⟩,
    fun _ => ((localcap x).1 wn).2⟩
   ·intro hm _
    exact le_sub_iff_add_le.mpr ((multi42 x hm).1.resolve_left wn)
   ·intro _ hm
    obtain ⟨ao,us,ev⟩:=good x hm
    rw[ev,mul_zero,sub_zero]
    exact ⟨fun hb => six45 (finite x) s u un us hg hn ao fn hs.symm hb hG hP wn,
     fun hb => three46 (finite x) s u un us hg hn ao fn hs.symm hb hP wn⟩
   ·intro _ hm hb
    obtain ⟨ao,us,ev⟩:=good x hm
    rw[ev,mul_zero,sub_zero]
    exact (improved_simple45 (finite x) s u un us hg hn ao fn f1 hs.symm hb).1 wn
  ·intro _ x hxJ hf nz
   rw[←ep x J] at hxJ
   obtain ⟨ao,us,ev⟩:=good x hxJ
   have du':(finite x).lb ((nativeDerivative F).dx u) 0:=by
    change (finite x).lb (rationalDerivative (φ J/φ e)) 0
    rw[rationalDerivative_fraction J e (hx _ he)]
    right
    rw[(finite x).div hn (pow_ne_zero 2 (hx _ he)),(finite x).pow (hx _ he),ev,mul_zero,sub_zero]
    exact ao.ge
   exact (seven47 (finite x) s u (nativeDerivative F) un us hg (hx _ he) ao ev du' fn
    hs.symm hf hG).resolve_left nz
end ProximityPrize.SubmissionBinaryLower.FifthJet
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
open FifthJet.Trial
def Rate47 (a:ℤ):Prop:=a=0∨a=2∨a=3
def oneED47 (a:ℤ):ℤ:=if a=0 then -28 else -42-a
def dSpec47 (a:ℤ):Spec :=
 ⟨-84,0,0,-28,oneED47 a,-56,14-a,84,-84,-84,-84,-42-a,-28,0,0,-84,-28,false,84,28⟩
def Blend47 (a m z b ν y:ℤ):Prop :=
 ∃ w d:ℤ,y=(14-a)*w+a*d∧HigherE45 .psi m b ν w ∧
  (m=0 → 0< z → min 0 b≤ w)∧w-w%2≤ d∧(a=0 → w%2=0)∧(a≠0 → m=1 → b=7 → 0≤ d)
variable {a m b ν y z H G L h K r w:ℤ}
private theorem normalize47 (ra:Rate47 a) (ed:Blend47 a m z b ν y) :
  (-84+14*min 0 b-a≤y)∧(0≤ b → -84≤ y) ∧
  (m=0 → 0< z → 0≤ b → 0≤ y)∧(m=0 → b=0 → 0≤ y) ∧
  (m=0 → b= -1 → -28≤ y)∧(m=0 → b=1 → oneED47 a≤ y) ∧
  (∀ n:ℤ,n≤ -2 → n≤ b → (14+a)*n-(84-2*a)≤ y) ∧
  (m=1 → b=7 → -84+6*a≤ y):=by
 obtain ⟨W,d,rfl,h,pole,dl,flat,seven⟩:=ed
 have P:=psiInfo h.1 pole
 have lo : -6+min 0 b≤W:=by simpa [psiSpec] using P.floor
 have plain:=P.plain
 have lt:m=0 → b= -1 → -2≤ W:=P.left
 have rt:m=0 → b=1 → -3≤ W:=P.right
 clear h P
 rcases ra with rfl|rfl|rfl<;>simp only[oneED47,ite_true,ite_false,zero_ne_one,
  ne_eq,not_true_eq_false,zero_mul,mul_zero]<;>refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | omega | (intro x; intro t; have:=pole x t; omega) | (intro n; omega)
theorem sevenED47 (ra:Rate47 a) (ed:Blend47 a m z b ν y)
  (mm:m=1) (bb:b=7) : -84+6*a≤y:=(normalize47 ra ed).2.2.2.2.2.2.2 mm bb
theorem edInfo47 (ra:Rate47 a) (hm:1≤ m) (hb:0≤ b)
  (p:Blend47 a m z b ν y):Info (dSpec47 a) m b ν y z:=by
 have floor:=(normalize47 ra p).2.1 hb
 obtain ⟨W,d,rfl,h,pole,dl,flat,seven⟩:=p
 have P:=psiInfo h.1 pole
 have mm:2≤ m → -2≤ W:=fun m2 => P.mult m2 hb
 have nn:2≤ m → b=0 → 0<ν → -2+2*ν≤ W:=P.mn
 have n1:m=1 → b=0 → 1≤ν → -4≤ W:=P.n1
 have n2:m=1 → b=0 → 2≤ν → 1≤ W:=fun x z => (h.2.2.1 rfl x z).1
 have n3:m=1 → b=0 → 3≤ν → 6≤ W:=fun x z => (h.2.2.1 rfl x z).2
 have m3:m=1 → b=3 → -3≤ W:=fun x => (h.2.1 rfl x).2
 have m4:m=1 → b=4 → -2≤ W:=P.m4
 have m5:m=1 → b=5 → 0≤ W:=P.m5
 have m6:m=1 → b=6 → 0≤ W:=fun x => (h.2.1 rfl x).1
 let y:=(14-a)*W+a*d
 have E (k:ℤ) (le:k≤ W) (ev:k%2=0):14*k≤ y:=by
  unfold y; clear * - dl le ev ra
  rcases ra with rfl|rfl|rfl<;>omega
 have O (k:ℤ) (le:k≤ W):14*k-a≤ y:=by
  unfold y; clear * - dl le ra
  rcases ra with rfl|rfl|rfl<;>omega
 refine ⟨?_,fun a _ => ?_,?_,?_,?_,?_,fun a b c => ?_,fun a b c => ?_,
  fun a b c => ?_,fun _ _ => floor,fun _ _ => floor,fun _ _ => floor,
  fun a b => ?_,fun a b => ?_,fun a b => ?_,fun a b => ⟨?_,rfl⟩,
  fun _ _ => floor,Or.inl rfl,fun a b c => ?_,fun a b c => ?_⟩
 ·simpa only [dSpec47,zero_mul,add_zero] using floor
 ·exact E (-2) (mm a) (by decide)
 ·intro l;omega
 ·intro l;omega
 ·intro l;omega
 ·intro l;omega
 ·exact E (-4) (n1 a b c) (by decide)
 ·exact O 1 (n2 a b c)
 ·exact E 6 (n3 a b (by omega)) (by decide)
 ·exact O (-3) (m3 a b)
 ·exact E (-2) (m4 a b) (by decide)
 ·exact E 0 (m5 a b) (by decide)
 ·exact E 0 (m6 a b) (by decide)
 ·have:=E (-2+2*ν) (nn a b c) (by omega)
  simp only[dSpec47]
  unfold y at this
  exact Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f3 ProximityPrize.SubmissionBinaryLower.fzk0 0 ⟨ζ,this,trivial⟩
 ·exact E 6 (n3 a b c) (by decide)
def ZeroED47 (a H t L xT yT:ℤ):Prop :=
 (t=0∧0≤ L∧0≤ xT∧0≤ yT)∨(4*t=H∧oneED47 a*H≤ yT) ∨
 (2*H≤4*t ∧ -84*H≤ yT) ∨
 (4*t= -H ∧ -H≤ xT ∧ -28*H≤ yT)∨(4*t= -H∧0≤ yT) ∨
 (4*t≤ -2*H∧(14+a)*(4*t)-(84-2*a)*H≤ yT)
theorem zeroED47 (a t:ℤ) (ra:Rate47 a) (hH:16≤ H) (hz:0≤ z) (hd:H∣z) (hb:H*b=4*(z+t))
  (hL0:b%2=0 → 0≤L) (hh4:4∣b → 0≤ h) (hp:b= -1 → -1≤ h)
  (p:Blend47 a (0/H) z b 0 y):ZeroED47 a H t L (H*h) (H*y):=by
 rw[Int.zero_ediv] at p
 obtain ⟨_,lo,pole,plain,lt,rt,long,_⟩:=normalize47 ra p
 obtain ⟨s,hs⟩:=hd
 let u:=b-4*s
 have hn:0≤ s:=by by_contra! h; nlinarith only[h,hH,hs,hz]
 have hu:4*t=H*u:=by unfold u; linarith only[hs,hb]
 have zero:z=0 → s=0:=fun h => (mul_eq_zero.mp (by omega:H*s=0)).resolve_left (by omega)
 have one:0< z → 1≤ s:=by intro h; by_contra! ht; rw[show s=0 by omega,mul_zero] at hs;omega
 have nn:0≤ H:=by omega
 have types:u≤ -2∨u= -1∨u=0∨u=1∨2≤ u:=by omega
 unfold ZeroED47
 rcases types with hu'|hu'|hu'|hu'|hu'
 ·refine .inr (.inr (.inr (.inr (.inr ⟨by nlinarith only[hu,hu',hH],?_⟩))))
  have l:=mul_le_mul_of_nonneg_left (long u hu' (by unfold u;omega)) nn
  rw[hu]
  linarith only[l]
 ·rw[hu',mul_neg_one] at hu
  by_cases h0:z=0
  ·have he:b= -1:=by have:=zero h0; unfold u at hu';omega
   have : -H≤ H*h:=by nlinarith only[hp he,hH]
   have : -28*H≤ H*y:=by nlinarith only[lt rfl he,hH]
   omega
  have:=mul_nonneg nn (pole rfl (by omega) (by have:=one (by omega);unfold u at hu';omega))
  omega
 ·rw[hu',mul_zero] at hu
  have d4:4∣b:=⟨s,by unfold u at hu'; omega⟩
  have l:=hL0 (by omega)
  have x:0≤ H*h:=mul_nonneg nn (hh4 d4)
  have yy:0≤ y:=by
   by_cases h0:z=0
   ·exact plain rfl (by have:=zero h0; unfold u at hu';omega)
   exact pole rfl (by omega) (by unfold u at hu';omega)
  have:=mul_nonneg nn yy
  omega
 ·rw[hu',mul_one] at hu
  have yy:oneED47 a≤ y:=by
   by_cases h0:z=0
   ·exact rt rfl (by have:=zero h0; unfold u at hu';omega)
   have:=pole rfl (by omega) (by unfold u at hu';omega)
   unfold oneED47; rcases ra with rfl|rfl|rfl<;>split<;>omega
  exact .inr (.inl ⟨hu,by nlinarith only[yy,nn]⟩)
 ·have:=lo (by unfold u at hu';omega)
  have : -84*H≤ H*y:=by nlinarith only[this,nn]
  have:2*H≤4*t:=by nlinarith only[hu,hu',hH]
  omega
def FarED47 (a H t yT:ℤ):Prop :=
 (4*t≤ -H∧14*(4*t)-(84+a)*H≤ yT)∨(0≤4*t ∧ -84*H≤ yT)
theorem farED47 {t:ℤ} (ra:Rate47 a) (hH:16≤ H) (hb:H*b=4*t)
  (p:Blend47 a m z b 0 y):FarED47 a H t (H*y):=by
 obtain ⟨lo,hi,_⟩:=normalize47 ra p
 by_cases hn:b≤ -1
 ·rw[min_eq_right (by omega:b≤0)] at lo
  exact .inl ⟨by nlinarith only[hH,hb,hn],by nlinarith only[hH,hb,lo]⟩
 ·have hh:=hi (by omega)
  exact .inr ⟨by nlinarith only[hH,hb,show 0≤ b by omega],by nlinarith only[hH,hh]⟩
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
open Point39
open B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
private theorem threeSource {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (pr:TerminalPointRows kind n) (hx:kind.threeCredit=1) :
  n.finalSource=(if 0< n.secondNumerator then 1 else 0):=by
 apply pr.originY1
 cases kind<;>simp[TerminalSiteKind.threeCredit,TerminalSiteKind.isNode] at hx ⊢
private theorem charge4 {H G c:ℤ} (hH:16≤H) (hd:H∣G)
  (hc:c=G-H*((G/H)%2)) (hg:4*H≤G):4*H ≤ c:=by
 obtain ⟨m,rfl⟩:=hd
 rw[Int.mul_ediv_cancel_left m (by omega:H≠0)] at hc
 have hp:4 ≤ m:=by by_contra! h; nlinarith only[h,hg,hH]
 have mm:4 ≤ m-m%2:=by omega
 nlinarith only[mm,hH,hc]
private theorem bucket15 {H b t:ℤ} (hH:16≤H) (ht:H*b=4*t)
  (le:4*t≤15*H):4*t≤14*H∨4*t=15*H:=by
 by_cases hb:b≤14
 ·left; nlinarith only[hb,hH,ht]
 right
 nlinarith only[le,ht,hH,hb]
private theorem zero_gap43 {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (pr:TerminalPointRows kind n) (hg:n.secondNumerator=0) (he:n.finalSource=1) :
  n.secondNumerator-n.firstDirection<2*n.terminalDenominator+n.finalSource:=by
 obtain ⟨wf,hr,src,hw,_,_⟩:=wall1_caseA_bounds pr hg
 have ha:=pr.first_numerator_nonneg
 have hc:=pr.cross_polynomial_nonneg
 have hv:=pr.wronskian
 have hD:=pr.D_eq
 have hF:=pr.second_factor
 have hE:=pr.cross_formula
 have hi:kind.lowAllowance=0:=by
  have hh:kind.lowAllowance=0∨kind.lowAllowance=1:=by cases kind<;>decide
  rcases hh with h|h
  ·exact h
  exact (by have:=src h; omega)
 have hc1:=pr.phi_eq
 have hl:=pr.loss
 have shift:=pr.shift_cap
 have hm:=pr.middle_plane
 have low:=pr.middle_lower
 have en:=pr.effective_pole_nonneg
 unfold TerminalPointNumbers.middlePayment TerminalPointNumbers.halfPole at hm
 omega
namespace Point39
structure ValidED47 (t a0:ℤ) (d:Spec) (P:Weight):Prop where
 zero:∀ {K r w e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H 0 c L xT →
  Range43 t H → 0≤ b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=0) → 0≤ z → (t= -512 → z=0) →
  H%16=0 → w≤ r+i → (e=1 → w< r) → (w<0 → -w≤ K) → (v=1 → e=0∧2≤ r∧w≤0∧(w<0 → 1-w≤ K)) →
  ZeroED47 a0 H (K-r+w) L xT yT → 0≤ P.localPrice K r w 0 e c L xT yT z v i b 0
 far:∀ {K r w G e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H G c L xT →
  Range43 t H → 0≤ b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=1) → (v=1 → e=1) → 0≤ z → 16∣H → H≤ G → w≤ r →
  (2*G-i≤ r∨2*G+a≤ w+r) →
  (4*(K-r+w)≤ H∨(4*(K-r+w)=2*H∧0≤ L)∨3*H≤4*(K-r+w)) →
  (K-r+w<0 → a+2*G≤ K+2*w∨2*G+r-i≤2*K+2*w) →
  FarED47 a0 H (K-r+w) yT →
  0≤ P.localPrice K r w G e c L xT yT z v i b e
 near:∀ {K r w G e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H G c L xT →
  Range43 t H → 0≤ b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=1) → 0≤ z →
  (G=H∨(G=2*H∧c=G)∨(3*H≤ G∧2*G≤3*c)) →
  K=r-w → 3*w≤2*r+3*i-4*v → (16∣H∧(v=1 → 2≤ r∧e=1)) → 0≤ L → -H≤ xT →
  Near d G H a r w i L xT yT → 0≤ P.localPrice K r w G e c L xT yT z v i b e
 main:∀ {K r w G e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H G c L xT →
  Range43 t H → 0≤ b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=1) → (v=1 → e=1) → 0≤ z →
  (G=H∨(G=2*H∧c=G)∨(G=3*H∧2*G≤3*c)∨(4*H≤ G∧4*H≤ c∧G-H≤ c)) →
  r< w → w=2*G+a-r → w≤2*r+i-4*v → 5*w≤4*G+4*r-2*e+5*i+2 →
  (2*H≤ G → d.rest*H≤ yT) →
  (G=2*H → 4*(K-r+w)≤9*H∨(4*(K-r+w)=10*H∧0≤ L)∨11*H≤4*(K-r+w)) →
  (G=3*H → (4*(K-r+w)≤15*H∧(4*(K-r+w)≤14*H∨4*(K-r+w)=15*H))∨(4*(K-r+w)=16*H∧0≤ L ∧ -H≤ xT)∨17*H≤4*(K-r+w)) →
  (G=H → Main d H (K-r+w) L xT yT) →
  (G=H → 7*H≤4*(K-r+w) → (4*(K-r+w)=7*H∧(-84+6*a0)*H≤ yT)∨8*H≤4*(K-r+w)) →
  0≤ P.localPrice K r w G e c L xT yT z v i b e
structure ValidD50 (t a0:ℤ) (d:Spec) (P:Weight) (Q:ℤ):Prop where
 zero:∀ {K r w e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H 0 c L xT →
  Range43 t H → 0≤ b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=0) → 0≤ z → (t= -512 → z=0) →
  H%16=0 → w≤ r+i → (e=1 → w< r) → (w<0 → -w≤ K) → (v=1 → e=0∧2≤ r∧w≤0∧(w<0 → 1-w≤ K)) →
  ZeroED47 a0 H (K-r+w) L xT yT → ∀ρ:ℤ,0≤ρ → (8*K-4*w-34-31*i≤ρ∧(P.C+20*Q≤P.B → 0<8*K-4*w-34-31*i → 5*(8*K-4*w-34-31*i)-40*r+66≤3*ρ)) → 0≤ P.localPrice K r w 0 e c L xT yT z v i b 0+Q*ρ
 far:∀ {K r w G e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H G c L xT →
  Range43 t H → 0≤ b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=1) → (v=1 → e=1) → 0≤ z → 16∣H → H≤ G → w≤ r →
  (2*G-i≤ r∨2*G+a≤ w+r) →
  (4*(K-r+w)≤ H∨(4*(K-r+w)=2*H∧0≤ L)∨3*H≤4*(K-r+w)) →
  (K-r+w<0 → a+2*G≤ K+2*w∨2*G+r-i≤2*K+2*w) →
  FarED47 a0 H (K-r+w) yT →
  0≤ P.localPrice K r w G e c L xT yT z v i b e
 near:∀ {K r w G e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H G c L xT →
  Range43 t H → 0≤ b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=1) → 0≤ z →
  (G=H∨(G=2*H∧c=G)∨(3*H≤ G∧2*G≤3*c)) →
  K=r-w → 3*w≤2*r+3*i-4*v → (16∣H∧(v=1 → 2≤ r∧e=1)) → 0≤ L → -H≤ xT →
  Near d G H a r w i L xT yT → 0≤ P.localPrice K r w G e c L xT yT z v i b e
 main:∀ {K r w G e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H G c L xT →
  Range43 t H → 0≤ b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=1) → (v=1 → e=1) → 0≤ z →
  (G=H∨(G=2*H∧c=G)∨(G=3*H∧2*G≤3*c)∨(4*H≤ G∧4*H≤ c∧G-H≤ c)) →
  r< w → w=2*G+a-r → w≤2*r+i-4*v → 5*w≤4*G+4*r-2*e+5*i+2 →
  (2*H≤ G → d.rest*H≤ yT) →
  (G=2*H → 4*(K-r+w)≤9*H∨(4*(K-r+w)=10*H∧0≤ L)∨11*H≤4*(K-r+w)) →
  (G=3*H → (4*(K-r+w)≤15*H∧(4*(K-r+w)≤14*H∨4*(K-r+w)=15*H))∨(4*(K-r+w)=16*H∧0≤ L ∧ -H≤ xT)∨17*H≤4*(K-r+w)) →
  (G=H → Main d H (K-r+w) L xT yT) →
  (G=H → 7*H≤4*(K-r+w) → (4*(K-r+w)=7*H∧(-84+6*a0)*H≤ yT)∨8*H≤4*(K-r+w)) →
  ∀ρ:ℤ,0≤ρ → 8*K-4*w-34-31*i≤ρ → 0≤ P.localPrice K r w G e c L xT yT z v i b e+Q*ρ
theorem ValidED47.fee50 {t a0:ℤ} {d:Spec} {P:Weight} (v:ValidED47 t a0 d P):ValidD50 t a0 d P 0:=by
 refine ⟨?_,v.far,v.near,?_⟩
 ·intro K r w e v0 i a H c L xT yT b z q rg b0 bi so src hz hsp mo hw gap hn h3 cost ρ _ _
  simpa using v.zero q rg b0 bi so src hz hsp mo hw gap hn h3 cost
 ·intro K r w G e v0 i a H c L xT yT b z q rg b0 bi so src sv hz c0 r0 w0 u0 y0 y2 y3 y4 y5 h9 ρ _ _
  simpa using v.main q rg b0 bi so src sv hz c0 r0 w0 u0 y0 y2 y3 y4 y5 h9
end Point39
theorem Point39.applyED47 {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (pr:TerminalPointRows kind n)
  (j:ℕ) (hj:4≤j)
  (b Λ h c:ℤ) (t:ℤ) (bc:ℤ) (V:ℤ)
  (a0:ℤ) (ra:Rate47 a0) (S:ℤ) (P:Weight) (pzero:P.V=0) (Q:ℤ) (qp:0≤ Q) (val:ValidD50 t a0 (dSpec47 a0) P Q)
  (range:Range43 t ((2^j:ℕ):ℤ)) (bc0:0≤bc) (bci:bc≤kind.lowAllowance)
  (so:4*kind.threeCredit-3*kind.lowAllowance+bc≤n.resultantDirection)
  (hsp:t= -512 → n.secondDenominator=0) :
  let H:ℤ:=((2 ^ j:ℕ):ℤ)
  let r:=2*n.terminalDenominator+n.finalSource
  let w:=n.secondNumerator-n.firstDirection
  let δ:=kind.lowAllowance
  let v:=kind.threeCredit
  let G:=n.secondNumerator
  let K:=n.determinantRoot
  let e:=n.finalSource
  (0< G → K-r+w<0 → n.leading+2*G≤ K+2*w∨2*G+r-δ≤2*K+2*w) →
  H∣G → H∣n.secondDenominator →
  c=G-H*((G/H) % 2) →
  H*b=4*(n.secondDenominator+K-r+w) →
  -H≤Λ → (b % 2=0 → 0≤Λ) →
  -2≤h → (G=0 → 4∣b → 0≤h) → (4∣b → -1≤h) →
  (G=H → 0<b → b % 4=1 → 0≤h) →
  (G=0 → b= -1 → -1≤ h) →
  Blend47 a0 (G/H) n.secondDenominator b 0 S →
  (0<G → 0<n.leading+2*G-w-r → 0<G+n.firstDenominator-n.crossPolynomial →
   b=0∧∃ ν:ℤ,0<ν ∧
    4*min (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial)≤H*ν ∧
    H*(ν-ν % 2)≤Λ∧ν-2≤h∧(4≤ν → 3≤h) ∧
    Blend47 a0 (G/H) n.secondDenominator b ν S) →
  ∀ρ:ℤ,0≤ρ → (8*K-4*w-34-31*δ≤ρ∧(P.C+20*Q≤P.B → 0<8*K-4*w-34-31*δ → 5*(8*K-4*w-34-31*δ)-40*r+66≤3*ρ)) →
  0≤P.score K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ bc (if 0< G then e else 0) (H*S)+Q*ρ:=by
 intro H r w δ v G K e hfar hGdiv hzdiv hc hb hL hL0 hh hh0 hh4 hh1 hhneg fresh hnear ρ qn qh
 let spec:=dSpec47 a0
 let τ:=S
 have eq:P.score K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ bc
   (if 0< G then e else 0) (H*S)=P.localPrice K r w G e c Λ (H*h) (H*τ)
   n.secondDenominator v δ bc (if 0< G then e else 0):=by
  unfold Weight.score Weight.localPrice τ
  rw[pzero]
  ring
 rw[eq]
 obtain ⟨hH,h16,_,_⟩:=H_properties j hj
 obtain ⟨hc0,hGcase,hG2⟩:=charge_properties H G c hH pr.second_numerator_nonneg hGdiv hc
 obtain ⟨hr,_,hK,hs,hshift,he1,hi,hv,hv1,src⟩:=wall1_basic pr
 have he:e=0∨e=1:=pr.second_source_simple
 have hi':0≤δ:=by clear * - hi; omega
 have hz:0≤n.secondDenominator:=pr.second_denominator_nonneg
 have hX : -2*H≤H*h:=by nlinarith only[hH,hh]
 have hr0:0 ≤ r:=by
  by_cases h:n.secondNumerator=0
  ·exact (wall1_caseA_bounds pr h).2.1
  have hgp:0<n.secondNumerator:=by have:=pr.second_numerator_nonneg; clear * - this h; omega
  by_cases hd:n.secondNumerator≤n.crossPolynomial
  ·have:=(wall1_caseB_ge pr hgp hd).2.1
   clear * - this hgp hi; omega
  exact (wall1_caseB_lt pr hgp (lt_of_not_ge hd)).2.2.1
 have hv':v+δ≤1:=by
  by_cases h:v=1
  ·have:=(hv1 h).1; clear * - this h; omega
  clear * - h hv hi; omega
 have q:Point6435 K r w e v δ n.leading H G c Λ (H*h) :=
  ⟨hH,hc0,hL,hX,by clear * - he; omega,hi',by clear * - hv hv'; omega,hr0,pr.leading_nonneg,hK,hs,
   fun h => ⟨(hv1 h).2.1,(hv1 h).2.2.1,(hv1 h).2.2.2.1⟩,
   fun h => by
    rcases he with h'|h'
    ·rw[h']; exact hr0
    rw[h']; exact he1 h h',
   by unfold r e; clear * - hj; omega⟩
 have so':4*v-3*δ+bc≤2*K-w:=by
  unfold v δ K w
  exact Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f8 ProximityPrize.SubmissionBinaryLower.fzk1 0 ⟨ζ,so,pr.S_eq,pr.det_eq,trivial⟩
 rcases hGcase with h0|hg
 ·obtain ⟨_,_,src0,hw,hn,hv3⟩:=wall1_caseA_bounds pr h0
  rw[h0] at q fresh ⊢
  rw[ite_eq_right (lt_irrefl (0:ℤ))]
  have zz:=zeroED47 a0 (K-r+w) ra hH hz hzdiv
   (by linarith only[hb]) hL0 (hh0 h0) (hhneg h0) fresh
  have mod16:H%16=0:=Int.emod_eq_zero_of_dvd h16
  have src3:v=1 → e=0:=by
   intro hx
   have hY:=threeSource pr hx
   change n.secondNumerator=0 at h0
   rw[h0] at hY
   simpa [e] using hY
  exact val.zero q range bc0 bci so' src0 hz hsp mod16 hw (zero_gap43 pr h0) hn (fun h => ⟨src3 h,hv3 h⟩) zz ρ qn qh
 have gp:0<G:=by clear * - hH hg; omega
 have zz:n.secondDenominator=0:=by rcases pr.coprime_second with h|h<;>clear * - h gp<;>omega
 have hgh:H≤G:=by clear * - hH hg; omega
 have mg:1≤ G/H:=(Int.le_ediv_iff_mul_le (by omega:0< H)).mpr (by rw[one_mul]; exact hgh)
 have hm:=charge37 hH hGdiv hc hgh
 rw[ite_eq_left gp]
 have he':=src gp
 have ve44:v=1 → e=1:=by
  intro hx
  have hY:=threeSource pr hx
  change 0< n.secondNumerator at gp
  rw[ite_eq_left gp] at hY
  exact hY
 have far:w≤ r → (2*G-δ≤ r∨2*G+n.leading≤ w+r) →
   0≤P.localPrice K r w G e c Λ (H*h) (H*τ) n.secondDenominator v δ bc e:=by
  intro hw ca
  have py:=far_parity6438 (K:=K) (r:=r) (w:=w) hH (by linarith only[hb,zz]) hL0
  exact val.far q range bc0 bci so' he' ve44 hz h16 hgh hw ca py (hfar gp)
   (farED47 ra hH (by exact Int.le_antisymm (Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f5 ProximityPrize.SubmissionBinaryLower.fzk2 0 ⟨ζ,hb,zz,trivial⟩) (Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f5 ProximityPrize.SubmissionBinaryLower.fzk2 1 ⟨ζ,hb,zz,trivial⟩)) fresh)
 by_cases hcG:n.secondNumerator≤n.crossPolynomial
 ·obtain ⟨_,h2g,hw⟩:=wall1_caseB_ge pr gp hcG
  exact add_nonneg (far hw (Or.inl h2g)) (mul_nonneg qp qn)
 obtain ⟨_,hθ,_,hLs,hv3⟩:=wall1_caseB_lt pr gp (lt_of_not_ge hcG)
 by_cases hLf:0<n.leading+2*G-w-r
 ·obtain ⟨hb0,ν,hν,hMin,hΛ,hx,hx4,two⟩:=hnear gp hLf hLs
  have hkw:K=r-w:=by rw[hb0,zz] at hb; exact Int.le_antisymm (Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f4 ProximityPrize.SubmissionBinaryLower.fzk3 0 ⟨ζ,hb,trivial⟩) (Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f4 ProximityPrize.SubmissionBinaryLower.fzk3 1 ⟨ζ,hb,trivial⟩)
  have h3w:3*w≤2*r+3*δ-4*v:=by
   rcases hv with h|h
   ·by_cases hgt:2*w>r+2*δ
    ·linarith only[hshift hgt,hθ,hkw,h]
    linarith only[hgt,hkw,hK,hi',h]
   have:=(hv1 h).2.2.1
   linarith only[this,h,hkw,hi']
  have hwit:4*(n.leading+2*G-w-r)≤H*ν∨4*G-2*(r+δ)≤H*ν:=by
   have:=pr.first_denominator_nonneg
   have:=pr.source_lower
   rcases min_cases (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial) with h|h
   ·rw[h.1] at hMin
    exact Or.inl hMin
   rw[h.1] at hMin
   right
   linarith only[pr.source_lower,pr.first_denominator_nonneg,hr,hMin]
  have hhL:0≤Λ:=hL0 (by rw[hb0]; decide)
  have hhX : -H≤H*h:=by nlinarith only[hH,hh4 (by rw[hb0]; exact dvd_zero 4)]
  have haG:G=H∨(G=2*H∧c=G)∨(3*H≤ G∧2*G≤3*c):=by
   rcases hm with hs'|hs'|hs'|hs'
   ·exact .inl hs'
   ·exact .inr (.inl hs')
   ·exact .inr (.inr ⟨le_of_eq hs'.1.symm,hs'.2⟩)
   ·exact .inr (.inr ⟨by clear * - hs' hH; omega,by clear * - hs' hH; omega⟩)
  have nw:=nearCost hH hGdiv hg (edInfo47 ra mg (by omega) two) hb0 hν hwit hΛ hx hx4
  have src3:v=1 → e=1:=by
   intro hx
   have hY:=threeSource pr hx
   change 0< n.secondNumerator at gp
   rw[ite_eq_left gp] at hY
   exact hY
  exact add_nonneg (val.near q range bc0 bci so' he' hz haG hkw h3w ⟨h16,fun h => ⟨hv3 h,src3 h⟩⟩ hhL hhX nw) (mul_nonneg qp qn)
 by_cases hw:w ≤ r
 ·exact add_nonneg (far hw (Or.inr (by clear * - hLf; omega))) (mul_nonneg qp qn)
 obtain ⟨_,_,_,_,hcase⟩:=wall1_caseC_dichotomy pr (by clear * - hH hgh; omega) (lt_of_not_ge hw)
 rcases hcase with ⟨hwr,_,h2r,_,h5,_⟩|bad
 ·have ht:H*b=4*(K-r+w):=by exact Int.le_antisymm (Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f5 ProximityPrize.SubmissionBinaryLower.fzk2 2 ⟨ζ,zz,hb,trivial⟩) (Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f5 ProximityPrize.SubmissionBinaryLower.fzk2 3 ⟨ζ,zz,hb,trivial⟩)
  have hw':r<w:=lt_of_not_ge hw
  have ht0:0≤K-r+w:=by clear * - hw' hK hi; omega
  have tm:=costMainMult37 hH ht hL0 hh4
  have bt:0≤b:=by by_contra! h'; nlinarith only[ht,ht0,h',hH]
  have lp:=edInfo47 ra mg bt fresh
  have m2:2*H≤ G → spec.rest*H≤H*τ:=by
   intro mg
   have mt:2≤G/H:=(Int.le_ediv_iff_mul_le (by clear * - hH; omega:0< H)).mpr mg
   nlinarith only[lp.mult mt bt,hH]
  have ch:G-H ≤ c:=by
   have m0:(G/H)%2≤1:=by clear * - hH; omega
   nlinarith only[hc,hH,m0]
  have hm':G=H∨(G=2*H∧c=G)∨(G=3*H∧2*G≤3*c)∨(4*H≤ G∧4*H≤ c∧G-H≤ c):=by
   rcases hm with hs'|hs'|hs'|hs'
   ·exact .inl hs'
   ·exact .inr (.inl hs')
   ·exact .inr (.inr (.inl hs'))
   ·exact .inr (.inr (.inr ⟨hs'.1,charge4 hH hGdiv hc hs'.1,ch⟩))
  refine val.main q range bc0 bci so' he' ve44 hz hm' hw' hwr h2r h5 m2 (fun _ => tm.1)
   (fun _ => tm.2.imp (fun le => ⟨le,bucket15 hH ht le⟩) id)
   (fun hq => mainCost hH ht ht0 hL0 hh4 (hh1 hq) lp hq) ?_ ρ qn qh.1
  intro hq seven
  have bg:7≤ b:=by by_contra! h'; nlinarith only[ht,h',hH,seven]
  rcases eq_or_lt_of_le bg with b7|b8
  ·have hp:G/H=1:=by rw[hq,Int.ediv_self (by omega:H≠0)]
   have py:=sevenED47 ra fresh hp b7.symm
   exact .inl ⟨by rw[←b7] at ht; omega,by nlinarith only[hH,py]⟩
  exact .inr (by nlinarith only[ht,hH,show 8≤ b by omega])
 exact False.elim (hLf bad.2.2.2.2.2.1)
