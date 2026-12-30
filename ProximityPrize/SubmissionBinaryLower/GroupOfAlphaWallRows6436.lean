import ProximityPrize.SubmissionBinaryLower.JetComplete
import ProximityPrize.SubmissionBinaryLower.NativePlaceBetaPoleForms6407
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.FifthJet
section
set_option maxHeartbeats 1500000
open Polynomial ubQ
noncomputable section
variable {F:Type*} [Field F]
local notation "E" => FractionRing F[X]
local notation "φ" => algebraMap F[X] E
def finite (x:F):AZk E where
 ord:=ubQ.ord x
 mul:=fun hx hy=>Tp x hx hy
 pow:=fun hx n=>Vj x hx n
 div:=fun hx hy=>AOi x hx hy
 add:=fun hx hy hs=>ulG x hx hy hs
 lt:=fun hx hy h=>uiJ x hx hy h
def infinity (F:Type*) [Field F]:AZk (FractionRing F[X]) where
 ord:=fun x=> -Mb x
 mul:=fun hx hy=>by rw[uc8 hx hy];ring
 pow:=fun hx n=>by rw[udA hx n];ring
 div:=fun hx hy=>by rw[ufz hx hy];ring
 add:=fun _ _ hs=>by
  have:=ukm hs
  omega
 lt:=by
  intro x y hx hy h
  obtain ⟨hn,he⟩:=usV hy hx (by omega)
  rw[add_comm]
  exact ⟨hn,congrArg Neg.neg he⟩
variable [CharP F 2] [PerfectRing F 2]
def EGH (F:Type*) [Field F] [CharP F 2] [PerfectRing F 2]:
  DQJ (FractionRing F[X]) where
 dx:=Ou
 add:=ufR
 mul:=ugO
 sq:=uhJ
 div:=uv7
theorem Local.forget {k:Branch} {m b ν L V:ℤ}
  (h:Local k m b ν L V):Local k m b 0 L V:=by
 cases k<;>simp only[Local] at h ⊢
 ·exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,fun p=>
   ⟨(h.2.2.2.2 p).1,(h.2.2.2.2 p).2.1,(h.2.2.2.2 p).2.2.1,
    fun _ h=>by omega,fun _ h=>by omega⟩⟩
 ·exact h
 ·exact h
end
end
section
inductive ABt where
 | WV
 | aux
 | skip
def ABt.Local (d:ABt) (m b ν T:ℤ):Prop:=
 match d with
 | .WV=>min 0 b-6≤T∧(2≤m→min 0 b-2≤T)∧
   (m=0→(b=0→0≤T)∧(b= -1→ -2≤T)∧(b=1→ -3≤T))∧
   (m=1→(b=3→ -4≤T)∧(b=4→ -2≤T)∧(b=5→0≤T)∧(b=6→ -3≤T)∧
    (b=0→(1≤ν→ -4≤T)∧(2≤ν→0≤T)∧(4≤ν→6≤T)))
 | .aux=> -4≤T∧(2≤m→ -2≤T)∧
   (m=0→(b=0→0≤T)∧(b= -1→ -2≤T)∧(b=1→ -2≤T))∧
   (m=1→(b=3→2≤T)∧(b=4→4≤T)∧(b=5→ -2≤T)∧(b=0→(1≤ν→0≤T)∧(4≤ν→12≤T)))
 | .skip=>T=0∧(m=1→b≠6)
theorem ABt.Local.forget {k:ABt} {m b ν T:ℤ}
  (h:ABt.Local k m b ν T):ABt.Local k m b 0 T:=by
 cases k<;>simp only[ABt.Local] at h ⊢
 ·exact ⟨h.1,h.2.1,h.2.2.1,fun p=>⟨(h.2.2.2 p).1,(h.2.2.2 p).2.1,
   (h.2.2.2 p).2.2.1,(h.2.2.2 p).2.2.2.1,fun _=>by omega⟩⟩
 ·exact ⟨h.1,h.2.1,h.2.2.1,fun p=>⟨(h.2.2.2 p).1,(h.2.2.2 p).2.1,
   (h.2.2.2 p).2.2.1,fun _=>by omega⟩⟩
 ·exact h
end
end ProximityPrize.SubmissionBinaryLower.FifthJet
end
section
namespace ProximityPrize.SubmissionBinaryLower.FifthJet
set_option maxHeartbeats 1500000
open Polynomial
noncomputable section
variable {F:Type*} [Field F] [CharP F 2]
local notation "E" => FractionRing F[X]
local notation "φ" => algebraMap F[X] E
namespace Native
variable {d:AEP (FractionRing F[X])}
variable (N:Native (F:=F) d)
include N
theorem OKl
  (src:∀ v:E,∃ a b:E,v=a^2+φ X*b^2)
  (ip:AZk E) (infty:∀ a:F[X],ip.ord (φ a)= -(a.natDegree:ℤ))
  (fp:F→AZk E)
  (BbG:∀ (x:F) (a:F[X]),(fp x).ord (φ a)=(a.rootMultiplicity x:ℤ))
  (J e:F[X]) (hJ:φ J≠0) (he:φ e≠0) (ha:(J*e).derivative≠0)
  (WU:∀ x:F,(fp x).ord (φ J)=1→(fp x).ord (φ e)=0)
  (f:E) (fn:f≠0) (fd:d.d1 f≠0)
  (H Z Y:ℤ) (hh:0<H) (hz:Z=H*(e.natDegree:ℤ)) (hy:0≤Y)
  (Kw:∀ i:ℕ,4*H*((e*hasseDeriv i J+J*hasseDeriv i e).natDegree:ℤ)≤8*Z+Y):
  ∃ (k:Branch) (w:E),w≠0∧ -(H*ip.ord w)≤CyG k Z Y∧
   (∀ x:F,k=.d→((fp x).ord w+2*((fp x).ord f-(fp x).ord (φ J)+(fp x).ord (φ e)))%8=0)∧
   ∀ x:F,Local k ((fp x).ord (φ J)) ((fp x).ord f) ((fp x).ord (f+1))
    ((fp x).ord (d.d1 f/f)) ((fp x).ord w)∧(1≤(fp x).ord (φ e)→0≤(fp x).ord w):=by
 let u:=φ J/φ e
 let A:=φ ((J*e).derivative)
 have hn:A≠0:=
  (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr ha
 have un:u≠0:=div_ne_zero hJ he
 obtain ⟨du,ns⟩:=N.u8P J e he ha
 obtain ⟨s,hs⟩:=M2i src ns f
 change f=u*g s u at hs
 subst f
 have hg:g s u≠0:=by intro h;apply fn;rw[h,mul_zero]
 let P:=(8*Z+Y)/(4*H)
 have hp:2*(e.natDegree:ℤ)≤P:=by
  apply (Int.le_ediv_iff_mul_le (by omega:0<4*H)).mpr
  rw[hz]
  linarith
 have Bbg (i:ℕ):((e*hasseDeriv i J+J*hasseDeriv i e).natDegree:ℤ)≤P:=by
  apply (Int.le_ediv_iff_mul_le (by omega:0<4*H)).mpr
  rw[mul_comm]
  exact Kw i
 have cost:P*(4*H)≤8*Z+Y:=
  (Int.le_ediv_iff_mul_le (by omega:0<4*H)).mp (le_refl P)
 obtain ⟨highE,DQU⟩:=N.M1L ip src infty s J e he hg P hp Bbg
 have localcap (x:F):=N.uye (fp x) src x (BbG x) s J e hJ he hn hg
 by_cases ee:Bcm s u=0
 ·by_cases dd:oA s u=0
  ·have C7T (p:AZk E):p.ord 1=0:=by
    have h:=p.mul (one_ne_zero:(1:E)≠0) one_ne_zero
    rw[mul_one] at h
    omega
   refine ⟨.z,1,one_ne_zero,by rw[C7T,mul_zero,neg_zero];exact le_refl _,(fun _ h=>by cases h),?_⟩
   intro x
   refine ⟨?_,fun _=>le_of_eq (C7T _).symm⟩
   refine ⟨C7T _,?_⟩
   intro hm
   obtain ⟨_,us,ds⟩:=(localcap x).2.2.2.2.2.2 hm (WU x hm)
   have hd:g s u+u*g1 s u≠0:=by
    intro h
    have h1:=d.rules.normalized_log s u
    rw[h,zero_div,mul_zero] at h1
    exact div_ne_zero fd fn h1
   have hl:=d.rules.normalized_log s u
   change d.d1 (u*g s u)/(u*g s u)=_ at hl
   rw[hl]
   exact HTR (fp x) s u un du us ds hg dd hd
  ·let w:=A^4*oA s u/(g s u)^2
   have wn:w≠0:=div_ne_zero (mul_ne_zero (pow_ne_zero 4 hn) dd) (pow_ne_zero 2 hg)
   refine ⟨.d,w,wn,?_,?_,?_⟩
   ·have hd: -(4*P)≤ ip.ord w:=DQU.resolve_left wn
    change -(H*ip.ord w)≤8*Z+Y
    linarith only[mul_le_mul_of_nonneg_left hd hh.le,cost]
   ·intro x _
    classical
    have sq:(fp x).ord A%2=0:=by
     by_contra nz
     have xt:φ (X-C x)≠0:=
      (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr (X_sub_C_ne_zero _)
     have xv:(fp x).ord (φ (X-C x))=1:=by rw[BbG,rootMultiplicity_X_sub_C];simp
     have nz':=((fp x).Jp0 d (N.ulb src x) xt xv hn (by omega)).1
     have hh:A=d.d1 (φ (J*e)):=by rw[N.ApW,hasseDeriv_one]
     rw[hh,d.IDa (N.u9J src)] at nz'
     contradiction
    obtain ⟨z,hz'⟩:=G2E s u ns ee
    have zn:z≠0:=by intro h;rw[hz',h,zero_pow (by decide:8≠0)] at dd;contradiction
    have ur:(fp x).ord u=(fp x).ord (φ J)-(fp x).ord (φ e):=(fp x).div hJ he
    unfold w
    rw[(fp x).mul un hg,(fp x).div (mul_ne_zero (pow_ne_zero 4 hn) dd) (pow_ne_zero 2 hg),
     (fp x).mul (pow_ne_zero 4 hn) dd,(fp x).pow hn,(fp x).pow hg,hz',(fp x).pow zn]
    omega
   intro x
   obtain ⟨_,low,_,Qw,reg,_,unit⟩:=localcap x
   refine ⟨?_,fun h=>(Qw h).2.resolve_left wn⟩
   have ld: -3≤(fp x).ord w:=low.resolve_left wn
   obtain ⟨z,hz'⟩:=G2E s u ns ee
   have zn:z≠0:=by intro h;rw[hz',h,zero_pow (by decide:8≠0)] at dd;contradiction
   have even:(fp x).ord w % 2=0:=by
    unfold w
    rw[(fp x).div (mul_ne_zero (pow_ne_zero 4 hn) dd) (pow_ne_zero 2 hg),
     (fp x).mul (pow_ne_zero 4 hn) dd,(fp x).pow hn,(fp x).pow hg,hz',(fp x).pow zn]
    omega
   refine ⟨by omega,fun hm hb=>(reg hm hb).2.resolve_left wn,?_⟩
   intro hm
   obtain ⟨au,us,_⟩:=unit hm (WU x hm)
   obtain ⟨u0,u1,_,u3⟩:=Mwx (fp x) s u ns un hn us au hg ee dd ld
   exact ⟨u0,u1,u3⟩
 ·let w:=A^8*Bcm s u/(g s u)^2
  have wn:w≠0:=div_ne_zero (mul_ne_zero (pow_ne_zero 8 hn) ee) (pow_ne_zero 2 hg)
  refine ⟨.e,w,wn,?_,(fun _ h=>by cases h),?_⟩
  ·have he': -(8*P)≤ ip.ord w:=highE.resolve_left wn
   change -(H*ip.ord w)≤16*Z+2*Y
   linarith only[mul_le_mul_of_nonneg_left he' hh.le,cost]
  intro x
  obtain ⟨low,_,mult,Qw,reg,E1o,unit⟩:=localcap x
  refine ⟨?_,fun h=>(Qw h).1.resolve_left wn⟩
  refine ⟨low.resolve_left wn,fun hm=>(mult hm).resolve_left wn,
   fun hm hb=>(reg hm hb).1.resolve_left wn,fun hm hb hv=>(E1o hm hb hv).resolve_left wn,?_⟩
  intro hm
  obtain ⟨au,us,_⟩:=unit hm (WU x hm)
  obtain ⟨_,u1,u2,u3⟩:=Mwu (fp x) s u un hn us au hg ee
  exact ⟨u1,u2,u3,fun hb=>(ICt (fp x) s u un hn us au hg ee hb).1,
   fun hb=>(ICt (fp x) s u un hn us au hg ee hb).2⟩
end Native
end
end ProximityPrize.SubmissionBinaryLower.FifthJet
namespace ProximityPrize.SubmissionBinaryLower.FifthJet
set_option maxHeartbeats 1500000
open Polynomial ubQ
noncomputable section
variable {F:Type*} [Field F]
local notation "E" => FractionRing F[X]
local notation "φ" => algebraMap F[X] E
variable [CharP F 2] [PerfectRing F 2]
theorem Mr5 (J e:F[X]) (hJ:J≠0) (he:e≠0)
  (ha:(J*e).derivative≠0)
  (WU:∀ x:F,(J.rootMultiplicity x:ℤ)=1→(e.rootMultiplicity x:ℤ)=0)
  (f:E) (fn:f≠0) (fd:Ou f≠0)
  (H Z Y:ℤ) (hh:0<H) (hz:Z=H*(e.natDegree:ℤ)) (hy:0≤Y)
  (Kw:∀ i:ℕ,4*H*((e*hasseDeriv i J+J*hasseDeriv i e).natDegree:ℤ)≤8*Z+Y):
  ∃ (k:Branch) (w:E),w≠0∧H*Mb w≤CyG k Z Y∧
   (∀ x:F,k=.d→(ord x w+2*(ord x f-(J.rootMultiplicity x:ℤ)+(e.rootMultiplicity x:ℤ)))%8=0)∧
   ∀ x:F,Local k (J.rootMultiplicity x:ℤ) (ord x f) (ord x (f+1))
    (ord x (Ou f/f)) (ord x w)∧(1≤(e.rootMultiplicity x:ℤ)→0≤ord x w):=by
 obtain ⟨d,N⟩:=us7 F
 have hd:(EGH F).dx (φ X)=1:=by
  change Ou (φ X)=1
  rw[ufU,derivative_X,map_one]
 have heq:d.d1 f=Ou f:=
  N.HeJ ukv (EGH F) hd f
 have hx:∀ P:F[X],P≠0→φ P≠0:=fun P hp=>
  (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr hp
 have ip (a:F[X]):(infinity F).ord (φ a)= -(a.natDegree:ℤ):=
  congrArg Neg.neg (AAJ a)
 have ep (x:F) (a:F[X]):(finite x).ord (φ a)=(a.rootMultiplicity x:ℤ):=
  AKm x a
 obtain ⟨k,w,wn,deg,div72,localBounds⟩:=N.OKl ukv
  (infinity F) ip finite ep J e (hx J hJ) (hx e he) ha
  (fun x=>by rw[ep,ep];exact WU x) f fn (by rwa [heq]) H Z Y hh hz hy Kw
 refine ⟨k,w,wn,?_,?_,?_⟩
 ·change -(H* -Mb w)≤_ at deg
  simpa only [mul_neg,neg_neg] using deg
 ·intro x h
  have dx:=div72 x h
  rw[ep,ep] at dx
  exact dx
 ·intro x
  have L:=localBounds x
  rw[ep,heq,ep] at L
  exact L
end
end ProximityPrize.SubmissionBinaryLower.FifthJet
namespace ProximityPrize.SubmissionBinaryLower.FifthJet
set_option maxHeartbeats 1500000
noncomputable section
namespace ABt
variable {F:Type*} [Field F] [CharP F 2]
section
variable (s:Coeff F) (u:F)
def raw:F:=u^4*(g3 s u)^2+g2 s u*(BU9 s u+u)
def alt:F:=c0 s u*c2 s u+u^4*(c3 s u)^2
def Aya (A:F):F:=A^10*raw s u/(u^4*(g s u)^2)
def BHN (A:F):F:=A^6*alt s u/(u^2*(g s u)^2)
theorem HaM:BU9 s u+u=(g s u+u)+u^4*g4 s u:=by
 rw[HW6]
 linear_combination -CharTwo.two_eq_zero (R:=F)*(u^4*g4 s u)
theorem GXp:alt s u=(g s u+u*g1 s u)*(g2 s u+u*g3 s u)+u^2*(g2 s u)^2:=by
 unfold alt g g1 g2 g3
 rw[add_pow_char _ _ 2]
 linear_combination -CharTwo.two_eq_zero (R:=F)*(
  u*(c1 s u*c2 s u+c0 s u*c3 s u)+
  u^2*(2*c1 s u*c3 s u+(c2 s u)^2)+2*u^3*c2 s u*c3 s u+2*u^4*(c3 s u)^2)
private theorem pair_zero {u a b:F} (ns:∀ z:F,z^2≠u) (h:a^2+u*b^2=0):a=0:=by
 by_cases z:b=0
 ·rw[z,zero_pow (by decide:2≠0),mul_zero,add_zero] at h
  exact (sq_eq_zero_iff).mp h
 exfalso
 apply ns (a/b)
 rw[div_pow]
 apply (div_eq_iff (pow_ne_zero 2 z)).mpr
 linear_combination h-CharTwo.two_eq_zero (R:=F)*(u*b^2)
private theorem IdC {u a b c d:F} (ns:∀ z:F,z^2≠u)
  (h:a^4+u*b^4+u^2*c^4+u^3*d^4=0):a=0:=by
 apply pair_zero (b:=c) ns
 apply pair_zero (b:=b^2+u*d^2) ns
 rw[add_pow_char _ _ 2,add_pow_char _ _ 2]
 convert h using 1
 ring
private theorem mX (x y:F):(x+y)^4=x^4+y^4:=by
 simpa using add_pow_char_pow x y 2 2
theorem Jiw (ns:∀ z:F,z^2≠u) (zero:raw s u=0):
  alt s u=u^4*(s.e^8*c2 s u+s.d^8*c3 s u):=by
 let L:=s.c^2+u*s.i^2
 let R:=s.d^2+u*s.j^2
 have l4:c2 s u=L^4:=by unfold L c2;rw[mX];ring
 have r4:c3 s u=R^4:=by unfold R c3;rw[mX];ring
 have A:=IdC (a:=L*s.a^2+u*R*s.d^2+u*R^2)
  (b:=L*(s.b^2+1)+R*s.a^2)
  (c:=L*s.c^2+R*(s.b^2+1)) (d:=L*s.d^2+R*s.c^2) ns
 have h:L*s.a^2+u*R*s.d^2+u*R^2=0:=by
  apply A
  unfold raw g2 g3 BU9 at zero
  rw[l4,r4] at zero
  simp only[mX,one_pow,mul_pow]
  convert zero using 1
  ring
 have h4:=congrArg (fun x:F=>x^4) h
 simp only[mX,zero_pow (by decide:4≠0)] at h4
 unfold alt c0
 rw[l4,r4]
 linear_combination h4-CharTwo.two_eq_zero (R:=F)*(u^4*R^4*s.d^8)
end
section
variable (p:AZk F) (s:Coeff F) (u:F)
omit [CharP F 2] in
theorem AZG {x:F} {a b:ℤ} (h:p.lb (x^8) a)
  (test:∀ n:ℤ,a≤n→n % 8=0→b≤n):p.lb (x^8) b:=by
 by_cases z:x^8=0
 ·exact Or.inl z
 exact Or.inr (test _ (h.resolve_left z) (p.IBS x z))
omit [CharP F 2] in
theorem CG5:p.ord (1:F)=0:=by
 have a:=p.mul (one_ne_zero:(1:F)≠0) one_ne_zero
 rw[mul_one] at a
 omega
theorem standard (hu:u≠0) (us:p.ord u=1) (n:ℤ)
  (h:p.lb (g s u) n):
  p.lb (raw s u) (n-2+min n 1)∧p.lb (alt s u) (2*n-2):=by
 obtain ⟨a,b,c,d,e,t,i,j⟩:=p.uqY s u hu (Or.inl us) n h
 have u1:p.lb u 1:=Or.inr us.ge
 have u2:=p.Aze hu 2
 have u3:=p.Aze hu 3
 have u4:=p.Aze hu 4
 have C:p.lb (c2 s u) (n-2):=(c.weaken (by omega)).add ((u4.mul i).weaken (by omega))
 have D:p.lb (c3 s u) (n-3):=(d.weaken (by omega)).add ((u4.mul j).weaken (by omega))
 have Z:p.lb (c0 s u) n:=a.add ((u4.mul e).weaken (by omega))
 have L:p.lb (BU9 s u+u) (min n 1):=by
  unfold BU9
  exact ((((a.weaken (by omega)).add ((u1.mul b).weaken (by omega))).add
   ((u2.mul c).weaken (by omega))).add ((u3.mul d).weaken (by omega))).add (u1.weaken (by omega))
 have N:p.lb (g2 s u) (n-2):=C.add ((u1.mul D).weaken (by omega))
 have J:=u4.mul (D.AEK 2 (by decide))
 exact ⟨(J.weaken (by omega)).add (N.mul L),((Z.mul C).weaken (by omega)).add (J.weaken (by omega))⟩
theorem principal (hu:u≠0) (us:p.ord u=1) (n:ℤ)
  (h:p.lb (g s u) n) (n0: -4≤n) (n1:n≤ -2):
  p.lb (raw s u) (-4)∧
  (raw s u=0→(∀ z:F,z^2≠u)→p.lb (alt s u) (if n= -4 then -8 else 0)):=by
 obtain ⟨a,b,c,d,e,_,i,j⟩:=p.uqY s u hu (Or.inl us) n h
 have u1:p.lb u 1:=Or.inr us.ge
 have u2:=p.Aze hu 2
 have u3:=p.Aze hu 3
 have u4:=p.Aze hu 4
 have a0:=AZG p (b:=0) a (by omega)
 have b0:=AZG p (b:=0) b (by omega)
 have c0':=AZG p (b:=0) c (by omega)
 have d0:=AZG p (b:=0) d (by omega)
 have i0:=AZG p (b:= -8) i (by omega)
 have j0:=AZG p (b:= -8) j (by omega)
 have C:p.lb (c2 s u) (-4):=(c0'.weaken (by omega)).add ((u4.mul i0).weaken (by omega))
 have D:p.lb (c3 s u) (-4):=(d0.weaken (by omega)).add ((u4.mul j0).weaken (by omega))
 have L:p.lb (BU9 s u+u) 0:=
  (((a0.add ((u1.mul b0).weaken (by omega))).add ((u2.mul c0').weaken (by omega))).add
   ((u3.mul d0).weaken (by omega))).add (u1.weaken (by omega))
 have N:p.lb (g2 s u) (-4):=C.add ((u1.mul D).weaken (by omega))
 refine ⟨((u4.mul (D.AEK 2 (by decide))).weaken (by omega)).add ((N.mul L).weaken (by omega)),?_⟩
 intro z ns
 rw[Jiw s u ns z]
 split<;>rename_i eq
 ·have e0:=AZG p (b:= -8) e (by omega)
  exact (u4.mul ((e0.mul C).add ((d0.mul D).weaken (by omega)))).weaken (by omega)
 ·have e0:=AZG p (b:=0) e (by omega)
  exact (u4.mul ((e0.mul C).add ((d0.mul D).weaken (by omega)))).weaken (by omega)
theorem Aud (hu:u≠0) (us:p.ord u=1) (hg:g s u≠0) (h:p.ord (g s u)= -5):
  p.lb (raw s u) (-9)∧alt s u≠0:=by
 obtain ⟨a,b,c,d,e,t,i,j⟩:=p.uqY s u hu (Or.inl us) (-5) (Or.inr h.ge)
 have u1:p.lb u 1:=Or.inr us.ge
 have u2:=p.Aze hu 2
 have u3:=p.Aze hu 3
 have u4:=p.Aze hu 4
 have a0:=AZG p (b:=0) a (by omega)
 have b0:=AZG p (b:=0) b (by omega)
 have c0':=AZG p (b:=0) c (by omega)
 have d0:=AZG p (b:= -8) d (by omega)
 have i0:=AZG p (b:= -8) i (by omega)
 have j0:=AZG p (b:= -8) j (by omega)
 have A:p.lb (c0 s u) (-4):=(a0.weaken (by omega)).add
  ((u4.mul (AZG p (b:= -8) e (by omega))).weaken (by omega))
 have B:p.lb (c1 s u) (-4):=(b0.weaken (by omega)).add
  ((u4.mul (AZG p (b:= -8) t (by omega))).weaken (by omega))
 have C:p.lb (c2 s u) (-4):=(c0'.weaken (by omega)).add ((u4.mul i0).weaken (by omega))
 have D:p.lb (c3 s u) (-8):=d0.add ((u4.mul j0).weaken (by omega))
 have M:p.lb (s.a^8+u*s.b^8+u^2*s.c^8+u) 0:=
  ((a0.add ((u1.mul b0).weaken (by omega))).add ((u2.mul c0').weaken (by omega))).add
   (u1.weaken (by omega))
 have L:p.lb (BU9 s u+u) (-5):=by
  unfold BU9
  rw[add_right_comm _ (u^3*s.d^8) u]
  exact (M.weaken (by omega)).add ((u3.mul d0).weaken (by omega))
 constructor
 ·have id:raw s u=c2 s u*(BU9 s u+u)+
    u*c3 s u*(s.a^8+u*s.b^8+u^2*s.c^8+u)+u^8*c3 s u*s.j^8:=by
   unfold raw g3 g2 BU9 c3
   linear_combination CharTwo.two_eq_zero (R:=F)*(u^4*s.d^8*(s.d^8+u^4*s.j^8))
  rw[id]
  exact (((C.mul L).weaken (by omega)).add (((u1.mul D).mul M).weaken (by omega))).add
   ((((p.Aze hu 8).mul D).mul j0).weaken (by omega))
 ·have nd:¬ p.lb (c3 s u) (-7):=by
   intro hi
   have g0:p.lb (g s u) (-4):=
    ((A.add ((u1.mul B).weaken (by omega))).add ((u2.mul C).weaken (by omega))).add
     ((u3.mul hi).weaken (by omega))
   have:=g0.resolve_left hg
   omega
  unfold AZk.lb at nd
  push Not at nd
  have dn:=nd.1
  have dc:=D.resolve_left dn
  have z:=mul_ne_zero (pow_ne_zero 4 hu) (pow_ne_zero 2 dn)
  have zp:=p.mul (pow_ne_zero 4 hu) (pow_ne_zero 2 dn)
  rw[p.pow hu,p.pow dn] at zp
  rcases A.mul C with lo|lo
  ·unfold alt;rw[lo,zero_add];exact z
  by_cases x:c0 s u*c2 s u=0
  ·unfold alt;rw[x,zero_add];exact z
  exact (p.distinct x z (by omega)).1
end
section
variable (p:AZk F) (s:Coeff F) (u:F)
def A8O:Coeff F:={s with b:=s.b+1}
theorem C6b:g (A8O s) u=g s u+u:=by
 unfold g A8O c0 c1 c2 c3
 simp only[show (s.b+1)^8=s.b^8+1 by simpa using add_pow_char_pow s.b (1:F) 2 3]
 ring
theorem Wu (hu:u≠0) (us:p.ord u=1) (ν:ℤ)
  (h:p.lb (g s u+u) (1+ν)) (v:1≤ν):
  p.lb (raw s u) 2∧(2≤ν→p.lb (raw s u) 6)∧
  (raw s u=0→(∀ z:F,z^2≠u)→p.lb (alt s u) 4)∧
  (4≤ν→p.lb (raw s u) 12∧
   (raw s u=0→(∀ z:F,z^2≠u)→p.lb (alt s u) 16)):=by
 rw[← C6b] at h
 obtain ⟨a,b,c,d,e,_,i,j⟩:=p.uqY (A8O s) u hu (Or.inl us) (1+ν) h
 simp only[A8O] at a b c d e i j
 have u1:p.lb u 1:=Or.inr us.ge
 have u2:=p.Aze hu 2
 have u3:=p.Aze hu 3
 have u4:=p.Aze hu 4
 have a8:=AZG p (b:=8) a (by omega)
 have b8:=AZG p (b:=8) b (by omega)
 have c0':=AZG p (b:=0) c (by omega)
 have d0:=AZG p (b:=0) d (by omega)
 have i0:=AZG p (b:=0) i (by omega)
 have j0:=AZG p (b:=0) j (by omega)
 have C:p.lb (c2 s u) 0:=c0'.add ((u4.mul i0).weaken (by omega))
 have D:p.lb (c3 s u) 0:=d0.add ((u4.mul j0).weaken (by omega))
 have lp:BU9 s u+u=s.a^8+u*(s.b+1)^8+u^2*s.c^8+u^3*s.d^8:=by
  unfold BU9
  rw[show (s.b+1)^8=s.b^8+1 by simpa using add_pow_char_pow s.b (1:F) 2 3]
  ring
 have base:p.lb (s.a^8+u*(s.b+1)^8) 8:=a8.add ((u1.mul b8).weaken (by omega))
 refine ⟨?_,?_,?_,?_⟩
 ·unfold raw g2 g3
  rw[lp]
  have L:=((base.weaken (m:=2) (by omega)).add ((u2.mul c0').weaken (by omega))).add
   ((u3.mul d0).weaken (by omega))
  exact ((u4.mul (D.AEK 2 (by decide))).weaken (by omega)).add
   (((C.add ((u1.mul D).weaken (by omega))).mul L).weaken (by omega))
 ·intro hn
  have c8:=AZG p (b:=8) c (by omega)
  have C4:p.lb (c2 s u) 4:=(c8.weaken (by omega)).add ((u4.mul i0).weaken (by omega))
  have L:=((base.weaken (m:=3) (by omega)).add ((u2.mul c8).weaken (by omega))).add
   ((u3.mul d0).weaken (by omega))
  have M:p.lb (s.a^8+u*s.b^8+u^2*s.c^8+u) 8:=by
   rw[add_right_comm _ (u^2*s.c^8) u,add_assoc _ (u*s.b^8) u,
    show u*s.b^8+u=u*(s.b+1)^8 by
     rw[show (s.b+1)^8=s.b^8+1 by simpa using add_pow_char_pow s.b (1:F) 2 3]
     ring]
   exact base.add ((u2.mul c8).weaken (by omega))
  have L3:p.lb (BU9 s u+u) 3:=by rw[lp];exact L
  have id:raw s u=c2 s u*(BU9 s u+u)+
    u*c3 s u*(s.a^8+u*s.b^8+u^2*s.c^8+u)+u^8*c3 s u*s.j^8:=by
   unfold raw g3 g2 BU9 c3
   linear_combination CharTwo.two_eq_zero (R:=F)*(u^4*s.d^8*(s.d^8+u^4*s.j^8))
  rw[id]
  exact (((C4.mul L3).weaken (by omega)).add (((u1.mul D).mul M).weaken (by omega))).add
   ((((p.Aze hu 8).mul D).mul j0).weaken (by omega))
 ·intro z ns
  have e0:=AZG p (b:=0) e (by omega)
  rw[Jiw s u ns z]
  exact (u4.mul ((e0.mul C).add (d0.mul D))).weaken (by omega)
 ·intro hn
  have c8:=AZG p (b:=8) c (by omega)
  have d8:=AZG p (b:=8) d (by omega)
  have e8:=AZG p (b:=8) e (by omega)
  have C4:p.lb (c2 s u) 4:=(c8.weaken (by omega)).add ((u4.mul i0).weaken (by omega))
  have D4:p.lb (c3 s u) 4:=(d8.weaken (by omega)).add ((u4.mul j0).weaken (by omega))
  have L:=(base.add ((u2.mul c8).weaken (by omega))).add ((u3.mul d8).weaken (by omega))
  refine ⟨?_,?_⟩
  ·unfold raw g2 g3
   rw[lp]
   exact ((u4.mul (D4.AEK 2 (by decide))).weaken (by omega)).add
    (((C4.add ((u1.mul D4).weaken (by omega))).mul L).weaken (by omega))
  intro z ns
  rw[Jiw s u ns z]
  exact (u4.mul ((e8.mul C4).add (d8.mul D4))).weaken (by omega)
theorem Ofe {A f:F} (hu:u≠0) (us:p.ord u=1) (hg:g s u≠0)
  (hn:A≠0) (az:p.ord A=0) (fn:f≠0) (fp:f+1≠0)
  (hf:g s u=u/f) (ns:∀ z:F,z^2≠u):
  (Aya s u A≠0→ABt.Local .WV 1 (p.ord f) (p.ord (f+1)) (p.ord (Aya s u A)))∧
  (raw s u=0→BHN s u A≠0→ABt.Local .aux 1 (p.ord f) (p.ord (f+1)) (p.ord (BHN s u A)))∧
  (alt s u=0→p.ord f≠6):=by
 have go:p.ord (g s u)=1-p.ord f:=by rw[hf,p.div hu fn,us]
 have p1 (n:ℤ) (a:p.lb (raw s u) n):
   p.lb (Aya s u A) (n-4-2*(1-p.ord f)):=by
  unfold Aya
  have x:=((p.Aze hn 10).mul a).div (mul_ne_zero (pow_ne_zero 4 hu) (pow_ne_zero 2 hg))
  apply x.weaken
  rw[p.mul (pow_ne_zero 4 hu) (pow_ne_zero 2 hg),p.pow hu,p.pow hg]
  omega
 have p2 (n:ℤ) (a:p.lb (alt s u) n):
   p.lb (BHN s u A) (n-2-2*(1-p.ord f)):=by
  unfold BHN
  have x:=((p.Aze hn 6).mul a).div (mul_ne_zero (pow_ne_zero 2 hu) (pow_ne_zero 2 hg))
  apply x.weaken
  rw[p.mul (pow_ne_zero 2 hu) (pow_ne_zero 2 hg),p.pow hu,p.pow hg]
  omega
 have base:=standard p s u hu us (1-p.ord f) (Or.inr go.ge)
 have princ (lo:3≤p.ord f) (hi:p.ord f≤5):=
  principal p s u hu us (1-p.ord f) (Or.inr go.ge) (by omega) (by omega)
 have nr (h:p.ord f=0) (e:1≤p.ord (f+1)):=
  Wu p s u hu us (p.ord (f+1)) (by
   have z:g s u+u=u*(f+1)/f:=by rw[hf];field_simp;ring
   rw[z]
   right
   rw[p.div (mul_ne_zero hu fp) fn,p.mul hu fp,us,h];omega) e
 have s6 (h:p.ord f=6):=Aud p s u hu us hg (by omega)
 refine ⟨?_,?_,fun a b=>(s6 b).2 a⟩
 ·intro nz
  have v:=(p1 _ base.1).resolve_left nz
  have pc (lo:3≤p.ord f) (hi:p.ord f≤5):=
   (p1 _ (princ lo hi).1).resolve_left nz
  refine ⟨by omega,by omega,by omega,fun _=>⟨?_,?_,?_,?_,?_⟩⟩
  ·intro h;have:=pc (by omega) (by omega);omega
  ·intro h;have:=pc (by omega) (by omega);omega
  ·intro h;have:=pc (by omega) (by omega);omega
  ·intro h;have:=(p1 _ (s6 h).1).resolve_left nz;omega
  ·intro h
   refine ⟨fun x=>?_,fun x=>?_,fun x=>?_⟩
   ·have:=(p1 _ (nr h x).1).resolve_left nz;omega
   ·have:=(p1 _ ((nr h (by omega)).2.1 x)).resolve_left nz;omega
   ·have:=(p1 _ ((nr h (by omega)).2.2.2 x).1).resolve_left nz;omega
 ·intro zero nz
  have v:=(p2 _ base.2).resolve_left nz
  have pc (lo:3≤p.ord f) (hi:p.ord f≤5):=
   (p2 _ ((princ lo hi).2 zero ns)).resolve_left nz
  refine ⟨by omega,by omega,by omega,fun _=>⟨?_,?_,?_,?_⟩⟩
  ·intro h;have:=pc (by omega) (by omega);split_ifs at this<;>omega
  ·intro h;have:=pc (by omega) (by omega);split_ifs at this<;>omega
  ·intro h;have:=pc (by omega) (by omega);split_ifs at this<;>omega
  ·intro h
   constructor
   ·intro x
    have:=(p2 _ ((nr h x).2.2.1 zero ns)).resolve_left nz
    omega
   ·intro x
    have:=(p2 _ (((nr h (by omega)).2.2.2 x).2 zero ns)).resolve_left nz
    omega
end
section
variable (s:Coeff F) (u A:F)
def t1:F:=A*g1 s u/g s u
def t2:F:=A^3*g2 s u/g s u
def t3:F:=A^4*g3 s u/g s u
def t4:F:=A^7*g4 s u/g s u
theorem Eqy (hu:u≠0) (hg:g s u≠0):
  Aya s u A=A^2*(t3 s u A)^2+t2 s u A*t4 s u A+
   t2 s u A*A^3*(A/u)^4*(1+u/g s u)∧
  BHN s u A=A*(A/u+t1 s u A)*(A/u*t2 s u A+t3 s u A)+(t2 s u A)^2:=by
 unfold Aya BHN raw t1 t2 t3 t4
 rw[HaM,GXp]
 constructor<;>field_simp<;>ring
variable (d:AEP F) (J e:F)
theorem IBW (he:e*u=J):
  let A:=e*d.d1 J+J*d.d1 e
  let B:=Bzm d J e
  let C:=CUH d J e
  let f:=g s u
  A*g1 s u=e^2*d.d1 f∧
  A^3*g2 s u=A*e^4*d.d2 f+e^3*B*d.d1 f∧
  A^4*g3 s u=A*e^6*d.d3 f+e^4*C*d.d1 f:=by
 dsimp only
 obtain ⟨a,b,c,_⟩:=uzI d J e u he
 obtain ⟨x,y,z,_⟩:=d.chain s u
 rw[←a,←b,←c,x,y,z]
 refine ⟨by ring,?_,?_⟩
 ·linear_combination -CharTwo.two_eq_zero (R:=F)*(e^6*d.d1 u*d.d2 u*g1 s u)
 ·linear_combination -CharTwo.two_eq_zero (R:=F)*(e^8*d.d1 u*d.d3 u*g1 s u)
variable (p:AZk F)
theorem B03 (h:e*u=J) (hg:g s u≠0)
  {a b c r t LG AyX Lc Ata BVu BLa BUM BZh:ℤ}
  (ha:p.lb (e*d.d1 J+J*d.d1 e) a) (hb:p.lb (Bzm d J e) b)
  (hc:p.lb (CUH d J e) c) (hr:p.lb (DAS d J e) r) (ht:p.lb e t)
  (h1:p.lb (d.d1 (g s u)) LG) (h2:p.lb (d.d2 (g s u)) AyX)
  (h3:p.lb (d.d3 (g s u)) Lc) (h4:p.lb (d.d4 (g s u)) Ata)
  (Kw:
   let n:=p.ord (g s u)
   BVu+n≤2*t+LG∧BLa+n≤a+4*t+AyX∧BLa+n≤3*t+b+LG∧
   BUM+n≤a+6*t+Lc∧BUM+n≤4*t+c+LG∧
   BZh+n≤3*a+8*t+Ata∧BZh+n≤2*a+7*t+b+Lc∧BZh+n≤a+6*t+2*b+AyX∧
   BZh+n≤5*t+2*a+r+LG∧BZh+n≤5*t+3*b+LG∧BZh+n≤5*t+a+b+c+LG):
  let A:=e*d.d1 J+J*d.d1 e
  p.lb (t1 s u A) BVu∧p.lb (t2 s u A) BLa∧p.lb (t3 s u A) BUM∧p.lb (t4 s u A) BZh:=by
 dsimp only[t1,t2,t3,t4] at Kw ⊢
 obtain ⟨x,y,z⟩:=IBW s u d J e h
 rw[x,y,z]
 refine ⟨(((ht.AEK 2 (by decide)).mul h1).div hg).weaken (by omega),?_,?_,?_⟩
 ·have a1:=(ha.mul (ht.AEK 4 (by decide))).mul h2
  have a2:=((ht.AEK 3 (by decide)).mul hb).mul h1
  exact (((a1.weaken (m:=BLa+p.ord (g s u)) (by omega)).add (a2.weaken (by omega))).div hg).weaken (by omega)
 ·have a1:=(ha.mul (ht.AEK 6 (by decide))).mul h3
  have a2:=((ht.AEK 4 (by decide)).mul hc).mul h1
  exact (((a1.weaken (m:=BUM+p.ord (g s u)) (by omega)).add (a2.weaken (by omega))).div hg).weaken (by omega)
 ·exact ((p.GTb d s J e u h ha hb hc hr ht h1 h2 h3 h4 (k:=BZh+p.ord (g s u))
   (by omega)).div hg).weaken (by omega)
theorem u2W (hu:u≠0) (hg:g s u≠0)
  {a l b BVu BLa BUM BZh v w:ℤ} (ha:p.lb A a) (hl:p.lb (A/u) l) (hf:p.lb (u/g s u) b)
  (h1:p.lb (t1 s u A) BVu) (h2:p.lb (t2 s u A) BLa) (h3:p.lb (t3 s u A) BUM)
  (h4:p.lb (t4 s u A) BZh)
  (Kw:
   v≤2*a+2*BUM∧v≤BLa+BZh∧v≤BLa+3*a+4*l+min 0 b∧
   w≤a+min l BVu+min (l+BLa) BUM∧w≤2*BLa):
  p.lb (Aya s u A) v∧p.lb (BHN s u A) w:=by
 obtain ⟨x,y⟩:=Eqy s u A hu hg
 rw[x,y]
 have z:p.lb (1:F) 0:=Or.inr (CG5 p).ge
 have f:=(z.weaken (m:=min 0 b) (by omega)).add (hf.weaken (by omega))
 have P:=(hl.weaken (m:=min l BVu) (by omega)).add (h1.weaken (by omega))
 have Q:=((hl.mul h2).weaken (m:=min (l+BLa) BUM) (by omega)).add (h3.weaken (by omega))
 exact ⟨(((((ha.AEK 2 (by decide)).mul (h3.AEK 2 (by decide))).weaken (by omega)).add
  ((h2.mul h4).weaken (by omega))).add
   ((((h2.mul (ha.AEK 3 (by decide))).mul (hl.AEK 4 (by decide))).mul f).weaken (by omega))),
  (((ha.mul P).mul Q).weaken (by omega)).add ((h2.AEK 2 (by decide)).weaken (by omega))⟩
theorem SJX {t:F} (hc:B85 d t) (ht:t≠0) (htv:p.ord t= -1)
  (hu:e*u=J) (un:u≠0) (hg:g s u≠0) (u0:p.ord u≤0) {P z:ℤ}
  (hz:2*z≤P) (z0:0≤z) (den:p.lb e (-z))
  (a:p.lb (e*d.d1 J+J*d.d1 e) (-P)) (b:p.lb (e*d.d2 J+J*d.d2 e) (-P))
  (c:p.lb (e*d.d3 J+J*d.d3 e) (-P)) (r:p.lb (e*d.d4 J+J*d.d4 e) (-P)):
  let A:=e*d.d1 J+J*d.d1 e
  p.lb (Aya s u A) (-10*P+min 0 (p.ord (u/g s u)-4*p.ord u))∧p.lb (BHN s u A) (-6*P):=by
 obtain ⟨e1,e2,e3,_⟩:=p.Brb d hc ht (Or.inr htv) e (-z) den
 obtain ⟨B,C,D⟩:=p.DZs d den (e1.weaken (by omega)) (e2.weaken (by omega))
  (e3.weaken (by omega)) a b c r
 have g0:p.lb (g s u) (p.ord (g s u)):=Or.inr (le_refl _)
 obtain ⟨g1',g2',g3',g4'⟩:=p.Brb d hc ht (Or.inr htv) _ _ g0
 obtain ⟨q1,q2,q3,q4⟩:=B03 s u d J e p hu hg a B C D den g1' g2' g3' g4'
  (BVu:= -P) (BLa:= -3*P) (BUM:= -4*P) (BZh:= -7*P) (by omega)
 exact u2W s u _ p un hg a (a.div un) (b:=p.ord (u/g s u))
  (Or.inr (le_refl _)) q1 q2 q3 q4 (by omega)
end
section
variable (s y:Coeff F) (u:F) (d:AEP F)
theorem LKE (du:d.d1 u≠0) (inv:g s u*g y u=1):
  g1 s u*g y u+g s u*g1 y u=0∧
  g2 s u*g y u+g1 s u*g1 y u+g s u*g2 y u=0∧
  g3 s u*g y u+g2 s u*g1 y u+g1 s u*g2 y u+g s u*g3 y u=0∧
  g4 s u*g y u+g3 s u*g1 y u+g2 s u*g2 y u+g1 s u*g3 y u+g s u*g4 y u=0:=by
 obtain ⟨a,b,c,e⟩:=d.chain s u
 obtain ⟨f,g',h,i⟩:=d.chain y u
 obtain ⟨l,m,n,o⟩:=d.D8s 1
 rw[one_pow,←inv,d.m1,a,f] at l
 rw[one_pow,←inv,d.m2,a,b,f,g'] at m
 rw[one_pow,←inv,d.m3,a,b,c,f,g',h] at n
 rw[one_pow,←inv,d.m4,a,b,c,e,f,g',h,i] at o
 have v1:g1 s u*g y u+g s u*g1 y u=0:=by
  apply mul_left_cancel₀ du
  linear_combination l
 have v2:g2 s u*g y u+g1 s u*g1 y u+g s u*g2 y u=0:=by
  apply mul_left_cancel₀ (pow_ne_zero 2 du)
  linear_combination m-d.d2 u*v1
 have v3:g3 s u*g y u+g2 s u*g1 y u+g1 s u*g2 y u+g s u*g3 y u=0:=by
  apply mul_left_cancel₀ (pow_ne_zero 3 du)
  linear_combination n-d.d3 u*v1-CharTwo.two_eq_zero (R:=F)*(d.d1 u*d.d2 u*g1 s u*g1 y u)
 refine ⟨v1,v2,v3,?_⟩
 apply mul_left_cancel₀ (pow_ne_zero 4 du)
 linear_combination o-d.d4 u*v1-d.d2 u^2*v2-d.d1 u^2*d.d2 u*v3-
  CharTwo.two_eq_zero (R:=F)*(d.d1 u*d.d3 u*g1 s u*g1 y u)
private theorem K2 (a b c d P Q R S:F)
  (l:a+P=0) (m:b+a*P+Q=0) (n:c+b*P+a*Q+R=0)
  (o:d+c*P+b*Q+a*R+S=0):
  a=P∧b=P^2+Q∧c=P^3+R∧d=P^4+P^2*Q+Q^2+S:=by
 have a1:a=P:=by linear_combination l-CharTwo.two_eq_zero (R:=F)*P
 subst a
 have b1:b=P^2+Q:=by linear_combination m-CharTwo.two_eq_zero (R:=F)*(P^2+Q)
 subst b
 have c1:c=P^3+R:=by linear_combination n-CharTwo.two_eq_zero (R:=F)*(P^3+P*Q+R)
 subst c
 exact ⟨rfl,rfl,rfl,by linear_combination o-CharTwo.two_eq_zero (R:=F)*(P^4+P^2*Q+Q^2+S+P*R)⟩
theorem IcA (du:d.d1 u≠0) (inv:g s u*g y u=1) (hs:g s u≠0) (hy:g y u≠0):
  let a:=g1 s u/g s u
  let b:=g2 s u/g s u
  let c:=g3 s u/g s u
  let e:=g4 s u/g s u
  let P:=g1 y u/g y u
  let Q:=g2 y u/g y u
  let R:=g3 y u/g y u
  let S:=g4 y u/g y u
  a=P∧b=P^2+Q∧c=P^3+R∧e=P^4+P^2*Q+Q^2+S:=by
 dsimp only
 obtain ⟨l,m,n,o⟩:=LKE s y u d du inv
 apply K2
 ·field_simp;linear_combination l
 ·field_simp;linear_combination m
 ·field_simp;linear_combination n
 ·field_simp;linear_combination o
theorem MpR (du:d.d1 u≠0) (inv:g s u*g y u=1) (hs:g s u≠0) (hy:g y u≠0)
  (un:u≠0) (A:F):
  let P:=g1 y u/g y u
  let Q:=g2 y u/g y u
  let R:=g3 y u/g y u
  let S:=g4 y u/g y u
  Aya s u A=A^10*(R^2+Q^3+P^2*S+Q*S+(P^2+Q)*(1+u/g s u)/u^4)∧
  BHN s u A=A^6*((P^2+Q)/u^2+(P*Q+R)/u+P*R+Q^2):=by
 dsimp only
 have p0:Aya s u A=A^10*((g3 s u/g s u)^2+(g2 s u/g s u)*(g4 s u/g s u)+
   (g2 s u/g s u)*(1+u/g s u)/u^4):=by
  unfold Aya raw
  rw[HaM];field_simp;ring
 have a0:BHN s u A=A^6*((1/u+g1 s u/g s u)*(g2 s u/g s u/u+g3 s u/g s u)+(g2 s u/g s u)^2):=by
  unfold BHN
  rw[GXp];field_simp
 obtain ⟨l,m,n,o⟩:=IcA s y u d du inv hs hy
 rw[p0,a0,l,m,n,o,add_pow_char _ _ 2,add_pow_char _ _ 2]
 constructor
 ·linear_combination CharTwo.two_eq_zero (R:=F)*(A^10*((g1 y u/g y u)^6+
   (g1 y u/g y u)^4*(g2 y u/g y u)+(g1 y u/g y u)^2*(g2 y u/g y u)^2))
 ·linear_combination CharTwo.two_eq_zero (R:=F)*(A^6*((g1 y u/g y u)^3/u+(g1 y u/g y u)^4))
end
section
variable (s:Coeff F) (u:F) (d:AEP F) (J e:F) (p:AZk F)
theorem Oef (du:d.d1 u≠0) (un:u≠0) (us:p.ord u=0)
  (hg:g s u≠0) {A:F} (z:p.lb A 0)
  (y:Coeff F) (inv:g s u*g y u=1)
  (hy:g y u≠0) (l:p.ord (g y u)=1)
  (v:p.lb (u/g s u) 1) (a:p.lb (g1 y u) 0) (b:p.lb (g2 y u) 0)
  (c:p.lb (g3 y u) 0) (r:p.lb (g4 y u) 0):
  p.lb (Aya s u A) (-3)∧p.lb (BHN s u A) (-2):=by
 obtain ⟨i,j⟩:=MpR s y u d du inv hg hy un A
 rw[i,j]
 have P:=(a.div hy).weaken (m:= -1) (by omega)
 have Q:=(b.div hy).weaken (m:= -1) (by omega)
 have R:=(c.div hy).weaken (m:= -1) (by omega)
 have S:=(r.div hy).weaken (m:= -1) (by omega)
 have X:=(P.AEK 2 (by decide)).weaken (m:= -2) (by decide)
 have B:=X.add (Q.weaken (by decide))
 have Z:p.lb (1:F) 0:=Or.inr (CG5 p).ge
 have K:=(B.mul (Z.add (v.weaken (by decide)))).div (pow_ne_zero 4 un)
 have v2:=p.pow un 2
 have v4:=p.pow un 4
 have low:=((((R.AEK 2 (by decide)).weaken (m:= -3) (by decide)).add
  ((Q.AEK 3 (by decide)).weaken (by decide))).add
   ((X.mul S).weaken (by decide))).add ((Q.mul S).weaken (by decide))
 have lo2:=(((B.div (pow_ne_zero 2 un)).weaken (m:= -2) (by omega)).add
  ((((P.mul Q).add (R.weaken (by decide))).div un).weaken (by omega))).add
   ((P.mul R).weaken (by decide))
 exact ⟨((z.AEK 10 (by decide)).mul (low.add (K.weaken (by omega)))).weaken (by decide),
  ((z.AEK 6 (by decide)).mul (lo2.add ((Q.AEK 2 (by decide)).weaken (by decide)))).weaken (by decide)⟩
theorem SDb {t:F} (hc:B85 d t) (ht:t≠0) (htv:p.ord t=1)
  (hu:e*u=J) (un:u≠0) (du:d.d1 u≠0) (hg:g s u≠0)
  {f:F} (hf:u/g s u=f) (ns:∀ z:F,z^2≠u)
  (hn:e*d.d1 J+J*d.d1 e≠0) {m z:ℤ}
  (hm:0≤m) (hz:0≤z) (eo:p.ord e=z) (uo:p.ord u=m-z)
  (a:0≤p.ord (e*d.d1 J+J*d.d1 e)) (am:m-1≤p.ord (e*d.d1 J+J*d.d1 e))
  (b:p.lb (Bzm d J e) 0) (c:p.lb (CUH d J e) 0) (r:p.lb (DAS d J e) 0)
  (mm:m≠1) (ν:ℤ):
  let A:=e*d.d1 J+J*d.d1 e
  (Aya s u A≠0→ABt.Local .WV m (p.ord f) ν (p.ord (Aya s u A)-6*z)∧
   (m=0→0<z→min 0 (p.ord f)≤p.ord (Aya s u A)-6*z))∧
  (BHN s u A≠0→ABt.Local .aux m (p.ord f) ν (p.ord (BHN s u A))):=by
 let A:=e*d.d1 J+J*d.d1 e
 have ac:p.lb A (p.ord A):=Or.inr (le_refl _)
 have a0:p.lb A 0:=Or.inr a
 change 0≤p.ord A at a
 change m-1≤p.ord A at am
 have den:p.lb e z:=Or.inr eo.ge
 have fv:p.lb (u/g s u) (p.ord f):=Or.inr (by rw[hf])
 have go:p.ord (g s u)=m-z-p.ord f:=by
  have:=p.div un hg
  rw[hf] at this
  omega
 have gv:p.lb (g s u) (p.ord (g s u)):=Or.inr (le_refl _)
 obtain ⟨a1,a2,a3,a4⟩:=p.Brb d hc ht (Or.inl htv) _ _ gv
 have base:p.lb (Aya s u A) (min 0 (p.ord f)-6)∧p.lb (BHN s u A) (-4):=by
  obtain ⟨l1,l2,l3,l4⟩:=B03 s u d J e p hu hg ac b c r den a1 a2 a3 a4
   (BVu:= -1) (BLa:= -2) (BUM:= -3) (BZh:= -4) (by omega)
  exact u2W s u A p un hg ac (ac.div un) fv l1 l2 l3 l4 (by omega)
 have AA0 (m1:1≤p.ord A):
   p.lb (Aya s u A) (min 0 (p.ord f)-2)∧p.lb (BHN s u A) (-2):=by
  obtain ⟨l1,l2,l3,l4⟩:=B03 s u d J e p hu hg ac b c r den a1 a2 a3 a4
   (BVu:= -1) (BLa:= -1) (BUM:= -2) (BZh:= -1) (by omega)
  exact u2W s u A p un hg ac (ac.div un) fv l1 l2 l3 l4 (by omega)
 have zerom (zero:m=0):
   (p.ord f=0→p.lb (Aya s u A) 0∧p.lb (BHN s u A) 0)∧
   (p.ord f= -1→p.lb (Aya s u A) (-2)∧p.lb (BHN s u A) (-2))∧
   (p.ord f=1→p.lb (Aya s u A) (-3)∧p.lb (BHN s u A) (-2)):=by
  by_cases hz1:1≤z
  ·obtain ⟨l1,l2,l3,l4⟩:=B03 s u d J e p hu hg ac b c r den a1 a2 a3 a4
    (BVu:=1) (BLa:=2) (BUM:=3) (BZh:=4) (by omega)
   have Qw (f0: -1≤p.ord f):p.lb (Aya s u A) 0∧p.lb (BHN s u A) 0:=
    u2W s u A p un hg ac (ac.div un) fv l1 l2 l3 l4 (by omega)
   exact ⟨fun h=>Qw (by omega),fun h=>⟨(Qw (by omega)).1.weaken (by decide),
    (Qw (by omega)).2.weaken (by decide)⟩,
    fun h=>⟨(Qw (by omega)).1.weaken (by decide),(Qw (by omega)).2.weaken (by decide)⟩⟩
  have GpS:p.lb e 0:=den.weaken hz
  have unit:p.ord u=0:=by omega
  have reg (h0:p.ord f≤0):
    p.lb (Aya s u A) (2*p.ord f)∧p.lb (BHN s u A) (2*p.ord f):=by
   obtain ⟨r1,r2,r3,r4⟩:=p.umY d hc ht htv (g s u) (gv.weaken (by omega))
   obtain ⟨l1,l2,l3,l4⟩:=B03 s u d J e p hu hg ac b c r GpS r1 r2 r3 r4
    (BVu:=p.ord f) (BLa:=p.ord f) (BUM:=p.ord f) (BZh:=p.ord f) (by omega)
   exact u2W s u A p un hg ac (ac.div un) fv l1 l2 l3 l4 (by omega)
  refine ⟨fun h=>⟨(reg (by omega)).1.weaken (by omega),(reg (by omega)).2.weaken (by omega)⟩,
   fun h=>⟨(reg (by omega)).1.weaken (by omega),(reg (by omega)).2.weaken (by omega)⟩,?_⟩
  intro so
  by_cases hp:1≤p.ord A
  ·exact ⟨(AA0 hp).1.weaken (by omega),(AA0 hp).2⟩
  have az:p.ord A=0:=by omega
  obtain ⟨y,iy⟩:=u1z (u4r hc.split ns) (g s u)⁻¹
  have yn:g y u≠0:=by rw[←iy];exact inv_ne_zero hg
  have inv:g s u*g y u=1:=by rw[←iy,mul_inv_cancel₀ hg]
  have yo:p.ord (g y u)=1:=by
   have:=p.mul hg yn
   rw[inv,CG5] at this
   omega
  obtain ⟨r1,r2,r3,r4⟩:=p.umY d hc ht htv (g y u) (Or.inr (by omega))
  obtain ⟨l1,l2,l3,l4⟩:=B03 y u d J e p hu yn ac b c r GpS r1 r2 r3 r4
   (BVu:= -1) (BLa:= -1) (BUM:= -1) (BZh:= -1) (by omega)
  have DUY (t:F) (k:ℕ) (h:p.lb (A^k*t/g y u) (-1)):p.lb t 0:=by
   by_cases zero:t=0
   ·exact Or.inl zero
   have av:=pow_ne_zero k hn
   have h':=h.resolve_left (div_ne_zero (mul_ne_zero av zero) yn)
   rw[p.div (mul_ne_zero av zero) yn,p.mul av zero,p.pow hn,az,yo] at h'
   right;omega
  apply Oef s u d p du un unit hg a0 y inv yn yo (fv.weaken so.ge)
  ·apply DUY _ 1
   rw[pow_one]
   exact l1
  ·exact DUY _ 3 l2
  ·exact DUY _ 4 l3
  ·exact DUY _ 7 l4
 refine ⟨?_,fun q=>⟨base.2.resolve_left q,fun h=>(AA0 (by omega)).2.resolve_left q,
  fun x=>⟨fun y=>((zerom x).1 y).2.resolve_left q,fun y=>((zerom x).2.1 y).2.resolve_left q,
   fun y=>((zerom x).2.2 y).2.resolve_left q⟩,fun h=>False.elim (mm h)⟩⟩
 intro q
 by_cases z0:z=0
 ·rw[z0,mul_zero,sub_zero]
  exact ⟨⟨base.1.resolve_left q,fun h=>(AA0 (by omega)).1.resolve_left q,
   fun x=>⟨fun y=>((zerom x).1 y).1.resolve_left q,fun y=>((zerom x).2.1 y).1.resolve_left q,
    fun y=>((zerom x).2.2 y).1.resolve_left q⟩,fun h=>False.elim (mm h)⟩,fun _ h=>by omega⟩
 obtain ⟨l1,l2,l3,l4⟩:=B03 s u d J e p hu hg ac b c r den a1 a2 a3 a4
  (BVu:=2*z-1) (BLa:=3*z-1) (BUM:=4*z-1) (BZh:=5*z-1) (by omega)
 have gen:=(u2W s u A p un hg ac (ac.div un) fv l1 l2 l3 l4
  (v:=6*z+min 0 (p.ord f)-2) (w:=0) (by omega)).1.resolve_left q
 have Qw (h:m=0):=(u2W s u A p un hg ac (ac.div un) fv l1 l2 l3 l4
  (v:=6*z+min 0 (p.ord f)) (w:=0) (by omega)).1.resolve_left q
 unfold A at gen Qw
 exact ⟨⟨by omega,fun _=>by omega,fun x=>by have:=Qw x;omega,
  fun h=>False.elim (mm h)⟩,fun x _=>by have:=Qw x;omega⟩
end
end ABt
end
end ProximityPrize.SubmissionBinaryLower.FifthJet
namespace ProximityPrize.SubmissionBinaryLower.FifthJet
section
set_option maxHeartbeats 1500000
open Polynomial ubQ
noncomputable section
namespace Native
open ABt
variable {F:Type*} [Field F] [CharP F 2]
local notation "E" => FractionRing F[X]
local notation "φ" => algebraMap F[X] E
variable {d:AEP (FractionRing F[X])}
variable (N:Native (F:=F) d)
include N
theorem Joe (p:AZk E)
  (src:∀ v:E,∃ a b:E,v=a^2+φ X*b^2)
  (infty:∀ a:F[X],p.ord (φ a)= -(a.natDegree:ℤ))
  (s:Coeff E) (J e:F[X]) (hJ:φ J≠0) (he:φ e≠0)
  (hg:g s (φ J/φ e)≠0) (P:ℤ)
  (hz:2*(e.natDegree:ℤ)≤P) (deg:e.natDegree≤J.natDegree)
  (Kw:∀ i:ℕ,((e*hasseDeriv i J+J*hasseDeriv i e).natDegree:ℤ)≤P):
  let A:=φ ((J*e).derivative)
  let u:=φ J/φ e
  p.lb (Aya s u A) (-10*P+min 0 (p.ord (u/g s u)-4*p.ord u))∧p.lb (BHN s u A) (-6*P):=by
 have xn:φ (X:F[X])≠0:=
  (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr X_ne_zero
 have xt:p.ord (φ X)= -1:=by rw[infty,natDegree_X];norm_num
 have q (i:ℕ):p.lb (φ e*φ (hasseDeriv i J)+φ J*φ (hasseDeriv i e)) (-P):=by
  right
  rw[← map_mul,← map_mul,← map_add,infty]
  exact neg_le_neg (Kw i)
 dsimp only
 rw[← N.Brc J e]
 have uo:p.ord (φ J/φ e)≤0:=by rw[p.div hJ he,infty,infty];omega
 apply SJX s (φ J/φ e) d (φ J) (φ e) p (N.u9J src) xn xt
  (mul_div_cancel₀ _ he) (div_ne_zero hJ he) hg uo hz (by omega)
 ·exact Or.inr (infty e).ge
 ·rw[N.ApW,N.ApW]
  exact q 1
 ·rw[N.map2,N.map2]
  exact q 2
 ·rw[N.D8p,N.D8p]
  exact q 3
 ·rw[N.D8q,N.D8q]
  exact q 4
theorem Jm8 (p:AZk E)
  (src:∀ v:E,∃ a b:E,v=a^2+φ X*b^2)
  (x:F) (BbG:∀ a:F[X],p.ord (φ a)=(a.rootMultiplicity x:ℤ))
  (s:Coeff E) (J e:F[X]) (hJ:φ J≠0) (he:φ e≠0)
  (ha:φ ((J*e).derivative)≠0)
  (du:d.d1 (φ J/φ e)≠0) (ns:∀ z:E,z^2≠φ J/φ e)
  (hg:g s (φ J/φ e)≠0) (WU:p.ord (φ J)=1→p.ord (φ e)=0)
  (f:E) (fn:f≠0) (fp:f+1≠0) (hf:g s (φ J/φ e)=φ J/φ e/f):
  let A:=φ ((J*e).derivative)
  let u:=φ J/φ e
  let m:=p.ord (φ J)
  (Aya s u A≠0→ABt.Local .WV m (p.ord f) (p.ord (f+1)) (p.ord (Aya s u A)-6*p.ord (φ e))∧
   (m=0→0<p.ord (φ e)→min 0 (p.ord f)≤p.ord (Aya s u A)-6*p.ord (φ e)))∧
  (raw s u=0→BHN s u A≠0→ABt.Local .aux m (p.ord f) (p.ord (f+1)) (p.ord (BHN s u A)))∧
  (alt s u=0→m=1→p.ord f≠6):=by
 dsimp only
 by_cases hm:p.ord (φ J)=1
 ·obtain ⟨av,us,_⟩:=(N.uye p src x BbG s J e hJ he ha hg).2.2.2.2.2.2 hm (WU hm)
  have r:=Ofe p s (φ J/φ e) (div_ne_zero hJ he) us hg ha av fn fp hf ns
  rw[hm,WU hm,mul_zero,sub_zero]
  exact ⟨fun hv=>⟨r.1 hv,fun h=>by omega⟩,r.2.1,fun v _=>r.2.2 v⟩
 classical
 have xn:φ (X-C x)≠0:=
  (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr (X_sub_C_ne_zero _)
 have xt:p.ord (φ (X-C x))=1:=by
  rw[BbG,rootMultiplicity_X_sub_C];simp
 have regular (a:F[X]):0≤p.ord (φ a):=by rw[BbG];exact Int.natCast_nonneg _
 have den:p.lb (φ e) 0:=Or.inr (regular _)
 have jd:=p.umY d (N.ulb src x) xn xt (φ J) (Or.inr (regular _))
 have ed:=p.umY d (N.ulb src x) xn xt (φ e) den
 have base:p.lb (φ J) 0:=Or.inr (regular _)
 have q {x y:E} (hx:p.lb x 0) (hy:p.lb y 0):
   p.lb (φ e*x+φ J*y) 0:=((den.mul hx).weaken (by decide)).add ((base.mul hy).weaken (by decide))
 obtain ⟨b,c,r⟩:=p.DZs d den ed.1 ed.2.1 ed.2.2.1 (q jd.1 ed.1)
  (q jd.2.1 ed.2.1) (q jd.2.2.1 ed.2.2.1) (q jd.2.2.2 ed.2.2.2)
 have az:p.lb (φ e*d.d1 (φ J)+φ J*d.d1 (φ e)) (p.ord (φ ((J*e).derivative))):=by
  rw[N.Brc]
  exact Or.inr (le_refl _)
 have mt:=p.mul hJ he
 rw[← map_mul] at mt
 have hd:=(p.Brb d (N.ulb src x) xn (Or.inl xt)
   (φ (J*e)) (p.ord (φ (J*e))) (Or.inr (le_refl _))).1
 rw[N.ApW,hasseDeriv_one] at hd
 have low:=hd.resolve_left ha
 have z0:=regular e
 have am:p.ord (φ J)-1≤p.ord (φ ((J*e).derivative)):=by omega
 have fh:φ J/φ e/g s (φ J/φ e)=f:=by
  rw[hf]
  exact div_div_cancel₀ (div_ne_zero hJ he)
 rw[←N.Brc] at ha am
 have a0:=regular ((J*e).derivative)
 rw[←N.Brc] at a0
 have m:=SDb s (φ J/φ e) d (φ J) (φ e) p (N.ulb src x) xn xt
  (mul_div_cancel₀ _ he) (div_ne_zero hJ he) du hg fh ns ha (regular J) z0 rfl
  (p.div hJ he) a0 am (b.weaken (by decide)) (c.weaken (by decide)) (r.weaken (by decide)) hm (p.ord (f+1))
 rw[N.Brc] at m
 exact ⟨m.1,fun _=>m.2,fun _ h=>False.elim (hm h)⟩
end Native
end
end
section
open Polynomial ubQ ABt
set_option maxHeartbeats 1500000
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "φ" => algebraMap F[X] E
end
end ProximityPrize.SubmissionBinaryLower.FifthJet
namespace ProximityPrize.SubmissionBinaryLower.ube.MY
structure Weight where
 A:ℤ
 B:ℤ
 C:ℤ
 D:ℤ
 F:ℤ
 E:ℤ
 L:ℤ
 X:ℤ
 V:ℤ
 T:ℤ
 P:ℤ
 I:ℤ
 N:ℤ
 J:ℤ
 S:ℤ
def Weight.score (t:Weight) (K r w G e c Λ X V z v i b joint S:ℤ):ℤ:=
 t.A*K+t.B*r-t.C*w-t.D*G-t.F*e+t.E*c+t.L*Λ+t.X*X+t.V*V+
  t.T*z-t.P*v+t.I*i-t.N*b+t.J*joint+t.S*S
inductive BXH where
 | YF | h32 | h64 | BnX | C9e | sp
def BXH.bound (t:BXH) (H:ℤ):Prop:=
 match t with
 | .YF=>H=16
 | .h32=>H=32
 | .h64=>H=64
 | .BnX=>H=128∨H=256
 | .C9e=>512≤H
 | .sp=>H=512
inductive Method where
 | simple | DgU | psi1 | aux | skip
end ProximityPrize.SubmissionBinaryLower.ube.MY
namespace ProximityPrize.SubmissionBinaryLower.ube
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
open MY
namespace MY
def table (t:BXH) (d:FifthJet.Branch) (m:Method):Weight:=
 match t,d,m with
 | .YF,.e,.simple=>⟨120,129,73,72,48,14,10,8,2,0,291,652,331,0,0⟩
 | .YF,.d,.simple=>⟨120,127,76,66,50,14,9,10,0,0,291,652,331,0,0⟩
 | .h32,.e,.simple=>⟨8790,8006,4960,4482,3413,717,424,738,143,0,19920,44136,22073,0,0⟩
 | .h32,.d,.simple=>⟨3018,1924,1363,1416,767,171,134,267,40,188,5858,12979,6494,0,0⟩
 | .h32,.e,.DgU=>⟨11401,13313,7217,6776,6900,693,569,0,0,0,29294,64926,32455,0,752⟩
 | .h32,.e,.psi1=>⟨11401,13313,7217,6776,6900,693,569,0,0,0,29294,64926,32455,0,752⟩
 | .h32,.e,.aux=>⟨7215,5148,2590,4419,2590,1067,306,534,0,729,14647,32468,16227,0,107⟩
 | .h32,.d,.DgU=>⟨11401,13313,7217,6776,6900,693,569,0,0,0,29294,64926,32455,0,752⟩
 | .h32,.d,.psi1=>⟨11401,13313,7217,6776,6900,693,569,0,0,0,29294,64926,32455,0,752⟩
 | .h32,.d,.aux=>⟨7215,5148,2590,4419,2590,1067,306,534,0,729,14647,32468,16227,0,107⟩
 | .h64,.e,.DgU=>⟨57569,65944,34595,35384,34116,2524,3348,0,0,0,146471,324570,162279,0,3667⟩
 | .h64,.e,.aux=>⟨72132,51377,24956,45128,26013,10556,3447,5189,0,7293,146471,324566,162279,0,1052⟩
 | .h64,.e,.skip=>⟨753,729,557,279,276,100,0,93,0,4,1747,3932,1971,0,0⟩
 | .h64,.e,.psi1=>⟨57569,65944,34595,35384,34116,2524,3348,0,0,0,146471,324570,162279,0,3667⟩
 | .h64,.d,.DgU=>⟨57569,65944,34595,35384,34116,2524,3348,0,0,0,146471,324570,162279,0,3667⟩
 | .h64,.d,.aux=>⟨72132,51377,24956,45128,26013,10556,3447,5189,0,7293,146471,324566,162279,0,1052⟩
 | .h64,.d,.skip=>⟨753,729,557,279,276,100,0,93,0,4,1747,3932,1971,0,0⟩
 | .h64,.d,.psi1=>⟨57569,65944,34595,35384,34116,2524,3348,0,0,0,146471,324570,162279,0,3667⟩
 | .BnX,.e,.DgU=>⟨114205,132799,68403,71490,68115,4282,7225,0,0,0,292942,649120,324558,0,7099⟩
 | .BnX,.e,.psi1=>⟨114205,132799,68403,71490,68115,4282,7225,0,0,0,292942,649120,324558,0,7099⟩
 | .BnX,.e,.aux=>⟨13540,11162,4645,9351,6057,3033,725,782,0,1644,29294,64914,32455,0,274⟩
 | .BnX,.e,.skip=>⟨19593,19680,14752,7391,7391,2531,29,2425,0,0,46303,104289,52153,0,0⟩
 | .BnX,.d,.DgU=>⟨114205,132799,68403,71490,68115,4282,7225,0,0,0,292942,649120,324558,0,7099⟩
 | .BnX,.d,.psi1=>⟨114205,132799,68403,71490,68115,4282,7225,0,0,0,292942,649120,324558,0,7099⟩
 | .BnX,.d,.aux=>⟨13540,11162,4645,9351,6057,3033,725,782,0,1644,29294,64914,32455,0,274⟩
 | .BnX,.d,.skip=>⟨19593,19680,14752,7391,7391,2531,29,2425,0,0,46303,104289,52153,0,0⟩
 | .C9e,.e,.DgU=>⟨57518,65996,34317,35320,123500,1819,3466,0,0,0,146471,324572,162279,0,3578⟩
 | .C9e,.e,.psi1=>⟨57518,65996,34317,35320,123500,1819,3466,0,0,0,146471,324572,162279,0,3578⟩
 | .C9e,.e,.aux=>⟨108999,138009,36738,102699,247000,64413,6353,0,0,30918,292942,649124,324558,0,5153⟩
 | .C9e,.e,.skip=>⟨746,736,555,276,1461,92,0,92,0,1,1747,3932,1971,0,0⟩
 | .C9e,.d,.DgU=>⟨57518,65996,34317,35320,123500,1819,3466,0,0,0,146471,324572,162279,0,3578⟩
 | .C9e,.d,.psi1=>⟨57518,65996,34317,35320,123500,1819,3466,0,0,0,146471,324572,162279,0,3578⟩
 | .C9e,.d,.aux=>⟨108999,138009,36738,102699,247000,64413,6353,0,0,30918,292942,649124,324558,0,5153⟩
 | .C9e,.d,.skip=>⟨746,736,555,276,1461,92,0,92,0,1,1747,3932,1971,0,0⟩
 | .sp,.e,.DgU=>⟨57623,65895,34357,35548,123500,2127,3555,0,0,378102,146471,324576,162279,192501,3557⟩
 | .sp,.e,.psi1=>⟨57623,65895,34357,35548,123500,2127,3555,0,0,378102,146471,324576,162279,192501,3557⟩
 | .sp,.e,.aux=>⟨109691,137315,36611,103378,247000,64537,6485,0,0,652015,292942,649122,324558,347357,5163⟩
 | .sp,.e,.skip=>⟨868,861,653,321,1729,114,0,107,0,0,2038,4588,2299,3458,0⟩
 | .sp,.d,.DgU=>⟨57623,65895,34357,35548,123500,2127,3555,0,0,378102,146471,324576,162279,192501,3557⟩
 | .sp,.d,.psi1=>⟨57623,65895,34357,35548,123500,2127,3555,0,0,378102,146471,324576,162279,192501,3557⟩
 | .sp,.d,.aux=>⟨109691,137315,36611,103378,247000,64537,6485,0,0,652015,292942,649122,324558,347357,5163⟩
 | .sp,.d,.skip=>⟨868,861,653,321,1729,114,0,107,0,0,2038,4588,2299,3458,0⟩
 | _,_,_=>⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩
end MY
end
section
inductive BFz (AEy lU AE7 AEq mY AHD AJi ADw:ℚ):Prop where
 | H86 (b0:4*lU+32≤mY)
   (row:580*524288+332*lU+154*mY+1164*ADw+1324*AJi≤240*AE7+516*AEq+292*AEy+2608*AHD):BFz AEy lU AE7 AEq mY AHD AJi ADw
 | DgN (b0:4*lU+32≤mY)
   (row:568*524288+432*lU+176*mY+1164*ADw+1324*AJi≤240*AE7+508*AEq+304*AEy+2608*AHD):BFz AEy lU AE7 AEq mY AHD AJi ADw
 | skip (b0:4*lU+64≤mY)
   (row:572*524288-32*lU+300*mY+1164*ADw≤194*AE7+600*AEq+444*AEy+1312*AHD):BFz AEy lU AE7 AEq mY AHD AJi ADw
 | P4316ZOpenm0 (b0:4*lU+32≤mY)
   (row:1189089024+1424*lU+1006*mY+4684*ADw+5192*AJi≤822*AE7+2312*AEq+580*AEy+10388*AHD):BFz AEy lU AE7 AEq mY AHD AJi ADw
 | P4432PsiMidm0 (b0:4*lU+64≤mY) (b1:mY≤15104)
   (row:44265159168+64248*lU+29145*mY+177096*ADw+194136*AJi≤34632*AE7+79044*AEq+41280*AEy+388380*AHD):BFz AEy lU AE7 AEq mY AHD AJi ADw
 | P4432PsiMidm1 (b0:4*lU+64≤mY) (b1:mY≤15104)
   (row:44265159168+32280*lU+29145*mY+177096*ADw+194136*AJi≤42624*AE7+63060*AEq+25296*AEy+388380*AHD):BFz AEy lU AE7 AEq mY AHD AJi ADw
 | P4432AuxMidm0 (b0:4*lU+64≤mY) (b1:mY≤15104)
   (row:44368573440+33384*lU+26193*mY+177096*ADw+194136*AJi≤41232*AE7+66012*AEq+26712*AEy+388548*AHD):BFz AEy lU AE7 AEq mY AHD AJi ADw
 | P4432PsiBigm0 (b0:4*lU+64≤mY) (b1:15104≤mY)
   (row:28422773888+41832*lU+91715*mY+118064*ADw+129428*AJi≤22672*AE7+53508*AEq+27460*AEy+258904*AHD):BFz AEy lU AE7 AEq mY AHD AJi ADw
 | P4432PsiBigm1 (b0:4*lU+64≤mY) (b1:15104≤mY)
   (row:28422773888+19976*lU+91715*mY+118064*ADw+129428*AJi≤28136*AE7+42580*AEq+16532*AEy+258904*AHD):BFz AEy lU AE7 AEq mY AHD AJi ADw
 | P4432AuxBigm0 (b0:4*lU+64≤mY) (b1:15104≤mY)
   (row:14170494592+14584*lU+47234*mY+59032*ADw+64712*AJi≤13928*AE7+21572*AEq+10576*AEy+129452*AHD):BFz AEy lU AE7 AEq mY AHD AJi ADw
 | P4464PsiMidm0 (b0:4*lU+128≤mY) (b1:mY≤7808)
   (row:44188893696+62544*lU+28982*mY+177096*ADw+194136*AJi≤34536*AE7+79164*AEq+42288*AEy+388308*AHD):BFz AEy lU AE7 AEq mY AHD AJi ADw
 | P4464PsiMidm1 (b0:4*lU+128≤mY) (b1:mY≤7808)
   (row:44188893696+27312*lU+28982*mY+177096*ADw+194136*AJi≤43344*AE7+61548*AEq+24672*AEy+388308*AHD):BFz AEy lU AE7 AEq mY AHD AJi ADw
 | P4464AuxMidm0 (b0:4*lU+128≤mY) (b1:mY≤7808)
   (row:44190860544+41772*lU+23012*mY+177096*ADw+194136*AJi≤43320*AE7+61644*AEq+31056*AEy+388356*AHD):BFz AEy lU AE7 AEq mY AHD AJi ADw
 | P4464PsiBigm0 (b0:4*lU+128≤mY) (b1:7808≤mY)
   (row:144406550784+212624*lU+457411*mY+590328*ADw+647140*AJi≤114794*AE7+264448*AEq+134728*AEy+1294312*AHD):BFz AEy lU AE7 AEq mY AHD AJi ADw
 | P4464PsiBigm1 (b0:4*lU+128≤mY) (b1:7808≤mY)
   (row:144406550784+100048*lU+457411*mY+590328*ADw+647140*AJi≤142938*AE7+208160*AEq+78440*AEy+1294312*AHD):BFz AEy lU AE7 AEq mY AHD AJi ADw
 | P4464AuxBigm0 (b0:4*lU+128≤mY) (b1:7808≤mY)
   (row:28856987392+28136*lU+94064*mY+118064*ADw+129428*AJi≤28424*AE7+41956*AEq+20128*AEy+258856*AHD):BFz AEy lU AE7 AEq mY AHD AJi ADw
 | P44128PsiMidm0 (b0:4*lU+256≤mY) (b1:mY≤4096)
   (row:20605493561600+29977200*lU+13698220*mY+82646000*ADw+90599600*AJi≤16108000*AE7+36944400*AEq+19093200*AEy+181199200*AHD):BFz AEy lU AE7 AEq mY AHD AJi ADw
 | P44128PsiMidm1 (b0:4*lU+256≤mY) (b1:mY≤4096)
   (row:20605493561600+14054000*lU+13698220*mY+82646000*ADw+90599600*AJi≤20088800*AE7+28982800*AEq+11131600*AEy+181199200*AHD):BFz AEy lU AE7 AEq mY AHD AJi ADw
 | P44128AuxMidm0 (b0:4*lU+256≤mY) (b1:mY≤4096)
   (row:14723647629600+7121200*lU+10294852*mY+59032800*ADw+64714000*AJi≤12621600*AE7+24165200*AEq+8452800*AEy+129436000*AHD):BFz AEy lU AE7 AEq mY AHD AJi ADw
 | P44128PsiBigm0 (b0:4*lU+256≤mY) (b1:4352≤mY)
   (row:145682551296+213372*lU+456527*mY+590328*ADw+647140*AJi≤115496*AE7+263044*AEq+134844*AEy+1294312*AHD):BFz AEy lU AE7 AEq mY AHD AJi ADw
 | P44128PsiBigm1 (b0:4*lU+256≤mY) (b1:4352≤mY)
   (row:145682551296+98940*lU+456527*mY+590328*ADw+647140*AJi≤144104*AE7+205828*AEq+77628*AEy+1294312*AHD):BFz AEy lU AE7 AEq mY AHD AJi ADw
 | P44128AuxBigm0 (b0:4*lU+256≤mY) (b1:4352≤mY)
   (row:58198806016+57200*lU+188180*mY+236132*ADw+258856*AJi≤57116*AE7+83372*AEq+40312*AEy+517712*AHD):BFz AEy lU AE7 AEq mY AHD AJi ADw
 | P44256PsiOnem0 (b0:4*lU+512≤mY) (b1:mY=512) (b2:lU=0)
   (row:58796810304+85172*lU+182145*mY+236132*ADw+258856*AJi≤46192*AE7+105220*AEq+54612*AEy+517712*AHD):BFz AEy lU AE7 AEq mY AHD AJi ADw
 | P44256PsiOnem1 (b0:4*lU+512≤mY) (b1:mY=512) (b2:lU=0)
   (row:58796810304+38708*lU+182145*mY+236132*ADw+258856*AJi≤57808*AE7+81988*AEq+31380*AEy+517712*AHD):BFz AEy lU AE7 AEq mY AHD AJi ADw
 | P44256AuxOnem0 (b0:4*lU+512≤mY) (b1:mY=512) (b2:lU=0)
   (row:205946047516+7200*lU+609751*mY+826460*ADw+905996*AJi≤152352*AE7+386972*AEq+102724*AEy+1812064*AHD):BFz AEy lU AE7 AEq mY AHD AJi ADw
 | P44256PsiTwom0 (b0:4*lU+512≤mY) (b1:mY=1024) (b2:lU=0)
   (row:58746619904+85172*lU+182145*mY+236132*ADw+258856*AJi≤46192*AE7+105220*AEq+54612*AEy+517712*AHD):BFz AEy lU AE7 AEq mY AHD AJi ADw
 | P44256PsiTwom1 (b0:4*lU+512≤mY) (b1:mY=1024) (b2:lU=0)
   (row:58746619904+38708*lU+182145*mY+236132*ADw+258856*AJi≤57808*AE7+81988*AEq+31380*AEy+517712*AHD):BFz AEy lU AE7 AEq mY AHD AJi ADw
 | P44256AuxTwom0 (b0:4*lU+512≤mY) (b1:mY=1024) (b2:lU=0)
   (row:205822115328+7200*lU+609751*mY+826460*ADw+905996*AJi≤152352*AE7+386972*AEq+102724*AEy+1812064*AHD):BFz AEy lU AE7 AEq mY AHD AJi ADw
 | P44256PsiThreem0 (b0:4*lU+512≤mY) (b1:mY=1536) (b2:lU=256)
   (row:146629278976+214724*lU+456483*mY+590328*ADw+647140*AJi≤114064*AE7+265892*AEq+136680*AEy+1294296*AHD):BFz AEy lU AE7 AEq mY AHD AJi ADw
 | P44256PsiThreem1 (b0:4*lU+512≤mY) (b1:mY=1536) (b2:lU=256)
   (row:146629278976+101668*lU+456483*mY+590328*ADw+647140*AJi≤142328*AE7+209364*AEq+80152*AEy+1294296*AHD):BFz AEy lU AE7 AEq mY AHD AJi ADw
 | P44256AuxThreem0 (b0:4*lU+512≤mY) (b1:mY=1536) (b2:lU=256)
   (row:29351207296+15836*lU+90680*mY+118064*ADw+129428*AJi≤25474*AE7+47856*AEq+17224*AEy+258856*AHD):BFz AEy lU AE7 AEq mY AHD AJi ADw
 | P44256PsiFourm0 (b0:4*lU+512≤mY) (b1:mY=2048)
   (row:146483355776+214724*lU+456483*mY+590328*ADw+647140*AJi≤114064*AE7+265892*AEq+136680*AEy+1294296*AHD):BFz AEy lU AE7 AEq mY AHD AJi ADw
 | P44256PsiFourm1 (b0:4*lU+512≤mY) (b1:mY=2048)
   (row:146483355776+101668*lU+456483*mY+590328*ADw+647140*AJi≤142328*AE7+209364*AEq+80152*AEy+1294296*AHD):BFz AEy lU AE7 AEq mY AHD AJi ADw
 | P44256AuxFourm0 (b0:4*lU+512≤mY) (b1:mY=2048)
   (row:29323938496+15836*lU+90680*mY+118064*ADw+129428*AJi≤25474*AE7+47856*AEq+17224*AEy+258856*AHD):BFz AEy lU AE7 AEq mY AHD AJi ADw
 | P44256PsiFivem0 (b0:4*lU+512≤mY) (b1:mY=2560) (b2:lU=512)
   (row:146220694016+214724*lU+456483*mY+590328*ADw+647140*AJi≤114064*AE7+265892*AEq+136680*AEy+1294296*AHD):BFz AEy lU AE7 AEq mY AHD AJi ADw
 | P44256PsiFivem1 (b0:4*lU+512≤mY) (b1:mY=2560) (b2:lU=512)
   (row:146220694016+101668*lU+456483*mY+590328*ADw+647140*AJi≤142328*AE7+209364*AEq+80152*AEy+1294296*AHD):BFz AEy lU AE7 AEq mY AHD AJi ADw
 | P44256AuxFivem0 (b0:4*lU+512≤mY) (b1:mY=2560) (b2:lU=512)
   (row:29274854656+15836*lU+90680*mY+118064*ADw+129428*AJi≤25474*AE7+47856*AEq+17224*AEy+258856*AHD):BFz AEy lU AE7 AEq mY AHD AJi ADw
 | P44256PsiBigm0 (b0:4*lU+512≤mY) (b1:3072≤mY)
   (row:58486872064+86012*lU+182749*mY+236132*ADw+258856*AJi≤45560*AE7+106492*AEq+54304*AEy+517720*AHD):BFz AEy lU AE7 AEq mY AHD AJi ADw
 | P44256PsiBigm1 (b0:4*lU+512≤mY) (b1:3072≤mY)
   (row:58486872064+40860*lU+182749*mY+236132*ADw+258856*AJi≤56848*AE7+83916*AEq+31728*AEy+517720*AHD):BFz AEy lU AE7 AEq mY AHD AJi ADw
 | P44256AuxBigm0 (b0:4*lU+512≤mY) (b1:3072≤mY)
   (row:58509908992+32624*lU+181688*mY+236132*ADw+258856*AJi≤50888*AE7+95916*AEq+34612*AEy+517800*AHD):BFz AEy lU AE7 AEq mY AHD AJi ADw
 | P44512PsiOnem0 (b0:4*lU+1024≤mY) (b1:mY=1024) (b2:lU=0)
   (row:293641664804+429628*lU+912896*mY+1180660*ADw+1294280*AJi≤228968*AE7+530124*AEq+272156*AEy+2588616*AHD):BFz AEy lU AE7 AEq mY AHD AJi ADw
 | P44512PsiOnem1 (b0:4*lU+1024≤mY) (b1:mY=1024) (b2:lU=0)
   (row:293641664804+202972*lU+912896*mY+1180660*ADw+1294280*AJi≤285632*AE7+416796*AEq+158828*AEy+2588616*AHD):BFz AEy lU AE7 AEq mY AHD AJi ADw
 | P44512AuxOnem0 (b0:4*lU+1024≤mY) (b1:mY=1024) (b2:lU=0)
   (row:881110833260+35624*lU+2614849*mY+3541980*ADw+3882840*AJi≤655128*AE7+1653796*AEq+432384*AEy+7765728*AHD):BFz AEy lU AE7 AEq mY AHD AJi ADw
 | P44512PsiTwom0 (b0:4*lU+1024≤mY) (b1:mY=2048) (b2:lU=0)
   (row:293137777664+429628*lU+912896*mY+1180660*ADw+1294280*AJi≤228968*AE7+530124*AEq+272156*AEy+2588616*AHD):BFz AEy lU AE7 AEq mY AHD AJi ADw
 | P44512PsiTwom1 (b0:4*lU+1024≤mY) (b1:mY=2048) (b2:lU=0)
   (row:293137777664+202972*lU+912896*mY+1180660*ADw+1294280*AJi≤285632*AE7+416796*AEq+158828*AEy+2588616*AHD):BFz AEy lU AE7 AEq mY AHD AJi ADw
 | P44512AuxTwom0 (b0:4*lU+1024≤mY) (b1:mY=2048) (b2:lU=0)
   (row:880058024960+35624*lU+2614849*mY+3541980*ADw+3882840*AJi≤655128*AE7+1653796*AEq+432384*AEy+7765728*AHD):BFz AEy lU AE7 AEq mY AHD AJi ADw
 | P44512PsiBigm0 (b0:4*lU+1024≤mY) (b1:3072≤mY)
   (row:146124224512+214268*lU+456371*mY+590328*ADw+647140*AJi≤114432*AE7+265196*AEq+135972*AEy+1294336*AHD):BFz AEy lU AE7 AEq mY AHD AJi ADw
 | P44512PsiBigm1 (b0:4*lU+1024≤mY) (b1:3072≤mY)
   (row:146124224512+99484*lU+456371*mY+590328*ADw+647140*AJi≤143128*AE7+207804*AEq+78580*AEy+1294336*AHD):BFz AEy lU AE7 AEq mY AHD AJi ADw
 | P44512AuxBigm0 (b0:4*lU+1024≤mY) (b1:3072≤mY)
   (row:204606013440+124112*lU+638498*mY+826460*ADw+905996*AJi≤181360*AE7+328924*AEq+124152*AEy+1812032*AHD):BFz AEy lU AE7 AEq mY AHD AJi ADw
 | P441024PsiOnem0 (b0:4*lU+2048≤mY) (b1:mY=2048) (b2:lU=0)
   (row:205118956428+299824*lU+638637*mY+826460*ADw+905996*AJi≤160440*AE7+370820*AEq+190880*AEy+1812088*AHD):BFz AEy lU AE7 AEq mY AHD AJi ADw
 | P441024PsiOnem1 (b0:4*lU+2048≤mY) (b1:mY=2048) (b2:lU=0)
   (row:205118956428+139184*lU+638637*mY+826460*ADw+905996*AJi≤200600*AE7+290500*AEq+110560*AEy+1812088*AHD):BFz AEy lU AE7 AEq mY AHD AJi ADw
 | P441024AuxOnem0 (b0:4*lU+2048≤mY) (b1:mY=2048) (b2:lU=0)
   (row:293412639772+10432*lU+871434*mY+1180660*ADw+1294280*AJi≤217872*AE7+552348*AEq+144664*AEy+2588648*AHD):BFz AEy lU AE7 AEq mY AHD AJi ADw
