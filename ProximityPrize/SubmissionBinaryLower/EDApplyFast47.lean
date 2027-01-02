import ProximityPrize.SubmissionBinaryLower.PDCNative47
import ProximityPrize.SubmissionBinaryLower.PackOfFourthMoveCharge47
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.Gj.KO
set_option maxHeartbeats 2800000
set_option maxRecDepth 8000
noncomputable section
variable {F:Type*} [Field F] [CharP F 2]
variable (p:ael F)
private lemma esO{x y:F}{n:ℤ}(a:p.lb (x+y) n)(b:p.lb y n):p.lb x n:=by
 simpa only[add_assoc,CharTwo.add_self_eq_zero,add_zero] using a.add b
private lemma iPi(x0 x1 x2 x3 x4 x5 x6 x7 u:F)(f:p.lb u 1)
  (h0:p.lb x0 0)(h1:p.lb x1 1)(h2:p.lb x2 (-6))(h3:p.lb x3 (-5))
  (h4:p.lb x4 (-4))(h5:p.lb x5 (-3))(h6:p.lb x6 (-2))(h7:p.lb x7 (-1))
  (b: ¬ p.lb ((x1+x3+x5+x7+u)+(x0+x2+x4+x6)) (-5))
  (G:biI x0 x1 x2 x3 x6 x7=0):
  p.lb (x6+x7) 4:=by
 have e: ¬p.lb x2 (-5):=by
  intro g
  exact b ((((((h1.weaken (by decide)).add h3).add (h5.weaken (by decide))).add
   (h7.weaken (by decide))).add (f.weaken (by decide))).add ((((h0.weaken
   (by decide)).add g).add (h4.weaken (by decide))).add (h6.weaken (by decide))))
 have c:x2≠0:=fun h=>e (Or.inl h)
 have k:p.ord x2< -5:=lt_of_not_ge (fun h=>e (Or.inr h))
 rw[show biI x0 x1 x2 x3 x6 x7=x2^2*(x6+x7)+(x0*x0*x0+x0*x0*x1+x0*x0*x2+x0*x0*x3+x0*x1*x1+x0*x2*x6+x0*x2*x7+x0*x3*x6+x0*x3*x7+x1*x1*x1+x1*x1*x6+x1*x1*x7+x1*x2*x6+x1*x2*x7+x1*x3*x6+x1*x3*x7+x2*x7*x7+x3*x7*x7) by unfold biI;ring] at G
 have a:=esO p (n:=-8) (Or.inl G) (((((((((((((((((((((h0.mul h0).mul h0).weaken (m:=-8) (by decide)).add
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
 by_cases d:x6+x7=0
 ·exact Or.inl d
 right
 have j:=a.resolve_left (mul_ne_zero (pow_ne_zero 2 c) d)
 rw[p.mul (pow_ne_zero 2 c) d,p.pow c] at j
 omega
variable (s:agc F)(u:F)
def dH2:F:=bxF (s.a^8) (u*(s.b+1)^8) (u^2*s.c^8) (u^3*s.d^8) 0 0
 (u^6*s.i^8) (u^7*s.j^8)
lemma lZL{f:F}(k:u≠0)(o:p.ord u=1)(L:g s u≠0)
  (G:f≠0)(K:g s u=u/f)(n:p.ord f=7)
  (J:aRC s u=0):p.lb (dH2 s u) (-5):=by
 have I:p.ord (g s u)= -6:=by rw[K,p.div k G,o,n];omega
 have A:p.lb u 1:=Or.inr o.ge
 have N:p.lb (g (aop s) u) (-6):=by
  rw[a9d]
  have H:p.lb (g s u) (-6):=Or.inr I.ge
  exact H.add (A.weaken (by decide))
 obtain⟨a,b,c,d,e,t,i,j⟩:=p.uqY (aop s) u k (Or.inl o) (-6) N
 simp only[aop] at a b c d e t i j
 have z: ¬ p.lb ((u*(s.b+1)^8+u^3*s.d^8+u^5*s.h^8+u^7*s.j^8+u)+
   (s.a^8+u^2*s.c^8+u^4*s.e^8+u^6*s.i^8)) (-5):=by
  have M:(u*(s.b+1)^8+u^3*s.d^8+u^5*s.h^8+u^7*s.j^8+u)+
    (s.a^8+u^2*s.c^8+u^4*s.e^8+u^6*s.i^8)=g s u:=by
   unfold g c0 c1 c2 c3
   rw[show (s.b+1)^8=s.b^8+1 by simpa using add_pow_char_pow s.b (1:F) 2 3]
   linear_combination u*CharTwo.two_eq_zero (R:=F)
  rw[M];intro h;have:=h.resolve_left L;omega
 have q:=aeh p (b:=0) a (by omega)
 have r:p.lb (u*(s.b+1)^8) 1:=
   (A.mul (aeh p (b:=0) b (by omega))).weaken (by decide)
 have v:p.lb (u^2*s.c^8) (-6):=
   ((p.alg k 2).mul (aeh p (b:=-8) c (by omega))).weaken (by omega)
 have w:p.lb (u^3*s.d^8) (-5):=
   ((p.alg k 3).mul (aeh p (b:=-8) d (by omega))).weaken (by omega)
 have C:p.lb (u^7*s.j^8) (-1):=
   ((p.alg k 7).mul (aeh p (b:=-8) j (by omega))).weaken (by omega)
 have B:=fsi s u k
 rw[J,mul_zero] at B
 have y:=iPi p _ _ _ _ _ _ _ _ u A q r v w
  (((p.alg k 4).mul (aeh p (b:=-8) e (by omega))).weaken (by omega))
  (((p.alg k 5).mul (aeh p (b:=-8) t (by omega))).weaken (by omega))
  (((p.alg k 6).mul (aeh p (b:=-8) i (by omega))).weaken (by omega))
  C z B.symm
 have D:=(esO p (y.weaken (by decide)) C).div (pow_ne_zero 6 k)
 rw[mul_comm,mul_div_cancel_right₀ _ (pow_ne_zero 6 k),p.pow k,o] at D
 have x:p.lb (u^6*s.i^8) 6:=
  ((p.alg k 6).mul (aeh p (b:=0) D (by omega))).weaken (by omega)
 rw[add_comm] at y
 have l:=esO p y (x.weaken (by decide))
 exact((((((q.mul w).weaken (m:=-5) (by decide)).add
  ((q.mul l).weaken (by decide))).add ((r.mul v).weaken (by decide))).add
  ((r.mul x).weaken (by decide))).add ((v.mul l).weaken (by decide))).add
  ((w.mul x).weaken (by decide))
private lemma i9p(x0 x1 x2 x3 x6 x7:F):
  bxF x0 x1 x2 x3 0 0 x6 x7=
   (x3+x7)*(x0+x1+x2+x3)+(x2+x3+x6+x7)*(x1+x3):=by
 unfold bxF
 linear_combination -CharTwo.two_eq_zero (R:=F)*(x1*x3+x1*x7+x2*x3+x3*x3+x3*x7)
lemma mgY(d:biN F){A e:F}(k:u≠0)(j:g s u≠0)(h:e≠0):
  d.dx (akQ s u A/e^6)=A^10*d.dx u*dH2 s u/(u^7*g s u^2*e^6):=by
 have a:u^3*d.dx (raw s u)=d.dx u*dH2 s u:=by
  unfold dH2
  rw[i9p]
  unfold raw g2 g3 c2 c3 awm
  simp only[d.add,d.mul,d.three,d.sq,d.four,d.aaD]
  rw[show (s.b+1)^8=s.b^8+1 by simpa using add_pow_char_pow s.b (1:F) 2 3]
  ring
 have f:d.dx (e^6)=0:=by rw[show (6:ℕ)=3*2 by decide,pow_mul,d.sq]
 have c:d.dx (A^10)=0:=by rw[show (10:ℕ)=5*2 by decide,pow_mul,d.sq]
 unfold akQ
 rw[d.div _ _ (pow_ne_zero 6 h),d.div _ _ (mul_ne_zero (pow_ne_zero 4 k) (pow_ne_zero 2 j)),
   d.mul (A^10) (raw s u),d.mul (u^4) (g s u^2),d.four,d.sq,f,c,mul_assoc (A^10) (d.dx u),<-a]
 field_simp
 ring
lemma mmz(d:biN F){A e f:F}(b:u≠0)(k:p.ord u=1)(c:g s u≠0)
  (h:e≠0)(n:p.ord A=0)(o:p.ord e=0)(du:p.lb (d.dx u) 0)
  (l:f≠0)(m:g s u=u/f)(a:p.ord f=7)
  (r:aRC s u=0):p.lb (d.dx (akQ s u A/e^6)) 0:=by
 rw[mgY s u d b c h]
 have q:p.ord (g s u)= -6:=by rw[m,p.div b l,k,a];omega
 have t:=lZL p s u b k c l m a r
 have j:p.lb A 0:=Or.inr n.ge
 have z:=(((j.QB 10 (by decide)).mul du).mul t).div
  (mul_ne_zero (mul_ne_zero (pow_ne_zero 7 b) (pow_ne_zero 2 c)) (pow_ne_zero 6 h))
 rw[p.mul (mul_ne_zero (pow_ne_zero 7 b) (pow_ne_zero 2 c)) (pow_ne_zero 6 h),
  p.mul (pow_ne_zero 7 b) (pow_ne_zero 2 c),p.pow b,p.pow c,p.pow h,k,q,o] at z
 exact z.weaken (by decide)
end
end ProximityPrize.SubmissionBinaryLower.Gj.KO
namespace ProximityPrize.SubmissionBinaryLower.Gj
open Polynomial ubQ KO
set_option maxHeartbeats 1500000
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "φ" => algebraMap F[X] E
lemma KO.l5q(J e:F[X])(U:J≠0)(B:e≠0)
  (ha:(J*e).derivative≠0)
  (S:∀ x:F,(J.rootMultiplicity x:ℤ)=1->(e.rootMultiplicity x:ℤ)=0)
  (f:E)(M:f≠0)(f1:f+1≠0)(fd:rationalDerivative f≠0)
  (H j c:ℤ)(hh:0<H)(hz:j=H*(e.natDegree:ℤ))(hy:0<=c)
  (cap:∀ i:ℕ,4*H*((e*hasseDeriv i J+J*hasseDeriv i e).natDegree:ℤ)<=8*j+c)
  (deg:e.natDegree<=J.natDegree)(wc:dhr J e f):
  ∃ (mode:Branch)(LS:E),LS≠0/\H*jO LS<=a6f mode j c /\
   (∀ x:F,Gj.Local mode (J.rootMultiplicity x:ℤ) (ord x f) (ord x (f+1))
    (ord x (rationalDerivative f/f)) (ord x LS)/\(1<=(e.rootMultiplicity x:ℤ)->0<=ord x LS)) /\
  ∃ (d:KO)(w:E),w≠0 /\
   2*H*jO w<=d.umu j c
    (H*(jO f-4*((J.natDegree:ℤ)-(e.natDegree:ℤ)))) /\
   (∀ x:F,KO.uny d (J.rootMultiplicity x:ℤ) (ord x f) (ord x (f+1)) (ord x w) /\
    (d=.psi->(J.rootMultiplicity x:ℤ)=0->0<(e.rootMultiplicity x:ℤ)->min 0 (ord x f)<=ord x w)) /\
  (d=.psi -> ∀ x:F,(J.rootMultiplicity x:ℤ)=1->ord x f=7 ->
   rationalDerivative w≠0->0<=ord x (rationalDerivative w)) /\
  ∃ (v:E),(d=.aux ->
   2*H*jO v<=3*(8*j+c) /\
   ∀x:F,KO.Local .aux (J.rootMultiplicity x:ℤ) (ord x f) (ord x (f+1)) (ord x v) /\
    ((2:ℤ)<=J.rootMultiplicity x->0<ord x (f+1)->2*ord x (f+1)-2<=ord x v) /\
    ((J.rootMultiplicity x:ℤ)=1->ord x f=0->3<=ord x (f+1)->4<=ord x v)) /\
  ∃ (r:E),r≠0/\4*H*jO r<=3*(8*j+c) /\
   (d=.skip -> ∃ s:agc E,g s (φ J/φ e)=(φ J/φ e)/f /\
    raw s (φ J/φ e)=0/\alt s (φ J/φ e)=0):=by
 obtain⟨mode,LS,jetNZ,jetCap,_,jetLocal⟩ :=
  hBY J e U B ha S f M fd H j c hh hz hy cap
 have wg:jO (1:E)=0:=by
  have:=aO1 (infinity F)
  change -jO (1:E)=0 at this
  omega
 have k:4*H*jO (1:E)<=3*(8*j+c):=by rw[wg,mul_zero,hz];positivity
 obtain⟨d,N⟩:=us7 F
 have m:∀ P:F[X],P≠0->φ P≠0:=fun P hp=>
  (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr hp
 have ip (a:F[X]):(infinity F).ord (φ a)=-(a.natDegree:ℤ):=
  congrArg Neg.neg (spatialDegree_algebraMap a)
 have p (x:F)(a:F[X]):(finite x).ord (φ a)=(a.rootMultiplicity x:ℤ):=
  ord_algebraMap x a
 let u:=φ J/φ e
 let A:=φ ((J*e).derivative)
 have D:A≠0:=m _ ha
 have K:u≠0:=div_ne_zero (m J U) (m e B)
 obtain⟨du,ns⟩:=N.u8P J e (m e B) ha
 obtain⟨s,gs,vg,vp⟩:=wc
 have O:u/f=g s u:=gs.symm
 have hG:aRC s u=0:=by
  by_contra ht
  exact(div_ne_zero (mul_ne_zero (pow_ne_zero 21 D) ht) (pow_ne_zero 3
   (show g s u≠0 by rw[<-O];exact div_ne_zero K M))) vg
 have hP:bQH s u=0:=by
  by_contra ht
  exact(div_ne_zero (mul_ne_zero (pow_ne_zero 15 D) ht) (mul_ne_zero (pow_ne_zero 9 K)
   (pow_ne_zero 5 (show g s u≠0 by rw[<-O];exact div_ne_zero K M)))) vp
 have C:g s u≠0:=by rw[<- O];exact div_ne_zero K M
 let P:=(8*j+c)/(4*H)
 have hp:2*(e.natDegree:ℤ)<=P:=by
  apply(Int.le_ediv_iff_mul_le (by omega:0<4*H)).mpr
  rw[hz]
  linarith
 have V (i:ℕ):((e*hasseDeriv i J+J*hasseDeriv i e).natDegree:ℤ)<=P:=by
  apply(Int.le_ediv_iff_mul_le (by omega:0<4*H)).mpr
  rw[mul_comm]
  exact cap i
 have I:P*(4*H)<=8*j+c:=
  (Int.le_ediv_iff_mul_le (by omega:0<4*H)).mp (le_refl P)
 obtain⟨q1,q2⟩:=N.fs0 (infinity F) ukv ip s J e
  (m J U) (m e B) C P hp deg V
 have b (x:F):=N.fq9 (finite x) ukv x (p x)
  s J e (m J U) (m e B) D du ns C (fun t=>by rw[p];rw[p] at t;exact S x t)
  f M f1 O.symm
 have n (x:F):=N.fra (finite x) ukv x (p x)
  s J e (m J U) (m e B) D du ns C (fun t=>by rw[p];rw[p] at t;exact S x t)
  f M f1 O.symm
 have y (x:F)(q:(finite x).ord (φ J)=1):
   (finite x).ord A=0/\(finite x).ord u=1/\(finite x).ord (φ e)=0:=by
  have wd:(finite x).ord (φ e)=0:=by rw[p];rw[p] at q;exact S x q
  obtain⟨ao,L,_⟩:=(N.uye (finite x) ukv x (p x)
   s J e (m J U) (m e B) D C).2.2.2.2.2.2 q wd
  exact⟨ao,L,wd⟩
 by_cases z:raw s u=0
 ·by_cases az:alt s u=0
  ·have Q:2*H*jO (1:E)<=KO.umu .skip j c (H*(jO f -
     4*((J.natDegree:ℤ)-(e.natDegree:ℤ)))):=by rw[wg,mul_zero];exact le_refl _
   have G:∀ x:F,KO.uny .skip (J.rootMultiplicity x:ℤ) (ord x f) (ord x (f+1))
     (ord x (1:E))/\(KO.skip=KO.psi->(J.rootMultiplicity x:ℤ)=0 ->
      0<(e.rootMultiplicity x:ℤ)->min 0 (ord x f)<=ord x (1:E)):=by
    intro x
    rw[<- p x J]
    exact⟨⟨⟨aO1 (finite x),(b x).2.2 az⟩,
     (fun h=>by cases h),(fun h=>by cases h),fun h=>by cases h⟩,fun h=>by cases h⟩
   exact⟨mode,LS,jetNZ,jetCap,jetLocal,.skip,1,one_ne_zero,Q,G,(fun h=>by cases h),
    1,(fun h=>by cases h),1,one_ne_zero,k,fun _=>⟨s,gs,z,az⟩⟩
  ·have o:arl s u A≠0:=div_ne_zero (mul_ne_zero (pow_ne_zero 6 D) az)
    (mul_ne_zero (pow_ne_zero 2 K) (pow_ne_zero 2 C))
   have nn:g2 s u≠0:=by
    intro W
    have wb:g3 s u=0:=by
     unfold raw at z
     rw[W,zero_mul,add_zero] at z
     exact sq_eq_zero_iff.mp ((mul_eq_zero.mp z).resolve_left (pow_ne_zero 4 K))
    apply az
    rw[cU5,W,wb]
    ring
   have tw:t2 s u A≠0:=div_ne_zero (mul_ne_zero (pow_ne_zero 3 D) nn) C
   refine⟨mode,LS,jetNZ,jetCap,jetLocal,.aux,arl s u A*t2 s u A,mul_ne_zero o tw,
    ?_,?_,(fun h=>by cases h),arl s u A,?_,1,one_ne_zero,k,fun h=>by cases h⟩
   ·have l:-6*P <=-jO (arl s u A):=q2.resolve_left o
    have hi:-3*P <=-jO (t2 s u A):=
     (N.diE (infinity F) ukv ip s J e
      (m J U) (m e B) C P hp deg V).resolve_left tw
    change 2*H*jO (arl s u A*t2 s u A)<=36*j+5*c
    rw[EU o tw]
    linarith only[mul_le_mul_of_nonneg_left l hh.le,mul_le_mul_of_nonneg_left hi hh.le,I,hy]
   ·intro x
    rw[<- p x J]
    have wi:=N.frb (finite x) ukv x (p x)
     s J e (m J U) (m e B) D du ns C (fun t=>by rw[p];rw[p] at t;exact S x t)
     f M f1 O.symm tw
    refine⟨⟨⟨(finite x).ord (arl s u A),(finite x).ord (t2 s u A),
     (finite x).mul o tw,(b x).2.1 z o,?_,wi⟩,
     (fun h=>by cases h),(fun h=>by cases h),?_⟩,fun h=>by cases h⟩
    ·intro q _
     exact((n x q).2.resolve_left o)
    ·intro _ q T hv
     obtain⟨ao,L,_⟩:=y x q
     have R:=(ftg (finite x) s u K L C D ao M f1 O.symm T).2 o hv
     have we:3<=(finite x).ord (t2 s u A):=((wi.2.2 q).2.2 T).2 hv
     change 7<=(finite x).ord (arl s u A*t2 s u A)
     rw[(finite x).mul o tw]
     exact add_le_add R we
   ·intro _
    have l:-6*P <=-jO (arl s u A):=q2.resolve_left o
    refine⟨by linarith only[mul_le_mul_of_nonneg_left l hh.le,I],?_⟩
    intro x
    rw[<- p x J]
    refine⟨(b x).2.1 z o,?_,?_⟩
    ·intro q _
     exact((n x q).2.resolve_left o)
    intro q T hv
    obtain⟨ao,L,_⟩:=y x q
    exact(ftg (finite x) s u K L C D ao M f1 O.symm T).2 o hv
 ·have o:akQ s u A≠0:=div_ne_zero (mul_ne_zero (pow_ne_zero 10 D) z)
   (mul_ne_zero (pow_ne_zero 4 K) (pow_ne_zero 2 C))
  have wa:=pow_ne_zero 6 (m e B)
  refine⟨mode,LS,jetNZ,jetCap,jetLocal,.psi,akQ s u A/(φ e)^6,div_ne_zero o wa,?_,?_,?_,1,(fun h=>by cases h),1,one_ne_zero,k,fun h=>by cases h⟩
  ·have l:-10*P+min 0 ((infinity F).ord (u/g s u)-4*(infinity F).ord u)
     <=-jO (akQ s u A):=q1.resolve_left o
   have uf:u/g s u=f:=by rw[<-O];exact div_div_cancel₀ K
   have L:(infinity F).ord u=-(J.natDegree:ℤ)+(e.natDegree:ℤ):=by
    unfold u
    rw[(infinity F).div (m J U) (m e B),ip,ip];omega
   rw[uf,L] at l
   change -10*P+min 0 (-jO f-4*(-(J.natDegree:ℤ)+(e.natDegree:ℤ)))
    <=-jO (akQ s u A) at l
   have wh:-jO (akQ s u A/(φ e)^6)= -jO (akQ s u A)+6*(e.natDegree:ℤ):=by
    change (infinity F).ord (akQ s u A/(φ e)^6)=(infinity F).ord (akQ s u A)+6*(e.natDegree:ℤ)
    rw[(infinity F).div o wa,(infinity F).pow (m e B),ip]
    norm_num
   simp only[KO.umu]
   rcases le_total (0:ℤ) (-jO f-4*(-(J.natDegree:ℤ)+(e.natDegree:ℤ))) with v|v
   ·rw[min_eq_left v] at l
    linarith only[mul_le_mul_of_nonneg_left l hh.le,congrArg (H*·) wh,hz,I,
     le_max_left (0:ℤ) (H*(jO f-4*((J.natDegree:ℤ)-(e.natDegree:ℤ))))]
   ·rw[min_eq_right v] at l
    linarith only[mul_le_mul_of_nonneg_left l hh.le,congrArg (H*·) wh,hz,I,
     le_max_right (0:ℤ) (H*(jO f-4*((J.natDegree:ℤ)-(e.natDegree:ℤ))))]
  ·intro x
   rw[<-p x J]
   rw[<-p x e]
   change KO.uny .psi _ _ _ ((finite x).ord _)/\(_->_->_->_<=(finite x).ord _)
   rw[(finite x).div o wa,(finite x).pow (m e B)]
   norm_num only[Nat.cast_ofNat]
   refine⟨⟨⟨((b x).1 o).1,?_⟩,?_,?_,fun h=>by cases h⟩,
    fun _=>((b x).1 o).2⟩
   ·intro q _
    exact le_sub_iff_add_le.mpr ((n x q).1.resolve_left o)
   ·intro _ q
    obtain⟨ao,L,ev⟩:=y x q
    rw[ev,mul_zero,sub_zero]
    exact⟨fun T=>jUt (finite x) s u K L C D ao M O.symm T hG hP o,
     fun T=>mLP (finite x) s u K L C D ao M O.symm T hP o⟩
   ·intro _ q T
    obtain⟨ao,L,ev⟩:=y x q
    rw[ev,mul_zero,sub_zero]
    exact(ftg (finite x) s u K L C D ao M f1 O.symm T).1 o
  ·intro _ x wf hf nz
   rw[<-p x J] at wf
   obtain⟨ao,L,ev⟩:=y x wf
   have wj:(finite x).lb ((bE8 F).dx u) 0:=by
    change (finite x).lb (rationalDerivative (φ J/φ e)) 0
    rw[uv8 J e (m _ B)]
    right
    rw[(finite x).div D (pow_ne_zero 2 (m _ B)),(finite x).pow (m _ B),ev,mul_zero,sub_zero]
    exact ao.ge
   exact(mmz (finite x) s u (bE8 F) K L C (m _ B) ao ev wj M
    O.symm hf hG).resolve_left nz
end ProximityPrize.SubmissionBinaryLower.Gj
namespace ProximityPrize.SubmissionBinaryLower.jZ.jY
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
open Gj.KO
def bQk(a:ℤ):Prop:=a=0\/a=2\/a=3
def uzA(a:ℤ):ℤ:=if a=0 then -28 else -42-a
def um9(a:ℤ):Spec:=
 ⟨-84,0,0,-28,uzA a,-56,14-a,84,-84,-84,-84,-42-a,-28,0,0,-84,-28,false,84,28⟩
def uzt(a m z b ν y:ℤ):Prop:=
 ∃ w d:ℤ,y=(14-a)*w+a*d/\uny .psi m b ν w /\
  (m=0->0< z->min 0 b<=w)/\w-w%2<=d/\(a=0->w%2=0)/\(a≠0->m=1->b=7->0<=d)
variable {a m b ν y z H G L h K r w:ℤ}
private lemma eg4(c:bQk a)(o:uzt a m z b ν y):
  (-84+14*min 0 b-a<=y)/\(0<=b -> -84<=y) /\
  (m=0->0< z->0<=b->0<=y)/\(m=0->b=0->0<=y) /\
  (m=0->b= -1 -> -28<=y)/\(m=0->b=1->uzA a<=y) /\
  (∀ n:ℤ,n<=-2->n<=b->(14+a)*n-(84-2*a)<=y) /\
  (m=1->b=7 -> -84+6*a<=y):=by
 obtain⟨W,d,rfl,h,OY,dl,flat,b4Z⟩:=o
 have P:=cvO h.1 OY
 have j:-6+min 0 b<=W:=by simpa [a5I] using P.floor
 have plain:=P.plain
 have q:m=0->b= -1 -> -2<=W:=P.left
 have r:m=0->b=1 -> -3<=W:=P.right
 clear h P
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·clear*-c j dl flat;rcases c with rfl|rfl|rfl<;>omega
 ·intro e;clear*-c j dl flat e;rcases c with rfl|rfl|rfl<;>omega
 ·intro f p e;have g:=OY f p;clear*-c dl flat g e;rcases c with rfl|rfl|rfl<;>omega
 ·intro f e;have g:=plain f e;clear*-c dl flat g;rcases c with rfl|rfl|rfl<;>omega
 ·intro f e;have g:=q f e;clear*-c dl flat g;rcases c with rfl|rfl|rfl<;>omega
 ·intro f e;have g:=r f e;clear*-c dl flat g;rcases c with rfl|rfl|rfl<;>simp only[uzA]<;>omega
 ·intro n k l;clear*-c j dl flat k l;rcases c with rfl|rfl|rfl<;>omega
 ·intro f e;clear*-c j dl flat b4Z f e;rcases c with rfl|rfl|rfl<;>omega
lemma hSg(f:bQk a)(d:uzt a m z b ν y)
 (e:m=1)(c:b=7):-84+6*a<=y:=(eg4 f d).2.2.2.2.2.2.2 e c
lemma eeB(f:bQk a)(u:1<=m)(g:0<=b)
  (p:uzt a m z b ν y):Info (um9 a) m b ν y z:=by
 have e:=(eg4 f p).2.1 g
 obtain⟨W,d,rfl,h,OY,dl,flat,b4Z⟩:=p
 have P:=cvO h.1 OY
 have r:2<=m -> -2<=W:=fun n=>P.mult n g
 have t:2<=m->b=0->0<ν -> -2+2*ν<=W:=P.mn
 have n1:m=1->b=0->1<=ν -> -4<=W:=P.n1
 have s:m=1->b=0->2<=ν->1<=W:=fun x z=>(h.2.2.1 rfl x z).1
 have j:m=1->b=0->3<=ν->6<=W:=fun x z=>(h.2.2.1 rfl x z).2
 have o:m=1->b=3 -> -3<=W:=fun x=>(h.2.1 rfl x).2
 have m4:m=1->b=4 -> -2<=W:=P.m4
 have m5:m=1->b=5->0<=W:=P.m5
 have q:m=1->b=6->0<=W:=fun x=>(h.2.1 rfl x).1
 let y:=(14-a)*W+a*d
 have E (k:ℤ)(le:k<=W)(ev:k%2=0):14*k<=y:=by
  unfold y;clear*-dl le ev f
  rcases f with rfl|rfl|rfl<;>omega
 have O (k:ℤ)(le:k<=W):14*k-a<=y:=by
  unfold y;clear*-dl le f
  rcases f with rfl|rfl|rfl<;>omega
 refine⟨?_,fun a _=> ?_,?_,?_,?_,?_,fun a b c=> ?_,fun a b c=> ?_,
  fun a b c=> ?_,fun _ _=>e,fun _ _=>e,fun _ _=>e,
  fun a b=> ?_,fun a b=> ?_,fun a b=> ?_,fun a b=>⟨?_,rfl⟩,
  fun _ _=>e,Or.inl rfl,fun a b c=> ?_,fun a b c=> ?_⟩
 ·simpa only[um9,zero_mul,add_zero] using e
 ·exact E (-2) (r a) (by decide)
 ·intro l;omega
 ·intro l;omega
 ·intro l;omega
 ·intro l;omega
 ·exact E (-4) (n1 a b c) (by decide)
 ·exact O 1 (s a b c)
 ·exact E 6 (j a b (by omega)) (by decide)
 ·exact O (-3) (o a b)
 ·exact E (-2) (m4 a b) (by decide)
 ·exact E 0 (m5 a b) (by decide)
 ·exact E 0 (q a b) (by decide)
 ·have:=E (-2+2*ν) (t a b c) (by omega)
  simp only[um9]
  unfold y at this
  linarith only[this]
 ·exact E 6 (j a b c) (by decide)
def u6D(a H t L c b:ℤ):Prop:=
 (t=0/\0<=L/\0<=c/\0<=b)\/(4*t=H/\uzA a*H<=b) \/
 (2*H<=4*t/\-84*H<=b) \/
 (4*t= -H/\-H<=c/\-28*H<=b)\/(4*t= -H/\0<=b) \/
 (4*t<=-2*H/\(14+a)*(4*t)-(84-2*a)*H<=b)
lemma fwX(a t:ℤ)(r:bQk a)(j:16<=H)(C:0<=z)(A:H∣z)(w:H*b=4*(z+t))
  (k:b%2=0->0<=L)(m:4∣b->0<=h)(B:b= -1 -> -1<=h)
  (p:uzt a (0/H) z b 0 y):u6D a H t L (H*h) (H*y):=by
 rw[Int.zero_ediv] at p
 obtain⟨_,lo,OY,plain,lt,rt,long,_⟩:=eg4 r p
 obtain⟨s,hs⟩:=A
 let u:=b-4*s
 have D:0<=s:=by by_contra! h;nlinarith only[h,j,hs,C]
 have d:4*t=H*u:=by unfold u;linarith only[hs,w]
 have zero:z=0->s=0:=fun h=>(mul_eq_zero.mp (by omega:H*s=0)).resolve_left (by omega)
 have n:0< z->1<=s:=by intro h;by_contra! G;rw[show s=0 by omega,mul_zero] at hs;omega
 have f:0<=H:=by omega
 have e:u<=-2\/u= -1\/u=0\/u=1\/2<=u:=by omega
 unfold u6D
 rcases e with c|c|c|c|c
 ·refine .inr (.inr (.inr (.inr (.inr ⟨by nlinarith only[d,c,j],?_⟩))))
  have l:=mul_le_mul_of_nonneg_left (long u c (by unfold u;omega)) f
  rw[d]
  linarith only[l]
 ·rw[c,mul_neg_one] at d
  by_cases g:z=0
  ·have q:b= -1:=by have:=zero g;unfold u at c;omega
   have:-H<=H*h:=by nlinarith only[B q,j]
   have:-28*H<=H*y:=by nlinarith only[lt rfl q,j]
   omega
  have:=mul_nonneg f (OY rfl (by omega) (by have:=n (by omega);unfold u at c;omega))
  omega
 ·rw[c,mul_zero] at d
  have v:4∣b:=⟨s,by unfold u at c;omega⟩
  have l:=k (by omega)
  have x:0<=H*h:=mul_nonneg f (m v)
  have o:0<=y:=by
   by_cases g:z=0
   ·exact plain rfl (by have:=zero g;unfold u at c;omega)
   exact OY rfl (by omega) (by unfold u at c;omega)
  have:=mul_nonneg f o
  omega
 ·rw[c,mul_one] at d
  have o:uzA a<=y:=by
   by_cases g:z=0
   ·exact rt rfl (by have:=zero g;unfold u at c;omega)
   have:=OY rfl (by omega) (by unfold u at c;omega)
   unfold uzA;rcases r with rfl|rfl|rfl<;>split<;>omega
  exact .inr (.inl ⟨d,by nlinarith only[o,f]⟩)
 ·have:=lo (by unfold u at c;omega)
  have:-84*H<=H*y:=by nlinarith only[this,f]
  have:2*H<=4*t:=by nlinarith only[d,c,j]
  omega
def u9Y(a H t b:ℤ):Prop:=
 (4*t<=-H/\14*(4*t)-(84+a)*H<=b)\/(0<=4*t/\-84*H<=b)
lemma hJ6{t:ℤ}(g:bQk a)(c:16<=H)(d:H*b=4*t)
  (p:uzt a m z b 0 y):u9Y a H t (H*y):=by
 obtain⟨lo,hi,_⟩:=eg4 g p
 by_cases f:b<=-1
 ·rw[min_eq_right (by omega:b<=0)] at lo
  exact .inl ⟨by nlinarith only[c,d,f],by nlinarith only[c,d,lo]⟩
 ·have e:=hi (by omega)
  exact .inr ⟨by nlinarith only[c,d,show 0<=b by omega],by nlinarith only[c,e]⟩
end ProximityPrize.SubmissionBinaryLower.jZ.jY
namespace ProximityPrize.SubmissionBinaryLower.jZ
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
open jY
open ubl lY Fl ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
private lemma aYY{a:oY}{n:TerminalPointNumbers}
  (c:aaH a n)(b:a.RO=1):
  n.finalSource=(if 0< n.secondNumerator then 1 else 0):=by
 apply c.originY1
 cases a<;>simp[oY.RO,oY.isNode] at b ⊢
private lemma upl{H G c:ℤ}(a:16<=H)(d:H∣G)
  (b:c=G-H*((G/H)%2))(e:4*H<=G):4*H<=c:=by
 obtain⟨m,rfl⟩:=d
 rw[Int.mul_ediv_cancel_left m (by omega:H≠0)] at b
 have g:4<=m:=by by_contra! h;nlinarith only[h,e,a]
 have f:4<=m-m%2:=by omega
 nlinarith only[f,a,b]
private lemma upj{H b t:ℤ}(a:16<=H)(d:H*b=4*t)
  (e:4*t<=15*H):4*t<=14*H\/4*t=15*H:=by
 by_cases c:b<=14
 ·left;nlinarith only[c,a,d]
 right
 nlinarith only[e,d,a,c]
private lemma uzl{a:oY}{n:TerminalPointNumbers}
  (b:aaH a n)(e:n.secondNumerator=0)(r:n.finalSource=1):
  n.secondNumerator-n.firstDirection<2*n.terminalDenominator+n.finalSource:=by
 obtain⟨wf,hr,src,hw,_,_⟩:=ul6 b e
 have p:=b.first_numerator_nonneg
 have q:=b.cross_polynomial_nonneg
 have u:=b.wronskian
 have l:=b.D_eq
 have o:=b.second_factor
 have m:=b.umD
 have s:a.qW=0:=by
  have f:a.qW=0\/a.qW=1:=by cases a<;>decide
  rcases f with h|h
  ·exact h
  exact(by have:=src h;omega)
 have d:=b.amv
 have t:=b.Di
 have c:=b.aJQ
 have g:=b.middle_plane
 have j:=b.middle_lower
 have k:=b.effective_pole_nonneg
 unfold TerminalPointNumbers.HG TerminalPointNumbers.GP at g
 omega
namespace jY
structure cQx (t a0:ℤ)(d:Spec)(P:Weight):Prop where
 zero:∀ {K r w e v i a H c L xT yT b z:ℤ},ahX K r w e v i a H 0 c L xT ->
  ufo t H->0<=b->b<=i->4*v-3*i+b<=2*K-w->(i=1->e=0)->0<=z->(t= -512->z=0) ->
  H%16=0->w<=r+i->(e=1->w< r)->(w<0 -> -w<=K)->(v=1->e=0/\2<=r/\w<=0/\(w<0->1-w<=K)) ->
  u6D a0 H (K-r+w) L xT yT->0<=P.afy K r w 0 e c L xT yT z v i b 0
 HZ:∀ {K r w G e v i a H c L xT yT b z:ℤ},ahX K r w e v i a H G c L xT ->
  ufo t H->0<=b->b<=i->4*v-3*i+b<=2*K-w->(i=1->e=1)->(v=1->e=1)->0<=z->16∣H->H<=G->w<=r ->
  (2*G-i<=r\/2*G+a<=w+r) ->
  (4*(K-r+w)<=H\/(4*(K-r+w)=2*H/\0<=L)\/3*H<=4*(K-r+w)) ->
  (K-r+w<0->a+2*G<=K+2*w\/2*G+r-i<=2*K+2*w) ->
  u9Y a0 H (K-r+w) yT ->
  0<=P.afy K r w G e c L xT yT z v i b e
 KI:∀ {K r w G e v i a H c L xT yT b z:ℤ},ahX K r w e v i a H G c L xT ->
  ufo t H->0<=b->b<=i->4*v-3*i+b<=2*K-w->(i=1->e=1)->0<=z ->
  (G=H\/(G=2*H/\c=G)\/(3*H<=G/\2*G<=3*c)) ->
  K=r-w->3*w<=2*r+3*i-4*v->(16∣H/\(v=1->2<=r/\e=1))->0<=L -> -H<=xT ->
  aqf d G H a r w i L xT yT->0<=P.afy K r w G e c L xT yT z v i b e
 main:∀ {K r w G e v i a H c L xT yT b z:ℤ},ahX K r w e v i a H G c L xT ->
  ufo t H->0<=b->b<=i->4*v-3*i+b<=2*K-w->(i=1->e=1)->(v=1->e=1)->0<=z ->
  (G=H\/(G=2*H/\c=G)\/(G=3*H/\2*G<=3*c)\/(4*H<=G/\4*H<=c/\G-H<=c)) ->
  r< w->w=2*G+a-r->w<=2*r+i-4*v->5*w<=4*G+4*r-2*e+5*i+2 ->
  (2*H<=G->d.Tj*H<=yT) ->
  (G=2*H->4*(K-r+w)<=9*H\/(4*(K-r+w)=10*H/\0<=L)\/11*H<=4*(K-r+w)) ->
  (G=3*H->(4*(K-r+w)<=15*H/\(4*(K-r+w)<=14*H\/4*(K-r+w)=15*H))\/(4*(K-r+w)=16*H/\0<=L/\-H<=xT)\/17*H<=4*(K-r+w)) ->
  (G=H->ase d H (K-r+w) L xT yT) ->
  (G=H->7*H<=4*(K-r+w)->(4*(K-r+w)=7*H/\(-84+6*a0)*H<=yT)\/8*H<=4*(K-r+w)) ->
  0<=P.afy K r w G e c L xT yT z v i b e
structure cRa (t a0:ℤ)(d:Spec)(P:Weight)(Q:ℤ):Prop where
 zero:∀ {K r w e v i a H c L xT yT b z:ℤ},ahX K r w e v i a H 0 c L xT ->
  ufo t H->0<=b->b<=i->4*v-3*i+b<=2*K-w->(i=1->e=0)->0<=z->(t= -512->z=0) ->
  H%16=0->w<=r+i->(e=1->w< r)->(w<0 -> -w<=K)->(v=1->e=0/\2<=r/\w<=0/\(w<0->1-w<=K)) ->
  u6D a0 H (K-r+w) L xT yT -> ∀ρ:ℤ,0<=ρ->(8*K-4*w-34-31*i<=ρ/\(P.C+20*Q<=P.B->0<8*K-4*w-34-31*i->5*(8*K-4*w-34-31*i)-40*r+66<=3*ρ))->0<=P.afy K r w 0 e c L xT yT z v i b 0+Q*ρ
 HZ:∀ {K r w G e v i a H c L xT yT b z:ℤ},ahX K r w e v i a H G c L xT ->
  ufo t H->0<=b->b<=i->4*v-3*i+b<=2*K-w->(i=1->e=1)->(v=1->e=1)->0<=z->16∣H->H<=G->w<=r ->
  (2*G-i<=r\/2*G+a<=w+r) ->
  (4*(K-r+w)<=H\/(4*(K-r+w)=2*H/\0<=L)\/3*H<=4*(K-r+w)) ->
  (K-r+w<0->a+2*G<=K+2*w\/2*G+r-i<=2*K+2*w) ->
  u9Y a0 H (K-r+w) yT ->
  0<=P.afy K r w G e c L xT yT z v i b e
 KI:∀ {K r w G e v i a H c L xT yT b z:ℤ},ahX K r w e v i a H G c L xT ->
  ufo t H->0<=b->b<=i->4*v-3*i+b<=2*K-w->(i=1->e=1)->0<=z ->
  (G=H\/(G=2*H/\c=G)\/(3*H<=G/\2*G<=3*c)) ->
  K=r-w->3*w<=2*r+3*i-4*v->(16∣H/\(v=1->2<=r/\e=1))->0<=L -> -H<=xT ->
  aqf d G H a r w i L xT yT->0<=P.afy K r w G e c L xT yT z v i b e
 main:∀ {K r w G e v i a H c L xT yT b z:ℤ},ahX K r w e v i a H G c L xT ->
  ufo t H->0<=b->b<=i->4*v-3*i+b<=2*K-w->(i=1->e=1)->(v=1->e=1)->0<=z ->
  (G=H\/(G=2*H/\c=G)\/(G=3*H/\2*G<=3*c)\/(4*H<=G/\4*H<=c/\G-H<=c)) ->
  r< w->w=2*G+a-r->w<=2*r+i-4*v->5*w<=4*G+4*r-2*e+5*i+2 ->
  (2*H<=G->d.Tj*H<=yT) ->
  (G=2*H->4*(K-r+w)<=9*H\/(4*(K-r+w)=10*H/\0<=L)\/11*H<=4*(K-r+w)) ->
  (G=3*H->(4*(K-r+w)<=15*H/\(4*(K-r+w)<=14*H\/4*(K-r+w)=15*H))\/(4*(K-r+w)=16*H/\0<=L/\-H<=xT)\/17*H<=4*(K-r+w)) ->
  (G=H->ase d H (K-r+w) L xT yT) ->
  (G=H->7*H<=4*(K-r+w)->(4*(K-r+w)=7*H/\(-84+6*a0)*H<=yT)\/8*H<=4*(K-r+w)) ->
  ∀ρ:ℤ,0<=ρ->8*K-4*w-34-31*i<=ρ->0<=P.afy K r w G e c L xT yT z v i b e+Q*ρ
lemma cQx.cAj{t p:ℤ}{d:Spec}{P:Weight}(v:cQx t p d P):cRa t p d P 0:=by
 refine⟨?_,v.HZ,v.KI,?_⟩
 ·intro K r w e J i a H c L N U b z q n h j o f m l B A k y u g ρ _ _
  simpa using v.zero q n h j o f m l B A k y u g
 ·intro K r w G e J i a H c L N U b z q n h j o f D m s C M I O Q R S T x ρ _ _
  simpa using v.main q n h j o f D m s C M I O Q R S T x
end jY
lemma jY.lhQ{g:oY}{n:TerminalPointNumbers}
  (d:aaH g n)
  (j:ℕ)(hj:4<=j)
  (b Λ h c:ℤ)(t:ℤ)(I:ℤ)(V:ℤ)
  (N:ℤ)(ra:bQk N)(S:ℤ)(P:Weight)(wd:P.V=0)(Q:ℤ)(qp:0<=Q)(D:cRa t N (um9 N) P Q)
  (l:ufo t ((2^j:ℕ):ℤ))(s:0<=I)(u:I<=g.qW)
  (so:4*g.RO-3*g.qW+I<=n.resultantDirection)
  (ww:t= -512->n.secondDenominator=0):
  let H:ℤ:=((2^j:ℕ):ℤ)
  let r:=2*n.terminalDenominator+n.finalSource
  let w:=n.secondNumerator-n.firstDirection
  let δ:=g.qW
  let v:=g.RO
  let G:=n.secondNumerator
  let K:=n.determinantRoot
  let e:=n.finalSource
  (0< G->K-r+w<0->n.leading+2*G<=K+2*w\/2*G+r-δ<=2*K+2*w) ->
  H∣G->H∣n.secondDenominator ->
  c=G-H*((G/H) % 2) ->
  H*b=4*(n.secondDenominator+K-r+w) ->
  -H<=Λ->(b % 2=0->0<=Λ) ->
  -2<=h->(G=0->4∣b->0<=h)->(4∣b -> -1<=h) ->
  (G=H->0<b->b % 4=1->0<=h) ->
  (G=0->b= -1 -> -1<=h) ->
  uzt N (G/H) n.secondDenominator b 0 S ->
  (0<G->0<n.leading+2*G-w-r->0<G+n.firstDenominator-n.crossPolynomial ->
   b=0/\∃ ν:ℤ,0<ν /\
    4*min (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial)<=H*ν /\
    H*(ν-ν % 2)<=Λ/\ν-2<=h/\(4<=ν->3<=h) /\
    uzt N (G/H) n.secondDenominator b ν S) ->
  ∀ρ:ℤ,0<=ρ->(8*K-4*w-34-31*δ<=ρ/\(P.C+20*Q<=P.B->0<8*K-4*w-34-31*δ->5*(8*K-4*w-34-31*δ)-40*r+66<=3*ρ)) ->
  0<=P.score K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ I (if 0< G then e else 0) (H*S)+Q*ρ:=by
 intro H r w δ v G K e wg k wb hc hb hL o hh wr W ws i f wa ρ qn qh
 let wm:=um9 N
 let τ:=S
 have eq:P.score K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ I
   (if 0< G then e else 0) (H*S)=P.afy K r w G e c Λ (H*h) (H*τ)
   n.secondDenominator v δ I (if 0< G then e else 0):=by
  unfold Weight.score Weight.afy τ
  rw[wd]
  ring
 rw[eq]
 obtain⟨hH,Cl,_,_⟩:=ayb j hj
 obtain⟨hc0,hGcase,hG2⟩:=unj H G c hH d.second_numerator_nonneg k hc
 obtain⟨hr,_,hK,hs,aCN,he1,hi,hv,hv1,src⟩:=uod d
 have he:e=0\/e=1:=d.second_source_simple
 have F:0<=δ:=by clear*-hi;omega
 have hz:0<=n.secondDenominator:=d.second_denominator_nonneg
 have hX:-2*H<=H*h:=by nlinarith only[hH,hh]
 have wi:0<=r:=by
  by_cases h:n.secondNumerator=0
  ·exact(ul6 d h).2.1
  have U:0<n.secondNumerator:=by have:=d.second_numerator_nonneg;clear*-this h;omega
  by_cases hd:n.secondNumerator<=n.crossPolynomial
  ·have:=(unb d U hd).2.1
   clear*-this U hi;omega
  exact(ukb d U (lt_of_not_ge hd)).2.2.1
 have wx:v+δ<=1:=by
  by_cases h:v=1
  ·have:=(hv1 h).1;clear*-this h;omega
  clear*-h hv hi;omega
 have q:ahX K r w e v δ n.leading H G c Λ (H*h):=
  ⟨hH,hc0,hL,hX,by clear*-he;omega,F,by clear*-hv wx;omega,wi,d.leading_nonneg,hK,hs,
   fun h=>⟨(hv1 h).2.1,(hv1 h).2.2.1,(hv1 h).2.2.2.1⟩,
   fun h=>by
    rcases he with J|J
    ·rw[J];exact wi
    rw[J];exact he1 h J,
   by unfold r e;clear*-hj;omega⟩
 have A:4*v-3*δ+I<=2*K-w:=by
  unfold v δ K w
  linarith only[so,d.S_eq,d.det_eq]
 rcases hGcase with O|hg
 ·obtain⟨_,_,src0,z,hn,hv3⟩:=ul6 d O
  rw[O] at q f ⊢
  rw[ite_eq_right (lt_irrefl (0:ℤ))]
  have zz:=fwX N (K-r+w) ra hH hz wb
   (by linarith only[hb]) o (wr O) (i O) f
  have wc:H%16=0:=Int.emod_eq_zero_of_dvd Cl
  have p:v=1->e=0:=by
   intro hx
   have L:=aYY d hx
   change n.secondNumerator=0 at O
   rw[O] at L
   simpa [e] using L
  exact D.zero q l s u A src0 hz ww wc z (uzl d O) hn (fun h=>⟨p h,hv3 h⟩) zz ρ qn qh
 have m:0<G:=by clear*-hH hg;omega
 have zz:n.secondDenominator=0:=by rcases d.coprime_second with h|h<;>clear*-h m<;>omega
 have x:H<=G:=by clear*-hH hg;omega
 have mg:1<=G/H:=(Int.le_ediv_iff_mul_le (by omega:0< H)).mpr (by rw[one_mul];exact x)
 have hm:=upk hH k hc x
 rw[ite_eq_left m]
 have T:=src m
 have M:v=1->e=1:=by
  intro hx
  have L:=aYY d hx
  change 0< n.secondNumerator at m
  rw[ite_eq_left m] at L
  exact L
 have HZ:w<=r->(2*G-δ<=r\/2*G+n.leading<=w+r) ->
   0<=P.afy K r w G e c Λ (H*h) (H*τ) n.secondDenominator v δ I e:=by
  intro z ca
  have py:=uqu (K:=K) (r:=r) (w:=w) hH (by linarith only[hb,zz]) o
  exact D.HZ q l s u A T M hz Cl x z ca py (wg m)
   (hJ6 ra hH (by linarith only[hb,zz]) f)
 by_cases wf:n.secondNumerator<=n.crossPolynomial
 ·obtain⟨_,h2g,z⟩:=unb d m wf
  exact add_nonneg (HZ z (Or.inl h2g)) (mul_nonneg qp qn)
 obtain⟨_,hθ,_,hLs,hv3⟩:=ukb d m (lt_of_not_ge wf)
 by_cases R:0<n.leading+2*G-w-r
 ·obtain⟨hb0,ν,hν,hMin,hΛ,hx,hx4,two⟩:=wa m R hLs
  have y:K=r-w:=by rw[hb0,zz] at hb;linarith only[hb]
  have wp:3*w<=2*r+3*δ-4*v:=by
   rcases hv with h|h
   ·by_cases wh:2*w>r+2*δ
    ·linarith only[aCN wh,hθ,y,h]
    linarith only[wh,y,hK,F,h]
   have:=(hv1 h).2.2.1
   linarith only[this,h,y,F]
  have wl:4*(n.leading+2*G-w-r)<=H*ν\/4*G-2*(r+δ)<=H*ν:=by
   have:=d.first_denominator_nonneg
   have:=d.uiX
   rcases min_cases (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial) with h|h
   ·rw[h.1] at hMin
    exact Or.inl hMin
   rw[h.1] at hMin
   right
   linarith only[d.uiX,d.first_denominator_nonneg,hr,hMin]
  have wt:0<=Λ:=o (by rw[hb0];decide)
  have wu:-H<=H*h:=by nlinarith only[hH,W (by rw[hb0];exact dvd_zero 4)]
  have wq:G=H\/(G=2*H/\c=G)\/(3*H<=G/\2*G<=3*c):=by
   rcases hm with a|a|a|a
   ·exact .inl a
   ·exact .inr (.inl a)
   ·exact .inr (.inr ⟨le_of_eq a.1.symm,a.2⟩)
   ·exact .inr (.inr ⟨by clear*-a hH;omega,by clear*-a hH;omega⟩)
  have nw:=aNd hH k hg (eeB ra mg (by omega) two) hb0 hν wl hΛ hx hx4
  have p:v=1->e=1:=by
   intro hx
   have L:=aYY d hx
   change 0< n.secondNumerator at m
   rw[ite_eq_left m] at L
   exact L
  exact add_nonneg (D.KI q l s u A T hz wq y wp ⟨Cl,fun h=>⟨hv3 h,p h⟩⟩ wt wu nw) (mul_nonneg qp qn)
 by_cases z:w<=r
 ·exact add_nonneg (HZ z (Or.inr (by clear*-R;omega))) (mul_nonneg qp qn)
 obtain⟨_,_,_,_,hcase⟩:=uwK d (by clear*-hH x;omega) (lt_of_not_ge z)
 rcases hcase with ⟨wy,_,wo,_,h5,_⟩|wn
 ·have ht:H*b=4*(K-r+w):=by linarith only[zz,hb]
  have wk:r<w:=lt_of_not_ge z
  have wj:0<=K-r+w:=by clear*-wk hK hi;omega
  have tm:=uve hH ht o W
  have bt:0<=b:=by by_contra! J;nlinarith only[ht,wj,J,hH]
  have lp:=eeB ra mg bt f
  have m2:2*H<=G->wm.Tj*H<=H*τ:=by
   intro mg
   have mt:2<=G/H:=(Int.le_ediv_iff_mul_le (by clear*-hH;omega:0< H)).mpr mg
   nlinarith only[lp.mult mt bt,hH]
  have ch:G-H<=c:=by
   have m0:(G/H)%2<=1:=by clear*-hH;omega
   nlinarith only[hc,hH,m0]
  have wv:G=H\/(G=2*H/\c=G)\/(G=3*H/\2*G<=3*c)\/(4*H<=G/\4*H<=c/\G-H<=c):=by
   rcases hm with a|a|a|a
   ·exact .inl a
   ·exact .inr (.inl a)
   ·exact .inr (.inr (.inl a))
   ·exact .inr (.inr (.inr ⟨a.1,upl hH k hc a.1,ch⟩))
  refine D.main q l s u A T M hz wv wk wy wo h5 m2 (fun _=>tm.1)
   (fun _=>tm.2.imp (fun le=>⟨le,upj hH ht le⟩) id)
   (fun hq=>a2j hH ht wj o W (ws hq) lp hq) ?_ ρ qn qh.1
  intro hq we
  have bg:7<=b:=by by_contra! J;nlinarith only[ht,J,hH,we]
  rcases eq_or_lt_of_le bg with b7|b8
  ·have hp:G/H=1:=by rw[hq,Int.ediv_self (by omega:H≠0)]
   have py:=hSg ra f hp b7.symm
   exact .inl ⟨by rw[<-b7] at ht;omega,by nlinarith only[hH,py]⟩
  exact .inr (by nlinarith only[ht,hH,show 8<=b by omega])
 exact False.elim (R wn.2.2.2.2.2.1)
