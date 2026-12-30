import ProximityPrize.SubmissionBinaryLower.PDCNative47
import ProximityPrize.SubmissionBinaryLower.PackOfFourthMoveCharge47
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
set_option maxHeartbeats 2800000
set_option maxRecDepth 8000
noncomputable section
variable {F:Type*} [Field F] [CharP F 2]
variable (p:Place F)
private lemma subseven {x y:F} {n:ℤ}(a:p.lb (x+y) n)(b:p.lb y n):p.lb x n:=by simpa only [add_assoc,CharTwo.add_self_eq_zero,add_zero] using a.add b
private lemma sumseven (x0 x1 x2 x3 x4 x5 x6 x7 u:F)(f:p.lb u 1)(h0:p.lb x0 0)(h1:p.lb x1 1)(h2:p.lb x2 (-6))(h3:p.lb x3 (-5))(h4:p.lb x4 (-4))(h5:p.lb x5 (-3))(h6:p.lb x6 (-2))(h7:p.lb x7 (-1))(e: ¬ p.lb ((x1+x3+x5+x7+u)+(x0+x2+x4+x6)) (-5))(G:Gpoly x0 x1 x2 x3 x6 x7=0):
  p.lb (x6+x7) 4:=by
 have c: ¬p.lb x2 (-5):=by
  intro g
  exact e ((((((h1.weaken (by decide)).add h3).add (h5.weaken (by decide))).add
   (h7.weaken (by decide))).add (f.weaken (by decide))).add ((((h0.weaken
   (by decide)).add g).add (h4.weaken (by decide))).add (h6.weaken (by decide))))
 have a:x2≠0:=fun h=> c (Or.inl h)
 have j:p.ord x2< -5:=lt_of_not_ge (fun h=> c (Or.inr h))
 rw[show Gpoly x0 x1 x2 x3 x6 x7=x2^2*(x6+x7)+(x0*x0*x0+x0*x0*x1+x0*x0*x2+x0*x0*x3+x0*x1*x1+x0*x2*x6+x0*x2*x7+x0*x3*x6+x0*x3*x7+x1*x1*x1+x1*x1*x6+x1*x1*x7+x1*x2*x6+x1*x2*x7+x1*x3*x6+x1*x3*x7+x2*x7*x7+x3*x7*x7) by unfold Gpoly;ring] at G
 have d:=subseven p (n:=-8) (Or.inl G) (((((((((((((((((((((h0.mul h0).mul h0).weaken (m:=-8) (by decide)).add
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
 by_cases b:x6+x7=0
 .exact Or.inl b
 right
 have i:=d.resolve_left (mul_ne_zero (pow_ne_zero 2 a) b);rw[p.mul (pow_ne_zero 2 a) b,p.pow a] at i;omega
variable (s:Coeff F)(u:F)
def sevenK:F:=pK45 (s.a^8) (u*(s.b+1)^8) (u^2*s.c^8) (u^3*s.d^8) 0 0
  (u^6*s.i^8) (u^7*s.j^8)
lemma uCRu {f:F}(k:u≠0)(us:p.ord u=1)(z:g s u≠0)(r:f≠0)(y:g s u=u/f)(unit:p.ord f=7)(x:tri45 s u=0):p.lb (sevenK s u) (-5):=by
 have w:p.ord (g s u)= -6:=by rw[y,p.div k r,us,unit];omega
 have u1:p.lb u 1:=Or.inr us.ge
 have xx:p.lb (g (plusOne s) u) (-6):=by
  rw[shift_g];have v:p.lb (g s u) (-6):=Or.inr w.ge;exact v.add (u1.weaken (by decide))
 obtain ⟨a,b,c,d,e,t,i,j⟩:=p.uqY (plusOne s) u k (Or.inl us) (-6) xx;simp only[plusOne] at a b c d e t i j
 have q: ¬ p.lb ((u*(s.b+1)^8+u^3*s.d^8+u^5*s.h^8+u^7*s.j^8+u)+
   (s.a^8+u^2*s.c^8+u^4*s.e^8+u^6*s.i^8)) (-5):=by
  have id:(u*(s.b+1)^8+u^3*s.d^8+u^5*s.h^8+u^7*s.j^8+u)+
    (s.a^8+u^2*s.c^8+u^4*s.e^8+u^6*s.i^8)=g s u:=by
   unfold g c0 c1 c2 c3;rw[show (s.b+1)^8=s.b^8+1 by simpa using add_pow_char_pow s.b (1:F) 2 3]
   linear_combination u*CharTwo.two_eq_zero (R:=F)
  rw[id];intro h;have:=h.resolve_left z;omega
 have h0:=improve p (b:=0) a (by omega)
 have h1:p.lb (u*(s.b+1)^8) 1:=
   (u1.mul (improve p (b:=0) b (by omega))).weaken (by decide)
 have h2:p.lb (u^2*s.c^8) (-6):=
   ((p.power_lb k 2).mul (improve p (b:=-8) c (by omega))).weaken (by omega)
 have h3:p.lb (u^3*s.d^8) (-5):=
   ((p.power_lb k 3).mul (improve p (b:=-8) d (by omega))).weaken (by omega)
 have h7:p.lb (u^7*s.j^8) (-1):=
   ((p.power_lb k 7).mul (improve p (b:=-8) j (by omega))).weaken (by omega)
 have eq:=uAg1 s u k;rw[x,mul_zero] at eq
 have l:=sumseven p _ _ _ _ _ _ _ _ u u1 h0 h1 h2 h3
  (((p.power_lb k 4).mul (improve p (b:=-8) e (by omega))).weaken (by omega))
  (((p.power_lb k 5).mul (improve p (b:=-8) t (by omega))).weaken (by omega))
  (((p.power_lb k 6).mul (improve p (b:=-8) i (by omega))).weaken (by omega))
  h7 q eq.symm
 have o:=(subseven p (l.weaken (by decide)) h7).div (pow_ne_zero 6 k)
 rw[mul_comm,mul_div_cancel_right₀ _ (pow_ne_zero 6 k),p.pow k,us] at o
 have h6:p.lb (u^6*s.i^8) 6:=
  ((p.power_lb k 6).mul (improve p (b:=0) o (by omega))).weaken (by omega)
 rw[add_comm] at l;have n:=subseven p l (h6.weaken (by decide))
 exact ((((((h0.mul h3).weaken (m:=-5) (by decide)).add
  ((h0.mul n).weaken (by decide))).add ((h1.mul h2).weaken (by decide))).add
  ((h1.mul h6).weaken (by decide))).add ((h2.mul n).weaken (by decide))).add
  ((h3.mul h6).weaken (by decide))
private lemma kexp47 (x0 x1 x2 x3 x6 x7:F):
  pK45 x0 x1 x2 x3 0 0 x6 x7 =
   (x3+x7)*(x0+x1+x2+x3)+(x2+x3+x6+x7)*(x1+x3):=by
 unfold pK45;linear_combination -CharTwo.two_eq_zero (R:=F)*(x1*x3+x1*x7+x2*x3+x3*x3+x3*x7)
lemma uDAg (d:Rules F) {A e:F}(j:u≠0)(i:g s u≠0)(h:e≠0):
  d.dx (psiV s u A/e^6)=A^10*d.dx u*sevenK s u/(u^7*g s u^2*e^6):=by
 have a:u^3*d.dx (raw s u)=d.dx u*sevenK s u:=by
  unfold sevenK;rw[kexp47];unfold raw g2 g3 c2 c3 lowPart;simp only[d.add,d.mul,d.three,d.sq,d.four,d.eight];rw[show (s.b+1)^8=s.b^8+1 by simpa using add_pow_char_pow s.b (1:F) 2 3]
  ring
 have f:d.dx (e^6)=0:=by rw[show (6:ℕ)=3*2 by decide,pow_mul,d.sq]
 have c:d.dx (A^10)=0:=by rw[show (10:ℕ)=5*2 by decide,pow_mul,d.sq]
 unfold psiV
 rw[d.div _ _ (pow_ne_zero 6 h),d.div _ _ (mul_ne_zero (pow_ne_zero 4 j) (pow_ne_zero 2 i)),
   d.mul (A^10) (raw s u),d.mul (u^4) (g s u^2),d.four,d.sq,f,c,mul_assoc (A^10) (d.dx u),<-a]
 field_simp;ring
lemma uDKz (d:Rules F) {A e f:F}(a:u≠0)(us:p.ord u=1)(b:g s u≠0)(c:e≠0)(k:p.ord A=0)(m:p.ord e=0)(l:p.lb (d.dx u) 0)(h:f≠0)(i:g s u=u/f)(unit:p.ord f=7)(o:tri45 s u=0):p.lb (d.dx (psiV s u A/e^6)) 0:=by
 rw[uDAg s u d a b c];have n:p.ord (g s u)= -6:=by rw[i,p.div a h,us,unit];omega
 have q:=uCRu p s u a us b h i unit o;have j:p.lb A 0:=Or.inr k.ge
 have z:=(((j.power 10 (by decide)).mul l).mul q).div
  (mul_ne_zero (mul_ne_zero (pow_ne_zero 7 a) (pow_ne_zero 2 b)) (pow_ne_zero 6 c))
 rw[p.mul (mul_ne_zero (pow_ne_zero 7 a) (pow_ne_zero 2 b)) (pow_ne_zero 6 c),
  p.mul (pow_ne_zero 7 a) (pow_ne_zero 2 b),p.pow a,p.pow b,p.pow c,us,n,m] at z
 exact z.weaken (by decide)
end
end ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
namespace ProximityPrize.SubmissionBinaryLower.FifthJet
open Polynomial ubQ Trial
set_option maxHeartbeats 1500000
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "φ" => algebraMap F[X] E
lemma Trial.uCZw (J e:F[X])(hJ:J≠0)(k:e≠0)(ha:(J*e).derivative≠0)(ac:∀ x:F,(J.rootMultiplicity x:ℤ)=1 -> (e.rootMultiplicity x:ℤ)=0)(f:E)(n:f≠0)(f1:f+1≠0)(fd:rationalDerivative f≠0)(H q p:ℤ)(hh:0<H)(hz:q=H*(e.natDegree:ℤ))(hy:0<=p)(cap:∀ i:ℕ,4*H*((e*hasseDeriv i J+J*hasseDeriv i e).natDegree:ℤ)<=8*q+p)(deg:e.natDegree<=J.natDegree)(au:uADh J e f) :
  ∃ (mode:Branch)(jet:E),jet≠0/\H*spatialDegree jet<=Price mode q p /\
   (∀ x:F,FifthJet.Local mode (J.rootMultiplicity x:ℤ) (ord x f) (ord x (f+1))
    (ord x (rationalDerivative f/f)) (ord x jet)/\(1<=(e.rootMultiplicity x:ℤ) -> 0<=ord x jet)) /\
  ∃ (d:Trial)(w:E),w≠0 /\
   2*H*spatialDegree w<=d.umu q p
    (H*(spatialDegree f-4*((J.natDegree:ℤ)-(e.natDegree:ℤ)))) /\
   (∀ x:F,Trial.uny d (J.rootMultiplicity x:ℤ) (ord x f) (ord x (f+1)) (ord x w) /\
    (d=.psi -> (J.rootMultiplicity x:ℤ)=0 -> 0<(e.rootMultiplicity x:ℤ) -> min 0 (ord x f)<=ord x w)) /\
  (d=.psi -> ∀ x:F,(J.rootMultiplicity x:ℤ)=1 -> ord x f=7 ->
   rationalDerivative w≠0 -> 0<=ord x (rationalDerivative w)) /\
  ∃ (v:E),(d=.aux ->
   2*H*spatialDegree v<=3*(8*q+p) /\
   ∀x:F,Trial.Local .aux (J.rootMultiplicity x:ℤ) (ord x f) (ord x (f+1)) (ord x v) /\
    ((2:ℤ)<=J.rootMultiplicity x -> 0<ord x (f+1) -> 2*ord x (f+1)-2<=ord x v) /\
    ((J.rootMultiplicity x:ℤ)=1 -> ord x f=0 -> 3<=ord x (f+1) -> 4<=ord x v)) /\
  ∃ (r:E),r≠0/\4*H*spatialDegree r<=3*(8*q+p) /\
   (d=.skip -> ∃ s:Coeff E,g s (φ J/φ e)=(φ J/φ e)/f /\
    raw s (φ J/φ e)=0/\alt s (φ J/φ e)=0):=by
 obtain ⟨mode,jet,jetNZ,jetCap,_,jetLocal⟩ :=
  uA9g J e hJ k ha ac f n fd H q p hh hz hy cap
 have ak:spatialDegree (1:E)=0:=by
  have:=one_zero (infinity F)
  change -spatialDegree (1:E)=0 at this
  omega
 have ae:4*H*spatialDegree (1:E)<=3*(8*q+p):=by rw[ak,mul_zero,hz];positivity
 obtain ⟨d,N⟩:=us7 F
 have b:∀ P:F[X],P≠0 -> φ P≠0:=fun P hp =>
  (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr hp
 have ip (a:F[X]):(infinity F).ord (φ a) = -(a.natDegree:ℤ) :=
  congrArg Neg.neg (spatialDegree_algebraMap a)
 have j (x:F) (a:F[X]):(finite x).ord (φ a)=(a.rootMultiplicity x:ℤ) :=
  ord_algebraMap x a
 let u:=φ J/φ e
 let A:=φ ((J*e).derivative)
 have m:A≠0:=b _ ha
 have un:u≠0:=div_ne_zero (b J hJ) (b e k)
 obtain ⟨du,ns⟩:=N.u8P J e (b e k) ha
 obtain ⟨s,gs,vg,vp⟩:=au
 have o:u/f=g s u:=gs.symm
 have hG:tri45 s u=0:=by
  by_contra ht
  exact (div_ne_zero (mul_ne_zero (pow_ne_zero 21 m) ht) (pow_ne_zero 3
   (show g s u≠0 by rw[<-o];exact div_ne_zero un n))) vg
 have hP:rawP45 s u=0:=by
  by_contra ht
  exact (div_ne_zero (mul_ne_zero (pow_ne_zero 15 m) ht) (mul_ne_zero (pow_ne_zero 9 un)
   (pow_ne_zero 5 (show g s u≠0 by rw[<-o];exact div_ne_zero un n)))) vp
 have l:g s u≠0:=by rw[<- o];exact div_ne_zero un n
 let P:=(8*q+p)/(4*H)
 have hp:2*(e.natDegree:ℤ)<=P:=by
  apply (Int.le_ediv_iff_mul_le (by omega:0<4*H)).mpr
  rw[hz]
  linarith
 have ah (i:ℕ):((e*hasseDeriv i J+J*hasseDeriv i e).natDegree:ℤ)<=P:=by
  apply (Int.le_ediv_iff_mul_le (by omega:0<4*H)).mpr
  rw[mul_comm]
  exact cap i
 have ad:P*(4*H)<=8*q+p :=
  (Int.le_ediv_iff_mul_le (by omega:0<4*H)).mp (le_refl P)
 obtain ⟨q1,q2⟩:=N.uAgz (infinity F) ukv ip s J e
  (b J hJ) (b e k) l P hp deg ah
 have aa (x:F):=N.uAeV (finite x) ukv x (j x)
  s J e (b J hJ) (b e k) m du ns l (fun t=>by rw[j];rw[j] at t;exact ac x t)
  f n f1 o.symm
 have af (x:F):=N.uAeW (finite x) ukv x (j x)
  s J e (b J hJ) (b e k) m du ns l (fun t=>by rw[j];rw[j] at t;exact ac x t)
  f n f1 o.symm
 have ab (x:F) (hm:(finite x).ord (φ J)=1) :
   (finite x).ord A=0/\(finite x).ord u=1/\(finite x).ord (φ e)=0:=by
  have aj:(finite x).ord (φ e)=0:=by rw[j];rw[j] at hm;exact ac x hm
  obtain ⟨ao,us,_⟩:=(N.uye (finite x) ukv x (j x)
   s J e (b J hJ) (b e k) m l).2.2.2.2.2.2 hm aj
  exact ⟨ao,us,aj⟩
 by_cases z:raw s u=0
 .by_cases az:alt s u=0
  .have ap:2*H*spatialDegree (1:E)<=Trial.umu .skip q p (H*(spatialDegree f -
     4*((J.natDegree:ℤ)-(e.natDegree:ℤ)))):=by rw[ak,mul_zero];exact le_refl _
   have an:∀ x:F,Trial.uny .skip (J.rootMultiplicity x:ℤ) (ord x f) (ord x (f+1))
     (ord x (1:E))/\(Trial.skip=Trial.psi -> (J.rootMultiplicity x:ℤ)=0 ->
      0<(e.rootMultiplicity x:ℤ) -> min 0 (ord x f)<=ord x (1:E)):=by
    intro x
    rw[<- j x J]
    exact ⟨⟨⟨one_zero (finite x),(aa x).2.2 az⟩,
     (fun h=>by cases h),(fun h=>by cases h),fun h=>by cases h⟩,fun h=>by cases h⟩
   exact ⟨mode,jet,jetNZ,jetCap,jetLocal,.skip,1,one_ne_zero,ap,an,(fun h=>by cases h),
    1,(fun h=>by cases h),1,one_ne_zero,ae,fun _=>⟨s,gs,z,az⟩⟩
  .have c:auxV s u A≠0:=div_ne_zero (mul_ne_zero (pow_ne_zero 6 m) az)
    (mul_ne_zero (pow_ne_zero 2 un) (pow_ne_zero 2 l))
   have nn:g2 s u≠0:=by
    intro ai
    have ar:g3 s u=0:=by
     unfold raw at z
     rw[ai,zero_mul,add_zero] at z
     exact sq_eq_zero_iff.mp ((mul_eq_zero.mp z).resolve_left (pow_ne_zero 4 un))
    apply az
    rw[alt_eq,ai,ar]
    ring
   have tw:t2 s u A≠0:=div_ne_zero (mul_ne_zero (pow_ne_zero 3 m) nn) l
   refine ⟨mode,jet,jetNZ,jetCap,jetLocal,.aux,auxV s u A*t2 s u A,mul_ne_zero c tw,
    ?_,?_,(fun h=>by cases h),auxV s u A,?_,1,one_ne_zero,ae,fun h=>by cases h⟩
   .have y : -6*P <= -spatialDegree (auxV s u A):=q2.resolve_left c
    have hi : -3*P <= -spatialDegree (t2 s u A) :=
     (N.uAFi (infinity F) ukv ip s J e
      (b J hJ) (b e k) l P hp deg ah).resolve_left tw
    change 2*H*spatialDegree (auxV s u A*t2 s u A)<=36*q+5*p
    rw[uc8 c tw]
    linarith only[mul_le_mul_of_nonneg_left y hh.le,mul_le_mul_of_nonneg_left hi hh.le,ad,hy]
   .intro x
    rw[<- j x J]
    have am:=N.uAeX (finite x) ukv x (j x)
     s J e (b J hJ) (b e k) m du ns l (fun t=>by rw[j];rw[j] at t;exact ac x t)
     f n f1 o.symm tw
    refine ⟨⟨⟨(finite x).ord (auxV s u A),(finite x).ord (t2 s u A),
     (finite x).mul c tw,(aa x).2.1 z c,?_,am⟩,
     (fun h=>by cases h),(fun h=>by cases h),?_⟩,fun h=>by cases h⟩
    .intro hm _
     exact ((af x hm).2.resolve_left c)
    .intro _ hm hb hv
     obtain ⟨ao,us,_⟩:=ab x hm
     have aq:=(uAhM (finite x) s u un us l m ao n f1 o.symm hb).2 c hv
     have av:3<=(finite x).ord (t2 s u A):=((am.2.2 hm).2.2 hb).2 hv
     change 7<=(finite x).ord (auxV s u A*t2 s u A)
     rw[(finite x).mul c tw]
     exact add_le_add aq av
   .intro _
    have y : -6*P <= -spatialDegree (auxV s u A):=q2.resolve_left c
    refine ⟨by linarith only[mul_le_mul_of_nonneg_left y hh.le,ad],?_⟩
    intro x
    rw[<- j x J]
    refine ⟨(aa x).2.1 z c,?_,?_⟩
    .intro hm _
     exact ((af x hm).2.resolve_left c)
    intro hm hb hv
    obtain ⟨ao,us,_⟩:=ab x hm
    exact (uAhM (finite x) s u un us l m ao n f1 o.symm hb).2 c hv
 .have c:psiV s u A≠0:=div_ne_zero (mul_ne_zero (pow_ne_zero 10 m) z)
   (mul_ne_zero (pow_ne_zero 4 un) (pow_ne_zero 2 l))
  have ag:=pow_ne_zero 6 (b e k)
  refine ⟨mode,jet,jetNZ,jetCap,jetLocal,.psi,psiV s u A/(φ e)^6,div_ne_zero c ag,?_,?_,?_,1,(fun h=>by cases h),1,one_ne_zero,ae,fun h=>by cases h⟩
  .have y : -10*P+min 0 ((infinity F).ord (u/g s u)-4*(infinity F).ord u)
     <= -spatialDegree (psiV s u A):=q1.resolve_left c
   have uf:u/g s u=f:=by rw[<-o];exact div_div_cancel₀ un
   have us:(infinity F).ord u = -(J.natDegree:ℤ)+(e.natDegree:ℤ):=by
    unfold u
    rw[(infinity F).div (b J hJ) (b e k),ip,ip];omega
   rw[uf,us] at y
   change -10*P+min 0 (-spatialDegree f-4*(-(J.natDegree:ℤ)+(e.natDegree:ℤ)))
    <= -spatialDegree (psiV s u A) at y
   have al : -spatialDegree (psiV s u A/(φ e)^6)= -spatialDegree (psiV s u A)+6*(e.natDegree:ℤ):=by
    change (infinity F).ord (psiV s u A/(φ e)^6)= (infinity F).ord (psiV s u A)+6*(e.natDegree:ℤ)
    rw[(infinity F).div c ag,(infinity F).pow (b e k),ip]
    norm_num
   simp only[Trial.umu]
   rcases le_total (0:ℤ) (-spatialDegree f-4*(-(J.natDegree:ℤ)+(e.natDegree:ℤ))) with v|v
   .rw[min_eq_left v] at y
    linarith only[mul_le_mul_of_nonneg_left y hh.le,congrArg (H*·) al,hz,ad,
     le_max_left (0:ℤ) (H*(spatialDegree f-4*((J.natDegree:ℤ)-(e.natDegree:ℤ))))]
   .rw[min_eq_right v] at y
    linarith only[mul_le_mul_of_nonneg_left y hh.le,congrArg (H*·) al,hz,ad,
     le_max_right (0:ℤ) (H*(spatialDegree f-4*((J.natDegree:ℤ)-(e.natDegree:ℤ))))]
  .intro x
   rw[<-j x J]
   rw[<-j x e]
   change Trial.uny .psi _ _ _ ((finite x).ord _)/\(_ -> _ -> _ -> _<=(finite x).ord _)
   rw[(finite x).div c ag,(finite x).pow (b e k)]
   norm_num only [Nat.cast_ofNat]
   refine ⟨⟨⟨((aa x).1 c).1,?_⟩,?_,?_,fun h=>by cases h⟩,
    fun _=>((aa x).1 c).2⟩
   .intro hm _
    exact le_sub_iff_add_le.mpr ((af x hm).1.resolve_left c)
   .intro _ hm
    obtain ⟨ao,us,ev⟩:=ab x hm
    rw[ev,mul_zero,sub_zero]
    exact ⟨fun hb=>six45 (finite x) s u un us l m ao n o.symm hb hG hP c,
     fun hb=>uDii (finite x) s u un us l m ao n o.symm hb hP c⟩
   .intro _ hm hb
    obtain ⟨ao,us,ev⟩:=ab x hm
    rw[ev,mul_zero,sub_zero]
    exact (uAhM (finite x) s u un us l m ao n f1 o.symm hb).1 c
  .intro _ x hxJ hf nz
   rw[<-j x J] at hxJ
   obtain ⟨ao,us,ev⟩:=ab x hxJ
   have aw:(finite x).lb ((nativeDerivative F).dx u) 0:=by
    change (finite x).lb (rationalDerivative (φ J/φ e)) 0
    rw[uv8 J e (b _ k)]
    right
    rw[(finite x).div m (pow_ne_zero 2 (b _ k)),(finite x).pow (b _ k),ev,mul_zero,sub_zero]
    exact ao.ge
   exact (uDKz (finite x) s u (nativeDerivative F) un us l (b _ k) ao ev aw n
    o.symm hf hG).resolve_left nz
end ProximityPrize.SubmissionBinaryLower.FifthJet
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
open FifthJet.Trial
def Rate47 (a:ℤ):Prop:=a=0\/a=2\/a=3
def uzA (a:ℤ):ℤ:=if a=0 then -28 else -42-a
def um9 (a:ℤ):Spec :=
 ⟨-84,0,0,-28,uzA a,-56,14-a,84,-84,-84,-84,-42-a,-28,0,0,-84,-28,false,84,28⟩
def uzt (a m z b ν y:ℤ):Prop :=
 ∃ w d:ℤ,y=(14-a)*w+a*d/\uny .psi m b ν w /\
  (m=0 -> 0< z -> min 0 b<= w)/\w-w%2<= d/\(a=0 -> w%2=0)/\(a≠0 -> m=1 -> b=7 -> 0<= d)
variable {a m b ν y z H G L h K r w:ℤ}
private lemma uAVo (e:Rate47 a)(c:uzt a m z b ν y) :
  (-84+14*min 0 b-a<=y)/\(0<= b -> -84<= y) /\
  (m=0 -> 0< z -> 0<= b -> 0<= y)/\(m=0 -> b=0 -> 0<= y) /\
  (m=0 -> b= -1 -> -28<= y)/\(m=0 -> b=1 -> uzA a<= y) /\
  (∀ n:ℤ,n<= -2 -> n<= b -> (14+a)*n-(84-2*a)<= y) /\
  (m=1 -> b=7 -> -84+6*a<= y):=by
 obtain ⟨W,d,rfl,h,pole,dl,flat,seven⟩:=c;have P:=psiInfo h.1 pole;have f : -6+min 0 b<=W:=by simpa [psiSpec] using P.floor
 have plain:=P.plain;have g:m=0 -> b= -1 -> -2<= W:=P.left;have i:m=0 -> b=1 -> -3<= W:=P.right;clear h P
 rcases e with rfl|rfl|rfl<;>simp only[uzA,ite_true,ite_false,zero_ne_one,
  ne_eq,not_true_eq_false,zero_mul,mul_zero]<;>refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | omega | (intro x;intro t;have:=pole x t;omega) | (intro n;omega)
lemma uBFt (f:Rate47 a)(d:uzt a m z b ν y)(e:m=1)(c:b=7) : -84+6*a<=y:=(uAVo f d).2.2.2.2.2.2.2 e c
lemma uATD (f:Rate47 a)(r:1<= m)(g:0<= b)(p:uzt a m z b ν y):Info (um9 a) m b ν y z:=by
 have e:=(uAVo f p).2.1 g;obtain ⟨W,d,rfl,h,pole,dl,flat,seven⟩:=p;have P:=psiInfo h.1 pole;have n:2<= m -> -2<= W:=fun m2=>P.mult m2 g
 have q:2<= m -> b=0 -> 0<ν -> -2+2*ν<= W:=P.mn;have n1:m=1 -> b=0 -> 1<=ν -> -4<= W:=P.n1;have o:m=1 -> b=0 -> 2<=ν -> 1<= W:=fun x z=>(h.2.2.1 rfl x z).1
 have n3:m=1 -> b=0 -> 3<=ν -> 6<= W:=fun x z=>(h.2.2.1 rfl x z).2
 have i:m=1 -> b=3 -> -3<= W:=fun x=>(h.2.1 rfl x).2
 have m4:m=1 -> b=4 -> -2<= W:=P.m4;have m5:m=1 -> b=5 -> 0<= W:=P.m5;have j:m=1 -> b=6 -> 0<= W:=fun x=>(h.2.1 rfl x).1
 let y:=(14-a)*W+a*d
 have E (k:ℤ) (le:k<= W) (ev:k%2=0):14*k<= y:=by
  unfold y;clear*-dl le ev f
  rcases f with rfl|rfl|rfl<;>omega
 have O (k:ℤ) (le:k<= W):14*k-a<= y:=by
  unfold y;clear*-dl le f
  rcases f with rfl|rfl|rfl<;>omega
 refine ⟨?_,fun a _=>?_,?_,?_,?_,?_,fun a b c=>?_,fun a b c=>?_,
  fun a b c=>?_,fun _ _=>e,fun _ _=>e,fun _ _=>e,
  fun a b=>?_,fun a b=>?_,fun a b=>?_,fun a b=>⟨?_,rfl⟩,
  fun _ _=>e,Or.inl rfl,fun a b c=>?_,fun a b c=>?_⟩
 .simpa only [um9,zero_mul,add_zero] using e
 .exact E (-2) (n a) (by decide)
 .intro l;omega
 .intro l;omega
 .intro l;omega
 .intro l;omega
 .exact E (-4) (n1 a b c) (by decide)
 .exact O 1 (o a b c)
 .exact E 6 (n3 a b (by omega)) (by decide)
 .exact O (-3) (i a b)
 .exact E (-2) (m4 a b) (by decide)
 .exact E 0 (m5 a b) (by decide)
 .exact E 0 (j a b) (by decide)
 .have:=E (-2+2*ν) (q a b c) (by omega)
  simp only[um9];unfold y at this;linarith only[this]
 .exact E 6 (n3 a b c) (by decide)
def u6D (a H t L c b:ℤ):Prop :=
 (t=0/\0<= L/\0<= c/\0<= b)\/(4*t=H/\uzA a*H<= b) \/
 (2*H<=4*t /\ -84*H<= b) \/
 (4*t= -H /\ -H<= c /\ -28*H<= b)\/(4*t= -H/\0<= b) \/
 (4*t<= -2*H/\(14+a)*(4*t)-(84-2*a)*H<= b)
lemma uAne (a t:ℤ)(f:Rate47 a)(e:16<= H)(r:0<= z)(o:H∣z)(n:H*b=4*(z+t))(i:b%2=0 -> 0<=L)(j:4∣b -> 0<= h)(q:b= -1 -> -1<= h)(p:uzt a (0/H) z b 0 y):u6D a H t L (H*h) (H*y):=by
 rw[Int.zero_ediv] at p;obtain ⟨_,lo,pole,plain,lt,rt,long,_⟩:=uAVo f p;obtain ⟨s,hs⟩:=o;let u:=b-4*s;have v:0<= s:=by by_contra! h;nlinarith only[h,e,hs,r]
 have c:4*t=H*u:=by unfold u;linarith only[hs,n]
 have zero:z=0 -> s=0:=fun h=>(mul_eq_zero.mp (by omega:H*s=0)).resolve_left (by omega)
 have k:0< z -> 1<= s:=by intro h;by_contra! ht;rw[show s=0 by omega,mul_zero] at hs;omega
 have d:0<= H:=by omega
 have g:u<= -2\/u= -1\/u=0\/u=1\/2<= u:=by omega
 unfold u6D;rcases g with hu'|hu'|hu'|hu'|hu'
 .refine .inr (.inr (.inr (.inr (.inr ⟨by nlinarith only[c,hu',e],?_⟩))))
  have l:=mul_le_mul_of_nonneg_left (long u hu' (by unfold u;omega)) d
  rw[c];linarith only[l]
 .rw[hu',mul_neg_one] at c
  by_cases h0:z=0
  .have he:b= -1:=by have:=zero h0;unfold u at hu';omega
   have : -H<= H*h:=by nlinarith only[q he,e]
   have : -28*H<= H*y:=by nlinarith only[lt rfl he,e]
   omega
  have:=mul_nonneg d (pole rfl (by omega) (by have:=k (by omega);unfold u at hu';omega))
  omega
 .rw[hu',mul_zero] at c
  have m:4∣b:=⟨s,by unfold u at hu';omega⟩
  have l:=i (by omega)
  have x:0<= H*h:=mul_nonneg d (j m)
  have yy:0<= y:=by
   by_cases h0:z=0
   .exact plain rfl (by have:=zero h0;unfold u at hu';omega)
   exact pole rfl (by omega) (by unfold u at hu';omega)
  have:=mul_nonneg d yy;omega
 .rw[hu',mul_one] at c
  have yy:uzA a<= y:=by
   by_cases h0:z=0
   .exact rt rfl (by have:=zero h0;unfold u at hu';omega)
   have:=pole rfl (by omega) (by unfold u at hu';omega)
   unfold uzA;rcases f with rfl|rfl|rfl<;>split<;>omega
  exact .inr (.inl ⟨c,by nlinarith only[yy,d]⟩)
 .have:=lo (by unfold u at hu';omega)
  have : -84*H<= H*y:=by nlinarith only[this,d]
  have:2*H<=4*t:=by nlinarith only[c,hu',e]
  omega
def u9Y (a H t b:ℤ):Prop :=
 (4*t<= -H/\14*(4*t)-(84+a)*H<= b)\/(0<=4*t /\ -84*H<= b)
lemma uAuu {t:ℤ}(g:Rate47 a)(c:16<= H)(d:H*b=4*t)(p:uzt a m z b 0 y):u9Y a H t (H*y):=by
 obtain ⟨lo,hi,_⟩:=uAVo g p
 by_cases f:b<= -1
 .rw[min_eq_right (by omega:b<=0)] at lo
  exact .inl ⟨by nlinarith only[c,d,f],by nlinarith only[c,d,lo]⟩
 .have e:=hi (by omega)
  exact .inr ⟨by nlinarith only[c,d,show 0<= b by omega],by nlinarith only[c,e]⟩
end ProximityPrize.SubmissionBinaryLower.ube.ubf
namespace ProximityPrize.SubmissionBinaryLower.ube
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
open ubf
open ubl ubY ucB ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
private lemma threeSource {a:TerminalSiteKind} {n:TerminalPointNumbers}(c:TerminalPointRows a n)(b:a.threeCredit=1) :
  n.finalSource=(if 0< n.secondNumerator then 1 else 0):=by
 apply c.originY1
 cases a<;>simp[TerminalSiteKind.threeCredit,TerminalSiteKind.isNode] at b ⊢
private lemma upl {H G c:ℤ}(a:16<=H)(d:H∣G)(b:c=G-H*((G/H)%2))(e:4*H<=G):4*H <= c:=by
 obtain ⟨m,rfl⟩:=d;rw[Int.mul_ediv_cancel_left m (by omega:H≠0)] at b
 have g:4 <= m:=by by_contra! h;nlinarith only[h,e,a]
 have f:4 <= m-m%2:=by omega
 nlinarith only[f,a,b]
private lemma upj {H b t:ℤ}(a:16<=H)(d:H*b=4*t)(e:4*t<=15*H):4*t<=14*H\/4*t=15*H:=by
 by_cases c:b<=14
 .left;nlinarith only[c,a,d]
 right
 nlinarith only[e,d,a,c]
private lemma uzl {b:TerminalSiteKind} {n:TerminalPointNumbers}(a:TerminalPointRows b n)(c:n.secondNumerator=0)(o:n.finalSource=1) :
  n.secondNumerator-n.firstDirection<2*n.terminalDenominator+n.finalSource:=by
 obtain ⟨wf,hr,src,hw,_,_⟩:=ul6 a c;have l:=a.first_numerator_nonneg;have m:=a.cross_polynomial_nonneg;have r:=a.wronskian;have i:=a.D_eq;have k:=a.second_factor;have j:=a.umD
 have p:b.lowAllowance=0:=by
  have d:b.lowAllowance=0\/b.lowAllowance=1:=by cases b<;>decide
  rcases d with h|h
  .exact h
  exact (by have:=src h;omega)
 have g:=a.phi_eq;have q:=a.loss;have f:=a.shift_cap;have e:=a.middle_plane;have low:=a.middle_lower;have en:=a.effective_pole_nonneg;unfold TerminalPointNumbers.middlePayment TerminalPointNumbers.halfPole at e;omega
namespace ubf
structure ValidED47 (t a0:ℤ)(d:Spec)(P:Weight):Prop where
 zero:∀ {K r w e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H 0 c L xT ->
  ufo t H -> 0<= b -> b <= i -> 4*v-3*i+b<=2*K-w -> (i=1 -> e=0) -> 0<= z -> (t= -512 -> z=0) ->
  H%16=0 -> w<= r+i -> (e=1 -> w< r) -> (w<0 -> -w<= K) -> (v=1 -> e=0/\2<= r/\w<=0/\(w<0 -> 1-w<= K)) ->
  u6D a0 H (K-r+w) L xT yT -> 0<= P.localPrice K r w 0 e c L xT yT z v i b 0
 far:∀ {K r w G e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H G c L xT ->
  ufo t H -> 0<= b -> b <= i -> 4*v-3*i+b<=2*K-w -> (i=1 -> e=1) -> (v=1 -> e=1) -> 0<= z -> 16∣H -> H<= G -> w<= r ->
  (2*G-i<= r\/2*G+a<= w+r) ->
  (4*(K-r+w)<= H\/(4*(K-r+w)=2*H/\0<= L)\/3*H<=4*(K-r+w)) ->
  (K-r+w<0 -> a+2*G<= K+2*w\/2*G+r-i<=2*K+2*w) ->
  u9Y a0 H (K-r+w) yT ->
  0<= P.localPrice K r w G e c L xT yT z v i b e
 near:∀ {K r w G e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H G c L xT ->
  ufo t H -> 0<= b -> b <= i -> 4*v-3*i+b<=2*K-w -> (i=1 -> e=1) -> 0<= z ->
  (G=H\/(G=2*H/\c=G)\/(3*H<= G/\2*G<=3*c)) ->
  K=r-w -> 3*w<=2*r+3*i-4*v -> (16∣H/\(v=1 -> 2<= r/\e=1)) -> 0<= L -> -H<= xT ->
  Near d G H a r w i L xT yT -> 0<= P.localPrice K r w G e c L xT yT z v i b e
 main:∀ {K r w G e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H G c L xT ->
  ufo t H -> 0<= b -> b <= i -> 4*v-3*i+b<=2*K-w -> (i=1 -> e=1) -> (v=1 -> e=1) -> 0<= z ->
  (G=H\/(G=2*H/\c=G)\/(G=3*H/\2*G<=3*c)\/(4*H<= G/\4*H<= c/\G-H<= c)) ->
  r< w -> w=2*G+a-r -> w<=2*r+i-4*v -> 5*w<=4*G+4*r-2*e+5*i+2 ->
  (2*H<= G -> d.rest*H<= yT) ->
  (G=2*H -> 4*(K-r+w)<=9*H\/(4*(K-r+w)=10*H/\0<= L)\/11*H<=4*(K-r+w)) ->
  (G=3*H -> (4*(K-r+w)<=15*H/\(4*(K-r+w)<=14*H\/4*(K-r+w)=15*H))\/(4*(K-r+w)=16*H/\0<= L /\ -H<= xT)\/17*H<=4*(K-r+w)) ->
  (G=H -> Main d H (K-r+w) L xT yT) ->
  (G=H -> 7*H<=4*(K-r+w) -> (4*(K-r+w)=7*H/\(-84+6*a0)*H<= yT)\/8*H<=4*(K-r+w)) ->
  0<= P.localPrice K r w G e c L xT yT z v i b e
structure ValidD50 (t a0:ℤ)(d:Spec)(P:Weight)(Q:ℤ):Prop where
 zero:∀ {K r w e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H 0 c L xT ->
  ufo t H -> 0<= b -> b <= i -> 4*v-3*i+b<=2*K-w -> (i=1 -> e=0) -> 0<= z -> (t= -512 -> z=0) ->
  H%16=0 -> w<= r+i -> (e=1 -> w< r) -> (w<0 -> -w<= K) -> (v=1 -> e=0/\2<= r/\w<=0/\(w<0 -> 1-w<= K)) ->
  u6D a0 H (K-r+w) L xT yT -> ∀ρ:ℤ,0<=ρ -> (8*K-4*w-34-31*i<=ρ/\(P.C+20*Q<=P.B -> 0<8*K-4*w-34-31*i -> 5*(8*K-4*w-34-31*i)-40*r+66<=3*ρ)) -> 0<= P.localPrice K r w 0 e c L xT yT z v i b 0+Q*ρ
 far:∀ {K r w G e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H G c L xT ->
  ufo t H -> 0<= b -> b <= i -> 4*v-3*i+b<=2*K-w -> (i=1 -> e=1) -> (v=1 -> e=1) -> 0<= z -> 16∣H -> H<= G -> w<= r ->
  (2*G-i<= r\/2*G+a<= w+r) ->
  (4*(K-r+w)<= H\/(4*(K-r+w)=2*H/\0<= L)\/3*H<=4*(K-r+w)) ->
  (K-r+w<0 -> a+2*G<= K+2*w\/2*G+r-i<=2*K+2*w) ->
  u9Y a0 H (K-r+w) yT ->
  0<= P.localPrice K r w G e c L xT yT z v i b e
 near:∀ {K r w G e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H G c L xT ->
  ufo t H -> 0<= b -> b <= i -> 4*v-3*i+b<=2*K-w -> (i=1 -> e=1) -> 0<= z ->
  (G=H\/(G=2*H/\c=G)\/(3*H<= G/\2*G<=3*c)) ->
  K=r-w -> 3*w<=2*r+3*i-4*v -> (16∣H/\(v=1 -> 2<= r/\e=1)) -> 0<= L -> -H<= xT ->
  Near d G H a r w i L xT yT -> 0<= P.localPrice K r w G e c L xT yT z v i b e
 main:∀ {K r w G e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H G c L xT ->
  ufo t H -> 0<= b -> b <= i -> 4*v-3*i+b<=2*K-w -> (i=1 -> e=1) -> (v=1 -> e=1) -> 0<= z ->
  (G=H\/(G=2*H/\c=G)\/(G=3*H/\2*G<=3*c)\/(4*H<= G/\4*H<= c/\G-H<= c)) ->
  r< w -> w=2*G+a-r -> w<=2*r+i-4*v -> 5*w<=4*G+4*r-2*e+5*i+2 ->
  (2*H<= G -> d.rest*H<= yT) ->
  (G=2*H -> 4*(K-r+w)<=9*H\/(4*(K-r+w)=10*H/\0<= L)\/11*H<=4*(K-r+w)) ->
  (G=3*H -> (4*(K-r+w)<=15*H/\(4*(K-r+w)<=14*H\/4*(K-r+w)=15*H))\/(4*(K-r+w)=16*H/\0<= L /\ -H<= xT)\/17*H<=4*(K-r+w)) ->
  (G=H -> Main d H (K-r+w) L xT yT) ->
  (G=H -> 7*H<=4*(K-r+w) -> (4*(K-r+w)=7*H/\(-84+6*a0)*H<= yT)\/8*H<=4*(K-r+w)) ->
  ∀ρ:ℤ,0<=ρ -> 8*K-4*w-34-31*i<=ρ -> 0<= P.localPrice K r w G e c L xT yT z v i b e+Q*ρ
lemma ValidED47.fee50 {t f:ℤ} {d:Spec} {P:Weight}(v:ValidED47 t f d P):ValidD50 t f d P 0:=by
 refine ⟨?_,v.far,v.near,?_⟩
 .intro K r w e v0 i a H c L xT yT b z q rg b0 bi so src hz hsp mo hw gap hn h3 cost ρ _ _
  simpa using v.zero q rg b0 bi so src hz hsp mo hw gap hn h3 cost
 .intro K r w G e v0 i a H c L xT yT b z q rg b0 bi so src sv hz c0 r0 w0 u0 y0 y2 y3 y4 y5 h9 ρ _ _
  simpa using v.main q rg b0 bi so src sv hz c0 r0 w0 u0 y0 y2 y3 y4 y5 h9
end ubf
lemma ubf.uBTu {k:TerminalSiteKind} {n:TerminalPointNumbers}(a:TerminalPointRows k n)(j:ℕ)(hj:4<=j)(b Λ h c:ℤ)(t:ℤ)(d:ℤ)(V:ℤ)(g:ℤ)(l:Rate47 g)(S:ℤ)(P:Weight)(am:P.V=0)(Q:ℤ)(qp:0<= Q)(z:ValidD50 t g (um9 g) P Q)(m:ufo t ((2^j:ℕ):ℤ))(o:0<=d)(p:d<=k.lowAllowance)(so:4*k.threeCredit-3*k.lowAllowance+d<=n.resultantDirection)(aw:t= -512 -> n.secondDenominator=0) :
  let H:ℤ:=((2 ^ j:ℕ):ℤ);let r:=2*n.terminalDenominator+n.finalSource;let w:=n.secondNumerator-n.firstDirection;let δ:=k.lowAllowance;let v:=k.threeCredit;let G:=n.secondNumerator;let K:=n.determinantRoot;let e:=n.finalSource
  (0< G -> K-r+w<0 -> n.leading+2*G<= K+2*w\/2*G+r-δ<=2*K+2*w) ->
  H∣G -> H∣n.secondDenominator ->
  c=G-H*((G/H) % 2) ->
  H*b=4*(n.secondDenominator+K-r+w) ->
  -H<=Λ -> (b % 2=0 -> 0<=Λ) ->
  -2<=h -> (G=0 -> 4∣b -> 0<=h) -> (4∣b -> -1<=h) ->
  (G=H -> 0<b -> b % 4=1 -> 0<=h) ->
  (G=0 -> b= -1 -> -1<= h) ->
  uzt g (G/H) n.secondDenominator b 0 S ->
  (0<G -> 0<n.leading+2*G-w-r -> 0<G+n.firstDenominator-n.crossPolynomial ->
   b=0/\∃ ν:ℤ,0<ν /\
    4*min (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial)<=H*ν /\
    H*(ν-ν % 2)<=Λ/\ν-2<=h/\(4<=ν -> 3<=h) /\
    uzt g (G/H) n.secondDenominator b ν S) ->
  ∀ρ:ℤ,0<=ρ -> (8*K-4*w-34-31*δ<=ρ/\(P.C+20*Q<=P.B -> 0<8*K-4*w-34-31*δ -> 5*(8*K-4*w-34-31*δ)-40*r+66<=3*ρ)) ->
  0<=P.score K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ d (if 0< G then e else 0) (H*S)+Q*ρ:=by
 intro H r w δ v G K e hfar hGdiv hzdiv hc hb hL hL0 hh hh0 hh4 hh1 hhneg fresh hnear ρ qn qh;let ao:=um9 g;let τ:=S
 have eq:P.score K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ d
   (if 0< G then e else 0) (H*S)=P.localPrice K r w G e c Λ (H*h) (H*τ)
   n.secondDenominator v δ d (if 0< G then e else 0):=by
  unfold Weight.score Weight.localPrice τ;rw[am];ring
 rw[eq];obtain ⟨hH,h16,_,_⟩:=H_properties j hj;obtain ⟨hc0,hGcase,hG2⟩:=unj H G c hH a.second_numerator_nonneg hGdiv hc;obtain ⟨hr,_,hK,hs,hshift,he1,hi,hv,hv1,src⟩:=uod a;have he:e=0\/e=1:=a.second_source_simple;have ae:0<=δ:=by clear*-hi;omega
 have hz:0<=n.secondDenominator:=a.second_denominator_nonneg;have hX : -2*H<=H*h:=by nlinarith only[hH,hh]
 have ai:0 <= r:=by
  by_cases h:n.secondNumerator=0
  .exact (ul6 a h).2.1
  have ad:0<n.secondNumerator:=by have:=a.second_numerator_nonneg;clear*-this h;omega
  by_cases hd:n.secondNumerator<=n.crossPolynomial
  .have:=(unb a ad hd).2.1
   clear*-this ad hi;omega
  exact (ukb a ad (lt_of_not_ge hd)).2.2.1
 have ax:v+δ<=1:=by
  by_cases h:v=1
  .have:=(hv1 h).1;clear*-this h;omega
  clear*-h hv hi;omega
 have q:Point6435 K r w e v δ n.leading H G c Λ (H*h) :=
  ⟨hH,hc0,hL,hX,by clear*-he;omega,ae,by clear*-hv ax;omega,ai,a.leading_nonneg,hK,hs,
   fun h=>⟨(hv1 h).2.1,(hv1 h).2.2.1,(hv1 h).2.2.2.1⟩,
   fun h=>by
    rcases he with h'|h'
    .rw[h'];exact ai
    rw[h'];exact he1 h h',
   by unfold r e;clear*-hj;omega⟩
 have y:4*v-3*δ+d<=2*K-w:=by
  unfold v δ K w;linarith only[so,a.S_eq,a.det_eq]
 rcases hGcase with h0|hg
 .obtain ⟨_,_,src0,hw,hn,hv3⟩:=ul6 a h0
  rw[h0] at q fresh ⊢;rw[ite_eq_right (lt_irrefl (0:ℤ))]
  have zz:=uAne g (K-r+w) l hH hz hzdiv
   (by linarith only[hb]) hL0 (hh0 h0) (hhneg h0) fresh
  have al:H%16=0:=Int.emod_eq_zero_of_dvd h16
  have aa:v=1 -> e=0:=by
   intro i;have f:=threeSource a i;change n.secondNumerator=0 at h0;rw[h0] at f;simpa [e] using f
  exact z.zero q m o p y src0 hz aw al hw (uzl a h0) hn (fun h=>⟨aa h,hv3 h⟩) zz ρ qn qh
 have gp:0<G:=by clear*-hH hg;omega
 have zz:n.secondDenominator=0:=by rcases a.coprime_second with h|h<;>clear*-h gp<;>omega
 have s:H<=G:=by clear*-hH hg;omega
 have mg:1<= G/H:=(Int.le_ediv_iff_mul_le (by omega:0< H)).mpr (by rw[one_mul];exact s)
 have hm:=upk hH hGdiv hc s;rw[ite_eq_left gp];have ac:=src gp
 have af:v=1 -> e=1:=by
  intro i;have f:=threeSource a i;change 0< n.secondNumerator at gp;rw[ite_eq_left gp] at f;exact f
 have far:w<= r -> (2*G-δ<= r\/2*G+n.leading<= w+r) ->
   0<=P.localPrice K r w G e c Λ (H*h) (H*τ) n.secondDenominator v δ d e:=by
  intro hw ca;have py:=uqu (K:=K) (r:=r) (w:=w) hH (by linarith only[hb,zz]) hL0
  exact z.far q m o p y ac af hz h16 s hw ca py (hfar gp)
   (uAuu l hH (by linarith only[hb,zz]) fresh)
 by_cases ag:n.secondNumerator<=n.crossPolynomial
 .obtain ⟨_,h2g,hw⟩:=unb a gp ag
  exact add_nonneg (far hw (Or.inl h2g)) (mul_nonneg qp qn)
 obtain ⟨_,hθ,_,hLs,hv3⟩:=ukb a gp (lt_of_not_ge ag)
 by_cases ab:0<n.leading+2*G-w-r
 .obtain ⟨hb0,ν,hν,hMin,hΛ,i,hx4,two⟩:=hnear gp ab hLs
  have x:K=r-w:=by rw[hb0,zz] at hb;linarith only[hb]
  have ap:3*w<=2*r+3*δ-4*v:=by
   rcases hv with h|h
   .by_cases ah:2*w>r+2*δ
    .linarith only[hshift ah,hθ,x,h]
    linarith only[ah,x,hK,ae,h]
   have:=(hv1 h).2.2.1;linarith only[this,h,x,ae]
  have an:4*(n.leading+2*G-w-r)<=H*ν\/4*G-2*(r+δ)<=H*ν:=by
   have:=a.first_denominator_nonneg;have:=a.uiX;rcases min_cases (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial) with h|h
   .rw[h.1] at hMin
    exact Or.inl hMin
   rw[h.1] at hMin
   right
   linarith only[a.uiX,a.first_denominator_nonneg,hr,hMin]
  have ar:0<=Λ:=hL0 (by rw[hb0];decide)
  have au : -H<=H*h:=by nlinarith only[hH,hh4 (by rw[hb0];exact dvd_zero 4)]
  have aq:G=H\/(G=2*H/\c=G)\/(3*H<= G/\2*G<=3*c):=by
   rcases hm with hs'|hs'|hs'|hs'
   .exact .inl hs'
   .exact .inr (.inl hs')
   .exact .inr (.inr ⟨le_of_eq hs'.1.symm,hs'.2⟩)
   .exact .inr (.inr ⟨by clear*-hs' hH;omega,by clear*-hs' hH;omega⟩)
  have nw:=nearCost hH hGdiv hg (uATD l mg (by omega) two) hb0 hν an hΛ i hx4
  have aa:v=1 -> e=1:=by
   intro i;have f:=threeSource a i;change 0< n.secondNumerator at gp;rw[ite_eq_left gp] at f;exact f
  exact add_nonneg (z.near q m o p y ac hz aq x ap ⟨h16,fun h=>⟨hv3 h,aa h⟩⟩ ar au nw) (mul_nonneg qp qn)
 by_cases hw:w <= r
 .exact add_nonneg (far hw (Or.inr (by clear*-ab;omega))) (mul_nonneg qp qn)
 obtain ⟨_,_,_,_,hcase⟩:=uwK a (by clear*-hH s;omega) (lt_of_not_ge hw)
 rcases hcase with ⟨hwr,_,h2r,_,h5,_⟩|bad
 .have ht:H*b=4*(K-r+w):=by linarith only[zz,hb]
  have ak:r<w:=lt_of_not_ge hw;have aj:0<=K-r+w:=by clear*-ak hK hi;omega
  have tm:=uve hH ht hL0 hh4;have bt:0<=b:=by by_contra! h';nlinarith only[ht,aj,h',hH]
  have lp:=uATD l mg bt fresh
  have m2:2*H<= G -> ao.rest*H<=H*τ:=by
   intro mg;have mt:2<=G/H:=(Int.le_ediv_iff_mul_le (by clear*-hH;omega:0< H)).mpr mg
   nlinarith only[lp.mult mt bt,hH]
  have ch:G-H <= c:=by
   have m0:(G/H)%2<=1:=by clear*-hH;omega
   nlinarith only[hc,hH,m0]
  have av:G=H\/(G=2*H/\c=G)\/(G=3*H/\2*G<=3*c)\/(4*H<= G/\4*H<= c/\G-H<= c):=by
   rcases hm with hs'|hs'|hs'|hs'
   .exact .inl hs'
   .exact .inr (.inl hs')
   .exact .inr (.inr (.inl hs'))
   .exact .inr (.inr (.inr ⟨hs'.1,upl hH hGdiv hc hs'.1,ch⟩))
  refine z.main q m o p y ac af hz av ak hwr h2r h5 m2 (fun _=>tm.1)
   (fun _=>tm.2.imp (fun le=>⟨le,upj hH ht le⟩) id)
   (fun hq=>mainCost hH ht aj hL0 hh4 (hh1 hq) lp hq) ?_ ρ qn qh.1
  intro hq seven;have bg:7<= b:=by by_contra! h';nlinarith only[ht,h',hH,seven]
  rcases eq_or_lt_of_le bg with b7|b8
  .have hp:G/H=1:=by rw[hq,Int.ediv_self (by omega:H≠0)]
   have py:=uBFt l fresh hp b7.symm;exact .inl ⟨by rw[<-b7] at ht;omega,by nlinarith only[hH,py]⟩
  exact .inr (by nlinarith only[ht,hH,show 8<= b by omega])
 exact False.elim (ab bad.2.2.2.2.2.1)
