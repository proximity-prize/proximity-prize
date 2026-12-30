import ProximityPrize.SubmissionBinaryLower.GroupOfAlphaWallRows6436
import Mathlib.Tactic.Linarith
set_option Elab.async false
set_option linter.all false
section UnitGroupOfAlphaCost39
section
namespace ProximityPrize.SubmissionBinaryLower.FifthJet
set_option maxHeartbeats 1500000
noncomputable section
namespace Trial
variable {F:Type*} [Field F] [CharP F 2]
variable (p:Place F)(s:Coeff F)(u:F)
def Skip41 (m b ν T:ℤ):Prop :=
 -2<=T/\(m=0->b=0->0<=T) /\
 (m=1->(b=4 -> -1<=T)/\(b=5->1<=T) /\
  (b=0->(2<=ν -> 0<=T)/\(4<=ν -> 3<=T)))
lemma uBGI {A f:F}(e:u≠0)(us:p.ord u=1)(q:g s u≠0)(hn:A≠0)(az:p.ord A=0)(w:f≠0)(x:f+1≠0)(y:g s u=u/f)(v:alt s u=0)(tw:t2 s u A≠0) :
  Skip41 1 (p.ord f) (p.ord (f+1)) (p.ord (t2 s u A)):=by
 have go:p.ord (g s u)=1-p.ord f:=by rw[y,p.div e w,us]
 have pay {n:ℤ} (ha:p.lb (g2 s u) n) :
   n-(1-p.ord f)<=p.ord (t2 s u A):=by
  have z:=(((p.power_lb hn 3).mul ha).div q).resolve_left tw;unfold t2;omega
 have l:p.lb u 1:=Or.inr us.ge;have z2:=p.power_lb e 2;have z3:=p.power_lb e 3;have a:=p.power_lb e 4
 have r {n:ℤ} (lo:-4<=n) (glo:p.lb (g s u) n) :
   p.lb (c1 s u) (-4)/\p.lb (c2 s u) (-4)/\p.lb (c3 s u) (-4):=by
  obtain ⟨_,b,c,d,_,t,i,j⟩:=p.uqY s u e (Or.inl us) n glo;have b0:=improve p (b:=0) b (by omega)
  have aa:=improve p (b:=0) c (by omega)
  have d0:=improve p (b:=0) d (by omega)
  have t0:=improve p (b:=-8) t (by omega)
  have i0:=improve p (b:=-8) i (by omega)
  have j0:=improve p (b:=-8) j (by omega)
  exact ⟨(b0.weaken (by omega)).add ((a.mul t0).weaken (by omega)),
   (aa.weaken (by omega)).add ((a.mul i0).weaken (by omega)),
   (d0.weaken (by omega)).add ((a.mul j0).weaken (by omega))⟩
 refine ⟨?_,fun h=>by omega,fun _=>⟨?_,?_,?_⟩⟩
 .obtain ⟨_,_,c,d,_,_,i,j⟩:=p.uqY s u e (Or.inl us) (1-p.ord f) (Or.inr go.ge)
  have k:p.lb (c2 s u) (1-p.ord f-2):=(c.weaken (by omega)).add ((a.mul i).weaken (by omega))
  have o:p.lb (c3 s u) (1-p.ord f-3):=(d.weaken (by omega)).add ((a.mul j).weaken (by omega))
  have:=pay (k.add ((l.mul o).weaken (by omega)))
  omega
 .intro h
  obtain ⟨_,c,d⟩:=r (n:=-4) (by omega) (Or.inr (by omega))
  have:=pay (c.add ((l.mul d).weaken (by omega)))
  omega
 .intro h
  obtain ⟨b,c,d⟩:=r (n:=-4) (by omega) (Or.inr (by omega))
  have eq:g s u*c2 s u=u^4*(c3 s u)^2+
    (u*c1 s u+u^2*c2 s u+u^3*c3 s u)*c2 s u:=by
   unfold g;unfold alt at v;linear_combination v-CharTwo.two_eq_zero (R:=F)*(u^4*(c3 s u)^2)
  have hi:p.lb (g s u*c2 s u) (-7):=by
   rw[eq]
   have tt:=((l.mul b).add ((z2.mul c).weaken (by omega))).add
    ((z3.mul d).weaken (by omega))
   exact ((a.mul (d.power 2 (by decide))).weaken (by omega)).add
    ((tt.mul c).weaken (by omega))
  have k:p.lb (c2 s u) (-3):=by
   have hh:=hi.div q;rw[mul_div_cancel_left₀ _ q] at hh;exact hh.weaken (by omega)
  have:=pay (k.add ((l.mul d).weaken (by omega)))
  omega
 .intro h
  have ab:p.lb (g (plusOne s) u) (1+p.ord (f+1)):=by
   rw[shift_g,show g s u+u=u*(f+1)/f by rw[y];field_simp;ring]
   right
   rw[p.div (mul_ne_zero e x) w,p.mul e x,us,h];omega
  obtain ⟨_,_,c,d,_,_,i,j⟩:=p.uqY (plusOne s) u e (Or.inl us) _ ab;simp only[plusOne] at c d i j;constructor
  .intro nr
   have k:p.lb (c2 s u) 4:=((improve p (b:=8) c (by omega)).weaken (by omega)).add
    ((a.mul (improve p (b:=0) i (by omega))).weaken (by omega))
   have o:p.lb (c3 s u) 0:=(improve p (b:=0) d (by omega)).add
    ((a.mul (improve p (b:=0) j (by omega))).weaken (by omega))
   have:=pay ((k.weaken (m:=1) (by omega)).add ((l.mul o).weaken (by omega)))
   omega
  .intro nr
   have k:p.lb (c2 s u) 4:=((improve p (b:=8) c (by omega)).weaken (by omega)).add
    ((a.mul (improve p (b:=0) i (by omega))).weaken (by omega))
   have o:p.lb (c3 s u) 4:=((improve p (b:=8) d (by omega)).weaken (by omega)).add
    ((a.mul (improve p (b:=0) j (by omega))).weaken (by omega))
   have:=pay (k.add ((l.mul o).weaken (by omega)))
   omega
end Trial
end
section
open Polynomial ubQ
noncomputable section
namespace Trial
variable {F:Type*} [Field F] [CharP F 2]
variable (s:Coeff F)(u:F)(d:Hasse F)(J e:F)(p:Place F)
lemma uCMA {t:F}(i:Coordinate d t)(j:t≠0)(h:p.ord t= -1)(m:e*u=J)(un:u≠0)(l:g s u≠0)(u0:p.ord u<=0) {P z:ℤ}(n:2*z<=P)(o:0<=z)(f:p.lb e (-z))(a:p.lb (e*d.d1 J+J*d.d1 e) (-P))(b:p.lb (e*d.d2 J+J*d.d2 e) (-P))(c:p.lb (e*d.d3 J+J*d.d3 e) (-P))(r:p.lb (e*d.d4 J+J*d.d4 e) (-P)) :
  let A:=e*d.d1 J+J*d.d1 e
  p.lb (t2 s u A) (-3*P):=by
 obtain ⟨e1,e2,e3,_⟩:=p.jet_bounds d i j (Or.inr h) e (-z) f
 obtain ⟨B,C,D⟩:=p.coeff_lb d f (e1.weaken (by omega)) (e2.weaken (by omega))
  (e3.weaken (by omega)) a b c r
 have k:p.lb (g s u) (p.ord (g s u)):=Or.inr (le_refl _);obtain ⟨g1',g2',g3',g4'⟩:=p.jet_bounds d i j (Or.inr h) _ _ k
 obtain ⟨q1,q2,q3,q4⟩:=jet_lowers s u d J e p m l a B C D f g1' g2' g3' g4'
  (j₁:=-P) (j₂:=-3*P) (j₃:=-4*P) (j₄:=-7*P) (by omega)
 exact q2
end Trial
namespace Native
open Trial
variable {F:Type*} [Field F] [CharP F 2]
local notation "E" => FractionRing F[X]
local notation "φ" => algebraMap F[X] E
variable {d:Hasse (FractionRing F[X])}
variable (N:Native (F:=F) d)
include N
lemma uAFi (p:Place E)(j:∀ v:E,∃ a b:E,v=a^2+φ X*b^2)(c:∀ a:F[X],p.ord (φ a)=-(a.natDegree:ℤ))(s:Coeff E)(J e:F[X])(h:φ J≠0)(f:φ e≠0)(k:g s (φ J/φ e)≠0)(P:ℤ)(l:2*(e.natDegree:ℤ)<=P)(deg:e.natDegree<=J.natDegree)(cap:∀ i:ℕ,((e*hasseDeriv i J+J*hasseDeriv i e).natDegree:ℤ)<=P) :
  let A:=φ ((J*e).derivative);let u:=φ J/φ e
  p.lb (t2 s u A) (-3*P):=by
 have m:φ (X:F[X])≠0 :=
  (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr X_ne_zero
 have n:p.ord (φ X)=-1:=by rw[c,natDegree_X];norm_num
 have q (i:ℕ):p.lb (φ e*φ (hasseDeriv i J)+φ J*φ (hasseDeriv i e)) (-P):=by
  right
  rw[<- map_mul,<- map_mul,<- map_add,c];exact neg_le_neg (cap i)
 dsimp only;rw[<- N.Wronskian J e];have uo:p.ord (φ J/φ e)<=0:=by rw[p.div h f,c,c];omega
 apply uCMA s (φ J/φ e) d (φ J) (φ e) p (N.u9J j) m n
  (mul_div_cancel₀ _ f) (div_ne_zero h f) k uo l (by omega)
 .exact Or.inr (c e).ge
 .rw[N.map1,N.map1]
  exact q 1
 .rw[N.map2,N.map2]
  exact q 2
 .rw[N.map3,N.map3]
  exact q 3
 .rw[N.map4,N.map4]
  exact q 4
lemma uAu1 (p:Place E)(k:∀ v:E,∃ a b:E,v=a^2+φ X*b^2)(x:F)(aa:∀ a:F[X],p.ord (φ a)=(a.rootMultiplicity x:ℤ))(s:Coeff E)(J e:F[X])(o:φ J≠0)(l:φ e≠0)(ha:φ ((J*e).derivative)≠0)(du:d.d1 (φ J/φ e)≠0)(ns:∀ z:E,z^2≠φ J/φ e)(n:g s (φ J/φ e)≠0)(ad:p.ord (φ J)=1->p.ord (φ e)=0)(f:E)(fn:f≠0)(fp:f+1≠0)(hf:g s (φ J/φ e)=φ J/φ e/f) :
  let A:=φ ((J*e).derivative);let u:=φ J/φ e;let m:=p.ord (φ J)
  alt s u=0->t2 s u A≠0->Skip41 m (p.ord f) (p.ord (f+1)) (p.ord (t2 s u A)):=by
 dsimp only;intro ah tw
 by_cases t:p.ord (φ J)=1
 .obtain ⟨av,us,_⟩:=(N.uye p k x aa s J e o l ha n).2.2.2.2.2.2 t (ad t)
  rw[t];exact uBGI p s (φ J/φ e) (div_ne_zero o l) us n ha av fn fp hf ah tw
 classical
 have xn:φ (X-C x)≠0 :=
  (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr (X_sub_C_ne_zero _)
 have xt:p.ord (φ (X-C x))=1:=by
  rw[aa,rootMultiplicity_X_sub_C];simp
 have j (a:F[X]):0<=p.ord (φ a):=by rw[aa];exact Int.natCast_nonneg _
 have ac:p.lb (φ e) 0:=Or.inr (j _);have w:=p.umY d (N.ulb k x) xn xt (φ J) (Or.inr (j _));have i:=p.umY d (N.ulb k x) xn xt (φ e) ac;have base:p.lb (φ J) 0:=Or.inr (j _)
 have q {x y:E} (hx:p.lb x 0) (hy:p.lb y 0) :
   p.lb (φ e*x+φ J*y) 0:=((ac.mul hx).weaken (by decide)).add ((base.mul hy).weaken (by decide))
 obtain ⟨b,c,r⟩:=p.coeff_lb d ac i.1 i.2.1 i.2.2.1 (q w.1 i.1)
  (q w.2.1 i.2.1) (q w.2.2.1 i.2.2.1) (q w.2.2.2 i.2.2.2)
 have az:p.lb (φ e*d.d1 (φ J)+φ J*d.d1 (φ e)) (p.ord (φ ((J*e).derivative))):=by
  rw[N.Wronskian];exact Or.inr (le_refl _)
 let u:=φ J/φ e;have gv:p.lb (g s u) (p.ord (g s u)):=Or.inr (le_refl _);have a0:=j ((J*e).derivative);have ab:p.lb (φ e) (p.ord (φ e)):=Or.inr (le_refl _);have z0:=j e;obtain ⟨a1,a2,a3,a4⟩:=p.jet_bounds d (N.ulb k x) xn (Or.inl xt) _ _ gv;have hu:φ e*u=φ J:=mul_div_cancel₀ _ l;rw[<-N.Wronskian] at tw ⊢
 obtain ⟨_,base2,_,_⟩:=jet_lowers s u d (φ J) (φ e) p hu n az b c r ab a1 a2 a3 a4
  (j₁:=-1) (j₂:=-2) (j₃:=-3) (j₄:=-4) (by omega)
 refine ⟨base2.resolve_left tw,?_,fun h=>False.elim (t h)⟩
 intro hz hf0
 by_cases hp:1<=p.ord (φ e)
 .obtain ⟨_,pole,_,_⟩:=jet_lowers s u d (φ J) (φ e) p hu n az b c r ab a1 a2 a3 a4
   (j₁:=-1) (j₂:=0) (j₃:=-3) (j₄:=-4) (by omega)
  exact pole.resolve_left tw
 have gh:p.ord (g s u)=0:=by
  unfold u;rw[hf,p.div (div_ne_zero o l) fn,p.div o l];omega
 obtain ⟨r1,r2,r3,r4⟩:=p.umY d (N.ulb k x) xn xt (g s u)
  (Or.inr gh.ge)
 obtain ⟨_,reg,_,_⟩:=jet_lowers s u d (φ J) (φ e) p hu n az b c r ab r1 r2 r3 r4
  (j₁:=0) (j₂:=0) (j₃:=0) (j₄:=0) (by omega)
 exact reg.resolve_left tw
end Native
end
end
noncomputable section
namespace Trial
variable {F:Type*} [Field F] [CharP F 2]
variable (s:Coeff F)(u A:F)
lemma uDLe (d:u≠0)(b:g s u≠0)(c:g (plusOne s) u≠0) :
  let r:=plusOne s;let a:=g r u/g s u
  psiV s u A=(A^2*(t3 r u A)^2+t2 r u A*t4 r u A+
   t2 r u A*A^3*(A/u)^4)*a^2 /\
  auxV s u A=auxV r u A*a^2:=by
 dsimp only;constructor
 .unfold psiV raw t2 t3 t4
  rw[low_eq,<- shift_g]
  change A^10*(u^4*(g3 (plusOne s) u)^2+
   g2 (plusOne s) u*(g (plusOne s) u+u^4*g4 (plusOne s) u))/
   (u^4*g s u^2)=_
  field_simp;ring
 .unfold auxV
  change A^6*alt (plusOne s) u/(u^2*g s u^2)=_;field_simp
variable (d:Hasse F)(J e:F)(p:Place F)
lemma uCYz {t:F}(hc:Coordinate d t)(ht:t≠0)(o:p.ord t=1)(hu:e*u=J)(un:u≠0)(i:g s u≠0)
  {f:F}(hf:u/g s u=f)(hp:f+1≠0)
  {m z:ℤ}(hm:2<=m)(hz:0<=z)(eo:p.ord e=z)(uo:p.ord u=m-z)(am:m-1<=p.ord (e*d.d1 J+J*d.d1 e))(b:p.lb (num2 d J e) 0)(c:p.lb (num3 d J e) 0)(r:p.lb (num4 d J e) 0) :
  let A:=e*d.d1 J+J*d.d1 e
  p.lb (psiV s u A) (2*p.ord (f+1)-2+6*z) /\
  p.lb (auxV s u A) (2*p.ord (f+1)-2):=by
 let A:=e*d.d1 J+J*d.d1 e;let w:=plusOne s;have a:g w u/g s u=f+1:=by rw[shift_g,add_div,div_self i,hf,add_comm]
 have h:g w u≠0:=by
  intro hn;rw[hn,zero_div] at a;exact hp a.symm
 have ac:p.lb A (m-1):=Or.inr am;have l:p.lb (A/u) (z-1):=(ac.div un).weaken (by omega)
 have n:p.lb e z:=Or.inr eo.ge;have gv:p.lb (g w u) (p.ord (g w u)):=Or.inr (le_refl _);obtain ⟨a1,a2,a3,a4⟩:=p.jet_bounds d hc ht (Or.inl o) _ _ gv
 obtain ⟨q1,q2,q3,q4⟩:=jet_lowers w u d J e p hu h ac b c r n a1 a2 a3 a4
  (j₁:=-1) (j₂:=3*z-1) (j₃:=4*z-2) (j₄:=5*z-1) (by omega)
 have q:p.lb (A^2*(t3 w u A)^2+t2 w u A*t4 w u A+
   t2 w u A*A^3*(A/u)^4) (6*z-2) :=
  ((((ac.power 2 (by decide)).mul (q3.power 2 (by decide))).weaken (by omega)).add
   ((q2.mul q4).weaken (by omega))).add
   (((q2.mul (ac.power 3 (by decide))).mul (l.power 4 (by decide))).weaken (by omega))
 have fv:p.lb (u/g w u) (p.ord (u/g w u)):=Or.inr (le_refl _)
 have ha:=(u2W w u A p un h ac l fv q1 q2 q3 q4
  (v:=min 0 (p.ord (u/g w u))-2) (w:=-2) (by omega)).2
 have k:p.lb (g w u/g s u) (p.ord (f+1)):=Or.inr (by rw[a])
 obtain ⟨x,y⟩:=uDLe s u A un i h;change p.lb (psiV s u A) _/\p.lb (auxV s u A) _;rw[x,y];have j:=k.power 2 (by decide)
 exact ⟨(q.mul j).weaken (by omega),(ha.mul j).weaken (by omega)⟩
end Trial
namespace Trial
variable {F:Type*} [Field F] [CharP F 2]
variable (p:Place F)(s:Coeff F)(u:F)
def uARM (m b ν T:ℤ):Prop :=
 -2<=T/\(m=0->b=0->0<=T) /\
 (m=1->(b=4 -> -1<=T)/\(b=5->0<=T) /\
  (b=0->(2<=ν -> 0<=T)/\(3<=ν -> 3<=T)))
lemma uDML {A f:F}(a:u≠0)(us:p.ord u=1)(hg:g s u≠0)(hn:A≠0)(az:p.ord A=0)(r:f≠0)(v:f+1≠0)(w:g s u=u/f)(tw:t2 s u A≠0) :
  uARM 1 (p.ord f) (p.ord (f+1)) (p.ord (t2 s u A)):=by
 have go:p.ord (g s u)=1-p.ord f:=by rw[w,p.div a r,us]
 have pay {n:ℤ} (ha:p.lb (g2 s u) n) :
   n-(1-p.ord f)<=p.ord (t2 s u A):=by
  have z:=(((p.power_lb hn 3).mul ha).div hg).resolve_left tw;unfold t2;omega
 have o:p.lb u 1:=Or.inr us.ge;have z2:=p.power_lb a 2;have z3:=p.power_lb a 3;have e:=p.power_lb a 4
 have q {n:ℤ} (lo:-4<=n) (glo:p.lb (g s u) n) :
   p.lb (c1 s u) (-4)/\p.lb (c2 s u) (-4)/\p.lb (c3 s u) (-4):=by
  obtain ⟨_,b,c,d,_,t,i,j⟩:=p.uqY s u a (Or.inl us) n glo;have b0:=improve p (b:=0) b (by omega)
  have x:=improve p (b:=0) c (by omega)
  have d0:=improve p (b:=0) d (by omega)
  have t0:=improve p (b:=-8) t (by omega)
  have i0:=improve p (b:=-8) i (by omega)
  have j0:=improve p (b:=-8) j (by omega)
  exact ⟨(b0.weaken (by omega)).add ((e.mul t0).weaken (by omega)),
   (x.weaken (by omega)).add ((e.mul i0).weaken (by omega)),
   (d0.weaken (by omega)).add ((e.mul j0).weaken (by omega))⟩
 refine ⟨?_,fun h=>by omega,fun _=>⟨?_,?_,?_⟩⟩
 .obtain ⟨_,_,c,d,_,_,i,j⟩:=p.uqY s u a (Or.inl us) (1-p.ord f) (Or.inr go.ge)
  have k:p.lb (c2 s u) (1-p.ord f-2):=(c.weaken (by omega)).add ((e.mul i).weaken (by omega))
  have l:p.lb (c3 s u) (1-p.ord f-3):=(d.weaken (by omega)).add ((e.mul j).weaken (by omega))
  have:=pay (k.add ((o.mul l).weaken (by omega)))
  omega
 .intro h
  obtain ⟨_,c,d⟩:=q (n:=-4) (by omega) (Or.inr (by omega))
  have:=pay (c.add ((o.mul d).weaken (by omega)))
  omega
 .intro h
  obtain ⟨_,c,d⟩:=q (n:=-4) (by omega) (Or.inr (by omega))
  have:=pay (c.add ((o.mul d).weaken (by omega)))
  omega
 .intro h
  have y:p.lb (g (plusOne s) u) (1+p.ord (f+1)):=by
   rw[shift_g,show g s u+u=u*(f+1)/f by rw[w];field_simp;ring]
   right
   rw[p.div (mul_ne_zero a v) r,p.mul a v,us,h];omega
  obtain ⟨_,_,c,d,_,_,i,j⟩:=p.uqY (plusOne s) u a (Or.inl us) _ y;simp only[plusOne] at c d i j;constructor
  .intro nr
   have k:p.lb (c2 s u) 4:=((improve p (b:=8) c (by omega)).weaken (by omega)).add
    ((e.mul (improve p (b:=0) i (by omega))).weaken (by omega))
   have l:p.lb (c3 s u) 0:=(improve p (b:=0) d (by omega)).add
    ((e.mul (improve p (b:=0) j (by omega))).weaken (by omega))
   have:=pay ((k.weaken (m:=1) (by omega)).add ((o.mul l).weaken (by omega)))
   omega
  .intro nr
   have k:p.lb (c2 s u) 4:=((improve p (b:=8) c (by omega)).weaken (by omega)).add
    ((e.mul (improve p (b:=0) i (by omega))).weaken (by omega))
   have l:p.lb (c3 s u) 4:=((improve p (b:=8) d (by omega)).weaken (by omega)).add
    ((e.mul (improve p (b:=0) j (by omega))).weaken (by omega))
   have:=pay (k.add ((o.mul l).weaken (by omega)))
   omega
def upE (d:Trial)(m b ν T:ℤ):Prop :=
 match d with
 | .psi=>Trial.Local .psi m b ν T/\(2<=m->0<ν -> 2*ν-2<=T)
 | .aux=>∃ a c:ℤ,T=a+c/\Trial.Local .aux m b ν a /\
  (2<=m->0<ν -> 2*ν-2<=a)/\uARM m b ν c
 | .skip=>Trial.Local .skip m b ν T
lemma upE.forget {k:Trial} {m b ν T:ℤ}(h:upE k m b ν T):upE k m b 0 T:=by cases k;{exact ⟨Trial.Local.forget h.1,fun _ n=>by omega⟩};{obtain ⟨a,c,w,x,_,y⟩:=h;refine ⟨a,c,w,Trial.Local.forget x,fun _ n=>by omega,y.1,y.2.1,?_⟩;exact fun m1=>⟨(y.2.2 m1).1,(y.2.2 m1).2.1,fun _=>by omega⟩};{exact Trial.Local.forget (k:=.skip) (m:=m) (b:=b) (ν:=ν) (T:=T) h}
def umu (d:Trial)(Z Y δ:ℤ):ℤ :=
 match d with
 | .psi=>28*Z+5*Y+2*max 0 δ
 | .aux=>36*Z+5*Y
 | .skip=>0
end Trial
open Polynomial ubQ
namespace Native
open Trial
variable {F:Type*} [Field F] [CharP F 2]
local notation "E" => FractionRing F[X]
local notation "φ" => algebraMap F[X] E
variable {d:Hasse (FractionRing F[X])}
variable (N:Native (F:=F) d)
include N
lemma uAeX (p:Place E)(k:∀ v:E,∃ a b:E,v=a^2+φ X*b^2)(x:F)(aa:∀ a:F[X],p.ord (φ a)=(a.rootMultiplicity x:ℤ))(s:Coeff E)(J e:F[X])(t:φ J≠0)(l:φ e≠0)(ha:φ ((J*e).derivative)≠0)(du:d.d1 (φ J/φ e)≠0)(ns:∀ z:E,z^2≠φ J/φ e)(n:g s (φ J/φ e)≠0)(ad:p.ord (φ J)=1->p.ord (φ e)=0)(f:E)(fn:f≠0)(fp:f+1≠0)(hf:g s (φ J/φ e)=φ J/φ e/f) :
  let A:=φ ((J*e).derivative);let u:=φ J/φ e;let m:=p.ord (φ J)
  t2 s u A≠0->uARM m (p.ord f) (p.ord (f+1)) (p.ord (t2 s u A)):=by
 dsimp only;intro o
 by_cases w:p.ord (φ J)=1
 .obtain ⟨av,us,_⟩:=(N.uye p k x aa s J e t l ha n).2.2.2.2.2.2 w (ad w)
  rw[w];exact uDML p s (φ J/φ e) (div_ne_zero t l) us n ha av fn fp hf o
 classical
 have xn:φ (X-C x)≠0 :=
  (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr (X_sub_C_ne_zero _)
 have xt:p.ord (φ (X-C x))=1:=by
  rw[aa,rootMultiplicity_X_sub_C];simp
 have j (a:F[X]):0<=p.ord (φ a):=by rw[aa];exact Int.natCast_nonneg _
 have ac:p.lb (φ e) 0:=Or.inr (j _);have jd:=p.umY d (N.ulb k x) xn xt (φ J) (Or.inr (j _));have i:=p.umY d (N.ulb k x) xn xt (φ e) ac;have base:p.lb (φ J) 0:=Or.inr (j _)
 have q {x y:E} (hx:p.lb x 0) (hy:p.lb y 0) :
   p.lb (φ e*x+φ J*y) 0:=((ac.mul hx).weaken (by decide)).add ((base.mul hy).weaken (by decide))
 obtain ⟨b,c,r⟩:=p.coeff_lb d ac i.1 i.2.1 i.2.2.1 (q jd.1 i.1)
  (q jd.2.1 i.2.1) (q jd.2.2.1 i.2.2.1) (q jd.2.2.2 i.2.2.2)
 have az:p.lb (φ e*d.d1 (φ J)+φ J*d.d1 (φ e)) (p.ord (φ ((J*e).derivative))):=by
  rw[N.Wronskian];exact Or.inr (le_refl _)
 let u:=φ J/φ e;have gv:p.lb (g s u) (p.ord (g s u)):=Or.inr (le_refl _);have a0:=j ((J*e).derivative);have ab:p.lb (φ e) (p.ord (φ e)):=Or.inr (le_refl _);have z0:=j e;obtain ⟨a1,a2,a3,a4⟩:=p.jet_bounds d (N.ulb k x) xn (Or.inl xt) _ _ gv;have hu:φ e*u=φ J:=mul_div_cancel₀ _ l;rw[<-N.Wronskian] at o ⊢
 obtain ⟨_,base2,_,_⟩:=jet_lowers s u d (φ J) (φ e) p hu n az b c r ab a1 a2 a3 a4
  (j₁:=-1) (j₂:=-2) (j₃:=-3) (j₄:=-4) (by omega)
 refine ⟨base2.resolve_left o,?_,fun h=>False.elim (w h)⟩
 intro hz hf0
 by_cases hp:1<=p.ord (φ e)
 .obtain ⟨_,pole,_,_⟩:=jet_lowers s u d (φ J) (φ e) p hu n az b c r ab a1 a2 a3 a4
   (j₁:=-1) (j₂:=0) (j₃:=-3) (j₄:=-4) (by omega)
  exact pole.resolve_left o
 have gh:p.ord (g s u)=0:=by
  unfold u;rw[hf,p.div (div_ne_zero t l) fn,p.div t l];omega
 obtain ⟨r1,r2,r3,r4⟩:=p.umY d (N.ulb k x) xn xt (g s u)
  (Or.inr gh.ge)
 obtain ⟨_,reg,_,_⟩:=jet_lowers s u d (φ J) (φ e) p hu n az b c r ab r1 r2 r3 r4
  (j₁:=0) (j₂:=0) (j₃:=0) (j₄:=0) (by omega)
 exact reg.resolve_left o
lemma uAeW (p:Place E)(k:∀ v:E,∃ a b:E,v=a^2+φ X*b^2)(x:F)(aa:∀ a:F[X],p.ord (φ a)=(a.rootMultiplicity x:ℤ))(s:Coeff E)(J e:F[X])(l:φ J≠0)(i:φ e≠0)(ha:φ ((J*e).derivative)≠0)(du:d.d1 (φ J/φ e)≠0)(ns:∀ z:E,z^2≠φ J/φ e)(hg:g s (φ J/φ e)≠0)(ab:p.ord (φ J)=1->p.ord (φ e)=0)(f:E)(fn:f≠0)(fp:f+1≠0)(hf:g s (φ J/φ e)=φ J/φ e/f) :
  let A:=φ ((J*e).derivative);let u:=φ J/φ e;let m:=p.ord (φ J)
  2<=m->p.lb (psiV s u A) (2*p.ord (f+1)-2+6*p.ord (φ e)) /\
   p.lb (auxV s u A) (2*p.ord (f+1)-2):=by
 dsimp only;intro hm;clear du ns ab fn
 classical
 have o:φ (X-C x)≠0 :=
  (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr (X_sub_C_ne_zero _)
 have t:p.ord (φ (X-C x))=1:=by
  rw[aa,rootMultiplicity_X_sub_C];simp
 have j (a:F[X]):0<=p.ord (φ a):=by rw[aa];exact Int.natCast_nonneg _
 have w:p.lb (φ e) 0:=Or.inr (j _);have n:=p.umY d (N.ulb k x) o t (φ J) (Or.inr (j _));have h:=p.umY d (N.ulb k x) o t (φ e) w;have base:p.lb (φ J) 0:=Or.inr (j _)
 have q {x y:E} (hx:p.lb x 0) (hy:p.lb y 0) :
   p.lb (φ e*x+φ J*y) 0:=((w.mul hx).weaken (by decide)).add ((base.mul hy).weaken (by decide))
 obtain ⟨b,c,r⟩:=p.coeff_lb d w h.1 h.2.1 h.2.2.1 (q n.1 h.1)
  (q n.2.1 h.2.1) (q n.2.2.1 h.2.2.1) (q n.2.2.2 h.2.2.2)
 have az:p.lb (φ e*d.d1 (φ J)+φ J*d.d1 (φ e)) (p.ord (φ ((J*e).derivative))):=by
  rw[N.Wronskian];exact Or.inr (le_refl _)
 have mt:=p.mul l i;rw[<- map_mul] at mt
 have hd:=(p.jet_bounds d (N.ulb k x) o (Or.inl t)
   (φ (J*e)) (p.ord (φ (J*e))) (Or.inr (le_refl _))).1
 rw[N.map1,hasseDeriv_one] at hd;have ac:=hd.resolve_left ha;have z0:=j e;have am:p.ord (φ J)-1<=p.ord (φ ((J*e).derivative)):=by omega
 have fh:φ J/φ e/g s (φ J/φ e)=f:=by
  rw[hf];exact div_div_cancel₀ (div_ne_zero l i)
 rw[<-N.Wronskian] at ha am
 have hh:=uCYz s (φ J/φ e) d (φ J) (φ e) p (N.ulb k x) o t
  (mul_div_cancel₀ _ i) (div_ne_zero l i) hg fh fp hm z0 rfl
  (p.div l i) am (b.weaken (by decide)) (c.weaken (by decide)) (r.weaken (by decide))
 rw[N.Wronskian] at hh;exact hh
end Native
end
end ProximityPrize.SubmissionBinaryLower.FifthJet
end
section
section
set_option maxHeartbeats 650000
namespace ProximityPrize.SubmissionBinaryLower.ube
structure Point6435 (K r w e v i a H G c L X:ℤ):Prop where
 hH:16<=H
 hc:0<=c
 hL:-H<=L
 hX:-2*H<=X
 he:0<=e/\e<=1
 hi:0<=i
 hv:0<=v/\i+v<=1
 hr:0<=r
 ha:0<=a
 hK:-i<=K
 hs:2*w-r-6*i<=4*K
 hv1:v=1->a=1/\w+4<=2*K/\1<=r
 he1:i=0->e<=r
 hp:(r-e)%2=0
variable {K r w e v i a H G c L X:ℤ}
def ux4 (K r w e v i G c L X:ℤ) :=
 104*K+95*r-57*w-54*G-38*e+15*c+6*L+10*X+260*i-260*v
lemma Point6435.zero (q:Point6435 K r w e v i a H 0 c L X)(z:ℤ)(k:0<=z)(j:w<=r+i)(g:w<0 -> -w<=K)(d:v=1->2<=r/\w<=0/\(w<0->1-w<=K))(f:(0<=K-r+w/\-104*(K-r+w)<=6*L+10*X) \/
   (4*(K-r+w) <=-H/\64*(K-r+w)<=6*L+10*X+10*z)) :
  0<=ux4 K r w e v i 0 c L X+10*z:=by
 unfold ux4;rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩;rcases f with h|h<;>by_cases h3:v=1
 .obtain ⟨h1,h2,_⟩:=d h3
  lia
 .by_cases h0:i=0
  .have:=he1 h0
   lia
  omega
 .obtain ⟨h1,h2,h3n⟩:=d h3
  have:=hv1 h3
  by_cases b:w<0
  .have:=h3n b
   lia
  omega
 .by_cases b:w<0
  .have:=g b
   lia
  omega
lemma Point6435.far (q:Point6435 K r w e v i a H G c L X)(d:H<=G)(f:w<=r)(b:2*G-i<=r\/(2*G+a<=w+r/\(w<=2*K+3*i\/2*w<=r+2*i))) :
  0<=ux4 K r w e v i G c L X:=by unfold ux4;rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩;by_cases h3:v=1;{have:=hv1 h3;rcases b with h|h<;>lia};rcases b with h|h<;>lia
lemma Point6435.near (q:Point6435 K r w e v i a H G c L X)(f:H%2=0)(j:G=H\/(2*H<=G/\2*G<=3*c))(o:K=r-w)(g:3*w<=2*r+3*i-4*v)(b:v=1->2<=r)(m:0<=L)(n:-H<=X)(k:∃ M:ℤ,(4*(a+2*G-w-r)<=M\/4*G-2*(r+i)<=M) /\
   M-H<=L/\M-2*H<=X/\(2*H<M->2*H<=L/\H<=X) /\
   (3*H<M->4*H<=L/\3*H<=X)) :
  0<=ux4 K r w e v i G c L X:=by
 unfold ux4;rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩;obtain ⟨M,hM,hML,hMX,high2,high3⟩:=k;rcases j with h|h
 .by_cases big:3*H<=4*r
  .subst G;obtain ⟨he0,he2⟩:=he;obtain ⟨hv0,hiv⟩:=hv
   clear hM hML hMX high2 high3 b hv1 he1 hp
   by_cases h16:H=16
   .subst H
    by_cases d:r=12
    .subst r;have p:w<=8+i-2*v:=by clear*-g hv0 hiv hi;omega
     linarith
    .have l:13<=r:=by clear*-big d;omega
     linarith
   .have h18:18<=H:=by clear*-hH f h16;omega
    linarith
  by_cases t:H-2<=2*r
  .have:=high2 (by lia)
   lia
  have x:2*r<=H-3:=by omega
  have:=high3 (by lia)
  by_cases h3:v=1
  .have:=b h3
   lia
  by_cases h0:i=0
  .have:=he1 h0
   lia
  omega
 .by_cases big:3*G<=5*r
  .lia
  have s:4*G-2*(r+i)<=M:=by lia
  lia
lemma Point6435.main (q:Point6435 K r w e v i a H G c L X)(ab:G=H\/(G=2*H/\c=G)\/(3*H<=G/\2*G<=3*c))(hw:r<w)(d:w=2*G+a-r)(aa:w<=2*r+i-4*v)(ag:w-3*i<=2*K)(h5:5*w<=4*G+4*r-2*e+5*i+2)(af:i=0->w%2=1->w+1<=2*K)(ht:G=H ->
   4*(K-r+w)<=3*H \/
   (4*(K-r+w)=4*H/\0<=L/\-H<=X) \/
   (4*(K-r+w)=5*H/\0<=X) \/
   (4*(K-r+w)=6*H/\0<=L) \/
   7*H<=4*(K-r+w)) :
  0<=ux4 K r w e v i G c L X:=by
 unfold ux4;rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩;let s:=2*K-w+3*i-4*v;let z:=3*r-2*G
 have f:0<=s:=by
  unfold s
  by_cases ac:v=1
  .have:=hv1 ac
   lia
  omega
 have g:38*e<=72*s+55*a+44*i+28*v:=by
  have y:(s-e-a-i)%2=0:=by unfold s;omega
  clear*-f ha hi hv y he
  lia
 have ad:a-i+4*v<=z:=by unfold z;linarith only[aa,d]
 have o:5*a+2*e-5*i-2<=3*z:=by unfold z;linarith only[h5,d]
 have p:161*a+38*e-260*i+260*v<=120*z:=by
  have ae:(z-e)%2=0:=by unfold z;omega
  have t:v=1->a=1:=fun h=>(hv1 h).1
  clear*-ad o ae ha hi hv he t
  by_cases h3:v=1
  .have:=t h3
   lia
  by_cases h3:3<=a
  .linarith only[h3,o,hi,he.1,show v=0 by omega]
  have av:a=0\/a=1\/a=2:=by omega
  have k:e=0\/e=1:=by lia
  have m:i=0\/i=1:=by omega
  rcases av with av|av|av<;>rcases k with k|k<;>rcases m with m|m<;>lia
 have j:104*K+95*r-57*w-54*G-38*e+15*c+6*L+10*X+260*i-260*v =
   72*s+56*G-40*(K-r+w)+55*a+44*i+28*v-38*e+15*c+6*L+10*X:=by
  unfold s;linarith only[d]
 have n:104*K+95*r-57*w-54*G-38*e+15*c+6*L+10*X+260*i-260*v =
   104*(K-r+w)+120*z-136*G-161*a-38*e+15*c+6*L+10*X+260*i-260*v:=by
  unfold z;linarith only[d]
 unfold s at f;rcases ab with gh|gh|gh
 .rcases ht gh with b|⟨b,l,x⟩|⟨b,x⟩|⟨b,l⟩|b
  .linarith only[j,g,gh,b,hL,hX,hc]
  .linarith only[j,g,gh,b,l,x,hc,hH]
  .linarith only[j,g,gh,b,hL,x,hc]
  .linarith only[n,p,gh,b,l,hX,hc]
  .linarith only[n,p,gh,b,hL,hX,hc,hH]
 .linarith only[f,d,h5,gh.1,gh.2,hH,hL,hX,he.2,hi,hv.2,ha]
 .linarith only[f,d,h5,gh.1,gh.2,hH,hL,hX,he.2,hi,hv.2,ha]
end ProximityPrize.SubmissionBinaryLower.ube
end
namespace ProximityPrize.SubmissionBinaryLower.ube
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 5000
inductive Window6436 where
 | low
 | high
 | special
end
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
end
section
set_option maxHeartbeats 800000
set_option maxRecDepth 5000
lemma upk {H G c:ℤ}(b:16<=H)(e:H∣G)(a:c=G-H*((G/H)%2))(f:H<=G) :
  G=H\/(G=2*H/\c=G)\/(G=3*H/\2*G<=3*c)\/(4*H<=G/\4*G<=5*c):=by
 obtain ⟨m,rfl⟩:=e;rw[Int.mul_ediv_cancel_left m (by omega:H≠0)] at a
 have g:1<=m:=by by_contra! h;nlinarith only[h,f,b]
 have d:m=1\/m=2\/m=3\/m=4\/5<=m:=by omega
 rcases d with rfl|rfl|rfl|rfl|hm
 .left;ring
 .norm_num at a;right;left;omega
 .norm_num at a;right;right;left;omega
 .norm_num at a;right;right;right;omega
 have i:m%2<=1:=by omega
 right;right;right
 constructor<;>nlinarith only[b,hm,i,a]
end
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
lemma uve {H b L h t:ℤ}(c:16<=H)(a:H*b=4*t)(e:b%2=0->0<=L)(f:4∣b -> -1<=h) :
  (4*t<=9*H\/(4*t=10*H/\0<=L)\/11*H<=4*t) /\
  (4*t<=15*H\/(4*t=16*H/\0<=L/\-H<=H*h)\/17*H<=4*t):=by
 constructor
 .have d:b<=9\/b=10\/11<=b:=by omega
  rcases d with low|rfl|high
  .left;nlinarith only[a,low,c]
  .exact .inr (.inl ⟨by linarith only[a],e (by decide)⟩)
  .right;right;nlinarith only[a,high,c]
 .have d:b<=15\/b=16\/17<=b:=by omega
  rcases d with low|rfl|high
  .left;nlinarith only[a,low,c]
  .exact .inr (.inl ⟨by linarith only[a],e (by decide),
    by nlinarith only[c,f (by decide)]⟩)
  .right;right;nlinarith only[a,high,c]
end
section
set_option maxHeartbeats 850000
set_option maxRecDepth 5000
end
section
lemma uqu {H b K r w L:ℤ}(c:16<=H)(a:H*b=4*(K-r+w))(d:b%2=0->0<=L) :
  4*(K-r+w)<=H\/(4*(K-r+w)=2*H/\0<=L)\/3*H<=4*(K-r+w):=by rcases lt_trichotomy b 2 with l|m|g;{left;rw[<- a];nlinarith only[c,show b<=1 by omega]};{right;left;exact ⟨by rw[<- a,m,mul_comm],d (by omega)⟩};{right;right;rw[<- a];nlinarith only[c,show 3<=b by omega]}
end
end ProximityPrize.SubmissionBinaryLower.ube
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
section
structure Spec where
 low:ℤ
 penalty:ℤ
 zero:ℤ
 minus:ℤ
 one:ℤ
 near1:ℤ
 near2:ℤ
 near4:ℤ
 main0:ℤ
 main1:ℤ
 main2:ℤ
 main3:ℤ
 main4:ℤ
 main5:ℤ
 main6:ℤ
 main7:ℤ
 rest:ℤ
 skip:Bool
 near3:ℤ
 multi:ℤ
def eSpec:Spec:=⟨-4,0,0,-4,-2,-4,-2,4,-4,0,-2,-2,-4,0,-2,-4,-2,false,-2,0⟩
def dSpec:Spec:=⟨-2,0,0,-2,-2,2,2,2,2,0,-2,4,2,0,-2,-2,-2,false,2,0⟩
def psiSpec:Spec:=⟨-6,1,0,-2,-3,-4,0,6,-6,-6,-6,-4,-2,0,-3,-6,-2,false,0,2⟩
def auxSpec:Spec:=⟨-6,0,-6,-4,-4,-2,0,15,-6,-6,-6,0,3,-2,-6,-6,-4,false,3,2⟩
def skipSpec:Spec:=⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,true,0,0⟩
structure Info (d:Spec)(m b ν y z:ℤ):Prop where
 floor:d.low+d.penalty*min 0 b<=y
 mult:2<=m->0<=b->d.rest<=y
 plain:m=0->b=0->0<=y
 pole:m=0->0< z->d.zero+d.penalty*min 0 b<=y
 left:m=0->b= -1->d.minus<=y
 right:m=0->b=1->d.one<=y
 n1:m=1->b=0->1<=ν -> d.near1<=y
 n2:m=1->b=0->2<=ν -> d.near2<=y
 n4:m=1->b=0->4<=ν -> d.near4<=y
 m0:m=1->b=0->d.main0<=y
 m1:m=1->b=1->d.main1<=y
 m2:m=1->b=2->d.main2<=y
 m3:m=1->b=3->d.main3<=y
 m4:m=1->b=4->d.main4<=y
 m5:m=1->b=5->d.main5<=y
 m6:m=1->b=6->d.main6<=y/\d.skip=false
 m7:m=1->7<=b->d.main7<=y
 pos:d.penalty=0\/d.penalty=1
 mn:2<=m->b=0->0<ν -> d.rest+d.multi*ν<= y
 n3:m=1->b=0->3<=ν -> d.near3<=y
variable {m b ν y z l:ℤ}
lemma eInfo (h:FifthJet.Local .e m b ν l y)(p:0< z->0<=y):Info eSpec m b ν y z:=by
 refine ⟨?_,fun a _=>h.2.1 a,h.2.2.1,?_,fun _ _=>h.1,?_,fun _ _ _=>h.1,
  fun a=>(h.2.2.2.2 a).2.2.2.1,fun a=>(h.2.2.2.2 a).2.2.2.2,fun _ _=>h.1,
  ?_,?_,?_,fun _ _=>h.1,?_,?_,fun _ _=>h.1,Or.inl rfl,fun a _ _=>by simpa [eSpec] using h.2.1 a,
  fun a x n=>(h.2.2.2.2 a).2.2.2.1 x (by omega)⟩
 .simpa [eSpec] using h.1
 .intro _ q;simpa [eSpec] using p q
 .intro a h1;exact h.2.2.2.1 a h1.ge (by omega)
 .intro a h1;exact (h.2.2.2.2 a).1 (by omega)
 .intro a h1;exact (h.2.2.2.2 a).2.1 (by omega)
 .intro a h1;exact (h.2.2.2.2 a).2.2.1 (by omega)
 .intro a h1;exact (h.2.2.2.2 a).1 (by omega)
 .intro a h1;exact ⟨(h.2.2.2.2 a).2.1 (by omega),rfl⟩
lemma dInfo (h:FifthJet.Local .d m b ν l y)(p:0< z->0<=y):Info dSpec m b ν y z:=by
 have e (a:m=1) (c:b=0):=(h.2.2 a).1 (by omega)
 refine ⟨?_,fun _ _=>h.1,h.2.1,?_,fun _ _=>h.1,fun _ _=>h.1,
  fun a x _=>e a x,fun a x _=>e a x,fun a x _=>e a x,e,
  ?_,fun _ _=>h.1,?_,?_,?_,fun _ _=>⟨h.1,rfl⟩,fun _ _=>h.1,Or.inl rfl,fun _ _ _=>by simpa [dSpec] using h.1,
  fun a x _=>e a x⟩
 .simpa [dSpec] using h.1
 .intro _ q;simpa [dSpec] using p q
 .intro a h1;exact (h.2.2 a).2.1 (by omega)
 .intro a h1;exact (h.2.2 a).2.2 (by omega)
 .intro a h1;exact (h.2.2 a).1 (by omega)
 .intro a h1;exact (h.2.2 a).2.1 (by omega)
lemma psiInfo (h42:FifthJet.Trial.upE .psi m b ν y)(d:m=0->0< z->min 0 b<=y):Info psiSpec m b ν y z:=by
 have h:=h42.1;have c (x:0<=b):-6<=y:=by have v:=h.1;omega
 refine ⟨?_,?_,fun a=>(h.2.2.1 a).1,?_,fun a=>(h.2.2.1 a).2.1,fun a=>(h.2.2.1 a).2.2,
  fun a x=>((h.2.2.2 a).2.2.2.2 x).1,fun a x=>((h.2.2.2 a).2.2.2.2 x).2.1,
  fun a x=>((h.2.2.2 a).2.2.2.2 x).2.2,fun _ x=>c x.ge,fun _ x=>c (by omega),
  fun _ x=>c (by omega),fun a=>(h.2.2.2 a).1,fun a=>(h.2.2.2 a).2.1,
  fun a=>(h.2.2.2 a).2.2.1,fun a x=>⟨(h.2.2.2 a).2.2.2.1 x,rfl⟩,
  fun _ x=>c (by omega),Or.inr rfl,
  fun a _ n=>by have:=h42.2 a n;simp only[psiSpec];omega,
  fun a x n=>((h.2.2.2 a).2.2.2.2 x).2.1 (by omega)⟩
 .simp[psiSpec];have:=h.1;omega
 .intro a x;have:=h.2.1 a;change -2<=y;omega
 .intro e hz;simpa [psiSpec] using d e hz
lemma auxInfo (h:FifthJet.Trial.upE .aux m b ν y):Info auxSpec m b ν y z:=by
 obtain ⟨a,c,rfl,hr,mr,hq⟩:=h;simp only[FifthJet.Trial.Local,FifthJet.Trial.uARM] at hr hq;constructor<;>try simp[auxSpec]
 all_goals grind
lemma skipInfo (h:FifthJet.Trial.upE .skip m b ν y):Info skipSpec m b ν y z:=by simp only[FifthJet.Trial.upE,FifthJet.Trial.Local] at h;constructor<;>simp[skipSpec,h.1]<;>exact h.2
variable {H G L h K r w a i:ℤ} {d:Spec}
def Zero (d:Spec)(H t z L X Y:ℤ):Prop :=
 (t=0/\0<=L/\0<=X/\0<=Y)\/(t=0/\0<=L/\0<=X/\H<=z/\d.zero*H<=Y) \/
 (4*t=H/\d.one*H<=Y)\/(4*t=H/\H<=z/\d.zero*H<=Y)\/(2*H<=4*t/\d.low*H<=Y) \/
 (4*t= -H/\-H<=X/\d.minus*H<=Y)\/(4*t= -H/\H<=z/\d.zero*H<=Y) \/
 (4*t<=-2*H/\d.low*H+d.penalty*(4*t)<=Y)
lemma zeroCost (t:ℤ)(a:16<=H)(hz:0<=z)(v:H∣z)(r:H*b=4*(z+t))(k:b%2=0->0<=L)(m:4∣b->0<=h)(w:b= -1 -> -1<=h)(p:Info d (0/H) b 0 y z):Zero d H t z L (H*h) (H*y):=by
 rw[Int.zero_ediv] at p;obtain ⟨s,hs⟩:=v;let u:=b-4*s;have hn:0<=s:=by by_contra! h;nlinarith only[h,a,hs,hz]
 have c:4*t=H*u:=by unfold u;linarith only[hs,r]
 have f:z=0\/H<=z:=by
  by_cases h:z=0
  .exact .inl h
  .exact .inr (Int.le_of_dvd (by omega) ⟨s,hs⟩)
 have g:z=0->s=0:=fun h=>(mul_eq_zero.mp (by omega:H*s=0)).resolve_left (by omega)
 have n:H<=z->1<=s:=fun h=>by
  have:s≠0:=by intro e;rw[e,mul_zero] at hs;omega
  omega
 have m0 (eq:0<=b):d.low*H<=H*y:=by
  have:=p.floor;rw[min_eq_left eq,mul_zero,add_zero] at this;nlinarith only[this,a]
 have i (hh:H<=z) (eq:0<=b):d.zero*H<=H*y:=by
  have:=p.pole rfl (by omega)
  rw[min_eq_left eq,mul_zero,add_zero] at this;nlinarith only[this,a]
 have j:u<=-2\/u= -1\/u=0\/u=1\/2<=u:=by omega
 unfold Zero;rcases j with hu'|hu'|hu'|hu'|hu'
 .have l:d.low+d.penalty*u<=y:=by
   have:=p.floor;rcases p.pos with h|h<;>rw[h] at this ⊢<;>unfold u at *<;>omega
  have q:d.low*H+d.penalty*(4*t)<=H*y:=by rw[c];nlinarith only[l,a]
  have:4*t<=-2*H:=by nlinarith only[c,hu',a]
  omega
 .rw[hu',mul_neg_one] at c
  rcases f with h0|h1
  .have he:b= -1:=by have:=g h0;unfold u at hu';omega
   have:-H<=H*h:=by nlinarith only[w he,a]
   have:d.minus*H<=H*y:=by nlinarith only[p.left rfl he,a]
   omega
  have:=i h1 (by have:=n h1;unfold u at hu';omega)
  omega
 .rw[hu',mul_zero] at c
  have o:4∣b:=⟨s,by unfold u at hu';omega⟩
  have l:=k (by omega)
  have x:0<=H*h:=mul_nonneg (by omega) (m o)
  rcases f with h0|h1
  .have he:b=0:=by have:=g h0;unfold u at hu';omega
   have:0<=H*y:=mul_nonneg (by omega) (p.plain rfl he)
   lia
  have:=i h1 (by unfold u at hu';omega)
  lia
 .rw[hu',mul_one] at c
  rcases f with h0|h1
  .have he:b=1:=by have:=g h0;unfold u at hu';omega
   have:d.one*H<=H*y:=by nlinarith only[p.right rfl he,a]
   lia
  have:=i h1 (by unfold u at hu';omega)
  lia
 .have:=m0 (by unfold u at hu';omega)
  have:2*H<=4*t:=by nlinarith only[c,hu',a]
  omega
end
section
variable {m b ν y z H G L h K r w a i:ℤ} {d:Spec}
def Near (d:Spec)(G H a r w i L X Y:ℤ):Prop :=
 ∃ M:ℤ,(4*(a+2*G-w-r)<=M\/4*G-2*(r+i)<=M) /\
 M-H<=L/\M-2*H<=X/\(4*G-H<M->4*G<=L/\4*G<=M)/\(G≠H->d.rest*H+d.multi*M<=Y) /\
 (G=H->((M<=H/\d.near1*H<=Y) \/
   (M<=2*H/\2*H<=L/\0<=X/\d.near2*H<=Y) \/
   (M<=3*H/\2*H<=L/\H<=X/\d.near3*H<=Y) \/
   (4*H<=L/\3*H<=X/\d.near4*H<=Y)))
lemma nearCost (c:16<=H)(o:H∣G)(hg:G=H\/2*H<=G)(p:Info d (G/H) b ν y z)(f:b=0)(l:0<ν)(x:4*(a+2*G-w-r)<=H*ν\/4*G-2*(r+i)<=H*ν)(e:H*(ν-ν%2)<=L)(k:ν-2<=h)(t:4<=ν -> 3<=h) :
  Near d G H a r w i L (H*h) (H*y):=by
 have q:0<H:=by omega
 refine ⟨H*ν,x,?_,?_,?_,?_,?_⟩
 .have j:ν%2<=1:=by omega
  nlinarith only[e,j,c]
 .nlinarith only[k,c]
 .intro j
  obtain ⟨m,hm'⟩:=o
  have a1:4*m-1<ν:=by
   by_contra! h'
   nlinarith only[h',c,hm',j]
  have v:4*m<=ν-ν%2:=by omega
  constructor<;>nlinarith only[v,c,hm',e,show 0<=ν%2 by omega]
 .intro no
  have hq:2<=G/H:=(Int.le_ediv_iff_mul_le q).mpr (by omega)
  have aa:=mul_le_mul_of_nonneg_left (p.mn hq f l) (by omega:0<=H)
  linarith only[aa]
 intro s;have g:G/H=1:=by rw[s,Int.ediv_self (by omega:H≠0)]
 have n:ν=1\/ν=2\/ν=3\/4<=ν:=by omega
 rcases n with h1|h2|h3|h4
 .exact .inl ⟨by rw[h1,mul_one],by nlinarith only[p.n1 g f l,c]⟩
 .have hp:2<=ν-ν%2:=by omega
  exact .inr (.inl ⟨by rw[h2,mul_comm],by nlinarith only[e,hp,c],
   by nlinarith only[c,k,h2],by nlinarith only[c,p.n2 g f (by omega)]⟩)
 .have hp:2<=ν-ν%2:=by omega
  exact .inr (.inr (.inl ⟨by rw[h3,mul_comm],by nlinarith only[e,hp,c],
   by nlinarith only[c,k,h3],by nlinarith only[c,p.n3 g f (by omega)]⟩))
 .have hp:4<=ν-ν%2:=by omega
  exact .inr (.inr (.inr ⟨by nlinarith only[e,hp,c],
   by nlinarith only[c,t h4],by nlinarith only[c,p.n4 g f h4]⟩))
def Main (d:Spec)(H t L X Y:ℤ):Prop :=
 (4*t=0*H/\0<=L/\-H<=X/\d.main0*H<=Y) \/
 (4*t=1*H/\0<=X/\d.main1*H<=Y) \/
 (4*t=2*H/\0<=L/\d.main2*H<=Y) \/
 (4*t=3*H/\d.main3*H<=Y) \/
 (4*t=4*H/\0<=L/\-H<=X/\d.main4*H<=Y) \/
 (4*t=5*H/\0<=X/\d.main5*H<=Y) \/
 (4*t=6*H/\0<=L/\d.main6*H<=Y/\d.skip=false) \/
 (7*H<=4*t/\d.main7*H<=Y)
lemma mainCost {t:ℤ}(a:16<=H)(c:H*b=4*t)(l:0<=t)(f:b%2=0->0<=L)(i:4∣b -> -1<=h)(g:0<b->b%4=1->0<=h)(p:Info d (G/H) b 0 y z)(k:G=H) :
  Main d H t L (H*h) (H*y):=by
 have e:G/H=1:=by rw[k,Int.ediv_self (by omega:H≠0)]
 have m:0<=b:=by by_contra! h';nlinarith only[a,h',c,l]
 have j:b=0\/b=1\/b=2\/b=3\/b=4\/b=5\/b=6\/7<=b:=by omega
 rcases j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|hi;exact .inl ⟨by linarith only[c],f (by decide),by nlinarith only[a,i (by decide)],by nlinarith only[a,p.m0 e rfl]⟩;exact .inr (.inl ⟨by linarith only[c],mul_nonneg (by omega) (g (by decide) (by decide)),by nlinarith only[a,p.m1 e rfl]⟩);exact .inr (.inr (.inl ⟨by linarith only[c],f (by decide),by nlinarith only[a,p.m2 e rfl]⟩));exact .inr (.inr (.inr (.inl ⟨by linarith only[c],by nlinarith only[a,p.m3 e rfl]⟩)));exact .inr (.inr (.inr (.inr (.inl ⟨by linarith only[c],f (by decide),by nlinarith only[a,i (by decide)],by nlinarith only[a,p.m4 e rfl]⟩))));exact .inr (.inr (.inr (.inr (.inr (.inl ⟨by linarith only[c],mul_nonneg (by omega) (g (by decide) (by decide)),by nlinarith only[a,p.m5 e rfl]⟩)))));exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by linarith only[c],f (by decide),by nlinarith only[a,(p.m6 e rfl).1],(p.m6 e rfl).2⟩))))));exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨by nlinarith only[a,hi,c],by nlinarith only[a,p.m7 e hi]⟩))))))
lemma farCost (a:16<=H)(c:H*b=4*(K-r+w))(p:Info d m b 0 y z) :
  d.low*H+d.penalty*min 0 (4*(K-r+w))<=H*y:=by
 have:=p.floor
 have h:min 0 (4*(K-r+w))=H*min 0 b:=by
  rw[<-c];obtain l|l:=le_total b 0
  .rw[min_eq_right l,min_eq_right (mul_nonpos_of_nonneg_of_nonpos (by omega) l)]
  .rw[min_eq_left l,min_eq_left (mul_nonneg (by omega) l),mul_zero]
 rw[h];nlinarith only[this,a]
def Weight.localPrice (t:Weight)(K r w G e c L X Y z v i b a:ℤ):ℤ :=
 t.A*K+t.B*r-t.C*w-t.D*G-t.F*e+t.E*c+t.L*L+t.X*X+(t.V+t.S)*Y+
  t.T*z-t.P*v+t.I*i-t.N*b+t.J*a
structure Valid (t:Window)(d:Spec)(P:Weight):Prop where
 zero:∀ {K r w e v i a H c L X Y b z:ℤ},Point6435 K r w e v i a H 0 c L X ->
  t.bound H->0<=b->b<=i->4*v-3*i+b<=2*K-w->(i=1->e=0)->0<=z->(t=.sp->z=0) ->
  H%16=0->w<=r+i->(w<0 -> -w<=K)->(v=1->e=0/\2<=r/\w<=0/\(w<0->1-w<=K)) ->
  Zero d H (K-r+w) z L X Y->0<=P.localPrice K r w 0 e c L X Y z v i b 0
 far:∀ {K r w G e v i a H c L X Y b z:ℤ},Point6435 K r w e v i a H G c L X ->
  t.bound H->0<=b->b<=i->4*v-3*i+b<=2*K-w->(i=1->e=1)->0<=z->16∣H->H<=G->w<=r ->
  (2*G-i<=r\/2*G+a<=w+r) ->
  (4*(K-r+w)<=H\/(4*(K-r+w)=2*H/\0<=L)\/3*H<=4*(K-r+w)) ->
  d.low*H+d.penalty*min 0 (4*(K-r+w))<=Y ->
  0<=P.localPrice K r w G e c L X Y z v i b e
 near:∀ {K r w G e v i a H c L X Y b z:ℤ},Point6435 K r w e v i a H G c L X ->
  t.bound H->0<=b->b<=i->4*v-3*i+b<=2*K-w->(i=1->e=1)->0<=z ->
  (G=H\/(G=2*H/\c=G)\/(3*H<=G/\2*G<=3*c)) ->
  K=r-w->3*w<=2*r+3*i-4*v->(16∣H/\(v=1->2<=r/\e=1))->0<=L -> -H<=X ->
  Near d G H a r w i L X Y->0<=P.localPrice K r w G e c L X Y z v i b e
 main:∀ {K r w G e v i a H c L X Y b z:ℤ},Point6435 K r w e v i a H G c L X ->
  t.bound H->0<=b->b<=i->4*v-3*i+b<=2*K-w->(i=1->e=1)->0<=z ->
  (G=H\/(G=2*H/\c=G)\/(G=3*H/\2*G<=3*c)\/(4*H<=G/\4*H<=c/\G-H<=c)) ->
  r< w->w=2*G+a-r->w<=2*r+i-4*v->5*w<=4*G+4*r-2*e+5*i+2 ->
  (2*H<=G->d.rest*H<=Y) ->
  (G=2*H->4*(K-r+w)<=9*H\/(4*(K-r+w)=10*H/\0<=L)\/11*H<=4*(K-r+w)) ->
  (G=3*H->(4*(K-r+w)<=15*H/\(4*(K-r+w)<=14*H\/4*(K-r+w)=15*H))\/(4*(K-r+w)=16*H/\0<=L/\-H<=X)\/17*H<=4*(K-r+w)) ->
  (G=H->Main d H (K-r+w) L X Y) ->
  0<=P.localPrice K r w G e c L X Y z v i b e
end
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
end UnitGroupOfAlphaCost39
section UnitGroupOfJINative45
section
namespace ProximityPrize.SubmissionBinaryLower.FifthJet
open Polynomial ubQ Trial
set_option maxHeartbeats 1500000
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "φ" => algebraMap F[X] E
lemma Trial.uCZt (J e:F[X])(m:J≠0)(j:e≠0)(ha:(J*e).derivative≠0)(aa: ∀ x:F,(J.rootMultiplicity x:ℤ)=1->(e.rootMultiplicity x:ℤ)=0)(f:E)(p:f≠0)(f1:f+1≠0)(fd:rationalDerivative f≠0)(H Z Y:ℤ)(q:0<H)(hz:Z=H*(e.natDegree:ℤ))(hy:0<=Y)(cap: ∀ i:ℕ,4*H*((e*hasseDeriv i J+J*hasseDeriv i e).natDegree:ℤ)<=8*Z+Y)(deg:e.natDegree<=J.natDegree):
  ∃ (mode:Branch)(jet:E),jet≠0/\H*spatialDegree jet<=Price mode Z Y /\
   (∀ x:F,FifthJet.Local mode (J.rootMultiplicity x:ℤ) (ord x f) (ord x (f+1))
    (ord x (rationalDerivative f/f)) (ord x jet)/\(1<=(e.rootMultiplicity x:ℤ)->0<=ord x jet)) /\
   (∀ x:F,mode=.d->(ord x jet+2*(ord x f-(J.rootMultiplicity x:ℤ)+(e.rootMultiplicity x:ℤ)))%8=0) /\
  ∃ (d:Trial)(w:E),w≠0 /\
   2*H*spatialDegree w<=d.umu Z Y
    (H*(spatialDegree f-4*((J.natDegree:ℤ)-(e.natDegree:ℤ)))) /\
   (∀ x:F,Trial.upE d (J.rootMultiplicity x:ℤ) (ord x f) (ord x (f+1)) (ord x w) /\
    (d=.psi->(J.rootMultiplicity x:ℤ)=0->0<(e.rootMultiplicity x:ℤ)->min 0 (ord x f)<=ord x w)) /\
  ∃ (r:E),r≠0/\4*H*spatialDegree r<=3*(8*Z+Y) /\
   (mode ≠ .z->d = .skip -> ∀ x:F,Skip41 (J.rootMultiplicity x:ℤ) (ord x f)
    (ord x (f+1)) (ord x r)):=by
 obtain ⟨mode,jet,jetNZ,jetCap,jetDiv72,jetLocal⟩:=
  uA9g J e m j ha aa f p fd H Z Y q hz hy cap
 have ah:spatialDegree (1:E)=0:=by
  have:=one_zero (infinity F)
  change -spatialDegree (1:E)=0 at this
  omega
 have ad:4*H*spatialDegree (1:E)<=3*(8*Z+Y):=by rw[ah,mul_zero,hz];positivity
 obtain ⟨d,N⟩:=us7 F
 have b: ∀ P:F[X],P≠0→φ P≠0:=fun P hp=>
  (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr hp
 have ip (a:F[X]):(infinity F).ord (φ a)=-(a.natDegree:ℤ):=
  congrArg Neg.neg (spatialDegree_algebraMap a)
 have c (x:F) (a:F[X]):(finite x).ord (φ a)=(a.rootMultiplicity x:ℤ):=
  ord_algebraMap x a
 let u:=φ J/φ e
 let A:=φ ((J*e).derivative)
 have o:A≠0:=b _ ha
 have un:u≠0:=div_ne_zero (b J m) (b e j)
 obtain ⟨du,ns⟩:=N.u8P J e (b e j) ha
 obtain ⟨s,hs⟩:=u1z (u4r ukv ns) (u/f)
 have k:g s u≠0:=by rw[<- hs];exact div_ne_zero un p
 let P:=(8*Z+Y)/(4*H)
 have hp:2*(e.natDegree:ℤ)<=P:=by
  apply (Int.le_ediv_iff_mul_le (by omega:0<4*H)).mpr
  rw[hz]
  linarith
 have af (i:ℕ):((e*hasseDeriv i J+J*hasseDeriv i e).natDegree:ℤ)<=P:=by
  apply (Int.le_ediv_iff_mul_le (by omega:0<4*H)).mpr
  rw[mul_comm]
  exact cap i
 have ac:P*(4*H)<=8*Z+Y:=
  (Int.le_ediv_iff_mul_le (by omega:0<4*H)).mp (le_refl P)
 obtain ⟨q1,q2⟩:=N.uAgz (infinity F) ukv ip s J e
  (b J m) (b e j) k P hp deg af
 have ab (x:F):=N.uAeV (finite x) ukv x (c x)
  s J e (b J m) (b e j) o du ns k (fun t=> by rw[c];rw[c] at t;exact aa x t)
  f p f1 hs.symm
 have ak (x:F):=N.uAeW (finite x) ukv x (c x)
  s J e (b J m) (b e j) o du ns k (fun t=> by rw[c];rw[c] at t;exact aa x t)
  f p f1 hs.symm
 by_cases z:raw s u=0
 .by_cases az:alt s u=0
  .have aj:2*H*spatialDegree (1:E)<=Trial.umu .skip Z Y (H*(spatialDegree f -
     4*((J.natDegree:ℤ)-(e.natDegree:ℤ)))):=by rw[ah,mul_zero];exact le_refl _
   have ai: ∀ x:F,Trial.upE .skip (J.rootMultiplicity x:ℤ) (ord x f) (ord x (f+1))
     (ord x (1:E))/\(Trial.skip=Trial.psi->(J.rootMultiplicity x:ℤ)=0 ->
      0<(e.rootMultiplicity x:ℤ)->min 0 (ord x f)<=ord x (1:E)):=by
    intro x
    rw[<- c x J]
    exact ⟨⟨one_zero (finite x),(ab x).2.2 az⟩,fun h=> by cases h⟩
   by_cases y:g2 s u=0
   .have ae:g3 s u=0:=by
     unfold raw at z
     rw[y,zero_mul,add_zero] at z
     exact sq_eq_zero_iff.mp ((mul_eq_zero.mp z).resolve_left (pow_ne_zero 4 un))
    have dd:determinant s u=0:=by unfold determinant;rw[y,ae,mul_zero,mul_zero,add_zero]
    refine ⟨.z,1,one_ne_zero,by rw[ah,mul_zero];exact le_refl _,?_,(fun _ h=>by cases h),
     .skip,1,one_ne_zero,aj,ai,1,one_ne_zero,ad,fun h=> False.elim (h rfl)⟩
    intro x
    have h1:ord x (1:E)=0:=one_zero (finite x)
    refine ⟨⟨h1,?_⟩,fun _=> h1.ge⟩
    intro hm
    have hd:(nativeDerivative F).dx (φ X)=1:=by
     change rationalDerivative (φ X)=1
     rw[ufU,derivative_X,map_one]
    have ao:d.d1 f=rationalDerivative f:=
     N.d1_eq ukv (nativeDerivative F) hd f
    have am:d.d1 (u*g s u)/(u*g s u)=rationalDerivative f/f:=by
     have q:u*g s u*f=u^2:=by rw[<-hs];field_simp
     have h:=congrArg d.d1 q
     rw[d.m1,d.sq1,ao] at h
     apply (div_eq_div_iff (mul_ne_zero un k) p).mpr
     linear_combination h-CharTwo.two_eq_zero (R:=E)*(u*g s u*rationalDerivative f)
    have hl:=d.rules.normalized_log s u
    change d.d1 (u*g s u)/(u*g s u)=_ at hl
    rw[am] at hl
    have an:g s u+u*g1 s u≠0:=by
     intro h
     rw[h,zero_div,mul_zero] at hl
     exact div_ne_zero fd p hl
    rw[hl]
    have unit:=(N.uye (finite x) ukv x (c x) s J e
     (b J m) (b e j) o k).2.2.2.2.2.2
    obtain ⟨_,us,ds⟩:=unit (by rw[c];exact hm) (by rw[c];exact aa x hm)
    exact zero_local (finite x) s u un du us ds k dd an
   .have tw:t2 s u A≠0:=div_ne_zero (mul_ne_zero (pow_ne_zero 3 o) y) k
    refine ⟨mode,jet,jetNZ,jetCap,jetLocal,jetDiv72,.skip,1,one_ne_zero,aj,ai,
     t2 s u A,tw,?_,?_⟩
    .have n: -3*P <=-spatialDegree (t2 s u A):=
      (N.uAFi (infinity F) ukv ip s J e
       (b J m) (b e j) k P hp deg af).resolve_left tw
     linarith only[mul_le_mul_of_nonneg_left n q.le,ac]
    .intro _ _ x
     rw[<-c x J]
     exact N.uAu1 (finite x) ukv x (c x)
      s J e (b J m) (b e j) o du ns k (fun t=> by rw[c];rw[c] at t;exact aa x t)
      f p f1 hs.symm az tw
  .have l:auxV s u A≠0:=div_ne_zero (mul_ne_zero (pow_ne_zero 6 o) az)
    (mul_ne_zero (pow_ne_zero 2 un) (pow_ne_zero 2 k))
   have nn:g2 s u≠0:=by
    intro y
    have ae:g3 s u=0:=by
     unfold raw at z
     rw[y,zero_mul,add_zero] at z
     exact sq_eq_zero_iff.mp ((mul_eq_zero.mp z).resolve_left (pow_ne_zero 4 un))
    apply az
    rw[alt_eq,y,ae]
    ring
   have tw:t2 s u A≠0:=div_ne_zero (mul_ne_zero (pow_ne_zero 3 o) nn) k
   refine ⟨mode,jet,jetNZ,jetCap,jetLocal,jetDiv72,.aux,auxV s u A*t2 s u A,mul_ne_zero l tw,
    ?_,?_,1,one_ne_zero,ad,fun _ h=> by cases h⟩
   .have n: -6*P <=-spatialDegree (auxV s u A):=q2.resolve_left l
    have hi: -3*P <=-spatialDegree (t2 s u A):=
     (N.uAFi (infinity F) ukv ip s J e
      (b J m) (b e j) k P hp deg af).resolve_left tw
    change 2*H*spatialDegree (auxV s u A*t2 s u A)<=36*Z+5*Y
    rw[uc8 l tw]
    linarith only[mul_le_mul_of_nonneg_left n q.le,mul_le_mul_of_nonneg_left hi q.le,ac,hy]
   .intro x
    rw[<- c x J]
    refine ⟨⟨(finite x).ord (auxV s u A),(finite x).ord (t2 s u A),
     (finite x).mul l tw,(ab x).2.1 z l,?_,?_⟩,fun h=> by cases h⟩
    .intro hm _
     exact ((ak x hm).2.resolve_left l)
    .exact N.uAeX (finite x) ukv x (c x)
      s J e (b J m) (b e j) o du ns k (fun t=> by rw[c];rw[c] at t;exact aa x t)
      f p f1 hs.symm tw
 .have l:psiV s u A≠0:=div_ne_zero (mul_ne_zero (pow_ne_zero 10 o) z)
   (mul_ne_zero (pow_ne_zero 4 un) (pow_ne_zero 2 k))
  have ag:=pow_ne_zero 6 (b e j)
  refine ⟨mode,jet,jetNZ,jetCap,jetLocal,jetDiv72,.psi,psiV s u A/(φ e)^6,div_ne_zero l ag,?_,?_,1,one_ne_zero,ad,fun _ h=> by cases h⟩
  .have n: -10*P+min 0 ((infinity F).ord (u/g s u)-4*(infinity F).ord u)
     <=-spatialDegree (psiV s u A):=q1.resolve_left l
   have uf:u/g s u=f:=by rw[<-hs];exact div_div_cancel₀ un
   have us:(infinity F).ord u=-(J.natDegree:ℤ)+(e.natDegree:ℤ):=by
    unfold u
    rw[(infinity F).div (b J m) (b e j),ip,ip];omega
   rw[uf,us] at n
   change -10*P+min 0 (-spatialDegree f-4*(-(J.natDegree:ℤ)+(e.natDegree:ℤ)))
    <=-spatialDegree (psiV s u A) at n
   have al: -spatialDegree (psiV s u A/(φ e)^6)= -spatialDegree (psiV s u A)+6*(e.natDegree:ℤ):=by
    change (infinity F).ord (psiV s u A/(φ e)^6)= (infinity F).ord (psiV s u A)+6*(e.natDegree:ℤ)
    rw[(infinity F).div l ag,(infinity F).pow (b e j),ip]
    norm_num
    <;> ring
   simp only[Trial.umu]
   rcases le_total (0:ℤ) (-spatialDegree f-4*(-(J.natDegree:ℤ)+(e.natDegree:ℤ))) with v|v
   .rw[min_eq_left v] at n
    linarith only[mul_le_mul_of_nonneg_left n q.le,congrArg (H*·) al,hz,ac,
     le_max_left (0:ℤ) (H*(spatialDegree f-4*((J.natDegree:ℤ)-(e.natDegree:ℤ))))]
   .rw[min_eq_right v] at n
    linarith only[mul_le_mul_of_nonneg_left n q.le,congrArg (H*·) al,hz,ac,
     le_max_right (0:ℤ) (H*(spatialDegree f-4*((J.natDegree:ℤ)-(e.natDegree:ℤ))))]
  .intro x
   rw[<-c x J]
   rw[<-c x e]
   change Trial.upE .psi _ _ _ ((finite x).ord _)/\(_->_->_->_<=(finite x).ord _)
   rw[(finite x).div l ag,(finite x).pow (b e j)]
   norm_num only[Nat.cast_ofNat]
   refine ⟨⟨((ab x).1 l).1,?_⟩,fun _=> ((ab x).1 l).2⟩
   intro hm _
   exact le_sub_iff_add_le.mpr ((ak x hm).1.resolve_left l)
end ProximityPrize.SubmissionBinaryLower.FifthJet
namespace ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000
noncomputable section
variable {F:Type*} [Field F] [CharP F 2]
section
variable (s:Coeff F)(u A:F)
def uoV:Coeff F:=⟨s.a,s.b+1,s.c,s.d,0,0,0,0⟩
def y4:F:=g (uoV s) u/u^4
def y5:F:=g1 (uoV s) u/u^4
def y6:F:=g2 (uoV s) u/u^4
lemma uCWW:g (uoV s) u=lowPart s u+u:=by
 unfold g uoV c0 c1 c2 c3 lowPart
 simp only[show (s.b+1)^8=s.b^8+1 by simpa using add_pow_char_pow s.b (1:F) 2 3,
  zero_pow (by decide:8≠0)]
 ring
lemma y4_eq (a:u≠0):y4 s u=g4 s u+(g s u+u)/u^4:=by unfold y4;rw[uCWW,low_eq];field_simp;ring
def tri45:F:=
 g2 s u*y4 s u*y6 s u+g2 s u*(y5 s u)^2+(g3 s u)^2*y6 s u+(y4 s u)^3
def jet45:F:=A^21*tri45 s u/(g s u)^3
omit [CharP F 2] in
lemma uBEc (a:g s u≠0):
  jet45 s u A=A*t2 s u A*(A^7*y4 s u/g s u)*(A^10*y6 s u/g s u)+
   A^2*t2 s u A*(A^8*y5 s u/g s u)^2+A^3*(t3 s u A)^2*(A^10*y6 s u/g s u)+
   (A^7*y4 s u/g s u)^3:=by
 unfold jet45 tri45 t2 t3;field_simp
lemma uAAo (a:u≠0)(b:g s u≠0):
  A^7*y4 s u/g s u=t4 s u A+A^3*(A/u)^4*(1+u/g s u):=by
 rw[y4_eq s u a];unfold t4;field_simp
variable (d:Hasse F)(J e:F)
lemma uArr (b:u≠0)(h:e*u=J) {t:F}(n:Coordinate d t):
  let a:=e*d.d1 J+J*d.d1 e;let B:=num2 d J e;let z:=a^7*y4 s u
  a^8*y5 s u=e^2*d.d1 z /\
  a^10*y6 s u=a*e^4*d.d2 z+e^4*d.d2 a*z+e^3*B*d.d1 z:=by
 let a:=e*d.d1 J+J*d.d1 e
 have l:d.d1 a=0:=by
  have m:a=d.d1 (e*J):=by unfold a;rw[d.m1,mul_comm (d.d1 e)]
  rw[m,d.uAWw n]
 have f:d.d1 (a^7)=0/\d.d2 (a^7)=a^6*d.d2 a:=by
  rw[show a^7=a^4*a^2*a by ring]
  simp only[d.m1,d.m2,(d.pow4 a).1,(d.pow4 a).2.1,d.sq1,d.sq2,l,
   zero_pow (by decide:2≠0),zero_mul,mul_zero,add_zero]
  constructor<;>first | trivial | ring
 have c:d.d1 (y4 s u)*u^4=d.d1 (g (uoV s) u) /\
   d.d2 (y4 s u)*u^4=d.d2 (g (uoV s) u):=by
  have i:y4 s u*u^4=g (uoV s) u:=div_mul_cancel₀ _ (pow_ne_zero 4 b);refine ⟨?_,?_⟩
  .rw[<- i,d.m1,(d.pow4 u).1,mul_zero,zero_add]
  .rw[<- i,d.m2,(d.pow4 u).1,(d.pow4 u).2.1,mul_zero,mul_zero,zero_add,zero_add]
 have j:a*y5 s u=e^2*d.d1 (y4 s u):=by
  apply mul_right_cancel₀ (pow_ne_zero 4 b);rw[mul_assoc,mul_assoc,y5,div_mul_cancel₀ _ (pow_ne_zero 4 b),c.1];exact (uATT (uoV s) u d J e h).1
 have k:a^3*y6 s u=a*e^4*d.d2 (y4 s u)+e^3*num2 d J e*d.d1 (y4 s u):=by
  apply mul_right_cancel₀ (pow_ne_zero 4 b);rw[add_mul,mul_assoc _ (y6 s u),mul_assoc _ (d.d2 (y4 s u)),mul_assoc _ (d.d1 (y4 s u)),y6,div_mul_cancel₀ _ (pow_ne_zero 4 b),c.1,c.2];exact (uATT (uoV s) u d J e h).2.1
 change a^8*y5 s u=e^2*d.d1 (a^7*y4 s u) /\
  a^10*y6 s u=a*e^4*d.d2 (a^7*y4 s u)+e^4*d.d2 a*(a^7*y4 s u)+e^3*num2 d J e*d.d1 (a^7*y4 s u)
 rw[d.m1,d.m2,f.1,f.2];constructor
 .linear_combination a^7*j
 .linear_combination a^7*k-CharTwo.two_eq_zero (R:=F)*(e^4*d.d2 a*a^7*y4 s u)
end
section
variable (s:Coeff F)(u A:F)
def Gpoly (x0 x1 x2 x3 x6 x7:F):F:=
 x0*x0*x0+x0*x0*x1+x0*x0*x2+x0*x0*x3+x0*x1*x1+x0*x2*x6+x0*x2*x7+x0*x3*x6+x0*x3*x7+x1*x1*x1+x1*x1*x6+x1*x1*x7+x1*x2*x6+x1*x2*x7+x1*x3*x6+x1*x3*x7+x2*x2*x6+x2*x2*x7+x2*x7*x7+x3*x7*x7
private lemma gpoly_eq (x0 x1 x2 x3 x6 x7:F):
 (x2+x3+x6+x7)*(x0+x1+x2+x3)*(x2+x3)+(x2+x3+x6+x7)*(x1+x3)^2+
 (x3+x7)^2*(x2+x3)+(x0+x1+x2+x3)^3=Gpoly x0 x1 x2 x3 x6 x7:=by
 unfold Gpoly;linear_combination CharTwo.two_eq_zero (R:=F)*(2*x1*x1*x2+2*x1*x1*x3+2*x1*x2*x2+5*x1*x2*x3+3*x1*x3*x3+x1*x3*x6+x1*x3*x7+x2*x2*x2+3*x2*x2*x3+4*x2*x3*x3+x2*x3*x6+2*x2*x3*x7+2*x3*x3*x3+x3*x3*x6+2*x3*x3*x7+2*x0*x2*x2+4*x0*x2*x3+2*x0*x3*x3+x0*x0*x1+x0*x0*x2+x0*x0*x3+x0*x1*x1+3*x0*x1*x2+3*x0*x1*x3)
lemma uAg1 (e:u≠0):
 u^12*tri45 s u=Gpoly (s.a^8) (u*(s.b+1)^8) (u^2*s.c^8) (u^3*s.d^8) (u^6*s.i^8) (u^7*s.j^8):=by rw[<- gpoly_eq];unfold tri45 y4 y5 y6 uoV g g1 g2 g3 c0 c1 c2 c3;simp only[zero_pow (by decide:8≠0),mul_zero,add_zero];field_simp;ring
omit [CharP F 2] in
private lemma many (p:Place F) {x0 x1 x2 x3 x6 x7:F} {n0 n1 c n3 g d q:ℤ}(a:p.lb x0 n0)(b:p.lb x1 n1)(e:p.lb x2 c)(h:p.lb x3 n3)(i:p.lb x6 g)(f:p.lb x7 d)(j:q<=n0+n0+n0 /\
   q<=n0+n0+n1 /\
   q<=n0+n0+c /\
   q<=n0+n0+n3 /\
   q<=n0+n1+n1 /\
   q<=n0+c+g /\
   q<=n0+c+d /\
   q<=n0+n3+g /\
   q<=n0+n3+d /\
   q<=n1+n1+n1 /\
   q<=n1+n1+g /\
   q<=n1+n1+d /\
   q<=n1+c+g /\
   q<=n1+c+d /\
   q<=n1+n3+g /\
   q<=n1+n3+d /\
   q<=c+c+g /\
   q<=c+c+d /\
   q<=c+d+d /\
   q<=n3+d+d):p.lb (Gpoly x0 x1 x2 x3 x6 x7) q:=by
 unfold Gpoly;obtain ⟨v000,v001,v002,v003,v011,v026,v027,v036,v037,v111,v116,v117,v126,v127,v136,v137,v226,v227,v277,v377⟩:=j
 exact ((((((((((((((((((((((a.mul a).mul a).weaken v000).add
  (((a.mul a).mul b).weaken v001)).add
  (((a.mul a).mul e).weaken v002)).add
  (((a.mul a).mul h).weaken v003)).add
  (((a.mul b).mul b).weaken v011)).add
  (((a.mul e).mul i).weaken v026)).add
  (((a.mul e).mul f).weaken v027)).add
  (((a.mul h).mul i).weaken v036)).add
  (((a.mul h).mul f).weaken v037)).add
  (((b.mul b).mul b).weaken v111)).add
  (((b.mul b).mul i).weaken v116)).add
  (((b.mul b).mul f).weaken v117)).add
  (((b.mul e).mul i).weaken v126)).add
  (((b.mul e).mul f).weaken v127)).add
  (((b.mul h).mul i).weaken v136)).add
  (((b.mul h).mul f).weaken v137)).add
  (((e.mul e).mul i).weaken v226)).add
  (((e.mul e).mul f).weaken v227)).add
  (((e.mul f).mul f).weaken v277)).add
  (((h.mul f).mul f).weaken v377))
variable (p:Place F)
def ut5 (n q:ℤ):Prop:=
 q<=(n+(0-n)%8)+(n+(0-n)%8)+(n+(0-n)%8) /\
 q<=(n+(0-n)%8)+(n+(0-n)%8)+(n+(1-n)%8) /\
 q<=(n+(0-n)%8)+(n+(0-n)%8)+(n+(2-n)%8) /\
 q<=(n+(0-n)%8)+(n+(0-n)%8)+(n+(3-n)%8) /\
 q<=(n+(0-n)%8)+(n+(1-n)%8)+(n+(1-n)%8) /\
 q<=(n+(0-n)%8)+(n+(2-n)%8)+(n+(6-n)%8) /\
 q<=(n+(0-n)%8)+(n+(2-n)%8)+(n+(7-n)%8) /\
 q<=(n+(0-n)%8)+(n+(3-n)%8)+(n+(6-n)%8) /\
 q<=(n+(0-n)%8)+(n+(3-n)%8)+(n+(7-n)%8) /\
 q<=(n+(1-n)%8)+(n+(1-n)%8)+(n+(1-n)%8) /\
 q<=(n+(1-n)%8)+(n+(1-n)%8)+(n+(6-n)%8) /\
 q<=(n+(1-n)%8)+(n+(1-n)%8)+(n+(7-n)%8) /\
 q<=(n+(1-n)%8)+(n+(2-n)%8)+(n+(6-n)%8) /\
 q<=(n+(1-n)%8)+(n+(2-n)%8)+(n+(7-n)%8) /\
 q<=(n+(1-n)%8)+(n+(3-n)%8)+(n+(6-n)%8) /\
 q<=(n+(1-n)%8)+(n+(3-n)%8)+(n+(7-n)%8) /\
 q<=(n+(2-n)%8)+(n+(2-n)%8)+(n+(6-n)%8) /\
 q<=(n+(2-n)%8)+(n+(2-n)%8)+(n+(7-n)%8) /\
 q<=(n+(2-n)%8)+(n+(7-n)%8)+(n+(7-n)%8) /\
 q<=(n+(3-n)%8)+(n+(7-n)%8)+(n+(7-n)%8)
lemma uAzZ (f:u≠0)(us:p.ord u=1)(r:g s u≠0)(m:A≠0)(w:p.ord A=0)(t:jet45 s u A≠0) {n q:ℤ}(o:p.lb (g s u+u) n)(v:ut5 n q):
  q-12-3*p.ord (g s u)<=p.ord (jet45 s u A):=by
 rw[<- shift_g] at o;obtain ⟨k0,k1,k2,k3,_,_,k6,k7⟩:=p.uqY (plusOne s) u f (Or.inl us) n o;simp only[plusOne,us,mul_one] at k0 k1 k2 k3 k6 k7
 have x:p.lb (s.a^8) (n+(0-n)%8):=by
  apply improve p k0;omega
 have y:p.lb (u*(s.b+1)^8) (n+(1-n)%8):=by
  have k:=improve p (b:=n-1+(1-n)%8) k1 (by omega)
  have e:=p.power_lb f 1;rw[us] at e;rw[pow_one] at e;exact (e.mul k).weaken (by omega)
 have b2:p.lb (u^2*s.c^8) (n+(2-n)%8):=by
  have k:=improve p (b:=n-2+(2-n)%8) k2 (by omega)
  have e:=p.power_lb f 2;rw[us] at e;exact (e.mul k).weaken (by omega)
 have b3:p.lb (u^3*s.d^8) (n+(3-n)%8):=by
  have k:=improve p (b:=n-3+(3-n)%8) k3 (by omega)
  have e:=p.power_lb f 3;rw[us] at e;exact (e.mul k).weaken (by omega)
 have b6:p.lb (u^6*s.i^8) (n+(6-n)%8):=by
  have k:=improve p (b:=n-6+(6-n)%8) k6 (by omega)
  have e:=p.power_lb f 6;rw[us] at e;exact (e.mul k).weaken (by omega)
 have b7:p.lb (u^7*s.j^8) (n+(7-n)%8):=by
  have k:=improve p (b:=n-7+(7-n)%8) k7 (by omega)
  have e:=p.power_lb f 7;rw[us] at e;exact (e.mul k).weaken (by omega)
 have bound:=many p x y b2 b3 b6 b7 v;rw[<- uAg1 s u f] at bound;unfold jet45 at t ⊢;have l:tri45 s u≠0:=by intro z;simp[z] at t
 have h:=bound.resolve_left (mul_ne_zero (pow_ne_zero 12 f) l);rw[p.mul (pow_ne_zero 12 f) l,p.pow f,us] at h;rw[p.div (mul_ne_zero (pow_ne_zero 21 m) l) (pow_ne_zero 3 r),p.mul (pow_ne_zero 21 m) l,p.pow m,w,p.pow r];omega
end
section
variable (s:Coeff F)(u A:F)
variable (p:Place F)
def uAoo (b ν T:ℤ):Prop:=
 -12+3*min 0 b<=T /\
 (b=2 -> -9<=T)/\(b=3 -> -6<=T)/\(b=4 -> -3<=T)/\(b=5->0<=T) /\
 (b=6 -> -4<=T)/\(b=7 -> -8<=T) /\
 (b=0->(1<=ν -> -5<=T)/\(2<=ν->2<=T)/\(3<=ν->9<=T))
lemma uDMB (c:u≠0)(us:p.ord u=1)(m:g s u≠0)(e:A≠0)(i:p.ord A=0)(r:jet45 s u A≠0) {f:F}(j:f≠0)(k:f+1≠0)(l:g s u=u/f):
  uAoo (p.ord f) (p.ord (f+1)) (p.ord (jet45 s u A)):=by
 have t:p.ord (g s u)=1-p.ord f:=by rw[l,p.div c j,us]
 have pay {n q:ℤ} (lb:n<=1-p.ord f) (lu:n<=1) (price:ut5 n q):
   q-12-3*p.ord (g s u)<=p.ord (jet45 s u A):=
  uAzZ s u A p c us m e i r
   (Place.lb.add (Or.inr (by omega)) (Or.inr (by omega))) price
 have d {n q:ℤ} (b:p.ord f=0) (v:n<=1+p.ord (f+1)) (price:ut5 n q):
   q-12-3*p.ord (g s u)<=p.ord (jet45 s u A):=by
  refine uAzZ s u A p c us m e i r (Or.inr ?_) price
  rw[show g s u +u=u*(f+1)/f by rw[l];field_simp;ring,
   p.div (mul_ne_zero c k) j,p.mul c k,us,b]
  omega
 refine ⟨?_,?_,?_,?_,?_,?_,?_,fun b=> ⟨?_,?_,?_⟩⟩
 .let n:=min (1-p.ord f) 1
  have pr:ut5 n (3*n):=by
   unfold ut5;refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩<;>omega
  have h:=pay (min_le_left _ _) (min_le_right _ _) pr;unfold n at h;omega
 .intro a
  have h:=pay (n:=-1) (q:=0) (by omega) (by omega) (by unfold ut5;decide)
  omega
 .intro a
  have h:=pay (n:=-2) (q:=0) (by omega) (by omega) (by unfold ut5;decide)
  omega
 .intro a
  have h:=pay (n:=-3) (q:=0) (by omega) (by omega) (by unfold ut5;decide)
  omega
 .intro a
  have h:=pay (n:=-4) (q:=0) (by omega) (by omega) (by unfold ut5;decide)
  omega
 .intro a
  have h:=pay (n:=-5) (q:=-7) (by omega) (by omega) (by unfold ut5;decide)
  omega
 .intro a
  have h:=pay (n:=-6) (q:=-14) (by omega) (by omega) (by unfold ut5;decide)
  omega
 .intro o
  have h:=d (n:=2) (q:=10) b (by omega) (by unfold ut5;decide)
  omega
 .intro o
  have h:=d (n:=3) (q:=17) b (by omega) (by unfold ut5;decide)
  omega
 .intro o
  have h:=d (n:=4) (q:=24) b (by omega) (by unfold ut5;decide)
  omega
end
section
variable (s y:Coeff F)(u:F)(d:Hasse F)
def q4 (s:Coeff F)(u:F):=y4 (plusOne s) u
def q5 (s:Coeff F)(u:F):=y5 (plusOne s) u
def q6 (s:Coeff F)(u:F):=y6 (plusOne s) u
lemma uDLc:plusOne (plusOne s)=s:=by unfold plusOne;simp only[add_assoc,CharTwo.add_self_eq_zero,add_zero]
lemma q4_eq (a:u≠0):q4 s u=g4 s u+g s u/u^4:=by rw[q4,y4_eq _ _ a,shift_g,add_assoc,CharTwo.add_self_eq_zero,add_zero];rfl
lemma uABg (c:u≠0):
  d.d1 (q4 s u)=d.d1 u*q5 s u /\
  d.d2 (q4 s u)=d.d2 u*q5 s u+d.d1 u^2*q6 s u:=by let l:=uoV (plusOne s);have a:=pow_ne_zero 4 c;have b:q4 s u*u^4=g l u:=div_mul_cancel₀ _ a;have v:=congrArg d.d1 b;have w:=congrArg d.d2 b;rw[d.m1,(d.pow4 u).1,mul_zero,zero_add,(d.chain l u).1] at v;rw[d.m2,(d.pow4 u).1,(d.pow4 u).2.1,mul_zero,mul_zero,zero_add,zero_add,(d.chain l u).2.1] at w;constructor;{apply mul_right_cancel₀ a;rw[v,mul_assoc,q5,y5,div_mul_cancel₀ _ a]};{apply mul_right_cancel₀ a;rw[w,add_mul,mul_assoc _ (q5 s u),mul_assoc _ (q6 s u),q5,q6,y5,y6,div_mul_cancel₀ _ a,div_mul_cancel₀ _ a]}
lemma uABB:
  d.d1 (g1 s u)=0/\d.d2 (g1 s u)=d.d1 u^2*g3 s u /\
  d.d1 (g2 s u)=d.d1 u*g3 s u/\d.d2 (g2 s u)=d.d2 u*g3 s u /\
  d.d1 (g3 s u)=0/\d.d2 (g3 s u)=0:=by
 have c (a b:F):
   d.d1 (a^8+u^4*b^8)=0/\d.d2 (a^8+u^4*b^8)=0:=by
  simp only[map_add,d.m1,d.m2,(d.pow8 a).1,(d.pow8 a).2.1,(d.pow8 b).1,
   (d.pow8 b).2.1,(d.pow4 u).1,(d.pow4 u).2.1,zero_mul,mul_zero,add_zero,and_self]
 have x:d.d1 (c1 s u)=0/\d.d2 (c1 s u)=0:=c _ _;have y0:d.d1 (c2 s u)=0/\d.d2 (c2 s u)=0:=c _ _;have z:d.d1 (c3 s u)=0/\d.d2 (c3 s u)=0:=c _ _
 simp only[g1,g2,g3,map_add,d.m1,d.m2,x.1,x.2,y0.1,y0.2,z.1,z.2,
  d.sq1,d.sq2,mul_zero,zero_mul,add_zero,zero_add,and_self]
lemma uAhZ (e:d.d1 u≠0)(f:g s u*g y u=1)(c:u≠0):
  q5 s u*g y u+q4 s u*g1 y u+g3 s u*g2 y u+g2 s u*g3 y u+g1 s u*q4 y u+g s u*q5 y u=0 /\
  q6 s u*g y u+q5 s u*g1 y u+q4 s u*g2 y u+g3 s u*g3 y u+g2 s u*q4 y u+g1 s u*q5 y u+g s u*q6 y u=0:=by
 obtain ⟨_,_,_,h⟩:=inv_jets s y u d e f
 have h4:q4 s u*g y u+g3 s u*g1 y u+g2 s u*g2 y u+g1 s u*g3 y u+g s u*q4 y u=0:=by
  rw[q4_eq _ _ c,q4_eq _ _ c];linear_combination h+CharTwo.two_eq_zero (R:=F)*(g s u*g y u/u^4)
 have a:=congrArg d.d1 h4;have b:=congrArg d.d2 h4;obtain ⟨s1,s2,s3,s4,s5,s6⟩:=uABB s u d;obtain ⟨r1,r2,r3,r4,r5,r6⟩:=uABB y u d
 simp only[map_zero,map_add,d.m1,d.m2,s1,s2,s3,s4,s5,s6,r1,r2,r3,r4,r5,r6,
  (d.chain s u).1,(d.chain s u).2.1,(d.chain y u).1,(d.chain y u).2.1,
  (uABg s u d c).1,(uABg s u d c).2,
  (uABg y u d c).1,(uABg y u d c).2,zero_mul,mul_zero,add_zero,zero_add] at a b
 constructor
 .apply mul_left_cancel₀ e
  linear_combination a
 .apply mul_left_cancel₀ (pow_ne_zero 3 e)
  linear_combination d.d1 u*b-d.d2 u*a-CharTwo.two_eq_zero (R:=F)*(d.d1 u^3*g3 s u*g3 y u)
end
section
def u4f (P Q R S T U:F):F:=
 Q*R^2*S+Q^3*U+P^2*S*U+Q*S*U+P^2*T^2+Q*T^2+R^4+R^2*U+Q^2*S^2+S^3
private lemma uCPc (a b c d e f P Q R S T U:F)(k:a=P)(l:b=P^2+Q)(m:c=P^3+R)(n:d=P^4+P^2*Q+Q^2+S)(g:e+d*P+c*Q+b*R+a*S+T=0)(h:f+e*P+d*Q+c*R+b*S+a*T+U=0):
  b*d*f+b*e^2+c^2*f+d^3=u4f P Q R S T U:=by
 subst a b c d
 have i:e=P^5+P*Q^2+P^2*R+T:=by
  linear_combination g-CharTwo.two_eq_zero (R:=F)*(P^5+P*Q^2+P^2*R+T+P^3*Q+P*S+Q*R)
 subst e
 have j:f=P^6+P^4*Q+Q^3+R^2+P^2*S+U:=by
  linear_combination h-CharTwo.two_eq_zero (R:=F)*(P^6+P^4*Q+Q^3+R^2+P^2*S+U+P^2*Q^2+P^3*R+P*T+Q*S)
 subst f;unfold u4f;linear_combination CharTwo.two_eq_zero (R:=F)*(2*P^12+4*P^10*Q+6*P^8*Q^2+7*P^6*Q^3+3*P^8*S+5*P^6*Q*S+5*P^4*Q^4+6*P^4*Q^2*S+3*P^2*Q^5+Q^6+4*P^2*Q^3*S+2*Q^4*S+2*P^6*R^2+2*P^4*Q*R^2+P^2*Q^2*R^2+Q^3*R^2+P^2*R^2*S+2*P^4*S^2+2*P^2*Q*S^2+P^6*U+P^4*Q*U+P^2*Q^2*U+2*P^9*R+2*P^7*Q*R+P^7*T+P^5*Q*T+P^5*Q^2*R+2*P^3*Q^3*R+P^3*Q^2*T+P*Q^3*T+P^4*R*T+P^2*Q*R*T+P^3*R^3+P^5*R*S+P^3*R*U+Q^2*S^2)
variable (s y:Coeff F)(u:F)(d:Hasse F)
lemma uCPd (i:d.d1 u≠0)(h:g s u*g y u=1)(f:u≠0)(j:g s u≠0)(k:g y u≠0):
  (g2 s u/g s u)*(q4 s u/g s u)*(q6 s u/g s u)+
   (g2 s u/g s u)*(q5 s u/g s u)^2+(g3 s u/g s u)^2*(q6 s u/g s u)+
    (q4 s u/g s u)^3 =
  u4f (g1 y u/g y u) (g2 y u/g y u) (g3 y u/g y u) (q4 y u/g y u)
   (q5 y u/g y u) (q6 y u/g y u):=by obtain ⟨a,b,c,e⟩:=inv_normal s y u d i h j k;obtain ⟨p,q⟩:=uAhZ s y u d i h f;apply uCPc (g1 s u/g s u) _ _ _ _ _ _ _ _ _ _ _ a b c;{rw[q4_eq _ _ f,q4_eq _ _ f];rw[add_div,add_div,div_right_comm (g s u),div_right_comm (g y u),div_self j,div_self k];linear_combination e};{field_simp;linear_combination p};{field_simp;linear_combination q}
lemma uCPX (c:d.d1 u≠0)(b:g (plusOne s) u*g y u=1)(e:u≠0)(h:g s u≠0)(a:g (plusOne s) u≠0)(f:g y u≠0)(A:F):
  jet45 s u A=(g (plusOne s) u/g s u)^3 *
   (A^21*u4f (g1 y u/g y u) (g2 y u/g y u) (g3 y u/g y u) (q4 y u/g y u)
     (q5 y u/g y u) (q6 y u/g y u)):=by
 rw[<- uCPd (plusOne s) y u d c b e a f,q4,q5,q6,uDLc];have h2:g2 (plusOne s) u=g2 s u:=rfl;have h3:g3 (plusOne s) u=g3 s u:=rfl;rw[h2,h3,jet45,tri45];field_simp
end
section
variable (p:Place F)
omit [CharP F 2] in
lemma uCPb {A P Q R S T U:F} {l:ℤ}(w:0<=l)(a:p.lb A 0)(f:p.lb (A*P) (-l))(b:p.lb (A^3*Q) (-l))(e:p.lb (A^4*R) (-l))(c:p.lb (A^7*S) (-l))(g:p.lb (A^8*T) (-l))(d:p.lb (A^10*U) (-l)):
  p.lb (A^21*u4f P Q R S T U) (-4*l):=by
 have h:A^21*u4f P Q R S T U =
   A^3*(A^3*Q)*(A^4*R)^2*(A^7*S)+
   A^2*(A^3*Q)^3*(A^10*U)+
   A^2*(A*P)^2*(A^7*S)*(A^10*U)+
   A*(A^3*Q)*(A^7*S)*(A^10*U)+
   A^3*(A*P)^2*(A^8*T)^2+
   A^2*(A^3*Q)*(A^8*T)^2+
   A^5*(A^4*R)^4+
   A^3*(A^4*R)^2*(A^10*U)+
   A*(A^3*Q)^2*(A^7*S)^2+
   (A^7*S)^3:=by unfold u4f;ring
 rw[h];have i:=((((a.power 3 (by decide)).mul b).mul (e.power 2 (by decide))).mul c).weaken (m:=-4*l) (by omega)
 have j:=(((a.power 2 (by decide)).mul (b.power 3 (by decide))).mul d).weaken (m:=-4*l) (by omega)
 have k:=((((a.power 2 (by decide)).mul (f.power 2 (by decide))).mul c).mul d).weaken (m:=-4*l) (by omega)
 have n:=(((a.mul b).mul c).mul d).weaken (m:=-4*l) (by omega)
 have o:=(((a.power 3 (by decide)).mul (f.power 2 (by decide))).mul (g.power 2 (by decide))).weaken (m:=-4*l) (by omega)
 have q:=(((a.power 2 (by decide)).mul b).mul (g.power 2 (by decide))).weaken (m:=-4*l) (by omega)
 have r:=((a.power 5 (by decide)).mul (e.power 4 (by decide))).weaken (m:=-4*l) (by omega)
 have s:=(((a.power 3 (by decide)).mul (e.power 2 (by decide))).mul d).weaken (m:=-4*l) (by omega)
 have t:=((a.mul (b.power 2 (by decide))).mul (c.power 2 (by decide))).weaken (m:=-4*l) (by omega)
 have v:=(c.power 3 (by decide)).weaken (m:=-4*l) (by omega)
 exact (((((((((i.add j).add k).add n).add o).add q).add r).add s).add t).add v)
variable (s:Coeff F)(u:F)(d:Hasse F)(J e:F)
lemma uAXi {t:F}(f:Coordinate d t)(h:t≠0)(g:p.ord t=1)(j:e*u=J)(un:u≠0)(a:p.lb (e*d.d1 J+J*d.d1 e) 0)(b:p.lb (num2 d J e) 0)(c:p.lb e 0)(z:p.lb ((e*d.d1 J+J*d.d1 e)^7*y4 s u) 0):
  let A:=e*d.d1 J+J*d.d1 e
  p.lb (A^8*y5 s u) 0/\p.lb (A^10*y6 s u) 0:=by obtain ⟨r1,r2,_,_⟩:=p.umY d f h g _ z;have i:=(p.umY d f h g _ a).2.1;obtain ⟨x,y⟩:=uArr s u d J e un j f;dsimp only;rw[x,y];have k:=((c.power 2 (by decide)).mul r1).weaken (m:=0) (by decide);have l:=((a.mul (c.power 4 (by decide))).mul r2).weaken (m:=0) (by decide);have n:=(((c.power 4 (by decide)).mul i).mul z).weaken (m:=0) (by decide);have o:=(((c.power 3 (by decide)).mul b).mul r1).weaken (m:=0) (by decide);exact ⟨k,(l.add n).add o⟩
omit [CharP F 2] in
lemma undo45 {x y:F} {l:ℤ}(b:y≠0)(a:p.ord y=l)(h:p.lb (x/y) (-l)):p.lb x 0:=by have c:p.lb y l:=Or.inr a.ge;have h0:=h.mul c;rw[div_mul_cancel₀ _ b] at h0;exact h0.weaken (by omega)
end
section
variable (s:Coeff F)(u:F)(d:Hasse F)(J e:F)(p:Place F)
omit [CharP F 2] in
lemma uAFz {A:F}(j:g s u≠0)
  {a b c r x y m:ℤ}(d:p.lb A a)(e:p.lb (t2 s u A) b)(i:p.lb (t3 s u A) c)(f:p.lb (A^7*y4 s u/g s u) r)(k:p.lb (A^8*y5 s u/g s u) x)(h:p.lb (A^10*y6 s u/g s u) y)(cap:m<=a+b+r+y/\m<=2*a+b+2*x/\m<=3*a+2*c+y/\m<=3*r):
  p.lb (jet45 s u A) m:=by rw[uBEc s u A j];have l:=(((d.mul e).mul f).mul h).weaken (m:=m) (by omega);have n:=(((d.power 2 (by decide)).mul e).mul (k.power 2 (by decide))).weaken (m:=m) (by omega);have o:=(((d.power 3 (by decide)).mul (i.power 2 (by decide))).mul h).weaken (m:=m) (by omega);exact ((l.add n).add o).add ((f.power 3 (by decide)).weaken (by omega))
lemma uCdH {t:F}(i:Coordinate d t)(n:t≠0)(l:p.ord t=1)(o:e*u=J)(un:u≠0)(du:d.d1 u≠0)(f:g s u≠0)(ns: ∀ z:F,z^2≠u)(us:p.ord u=0)(a:p.lb (e*d.d1 J+J*d.d1 e) 0)(b:p.lb (num2 d J e) 0)(c:p.lb (num3 d J e) 0)(r:p.lb (num4 d J e) 0)(j:p.lb e 0)
  {k:ℤ}(go:p.ord (g s u)= -k):
  p.lb (jet45 s u (e*d.d1 J+J*d.d1 e)) (if k<=0 then 3*k else -4*k):=by
 let A:=e*d.d1 J+J*d.d1 e;have v4:=p.pow un 4;have v:=(a.power 7 (by decide)).weaken (m:=0) (by decide)
 by_cases h:k<=0
 .rw[ite_eq_left h]
  have w:p.lb (g s u) 0:=Or.inr (by omega)
  have uv:p.lb u 0:=Or.inr us.ge;obtain ⟨r1,r2,r3,r4⟩:=p.umY d i n l _ w
  obtain ⟨_,l2,l3,l4⟩:=jet_lowers s u d J e p o f a b c r j r1 r2 r3 r4
   (j₁:=k) (j₂:=k) (j₃:=k) (j₄:=k) (by omega)
  have q:p.lb (A^7*g4 s u) 0:=
   undo45 p f go (l4.weaken (by omega))
  have Z:p.lb (A^7*y4 s u) 0:=by
   rw[y4_eq s u un,mul_add];exact q.add ((v.mul ((w.add uv).div (pow_ne_zero 4 un))).weaken (by omega))
  obtain ⟨Y5,Y6⟩:=uAXi p s u d J e i n l o un a b j Z;exact uAFz s u p f a l2 l3 (Z.div f) (Y5.div f) (Y6.div f) (by omega)
 rw[ite_eq_right h];obtain ⟨hs,gs⟩:=p.lt f un (by omega)
 rw[<-shift_g] at hs gs;obtain ⟨y,iy⟩:=u1z (u4r i.split ns) (g (plusOne s) u)⁻¹;have yn:g y u≠0:=by rw[<-iy];exact inv_ne_zero hs
 have inv:g (plusOne s) u*g y u=1:=by rw[<-iy,mul_inv_cancel₀ hs]
 have yo:p.ord (g y u)=k:=by
  have:=p.mul hs yn;rw[inv,one_zero] at this;omega
 have yh:p.lb (g y u) 0:=Or.inr (by omega)
 obtain ⟨r1,r2,r3,r4⟩:=p.umY d i n l _ yh
 obtain ⟨l1,l2,l3,l4⟩:=jet_lowers y u d J e p o yn a b c r j r1 r2 r3 r4
  (j₁:=-k) (j₂:=-k) (j₃:=-k) (j₄:=-k) (by omega)
 have q:p.lb (A^7*g4 y u) 0:=undo45 p yn yo l4
 have Z:p.lb (A^7*y4 (plusOne y) u) 0:=by
  change p.lb (A^7*q4 y u) 0;rw[q4_eq y u un,mul_add];exact q.add ((v.mul (yh.div (pow_ne_zero 4 un))).weaken (by omega))
 obtain ⟨Y5,Y6⟩:=uAXi p (plusOne y) u d J e i n l o un a b j Z;have aa:p.lb (g (plusOne s) u/g s u) 0:=Or.inr (by rw[p.div hs f];omega)
 rw[uCPX s y u d du inv un f hs yn]
 have x:p.lb (A^21*u4f (g1 y u/g y u) (g2 y u/g y u)
   (g3 y u/g y u) (q4 y u/g y u) (q5 y u/g y u) (q6 y u/g y u)) (-4*k):=by
  apply uCPb p (by omega) a
  .rw[<-mul_div_assoc];exact l1
  .rw[<-mul_div_assoc];exact l2
  .rw[<-mul_div_assoc];exact l3
  .rw[<-mul_div_assoc];exact (Z.div yn).weaken (by omega)
  .rw[<-mul_div_assoc];exact (Y5.div yn).weaken (by omega)
  .rw[<-mul_div_assoc];exact (Y6.div yn).weaken (by omega)
 exact ((aa.power 3 (by decide)).mul x).weaken (by omega)
end
section
variable (s:Coeff F)(u:F)(d:Hasse F)(J e:F)(p:Place F)
lemma tail45 {t:F}(f:Coordinate d t)(l:t≠0)(i:p.ord t=1\/p.ord t= -1)(v:e*u=J)(un:u≠0)(h:g s u≠0) {a b k r x y:ℤ}(j:p.lb (e*d.d1 J+J*d.d1 e) a)(q:p.lb (num2 d J e) b)(c:p.lb e k)(z:p.lb ((e*d.d1 J+J*d.d1 e)^7*y4 s u/g s u) r)(cap:x<=2*k+r-p.ord t/\y<=a+4*k+r-2*p.ord t/\y<=3*k+b+r-p.ord t):
  let A:=e*d.d1 J+J*d.d1 e
  p.lb (A^8*y5 s u/g s u) x/\p.lb (A^10*y6 s u/g s u) y:=by let A:=e*d.d1 J+J*d.d1 e;have o:p.lb (g s u) (p.ord (g s u)):=Or.inr (le_refl _);have zg:=z.mul o;rw[div_mul_cancel₀ _ h] at zg;obtain ⟨r1,r2,_,_⟩:=p.jet_bounds d f l i _ _ zg;have n:=(p.jet_bounds d f l i _ _ j).2.1;obtain ⟨xx,yy⟩:=uArr s u d J e un v f;dsimp only;rw[xx,yy];have w:=((c.power 2 (by decide)).mul r1).div h;have z2:=((j.mul (c.power 4 (by decide))).mul r2).weaken (m:=y+p.ord (g s u)) (by omega);have z3:=(((c.power 4 (by decide)).mul n).mul zg).weaken (m:=y+p.ord (g s u)) (by omega);have z4:=(((c.power 3 (by decide)).mul q).mul r1).weaken (m:=y+p.ord (g s u)) (by omega);exact ⟨w.weaken (by omega),(((z2.add z3).add z4).div h).weaken (by omega)⟩
lemma uCY0 {t:F}(o:Coordinate d t)(v:t≠0)(n:p.ord t=1)(hu:e*u=J)(un:u≠0)(j:g s u≠0)
  {f:F}(q:u/g s u=f)(hp:f+1≠0)
  {m z:ℤ}(hm:2<=m)(hz:0<=z)(eo:p.ord e=z)(uo:p.ord u=m-z)(am:m-1<=p.ord (e*d.d1 J+J*d.d1 e))(b:p.lb (num2 d J e) 0)(c:p.lb (num3 d J e) 0)(r:p.lb (num4 d J e) 0):
  let A:=e*d.d1 J+J*d.d1 e
  p.lb (jet45 s u A) (3*p.ord (f+1)-3):=by
 let A:=e*d.d1 J+J*d.d1 e;let w:=plusOne s;have a:g w u/g s u=f+1:=by rw[shift_g,add_div,div_self j,q,add_comm]
 have k:g w u≠0:=by
  intro hn;rw[hn,zero_div] at a;exact hp a.symm
 have ac:p.lb A (m-1):=Or.inr am;have l:p.lb e z:=Or.inr eo.ge;have gv:p.lb (g w u) (p.ord (g w u)):=Or.inr (le_refl _);obtain ⟨a1,a2,a3,a4⟩:=p.jet_bounds d o v (Or.inl n) _ _ gv
 obtain ⟨_,q2,q3,q4⟩:=jet_lowers w u d J e p hu k ac b c r l a1 a2 a3 a4
  (j₁:=-1) (j₂:=-1) (j₃:=-2) (j₄:=-1) (by omega)
 have i:p.lb (g w u/g s u) (p.ord (f+1)):=Or.inr (by rw[a])
 have aa:p.lb (t2 s u A) (p.ord (f+1)-1):=by
  have h:t2 s u A=t2 w u A*(g w u/g s u):=by
   unfold t2;rw[<-mul_div_assoc,div_mul_cancel₀ _ k]
   rfl
  rw[h];exact (q2.mul i).weaken (by omega)
 have ab:p.lb (t3 s u A) (p.ord (f+1)-2):=by
  have h:t3 s u A=t3 w u A*(g w u/g s u):=by
   unfold t3;rw[<-mul_div_assoc,div_mul_cancel₀ _ k]
   rfl
  rw[h];exact (q3.mul i).weaken (by omega)
 have z4:p.lb (A^7*y4 s u/g s u) (p.ord (f+1)-1):=by
  rw[uAAo _ _ _ un j,q,add_comm (1:F)]
  have h:t4 s u A=t4 w u A*(g w u/g s u):=by
   unfold t4;rw[<-mul_div_assoc,div_mul_cancel₀ _ k]
   rfl
  have ro:=congrArg p.ord a;rw[h,<-a]
  exact ((q4.mul i).weaken (by omega)).add
   ((((ac.power 3 (by decide)).mul ((ac.div un).power 4 (by decide))).mul i).weaken (by omega))
 obtain ⟨y5,y6⟩:=tail45 s u d J e p o v (Or.inl n) hu un j ac b l z4
  (x:=p.ord (f+1)-2) (y:=p.ord (f+1)-2) (by omega)
 exact uAFz s u p j ac aa ab z4 y5 y6 (by omega)
end
section
variable (s:Coeff F)(u:F)(d:Hasse F)(J e:F)(p:Place F)
lemma pole45 {t:F}(j:Coordinate d t)(m:t≠0)(i:p.ord t=1)(n:e*u=J)(un:u≠0)(f:g s u≠0)
  {z:ℤ}(hz:1<=z)(v:p.ord e=z)(uo:p.ord u= -z)(a:p.lb (e*d.d1 J+J*d.d1 e) 0)(b:p.lb (num2 d J e) 0)(c:p.lb (num3 d J e) 0)(r:p.lb (num4 d J e) 0):
  let A:=e*d.d1 J+J*d.d1 e
  p.lb (jet45 s u A) (3*min 0 (p.ord (u/g s u))):=by
 let A:=e*d.d1 J+J*d.d1 e;let l:=min 0 (p.ord (u/g s u));have k:l<=0:=min_le_left _ _;have h:p.lb e z:=Or.inr v.ge;have gv:p.lb (g s u) (p.ord (g s u)):=Or.inr (le_refl _);obtain ⟨a1,a2,a3,a4⟩:=p.jet_bounds d j m (Or.inl i) _ _ gv
 obtain ⟨_,q2,q3,q4⟩:=jet_lowers s u d J e p n f a b c r h a1 a2 a3 a4
  (j₁:=0) (j₂:=0) (j₃:=0) (j₄:=0) (by omega)
 have q:p.lb (1:F) l:=Or.inr (by rw[one_zero];exact k)
 have w:p.lb (u/g s u) l:=Or.inr (min_le_right _ _)
 have o:p.lb (A^7*y4 s u/g s u) l:=by
  rw[uAAo _ _ _ un f]
  exact (q4.weaken k).add ((((a.power 3 (by decide)).mul
   ((a.div un).power 4 (by decide))).mul (q.add w)).weaken (by omega))
 obtain ⟨y5,y6⟩:=tail45 s u d J e p j m (Or.inl i) n un f a b h o
  (x:=l) (y:=l) (by omega)
 exact uAFz s u p f a q2 q3 o y5 y6 (by omega)
lemma uCMB {t:F}(j:Coordinate d t)(k:t≠0)(i:p.ord t= -1)(n:e*u=J)(un:u≠0)(h:g s u≠0)(u0:p.ord u<=0) {P z:ℤ}(hz:2*z<=P)(_z0:0<=z)(f:p.lb e (-z))(a:p.lb (e*d.d1 J+J*d.d1 e) (-P))(b:p.lb (e*d.d2 J+J*d.d2 e) (-P))(c:p.lb (e*d.d3 J+J*d.d3 e) (-P))(r:p.lb (e*d.d4 J+J*d.d4 e) (-P)):
  let A:=e*d.d1 J+J*d.d1 e
  p.lb (jet45 s u A) (-21*P+3*min 0 (p.ord (u/g s u)-4*p.ord u)):=by
 obtain ⟨e1,e2,e3,_⟩:=p.jet_bounds d j k (Or.inr i) e (-z) f
 obtain ⟨B,C,D⟩:=p.coeff_lb d f (e1.weaken (by omega)) (e2.weaken (by omega))
  (e3.weaken (by omega)) a b c r
 have g0:p.lb (g s u) (p.ord (g s u)):=Or.inr (le_refl _);obtain ⟨g1',g2',g3',g4'⟩:=p.jet_bounds d j k (Or.inr i) _ _ g0
 obtain ⟨_,q2,q3,q4⟩:=jet_lowers s u d J e p n h a B C D f g1' g2' g3' g4'
  (j₁:=-P) (j₂:=-3*P) (j₃:=-4*P) (j₄:=-7*P) (by omega)
 let A:=e*d.d1 J+J*d.d1 e;let l:=min 0 (p.ord (u/g s u)-4*p.ord u);have hl:l<=0:=min_le_left _ _;have q:p.lb (1:F) 0:=Or.inr (one_zero p).ge;have w:p.lb (u/g s u) (p.ord (u/g s u)):=Or.inr (le_refl _)
 have o:p.lb (A^7*y4 s u/g s u) (-7*P+l):=by
  rw[uAAo _ _ _ un h];have v:=(q.weaken (m:=min 0 (p.ord (u/g s u))) (by omega)).add (w.weaken (by omega))
  exact (q4.weaken (by omega)).add ((((a.power 3 (by decide)).mul
   ((a.div un).power 4 (by decide))).mul v).weaken (by omega))
 obtain ⟨y5,y6⟩:=tail45 s u d J e p j k (Or.inr i) n un h a B f o
  (x:=-8*P+l) (y:=-10*P+l) (by omega)
 exact uAFz s u p h a q2 q3 o y5 y6 (by omega)
end
end
end ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
namespace ProximityPrize.SubmissionBinaryLower.FifthJet
section
set_option maxHeartbeats 1500000
open Polynomial ubQ
noncomputable section
def Trial.un2 (m z b ν T:ℤ):Prop:=
 (m=0->z=0->(if b<=0 then 3*b else max (-4*b) (-12))<=T) /\
 (m=0->0< z->3*min 0 b<=T) /\
 (m=1->Trial.uAoo b ν T) /\
 (2<=m->3*ν-3<=T)
namespace Native
open Trial
variable {F:Type*} [Field F] [CharP F 2]
local notation "E" => FractionRing F[X]
local notation "φ" => algebraMap F[X] E
variable {d:Hasse (FractionRing F[X])}
variable (N:Native (F:=F) d)
include N
lemma uCMH (p:Place E)(j: ∀ v:E,∃ a b:E,v=a^2+φ X*b^2)(c: ∀ a:F[X],p.ord (φ a)=-(a.natDegree:ℤ))(s:Coeff E)(J e:F[X])(h:φ J≠0)(f:φ e≠0)(k:g s (φ J/φ e)≠0)(P:ℤ)(l:2*(e.natDegree:ℤ)<=P)(deg:e.natDegree<=J.natDegree)(cap: ∀ i:ℕ,((e*hasseDeriv i J+J*hasseDeriv i e).natDegree:ℤ)<=P):
  let A:=φ ((J*e).derivative);let u:=φ J/φ e
  p.lb (jet45 s u A) (-21*P+3*min 0 (p.ord (u/g s u)-4*p.ord u)):=by
 have m:φ (X:F[X])≠0:=
  (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr X_ne_zero
 have n:p.ord (φ X)=-1:=by rw[c,natDegree_X];norm_num
 have q (i:ℕ):p.lb (φ e*φ (hasseDeriv i J)+φ J*φ (hasseDeriv i e)) (-P):=by
  right
  rw[<- map_mul,<- map_mul,<- map_add,c];exact neg_le_neg (cap i)
 dsimp only;rw[<- N.Wronskian J e];have uo:p.ord (φ J/φ e)<=0:=by rw[p.div h f,c,c];omega
 apply uCMB s (φ J/φ e) d (φ J) (φ e) p (N.u9J j) m n
  (mul_div_cancel₀ _ f) (div_ne_zero h f) k uo l (by omega)
 .exact Or.inr (c e).ge
 .rw[N.map1,N.map1]
  exact q 1
 .rw[N.map2,N.map2]
  exact q 2
 .rw[N.map3,N.map3]
  exact q 3
 .rw[N.map4,N.map4]
  exact q 4
lemma uCDW (p:Place E)(ac: ∀ v:E,∃ a b:E,v=a^2+φ X*b^2)(x:F)(ad: ∀ a:F[X],p.ord (φ a)=(a.rootMultiplicity x:ℤ))(s:Coeff E)(J e:F[X])(t:φ J≠0)(n:φ e≠0)(ha:φ ((J*e).derivative)≠0)(du:d.d1 (φ J/φ e)≠0)(ns: ∀ z:E,z^2≠φ J/φ e)(i:g s (φ J/φ e)≠0)(ae:p.ord (φ J)=1->p.ord (φ e)=0)(f:E)(fn:f≠0)(fp:f+1≠0)(hf:g s (φ J/φ e)=φ J/φ e/f):
  let A:=φ ((J*e).derivative);let u:=φ J/φ e;let m:=p.ord (φ J)
  jet45 s u A≠0->un2 m (p.ord (φ e)) (p.ord f) (p.ord (f+1)) (p.ord (jet45 s u A)):=by
 dsimp only;intro w
 by_cases hm:p.ord (φ J)=1
 .obtain ⟨av,us,_⟩:=(N.uye p ac x ad s J e t n ha i).2.2.2.2.2.2 hm (ae hm)
  exact ⟨fun h=> by omega,fun h=> by omega,fun _=>
   uDMB s (φ J/φ e) _ p (div_ne_zero t n) us i ha av w fn fp hf,fun h=> by omega⟩
 classical
 have j:φ (X-C x)≠0:=
  (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr (X_sub_C_ne_zero _)
 have k:p.ord (φ (X-C x))=1:=by
  rw[ad,rootMultiplicity_X_sub_C];simp
 have aa (a:F[X]):0<=p.ord (φ a):=by rw[ad];exact Int.natCast_nonneg _
 have o:p.lb (φ e) 0:=Or.inr (aa _);have jd:=p.umY d (N.ulb ac x) j k (φ J) (Or.inr (aa _));have l:=p.umY d (N.ulb ac x) j k (φ e) o;have base:p.lb (φ J) 0:=Or.inr (aa _)
 have q {x y:E} (hx:p.lb x 0) (hy:p.lb y 0):
   p.lb (φ e*x+φ J*y) 0:=((o.mul hx).weaken (by decide)).add ((base.mul hy).weaken (by decide))
 obtain ⟨b,c,r⟩:=p.coeff_lb d o l.1 l.2.1 l.2.2.1 (q jd.1 l.1)
  (q jd.2.1 l.2.1) (q jd.2.2.1 l.2.2.1) (q jd.2.2.2 l.2.2.2)
 have az:p.lb (φ e*d.d1 (φ J)+φ J*d.d1 (φ e)) (p.ord (φ ((J*e).derivative))):=by
  rw[N.Wronskian];exact Or.inr (le_refl _)
 have mt:=p.mul t n;rw[<- map_mul] at mt
 have hd:=(p.jet_bounds d (N.ulb ac x) j (Or.inl k)
   (φ (J*e)) (p.ord (φ (J*e))) (Or.inr (le_refl _))).1
 rw[N.map1,hasseDeriv_one] at hd;have ag:=hd.resolve_left ha;have z0:=aa e;have am:p.ord (φ J)-1<=p.ord (φ ((J*e).derivative)):=by omega
 have fh:φ J/φ e/g s (φ J/φ e)=f:=by
  rw[hf];exact div_div_cancel₀ (div_ne_zero t n)
 rw[<-N.Wronskian] at ha am;have a0:=aa ((J*e).derivative);rw[<-N.Wronskian] at a0;rw[<-N.Wronskian] at w ⊢;let u:=φ J/φ e;let A:=φ e*d.d1 (φ J)+φ J*d.d1 (φ e);have hc:=N.ulb ac x;have ab:φ e*u=φ J:=mul_div_cancel₀ _ n;have un:=div_ne_zero t n;have av:p.lb A 0:=Or.inr a0;have B:=b.weaken (m:=0) (by decide)
 have C':=c.weaken (m:=0) (by decide)
 have D:=r.weaken (m:=0) (by decide)
 have uo:=p.div t n;have go:=p.div un i;rw[fh] at go;refine ⟨?_,?_,fun h=> False.elim (hm h),?_⟩
 .intro j0 e0
  have us:p.ord u=0:=by unfold u;omega
  have os:p.ord (g s u)= -p.ord f:=by unfold u;omega
  have q:=(uCdH s u d (φ J) (φ e) p hc j k ab un du i ns us av B C' D o os).resolve_left w
  by_cases h:p.ord f<=0
  .simpa only[ite_eq_left h] using q
  .rw[ite_eq_right h] at q ⊢
   apply max_le q;have gv:p.lb (g s u) (p.ord (g s u)):=Or.inr (le_refl _);obtain ⟨a1,a2,a3,a4⟩:=p.jet_bounds d hc j (Or.inl k) _ _ gv
   obtain ⟨_,q2,q3,q4⟩:=jet_lowers s u d (φ J) (φ e) p ab i av B C' D o a1 a2 a3 a4
    (j₁:=-1) (j₂:=-2) (j₃:=-3) (j₄:=-4) (by omega)
   have fv:p.lb (u/g s u) 0:=Or.inr (by rw[fh];omega)
   have one:p.lb (1:E) 0:=Or.inr (one_zero p).ge
   have z4:p.lb (A^7*y4 s u/g s u) (-4):=by
    rw[uAAo _ _ _ un i]
    exact q4.add ((((av.power 3 (by decide)).mul
     ((av.div un).power 4 (by decide))).mul (one.add fv)).weaken (by omega))
   obtain ⟨y5,y6⟩:=tail45 s u d (φ J) (φ e) p hc j (Or.inl k) ab un i av B o z4
    (x:=-5) (y:=-6) (by omega)
   exact (uAFz s u p i av q2 q3 z4 y5 y6 (m:=-12) (by decide)).resolve_left w
 .intro j0 ep
  have q:=(pole45 s u d (φ J) (φ e) p hc j k ab un i ep rfl
   (by unfold u;omega) av B C' D).resolve_left w
  rw[fh] at q;exact q
 .intro af
  exact (uCY0 s u d (φ J) (φ e) p hc j k ab un i fh fp af z0 rfl uo am B C' D).resolve_left w
end Native
end
end
section
open Polynomial ubQ Trial
set_option maxHeartbeats 1500000
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "φ" => algebraMap F[X] E
def Trial.Zero45 (J e:F[X])(f:E):Prop:=
 ∃ s:Coeff E,g s (φ J/φ e)=(φ J/φ e)/f /\
  jet45 s (φ J/φ e) (φ ((J*e).derivative))=0
def Trial.uBRa (J e:F[X])(f:E)(H Z Y δ:ℤ):Prop:=
 ∃ v:E,v≠0/\4*H*spatialDegree v<=21*(8*Z+Y)+12*max 0 δ /\
  ∀ x:F,un2 (J.rootMultiplicity x:ℤ) (e.rootMultiplicity x:ℤ)
   (ord x f) (ord x (f+1)) (ord x v)
lemma Trial.uCZu (J e:F[X])(k:J≠0)(j:e≠0)(n:(J*e).derivative≠0)(r: ∀ x:F,(J.rootMultiplicity x:ℤ)=1->(e.rootMultiplicity x:ℤ)=0)(f:E)(m:f≠0)(w:f+1≠0)(H Z Y:ℤ)(p:0<H)(hz:Z=H*(e.natDegree:ℤ))(hy:0<=Y)(cap: ∀ i:ℕ,4*H*((e*hasseDeriv i J+J*hasseDeriv i e).natDegree:ℤ)<=8*Z+Y)(deg:e.natDegree<=J.natDegree):
  Zero45 J e f \/
  uBRa J e f H Z Y (H*(spatialDegree f-4*((J.natDegree:ℤ)-(e.natDegree:ℤ)))):=by
 obtain ⟨d,N⟩:=us7 F
 have b: ∀ P:F[X],P≠0→φ P≠0:=fun P hp=>
  (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr hp
 have ip (a:F[X]):(infinity F).ord (φ a)=-(a.natDegree:ℤ):=
  congrArg Neg.neg (spatialDegree_algebraMap a)
 have h (x:F) (a:F[X]):(finite x).ord (φ a)=(a.rootMultiplicity x:ℤ):=
  ord_algebraMap x a
 let u:=φ J/φ e;let A:=φ ((J*e).derivative);have y:A≠0:=b _ n;have un:u≠0:=div_ne_zero (b J k) (b e j);obtain ⟨du,ns⟩:=N.u8P J e (b e j) n;obtain ⟨s,hs⟩:=u1z (u4r ukv ns) (u/f);have o:g s u≠0:=by rw[<- hs];exact div_ne_zero un m
 let P:=(8*Z+Y)/(4*H)
 have hp:2*(e.natDegree:ℤ)<=P:=by
  apply (Int.le_ediv_iff_mul_le (by omega:0<4*H)).mpr
  rw[hz];linarith
 have q (i:ℕ):((e*hasseDeriv i J+J*hasseDeriv i e).natDegree:ℤ)<=P:=by
  apply (Int.le_ediv_iff_mul_le (by omega:0<4*H)).mpr
  rw[mul_comm];exact cap i
 have l:P*(4*H)<=8*Z+Y:=
  (Int.le_ediv_iff_mul_le (by omega:0<4*H)).mp (le_refl P)
 by_cases z:jet45 s u A=0
 .exact Or.inl ⟨s,hs.symm,z⟩
 refine Or.inr ⟨jet45 s u A,z,?_,?_⟩
 .have q1:=N.uCMH (infinity F) ukv ip s J e
   (b J k) (b e j) o P hp deg q
  have c: -21*P+3*min 0 ((infinity F).ord (u/g s u)-4*(infinity F).ord u)
    <=-spatialDegree (jet45 s u A):=q1.resolve_left z
  have uf:u/g s u=f:=by rw[<-hs];exact div_div_cancel₀ un
  have us:(infinity F).ord u=-(J.natDegree:ℤ)+(e.natDegree:ℤ):=by
   unfold u;rw[(infinity F).div (b J k) (b e j),ip,ip];omega
  rw[uf,us] at c
  change -21*P+3*min 0 (-spatialDegree f-4*(-(J.natDegree:ℤ)+(e.natDegree:ℤ)))
   <=-spatialDegree (jet45 s u A) at c
  rcases le_total (0:ℤ) (-spatialDegree f-4*(-(J.natDegree:ℤ)+(e.natDegree:ℤ))) with v|v
  .rw[min_eq_left v] at c
   linarith only[mul_le_mul_of_nonneg_left c p.le,l,
    le_max_left (0:ℤ) (H*(spatialDegree f-4*((J.natDegree:ℤ)-(e.natDegree:ℤ))))]
  .rw[min_eq_right v] at c
   linarith only[mul_le_mul_of_nonneg_left c p.le,l,
    le_max_right (0:ℤ) (H*(spatialDegree f-4*((J.natDegree:ℤ)-(e.natDegree:ℤ))))]
 .intro x
  rw[<-h x J,<-h x e]
  exact N.uCDW (finite x) ukv x (h x)
   s J e (b J k) (b e j) y du ns o (fun t=> by rw[h];rw[h] at t;exact r x t)
   f m w hs.symm z
end
end ProximityPrize.SubmissionBinaryLower.FifthJet
end
end UnitGroupOfJINative45
section UnitPriceFacts50
namespace ProximityPrize.SubmissionBinaryLower.ube
set_option maxHeartbeats 1800000
variable {K r w e v i a H G c L X b:ℤ}
lemma uy9 (h:0<=e/\e<=1)(j:0<=i)(k:0<=v/\i+v<=1)(f:0<=b)(g:b<=i)(l:i+v<=e)(c:v=1->a=1) :
 (v=1/\a=1/\e=1/\i=0/\b=0)\/(v=0/\e=1/\i=1/\b=1) \/
 (v=0/\e=1/\i=1/\b=0)\/(v=0/\e=1/\i=0/\b=0)\/(v=0/\e=0/\i=0/\b=0):=by
 by_cases d:v=1
 .have:=c d
  lia
 lia
lemma numA4 (b:0<=a):a=0\/a=1\/a=2\/a=3\/4<=a:=by omega
lemma numA7 (b:0<=a):a=0\/a=1\/a=2\/a=3\/a=4\/a=5\/a=6\/7<=a:=by omega
lemma u7u (q:Point6435 K r w e v i a H G c L X)(k:w<=r+i)(d:e=1->w< r)(j:w<0 -> -w<=K)(b:v=1->e=0/\2<=r/\w<=0/\(w<0->1-w<=K)) :
 (e+2*v<=r)/\(e+2*v-i<=r-w)/\(2*v-i<=K)/\(-i<=K+w):=by
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩;have f:e+2*v<=r:=by clear*-hr hp he hv b hi;by_cases h:v=1<;>omega
  have g:e+2*v-i<=r-w:=by clear*-hi hv k b d he;by_cases h:v=1<;>omega
  have l:2*v-i<=K:=by clear*-hi hK hv hv1 b;omega
  have m:-i<=K+w:=by clear*-hi hK j;omega
  exact ⟨f,g,l,m⟩
lemma u0t (q:Point6435 K r w e v i a H G c L X)(k:0<=b)(m:b<=i)(n:4*v-3*i+b<=2*K-w)(d:16∣H)(f:H<=G)(g:w<=r)(j:2*G-i<=r\/2*G+a<=w+r) :
 (v<=a)/\(e<=2*K-w+4*i-4*v-b+r-w)/\(G<=r)/\(H+e<=r):=by
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  have o:v<=a:=by
   clear*-hv hi ha hv1
   by_cases v1:v=1
   .have:=(hv1 v1).1
    omega
   omega
  have h:e<=2*K-w+4*i-4*v-b+r-w:=by
   clear*-g he n hp hi k m
   by_cases p:i=0<;>lia
  have rG:G<=r:=by clear*-g j ha f hH hi hv;omega
  have s:H+e<=r:=by
   clear*-d hp he f rG;obtain ⟨l,hl⟩:=d;omega
  exact ⟨o,h,rG,s⟩
lemma u2X (q:Point6435 K r w e v i a H G c L X)(k:i=1->e=1)(g:3*w<=2*r+3*i-4*v)(h:16∣H/\(v=1->2<=r/\e=1)) :
 (e<=r)/\(i<=r)/\(2*v<=r)/\(r=1->w<=i):=by
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩;have b:e<=r:=by clear*-he hr hp;omega
  have d:i<=r:=by clear*-hv hi hr b k;omega
  have f:2*v<=r:=by clear*-hv hi hr h;omega
  have j:r=1->w<=i:=by clear*-g hv;omega
  exact ⟨b,d,f,j⟩
lemma u0u (q:Point6435 K r w e v i a H G c L X)(t:0<=b)(x:b<=i)(so:4*v-3*i+b<=2*K-w)(d:i=1->e=1)(m:v=1->e=1)(g:w=2*G+a-r)(aa:w<=2*r+i-4*v)(h5:5*w<=4*G+4*r-2*e+5*i+2)(s y:ℤ)(se:s=2*K-w+3*i-4*v-b)(ye:y=3*r-2*G) :
 (0<=s)/\(a-i+4*v<=y)/\(5*a+2*e-5*i-2<=3*y)/\((y-e)%2=0)/\(3*(a-i)+e<=2*y)/\(e+b<=s+a+i)/\(v=1->a=1)/\((s-e-a-i-b)%2=0)/\((y+2*G)%3=0)/\(i+v<=e):=by
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩;subst s y;let s:=2*K-w+3*i-4*v-b;let y:=3*r-2*G;have f:0<=s:=by unfold s;linarith
  have k:a-i+4*v<=y:=by unfold y;linarith
  have j:5*a+2*e-5*i-2<=3*y:=by unfold y;linarith
  have l:(y-e)%2=0:=by unfold y;clear*-hp;omega
  have o:3*(a-i)+e<=2*y:=by
   clear*-l k j ha hi hv he d
   clear_value y
   by_cases h:i=1
   .have:=d h
    have av:a=0\/a=1\/a=2\/a=3\/4<=a:=by omega
    rcases av with av|av|av|av|av<;>lia
   have iz:i=0:=by omega
   omega
  have n:e+b<=s+a+i:=by
   have p:(s-e-a-i-b)%2=0:=by unfold s;clear*-g hp;lia
   clear*-p f ha hi hv he t x
   clear_value s
   omega
  have va:v=1->a=1:=fun h=>(hv1 h).1
  have sy:(s-e-a-i-b)%2=0:=by unfold s;clear*-g hp;omega
  have yi:(y+2*G)%3=0:=by unfold y;omega
  have z:i+v<=e:=by
   clear*-he hi hv d m
   by_cases vv:v=1
   .have:=m vv;omega
   by_cases ii:i=1
   .have:=d ii;omega
   omega
  exact ⟨f,k,j,l,o,n,va,sy,yi,z⟩
