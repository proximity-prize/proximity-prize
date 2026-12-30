import ProximityPrize.SubmissionBinaryLower.GroupOfAlphaWallRows6436
import Mathlib.Tactic.Linarith
set_option Elab.async false
set_option linter.all false
section UnitGroupOfAlphaCost39
section
namespace ProximityPrize.SubmissionBinaryLower.FifthJet
set_option maxHeartbeats 1500000
noncomputable section
namespace ABt
variable {F:Type*} [Field F] [CharP F 2]
variable (p:AZk F) (s:Coeff F) (u:F)
def D1k (m b ν T:ℤ):Prop:=
 -2≤T∧(m=0→b=0→0≤T)∧
 (m=1→(b=4→ -1≤T)∧(b=5→1≤T)∧
  (b=0→(2≤ν→0≤T)∧(4≤ν→3≤T)))
theorem M5H {A f:F} (hu:u≠0) (us:p.ord u=1) (hg:g s u≠0)
  (hn:A≠0) (az:p.ord A=0) (fn:f≠0) (fp:f+1≠0)
  (hf:g s u=u/f) (FyE:alt s u=0) (tw:t2 s u A≠0):
  D1k 1 (p.ord f) (p.ord (f+1)) (p.ord (t2 s u A)):=by
 have go:p.ord (g s u)=1-p.ord f:=by rw[hf,p.div hu fn,us]
 have KX {n:ℤ} (ha:p.lb (g2 s u) n):
   n-(1-p.ord f)≤p.ord (t2 s u A):=by
  have z:=(((p.Aze hn 3).mul ha).div hg).resolve_left tw
  unfold t2
  omega
 have z1:p.lb u 1:=Or.inr us.ge
 have z2:=p.Aze hu 2
 have z3:=p.Aze hu 3
 have z4:=p.Aze hu 4
 have simple {n:ℤ} (lo: -4≤n) (glo:p.lb (g s u) n):
   p.lb (c1 s u) (-4)∧p.lb (c2 s u) (-4)∧p.lb (c3 s u) (-4):=by
  obtain ⟨_,b,c,d,_,t,i,j⟩:=p.uqY s u hu (Or.inl us) n glo
  have b0:=AZG p (b:=0) b (by omega)
  have c0':=AZG p (b:=0) c (by omega)
  have d0:=AZG p (b:=0) d (by omega)
  have t0:=AZG p (b:= -8) t (by omega)
  have i0:=AZG p (b:= -8) i (by omega)
  have j0:=AZG p (b:= -8) j (by omega)
  exact ⟨(b0.weaken (by omega)).add ((z4.mul t0).weaken (by omega)),
   (c0'.weaken (by omega)).add ((z4.mul i0).weaken (by omega)),
   (d0.weaken (by omega)).add ((z4.mul j0).weaken (by omega))⟩
 refine ⟨?_,fun h=>by omega,fun _=>⟨?_,?_,?_⟩⟩
 ·obtain ⟨_,_,c,d,_,_,i,j⟩:=p.uqY s u hu (Or.inl us) (1-p.ord f) (Or.inr go.ge)
  have ch:p.lb (c2 s u) (1-p.ord f-2):=(c.weaken (by omega)).add ((z4.mul i).weaken (by omega))
  have dh:p.lb (c3 s u) (1-p.ord f-3):=(d.weaken (by omega)).add ((z4.mul j).weaken (by omega))
  have:=KX (ch.add ((z1.mul dh).weaken (by omega)))
  omega
 ·intro h
  obtain ⟨_,c,d⟩:=simple (n:=-4) (by omega) (Or.inr (by omega))
  have:=KX (c.add ((z1.mul d).weaken (by omega)))
  omega
 ·intro h
  obtain ⟨b,c,d⟩:=simple (n:=-4) (by omega) (Or.inr (by omega))
  have eq:g s u*c2 s u=u^4*(c3 s u)^2+
    (u*c1 s u+u^2*c2 s u+u^3*c3 s u)*c2 s u:=by
   unfold g
   unfold alt at FyE
   linear_combination FyE-CharTwo.two_eq_zero (R:=F)*(u^4*(c3 s u)^2)
  have hi:p.lb (g s u*c2 s u) (-7):=by
   rw[eq]
   have tt:=((z1.mul b).add ((z2.mul c).weaken (by omega))).add
    ((z3.mul d).weaken (by omega))
   exact ((z4.mul (d.AEK 2 (by decide))).weaken (by omega)).add
    ((tt.mul c).weaken (by omega))
  have ch:p.lb (c2 s u) (-3):=by
   have hh:=hi.div hg
   rw[mul_div_cancel_left₀ _ hg] at hh
   exact hh.weaken (by omega)
  have:=KX (ch.add ((z1.mul d).weaken (by omega)))
  omega
 ·intro h
  have hν:p.lb (g (A8O s) u) (1+p.ord (f+1)):=by
   rw[C6b,show g s u+u=u*(f+1)/f by rw[hf];field_simp;ring]
   right
   rw[p.div (mul_ne_zero hu fp) fn,p.mul hu fp,us,h];omega
  obtain ⟨_,_,c,d,_,_,i,j⟩:=p.uqY (A8O s) u hu (Or.inl us) _ hν
  simp only[A8O] at c d i j
  constructor
  ·intro nr
   have ch:p.lb (c2 s u) 4:=((AZG p (b:=8) c (by omega)).weaken (by omega)).add
    ((z4.mul (AZG p (b:=0) i (by omega))).weaken (by omega))
   have dh:p.lb (c3 s u) 0:=(AZG p (b:=0) d (by omega)).add
    ((z4.mul (AZG p (b:=0) j (by omega))).weaken (by omega))
   have:=KX ((ch.weaken (m:=1) (by omega)).add ((z1.mul dh).weaken (by omega)))
   omega
  ·intro nr
   have ch:p.lb (c2 s u) 4:=((AZG p (b:=8) c (by omega)).weaken (by omega)).add
    ((z4.mul (AZG p (b:=0) i (by omega))).weaken (by omega))
   have dh:p.lb (c3 s u) 4:=((AZG p (b:=8) d (by omega)).weaken (by omega)).add
    ((z4.mul (AZG p (b:=0) j (by omega))).weaken (by omega))
   have:=KX (ch.add ((z1.mul dh).weaken (by omega)))
   omega
end ABt
end
section
open Polynomial ubQ
noncomputable section
namespace ABt
variable {F:Type*} [Field F] [CharP F 2]
variable (s:Coeff F) (u:F) (d:AEP F) (J e:F) (p:AZk F)
theorem SKE {t:F} (hc:B85 d t) (ht:t≠0) (htv:p.ord t= -1)
  (hu:e*u=J) (un:u≠0) (hg:g s u≠0) (u0:p.ord u≤0) {P z:ℤ}
  (hz:2*z≤P) (z0:0≤z) (den:p.lb e (-z))
  (a:p.lb (e*d.d1 J+J*d.d1 e) (-P)) (b:p.lb (e*d.d2 J+J*d.d2 e) (-P))
  (c:p.lb (e*d.d3 J+J*d.d3 e) (-P)) (r:p.lb (e*d.d4 J+J*d.d4 e) (-P)):
  let A:=e*d.d1 J+J*d.d1 e
  p.lb (t2 s u A) (-3*P):=by
 obtain ⟨e1,e2,e3,_⟩:=p.Brb d hc ht (Or.inr htv) e (-z) den
 obtain ⟨B,C,D⟩:=p.DZs d den (e1.weaken (by omega)) (e2.weaken (by omega))
  (e3.weaken (by omega)) a b c r
 have g0:p.lb (g s u) (p.ord (g s u)):=Or.inr (le_refl _)
 obtain ⟨g1',g2',g3',g4'⟩:=p.Brb d hc ht (Or.inr htv) _ _ g0
 obtain ⟨q1,q2,q3,q4⟩:=B03 s u d J e p hu hg a B C D den g1' g2' g3' g4'
  (BVu:= -P) (BLa:= -3*P) (BUM:= -4*P) (BZh:= -7*P) (by omega)
 exact q2
end ABt
namespace Native
open ABt
variable {F:Type*} [Field F] [CharP F 2]
local notation "E" => FractionRing F[X]
local notation "φ" => algebraMap F[X] E
variable {d:AEP (FractionRing F[X])}
variable (N:Native (F:=F) d)
include N
theorem G2f (p:AZk E)
  (src:∀ v:E,∃ a b:E,v=a^2+φ X*b^2)
  (infty:∀ a:F[X],p.ord (φ a)= -(a.natDegree:ℤ))
  (s:Coeff E) (J e:F[X]) (hJ:φ J≠0) (he:φ e≠0)
  (hg:g s (φ J/φ e)≠0) (P:ℤ)
  (hz:2*(e.natDegree:ℤ)≤P) (deg:e.natDegree≤J.natDegree)
  (Kw:∀ i:ℕ,((e*hasseDeriv i J+J*hasseDeriv i e).natDegree:ℤ)≤P):
  let A:=φ ((J*e).derivative)
  let u:=φ J/φ e
  p.lb (t2 s u A) (-3*P):=by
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
 apply SKE s (φ J/φ e) d (φ J) (φ e) p (N.u9J src) xn xt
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
theorem MxT (p:AZk E)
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
  alt s u=0→t2 s u A≠0→D1k m (p.ord f) (p.ord (f+1)) (p.ord (t2 s u A)):=by
 dsimp only
 intro ah tw
 by_cases hm:p.ord (φ J)=1
 ·obtain ⟨av,us,_⟩:=(N.uye p src x BbG s J e hJ he ha hg).2.2.2.2.2.2 hm (WU hm)
  rw[hm]
  exact M5H p s (φ J/φ e) (div_ne_zero hJ he) us hg ha av fn fp hf ah tw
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
 let u:=φ J/φ e
 have gv:p.lb (g s u) (p.ord (g s u)):=Or.inr (le_refl _)
 have a0:=regular ((J*e).derivative)
 have K2:p.lb (φ e) (p.ord (φ e)):=Or.inr (le_refl _)
 have z0:=regular e
 obtain ⟨a1,a2,a3,a4⟩:=p.Brb d (N.ulb src x) xn (Or.inl xt) _ _ gv
 have hu:φ e*u=φ J:=mul_div_cancel₀ _ he
 rw[←N.Brc] at tw ⊢
 obtain ⟨_,Gbh,_,_⟩:=B03 s u d (φ J) (φ e) p hu hg az b c r K2 a1 a2 a3 a4
  (BVu:= -1) (BLa:= -2) (BUM:= -3) (BZh:= -4) (by omega)
 refine ⟨Gbh.resolve_left tw,?_,fun h=>False.elim (hm h)⟩
 intro hz hf0
 by_cases hp:1≤p.ord (φ e)
 ·obtain ⟨_,Qw,_,_⟩:=B03 s u d (φ J) (φ e) p hu hg az b c r K2 a1 a2 a3 a4
   (BVu:= -1) (BLa:=0) (BUM:= -3) (BZh:= -4) (by omega)
  exact Qw.resolve_left tw
 have gh:p.ord (g s u)=0:=by
  unfold u
  rw[hf,p.div (div_ne_zero hJ he) fn,p.div hJ he]
  omega
 obtain ⟨r1,r2,r3,r4⟩:=p.umY d (N.ulb src x) xn xt (g s u)
  (Or.inr gh.ge)
 obtain ⟨_,reg,_,_⟩:=B03 s u d (φ J) (φ e) p hu hg az b c r K2 r1 r2 r3 r4
  (BVu:=0) (BLa:=0) (BUM:=0) (BZh:=0) (by omega)
 exact reg.resolve_left tw
end Native
end
end
noncomputable section
namespace ABt
variable {F:Type*} [Field F] [CharP F 2]
variable (s:Coeff F) (u A:F)
theorem SlK (hu:u≠0) (hg:g s u≠0) (hr:g (A8O s) u≠0):
  let r:=A8O s
  let ratio:=g r u/g s u
  Aya s u A=(A^2*(t3 r u A)^2+t2 r u A*t4 r u A+
   t2 r u A*A^3*(A/u)^4)*ratio^2∧
  BHN s u A=BHN r u A*ratio^2:=by
 dsimp only
 constructor
 ·unfold Aya raw t2 t3 t4
  rw[HaM,← C6b]
  change A^10*(u^4*(g3 (A8O s) u)^2+
   g2 (A8O s) u*(g (A8O s) u+u^4*g4 (A8O s) u))/
   (u^4*g s u^2)=_
  field_simp
  ring
 ·unfold BHN
  change A^6*alt (A8O s) u/(u^2*g s u^2)=_
  field_simp
variable (d:AEP F) (J e:F) (p:AZk F)
theorem SRb {t:F} (hc:B85 d t) (ht:t≠0) (htv:p.ord t=1)
  (hu:e*u=J) (un:u≠0) (hg:g s u≠0)
  {f:F} (hf:u/g s u=f) (hp:f+1≠0)
  {m z:ℤ} (hm:2≤m) (hz:0≤z) (eo:p.ord e=z) (uo:p.ord u=m-z)
  (am:m-1≤p.ord (e*d.d1 J+J*d.d1 e))
  (b:p.lb (Bzm d J e) 0) (c:p.lb (CUH d J e) 0) (r:p.lb (DAS d J e) 0):
  let A:=e*d.d1 J+J*d.d1 e
  p.lb (Aya s u A) (2*p.ord (f+1)-2+6*z)∧
  p.lb (BHN s u A) (2*p.ord (f+1)-2):=by
 let A:=e*d.d1 J+J*d.d1 e
 let w:=A8O s
 have ratio:g w u/g s u=f+1:=by rw[C6b,add_div,div_self hg,hf,add_comm]
 have hw:g w u≠0:=by
  intro hn
  rw[hn,zero_div] at ratio
  exact hp ratio.symm
 have ac:p.lb A (m-1):=Or.inr am
 have l:p.lb (A/u) (z-1):=(ac.div un).weaken (by omega)
 have den:p.lb e z:=Or.inr eo.ge
 have gv:p.lb (g w u) (p.ord (g w u)):=Or.inr (le_refl _)
 obtain ⟨a1,a2,a3,a4⟩:=p.Brb d hc ht (Or.inl htv) _ _ gv
 obtain ⟨q1,q2,q3,q4⟩:=B03 w u d J e p hu hw ac b c r den a1 a2 a3 a4
  (BVu:= -1) (BLa:=3*z-1) (BUM:=4*z-2) (BZh:=5*z-1) (by omega)
 have hψ:p.lb (A^2*(t3 w u A)^2+t2 w u A*t4 w u A+
   t2 w u A*A^3*(A/u)^4) (6*z-2):=
  ((((ac.AEK 2 (by decide)).mul (q3.AEK 2 (by decide))).weaken (by omega)).add
   ((q2.mul q4).weaken (by omega))).add
   (((q2.mul (ac.AEK 3 (by decide))).mul (l.AEK 4 (by decide))).weaken (by omega))
 have fv:p.lb (u/g w u) (p.ord (u/g w u)):=Or.inr (le_refl _)
 have ha:=(u2W w u A p un hw ac l fv q1 q2 q3 q4
  (v:=min 0 (p.ord (u/g w u))-2) (w:= -2) (by omega)).2
 have Bur:p.lb (g w u/g s u) (p.ord (f+1)):=Or.inr (by rw[ratio])
 obtain ⟨x,y⟩:=SlK s u A un hg hw
 change p.lb (Aya s u A) _∧p.lb (BHN s u A) _
 rw[x,y]
 have hs:=Bur.AEK 2 (by decide)
 exact ⟨(hψ.mul hs).weaken (by omega),(ha.mul hs).weaken (by omega)⟩
end ABt
namespace ABt
variable {F:Type*} [Field F] [CharP F 2]
variable (p:AZk F) (s:Coeff F) (u:F)
def H99 (m b ν T:ℤ):Prop:=
 -2≤T∧(m=0→b=0→0≤T)∧
 (m=1→(b=4→ -1≤T)∧(b=5→0≤T)∧
  (b=0→(2≤ν→0≤T)∧(3≤ν→3≤T)))
theorem Slf {A f:F} (hu:u≠0) (us:p.ord u=1) (hg:g s u≠0)
  (hn:A≠0) (az:p.ord A=0) (fn:f≠0) (fp:f+1≠0)
  (hf:g s u=u/f) (tw:t2 s u A≠0):
  H99 1 (p.ord f) (p.ord (f+1)) (p.ord (t2 s u A)):=by
 have go:p.ord (g s u)=1-p.ord f:=by rw[hf,p.div hu fn,us]
 have KX {n:ℤ} (ha:p.lb (g2 s u) n):
   n-(1-p.ord f)≤p.ord (t2 s u A):=by
  have z:=(((p.Aze hn 3).mul ha).div hg).resolve_left tw
  unfold t2
  omega
 have z1:p.lb u 1:=Or.inr us.ge
 have z2:=p.Aze hu 2
 have z3:=p.Aze hu 3
 have z4:=p.Aze hu 4
 have simple {n:ℤ} (lo: -4≤n) (glo:p.lb (g s u) n):
   p.lb (c1 s u) (-4)∧p.lb (c2 s u) (-4)∧p.lb (c3 s u) (-4):=by
  obtain ⟨_,b,c,d,_,t,i,j⟩:=p.uqY s u hu (Or.inl us) n glo
  have b0:=AZG p (b:=0) b (by omega)
  have c0':=AZG p (b:=0) c (by omega)
  have d0:=AZG p (b:=0) d (by omega)
  have t0:=AZG p (b:= -8) t (by omega)
  have i0:=AZG p (b:= -8) i (by omega)
  have j0:=AZG p (b:= -8) j (by omega)
  exact ⟨(b0.weaken (by omega)).add ((z4.mul t0).weaken (by omega)),
   (c0'.weaken (by omega)).add ((z4.mul i0).weaken (by omega)),
   (d0.weaken (by omega)).add ((z4.mul j0).weaken (by omega))⟩
 refine ⟨?_,fun h=>by omega,fun _=>⟨?_,?_,?_⟩⟩
 ·obtain ⟨_,_,c,d,_,_,i,j⟩:=p.uqY s u hu (Or.inl us) (1-p.ord f) (Or.inr go.ge)
  have ch:p.lb (c2 s u) (1-p.ord f-2):=(c.weaken (by omega)).add ((z4.mul i).weaken (by omega))
  have dh:p.lb (c3 s u) (1-p.ord f-3):=(d.weaken (by omega)).add ((z4.mul j).weaken (by omega))
  have:=KX (ch.add ((z1.mul dh).weaken (by omega)))
  omega
 ·intro h
  obtain ⟨_,c,d⟩:=simple (n:=-4) (by omega) (Or.inr (by omega))
  have:=KX (c.add ((z1.mul d).weaken (by omega)))
  omega
 ·intro h
  obtain ⟨_,c,d⟩:=simple (n:=-4) (by omega) (Or.inr (by omega))
  have:=KX (c.add ((z1.mul d).weaken (by omega)))
  omega
 ·intro h
  have hν:p.lb (g (A8O s) u) (1+p.ord (f+1)):=by
   rw[C6b,show g s u+u=u*(f+1)/f by rw[hf];field_simp;ring]
   right
   rw[p.div (mul_ne_zero hu fp) fn,p.mul hu fp,us,h];omega
  obtain ⟨_,_,c,d,_,_,i,j⟩:=p.uqY (A8O s) u hu (Or.inl us) _ hν
  simp only[A8O] at c d i j
  constructor
  ·intro nr
   have ch:p.lb (c2 s u) 4:=((AZG p (b:=8) c (by omega)).weaken (by omega)).add
    ((z4.mul (AZG p (b:=0) i (by omega))).weaken (by omega))
   have dh:p.lb (c3 s u) 0:=(AZG p (b:=0) d (by omega)).add
    ((z4.mul (AZG p (b:=0) j (by omega))).weaken (by omega))
   have:=KX ((ch.weaken (m:=1) (by omega)).add ((z1.mul dh).weaken (by omega)))
   omega
  ·intro nr
   have ch:p.lb (c2 s u) 4:=((AZG p (b:=8) c (by omega)).weaken (by omega)).add
    ((z4.mul (AZG p (b:=0) i (by omega))).weaken (by omega))
   have dh:p.lb (c3 s u) 4:=((AZG p (b:=8) d (by omega)).weaken (by omega)).add
    ((z4.mul (AZG p (b:=0) j (by omega))).weaken (by omega))
   have:=KX (ch.add ((z1.mul dh).weaken (by omega)))
   omega
def upE (d:ABt) (m b ν T:ℤ):Prop:=
 match d with
 | .WV=>ABt.Local .WV m b ν T∧(2≤m→0<ν→2*ν-2≤T)
 | .aux=>∃ a c:ℤ,T=a+c∧ABt.Local .aux m b ν a∧
    (2≤m→0<ν→2*ν-2≤a)∧H99 m b ν c
 | .skip=>ABt.Local .skip m b ν T
theorem upE.forget {k:ABt} {m b ν T:ℤ}
  (h:upE k m b ν T):upE k m b 0 T:=by
 cases k
 ·exact ⟨ABt.Local.forget h.1,fun _ n=>by omega⟩
 ·obtain ⟨a,c,w,x,_,y⟩:=h
  refine ⟨a,c,w,ABt.Local.forget x,fun _ n=>by omega,y.1,y.2.1,?_⟩
  exact fun m1=>⟨(y.2.2 m1).1,(y.2.2 m1).2.1,fun _=>by omega⟩
 ·exact ABt.Local.forget (k:=.skip) (m:=m) (b:=b) (ν:=ν) (T:=T) h
def umu (d:ABt) (Z Y δ:ℤ):ℤ:=
 match d with
 | .WV=>28*Z+5*Y+2*max 0 δ
 | .aux=>36*Z+5*Y
 | .skip=>0
end ABt
open Polynomial ubQ
namespace Native
open ABt
variable {F:Type*} [Field F] [CharP F 2]
local notation "E" => FractionRing F[X]
local notation "φ" => algebraMap F[X] E
variable {d:AEP (FractionRing F[X])}
variable (N:Native (F:=F) d)
include N
theorem JnA (p:AZk E)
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
  t2 s u A≠0→H99 m (p.ord f) (p.ord (f+1)) (p.ord (t2 s u A)):=by
 dsimp only
 intro tw
 by_cases hm:p.ord (φ J)=1
 ·obtain ⟨av,us,_⟩:=(N.uye p src x BbG s J e hJ he ha hg).2.2.2.2.2.2 hm (WU hm)
  rw[hm]
  exact Slf p s (φ J/φ e) (div_ne_zero hJ he) us hg ha av fn fp hf tw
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
 let u:=φ J/φ e
 have gv:p.lb (g s u) (p.ord (g s u)):=Or.inr (le_refl _)
 have a0:=regular ((J*e).derivative)
 have K2:p.lb (φ e) (p.ord (φ e)):=Or.inr (le_refl _)
 have z0:=regular e
 obtain ⟨a1,a2,a3,a4⟩:=p.Brb d (N.ulb src x) xn (Or.inl xt) _ _ gv
 have hu:φ e*u=φ J:=mul_div_cancel₀ _ he
 rw[←N.Brc] at tw ⊢
 obtain ⟨_,Gbh,_,_⟩:=B03 s u d (φ J) (φ e) p hu hg az b c r K2 a1 a2 a3 a4
  (BVu:= -1) (BLa:= -2) (BUM:= -3) (BZh:= -4) (by omega)
 refine ⟨Gbh.resolve_left tw,?_,fun h=>False.elim (hm h)⟩
 intro hz hf0
 by_cases hp:1≤p.ord (φ e)
 ·obtain ⟨_,Qw,_,_⟩:=B03 s u d (φ J) (φ e) p hu hg az b c r K2 a1 a2 a3 a4
   (BVu:= -1) (BLa:=0) (BUM:= -3) (BZh:= -4) (by omega)
  exact Qw.resolve_left tw
 have gh:p.ord (g s u)=0:=by
  unfold u
  rw[hf,p.div (div_ne_zero hJ he) fn,p.div hJ he]
  omega
 obtain ⟨r1,r2,r3,r4⟩:=p.umY d (N.ulb src x) xn xt (g s u)
  (Or.inr gh.ge)
 obtain ⟨_,reg,_,_⟩:=B03 s u d (φ J) (φ e) p hu hg az b c r K2 r1 r2 r3 r4
  (BVu:=0) (BLa:=0) (BUM:=0) (BZh:=0) (by omega)
 exact reg.resolve_left tw
theorem Jm9 (p:AZk E)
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
  2≤m→p.lb (Aya s u A) (2*p.ord (f+1)-2+6*p.ord (φ e))∧
   p.lb (BHN s u A) (2*p.ord (f+1)-2):=by
 dsimp only
 intro hm
 clear du ns WU fn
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
 have hh:=SRb s (φ J/φ e) d (φ J) (φ e) p (N.ulb src x) xn xt
  (mul_div_cancel₀ _ he) (div_ne_zero hJ he) hg fh fp hm z0 rfl
  (p.div hJ he) am (b.weaken (by decide)) (c.weaken (by decide)) (r.weaken (by decide))
 rw[N.Brc] at hh
 exact hh
end Native
end
end ProximityPrize.SubmissionBinaryLower.FifthJet
end
section
section
set_option maxHeartbeats 650000
namespace ProximityPrize.SubmissionBinaryLower.ube
structure AtH (K r w e v i a H G c L X:ℤ):Prop where
 hH:16≤H
 hc:0≤c
 hL: -H≤L
 hX: -2*H≤X
 he:0≤e∧e≤1
 hi:0≤ i
 hv:0≤v∧i+v≤1
 hr:0≤r
 ha:0≤a
 hK: -i≤K
 hs:2*w-r-6*i≤4*K
 hv1:v=1→a=1∧w+4≤2*K∧1≤r
 he1:i=0→e≤r
 hp:(r-e)%2=0
variable {K r w e v i a H G c L X:ℤ}
def ux4 (K r w e v i G c L X:ℤ):=
 104*K+95*r-57*w-54*G-38*e+15*c+6*L+10*X+260*i-260*v
theorem AtH.zero (q:AtH K r w e v i a H 0 c L X) (z:ℤ)
  (hz:0≤z) (hw:w≤r+i) (hn:w<0→ -w≤K)
  (hv3:v=1→2≤r∧w≤0∧(w<0→1-w≤K))
  (Bmh:(0≤K-r+w∧ -104*(K-r+w)≤6*L+10*X)∨
   (4*(K-r+w)≤ -H∧64*(K-r+w)≤6*L+10*X+10*z)):
  0≤ux4 K r w e v i 0 c L X+10*z:=by
 unfold ux4
 rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
 rcases Bmh with h|h<;>by_cases h3:v=1
 ·obtain ⟨h1,h2,_⟩:=hv3 h3
  lia
 ·by_cases h0:i=0
  ·have:=he1 h0
   lia
  omega
 ·obtain ⟨h1,h2,h3n⟩:=hv3 h3
  have:=hv1 h3
  by_cases hw0:w<0
  ·have:=h3n hw0
   lia
  omega
 ·by_cases hw0:w<0
  ·have:=hn hw0
   lia
  omega
theorem AtH.X4 (q:AtH K r w e v i a H G c L X)
  (hG:H≤G) (hw:w≤r)
  (ATR:2*G-i≤r∨(2*G+a≤w+r∧(w≤2*K+3*i∨2*w≤r+2*i))):
  0≤ux4 K r w e v i G c L X:=by
 unfold ux4
 rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
 by_cases h3:v=1
 ·have:=hv1 h3
  rcases ATR with h|h<;>lia
 rcases ATR with h|h<;>lia
theorem AtH.Wu (q:AtH K r w e v i a H G c L X)
  (hH2:H%2=0) (hG:G=H∨(2*H≤G∧2*G≤3*c)) (hkw:K=r-w)
  (hs3:3*w≤2*r+3*i-4*v) (hv3:v=1→2≤r)
  (hL0:0≤L) (hX0: -H≤X)
  (hN:∃ M:ℤ,(4*(a+2*G-w-r)≤M∨4*G-2*(r+i)≤M)∧
   M-H≤L∧M-2*H≤X∧(2*H<M→2*H≤L∧H≤X)∧
   (3*H<M→4*H≤L∧3*H≤X)):
  0≤ux4 K r w e v i G c L X:=by
 unfold ux4
 rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
 obtain ⟨M,hM,hML,hMX,high2,B5P⟩:=hN
 rcases hG with h|h
 ·by_cases Qm:3*H≤4*r
  ·subst G;obtain ⟨he0,he2⟩:=he;obtain ⟨hv0,hiv⟩:=hv
   clear hM hML hMX high2 B5P hv3 hv1 he1 hp
   by_cases YF:H=16
   ·subst H
    by_cases hr12:r=12
    ·subst r;have K8:w≤8+i-2*v:=by clear * - hs3 hv0 hiv hi;omega
     linarith
    ·have K7:13≤r:=by clear * - Qm hr12;omega
     linarith
   ·have Qe:18≤H:=by clear * - hH hH2 YF;omega
    linarith
  by_cases mid:H-2≤2*r
  ·have:=high2 (by lia)
   lia
  have hm:2*r≤H-3:=by omega
  have:=B5P (by lia)
  by_cases h3:v=1
  ·have:=hv3 h3
   lia
  by_cases h0:i=0
  ·have:=he1 h0
   lia
  omega
 ·by_cases Qm:3*G≤5*r
  ·lia
  have low:4*G-2*(r+i)≤M:=by lia
  lia
theorem AtH.main (q:AtH K r w e v i a H G c L X)
  (hmc:G=H∨(G=2*H∧c=G)∨(3*H≤G∧2*G≤3*c))
  (hw:r<w) (hwr:w=2*G+a-r) (h2r:w≤2*r+i-4*v)
  (h2K:w-3*i≤2*K) (h5:5*w≤4*G+4*r-2*e+5*i+2)
  (A1z:i=0→w%2=1→w+1≤2*K)
  (ht:G=H→
   4*(K-r+w)≤3*H∨
   (4*(K-r+w)=4*H∧0≤L∧ -H≤X)∨
   (4*(K-r+w)=5*H∧0≤X)∨
   (4*(K-r+w)=6*H∧0≤L)∨
   7*H≤4*(K-r+w)):
  0≤ux4 K r w e v i G c L X:=by
 unfold ux4
 rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
 let s:=2*K-w+3*i-4*v
 let z:=3*r-2*G
 have hS:0≤s:=by
  unfold s
  by_cases hv':v=1
  ·have:=hv1 hv'
   lia
  omega
 have BVC:38*e≤72*s+55*a+44*i+28*v:=by
  have D7M:(s-e-a-i)%2=0:=by unfold s;omega
  clear * - hS ha hi hv D7M he
  lia
 have hz1:a-i+4*v≤z:=by unfold z;linarith only[h2r,hwr]
 have hz2:5*a+2*e-5*i-2≤3*z:=by unfold z;linarith only[h5,hwr]
 have hz3:161*a+38*e-260*i+260*v≤120*z:=by
  have K6:(z-e)%2=0:=by unfold z;omega
  have va:v=1→a=1:=fun h=>(hv1 h).1
  clear * - hz1 hz2 K6 ha hi hv he va
  by_cases h3:v=1
  ·have:=va h3
   lia
  by_cases h3:3≤a
  ·linarith only[h3,hz2,hi,he.1,show v=0 by omega]
  have av:a=0∨a=1∨a=2:=by omega
  have ev:e=0∨e=1:=by lia
  have iv:i=0∨i=1:=by omega
  rcases av with av|av|av<;>rcases ev with ev|ev<;>rcases iv with iv|iv<;>lia
 have Clh:104*K+95*r-57*w-54*G-38*e+15*c+6*L+10*X+260*i-260*v=
   72*s+56*G-40*(K-r+w)+55*a+44*i+28*v-38*e+15*c+6*L+10*X:=by
  unfold s
  linarith only[hwr]
 have Csy:104*K+95*r-57*w-54*G-38*e+15*c+6*L+10*X+260*i-260*v=
   104*(K-r+w)+120*z-136*G-161*a-38*e+15*c+6*L+10*X+260*i-260*v:=by
  unfold z
  linarith only[hwr]
 unfold s at hS
 rcases hmc with gh|gh|gh
 ·rcases ht gh with b|⟨b,l,x⟩|⟨b,x⟩|⟨b,l⟩|b
  ·linarith only[Clh,BVC,gh,b,hL,hX,hc]
  ·linarith only[Clh,BVC,gh,b,l,x,hc,hH]
  ·linarith only[Clh,BVC,gh,b,hL,x,hc]
  ·linarith only[Csy,hz3,gh,b,l,hX,hc]
  ·linarith only[Csy,hz3,gh,b,hL,hX,hc,hH]
 ·linarith only[hS,hwr,h5,gh.1,gh.2,hH,hL,hX,he.2,hi,hv.2,ha]
 ·linarith only[hS,hwr,h5,gh.1,gh.2,hH,hL,hX,he.2,hi,hv.2,ha]
end ProximityPrize.SubmissionBinaryLower.ube
end
namespace ProximityPrize.SubmissionBinaryLower.ube
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 5000
inductive TFw where
 | low
 | high
 | A3R
end
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
end
section
set_option maxHeartbeats 800000
set_option maxRecDepth 5000
theorem upk {H G c:ℤ} (hH:16≤H) (hd:H∣G)
  (hc:c=G-H*((G/H)%2)) (hg:H≤G):
  G=H∨(G=2*H∧c=G)∨(G=3*H∧2*G≤3*c)∨(4*H≤G∧4*G≤5*c):=by
 obtain ⟨m,rfl⟩:=hd
 rw[Int.mul_ediv_cancel_left m (by omega:H≠0)] at hc
 have hp:1≤m:=by by_contra! h;nlinarith only[h,hg,hH]
 have types:m=1∨m=2∨m=3∨m=4∨5≤m:=by omega
 rcases types with rfl|rfl|rfl|rfl|hm
 ·left;ring
 ·norm_num at hc;right;left;omega
 ·norm_num at hc;right;right;left;omega
 ·norm_num at hc;right;right;right;omega
 have rem:m%2≤1:=by omega
 right;right;right
 constructor<;>nlinarith only[hH,hm,rem,hc]
end
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
theorem uve {H b L h t:ℤ} (hH:16≤H)
  (hb:H*b=4*t)
  (hL0:b%2=0→0≤L)
  (SX:4∣b→ -1≤h):
  (4*t≤9*H∨(4*t=10*H∧0≤L)∨11*H≤4*t)∧
  (4*t≤15*H∨(4*t=16*H∧0≤L∧ -H≤H*h)∨17*H≤4*t):=by
 constructor
 ·have K3:b≤9∨b=10∨11≤b:=by omega
  rcases K3 with low|rfl|high
  ·left;nlinarith only[hb,low,hH]
  ·exact .inr (.inl ⟨by linarith only[hb],hL0 (by decide)⟩)
  ·right;right;nlinarith only[hb,high,hH]
 ·have K3:b≤15∨b=16∨17≤b:=by omega
  rcases K3 with low|rfl|high
  ·left;nlinarith only[hb,low,hH]
  ·exact .inr (.inl ⟨by linarith only[hb],hL0 (by decide),
    by nlinarith only[hH,SX (by decide)]⟩)
  ·right;right;nlinarith only[hb,high,hH]
end
section
set_option maxHeartbeats 850000
set_option maxRecDepth 5000
end
section
theorem uqu {H b K r w L:ℤ} (pos:16≤H)
  (hb:H*b=4*(K-r+w)) (hL:b%2=0→0≤L):
  4*(K-r+w)≤H∨(4*(K-r+w)=2*H∧0≤L)∨3*H≤4*(K-r+w):=by
 rcases lt_trichotomy b 2 with l|m|g
 ·left
  rw[← hb]
  nlinarith only[pos,show b≤1 by omega]
 ·right
  left
  exact ⟨by rw[← hb,m,mul_comm],hL (by omega)⟩
 ·right
  right
  rw[← hb]
  nlinarith only[pos,show 3≤b by omega]
end
end ProximityPrize.SubmissionBinaryLower.ube
namespace ProximityPrize.SubmissionBinaryLower.ube.MY
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
section
structure Spec where
 low:ℤ
 penalty:ℤ
 zero:ℤ
 minus:ℤ
 one:ℤ
 BdK:ℤ
 CDK:ℤ
 Doh:ℤ
 FKb:ℤ
 FKc:ℤ
 FKd:ℤ
 FKe:ℤ
 FKf:ℤ
 FKg:ℤ
 FKh:ℤ
 D29:ℤ
 ADd:ℤ
 skip:Bool
 Dbw:ℤ
 DQa:ℤ
def FJz:Spec:=⟨-4,0,0,-4,-2,-4,-2,4,-4,0,-2,-2,-4,0,-2,-4,-2,false,-2,0⟩
def Etj:Spec:=⟨-2,0,0,-2,-2,2,2,2,2,0,-2,4,2,0,-2,-2,-2,false,2,0⟩
def Cxp:Spec:=⟨-6,1,0,-2,-3,-4,0,6,-6,-6,-6,-4,-2,0,-3,-6,-2,false,0,2⟩
def DPf:Spec:=⟨-6,0,-6,-4,-4,-2,0,15,-6,-6,-6,0,3,-2,-6,-6,-4,false,3,2⟩
def C6M:Spec:=⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,true,0,0⟩
structure Info (d:Spec) (m b ν y z:ℤ):Prop where
 floor:d.low+d.penalty*min 0 b≤y
 mult:2≤m→0≤b→d.ADd≤y
 plain:m=0→b=0→0≤y
 Qw:m=0→0<z→d.zero+d.penalty*min 0 b≤y
 left:m=0→b= -1→d.minus≤y
 right:m=0→b=1→d.one≤y
 n1:m=1→b=0→1≤ν→d.BdK≤y
 n2:m=1→b=0→2≤ν→d.CDK≤y
 n4:m=1→b=0→4≤ν→d.Doh≤y
 m0:m=1→b=0→d.FKb≤y
 m1:m=1→b=1→d.FKc≤y
 m2:m=1→b=2→d.FKd≤y
 m3:m=1→b=3→d.FKe≤y
 m4:m=1→b=4→d.FKf≤y
 m5:m=1→b=5→d.FKg≤y
 m6:m=1→b=6→d.FKh≤y∧d.skip=false
 m7:m=1→7≤b→d.D29≤y
 pos:d.penalty=0∨d.penalty=1
 mn:2≤m→b=0→0<ν→d.ADd+d.DQa*ν≤y
 n3:m=1→b=0→3≤ν→d.Dbw≤y
variable {m b ν y z l:ℤ}
theorem O84 (h:FifthJet.Local .e m b ν l y) (p:0<z→0≤y):Info FJz m b ν y z:=by
 refine ⟨?_,fun a _=>h.2.1 a,h.2.2.1,?_,fun _ _=>h.1,?_,fun _ _ _=>h.1,
  fun a=>(h.2.2.2.2 a).2.2.2.1,fun a=>(h.2.2.2.2 a).2.2.2.2,fun _ _=>h.1,
  ?_,?_,?_,fun _ _=>h.1,?_,?_,fun _ _=>h.1,Or.inl rfl,fun a _ _=>by simpa [FJz] using h.2.1 a,
  fun a x n=>(h.2.2.2.2 a).2.2.2.1 x (by omega)⟩
 ·simpa [FJz] using h.1
 ·intro _ q;simpa [FJz] using p q
 ·intro a h1;exact h.2.2.2.1 a h1.ge (by omega)
 ·intro a h1;exact (h.2.2.2.2 a).1 (by omega)
 ·intro a h1;exact (h.2.2.2.2 a).2.1 (by omega)
 ·intro a h1;exact (h.2.2.2.2 a).2.2.1 (by omega)
 ·intro a h1;exact (h.2.2.2.2 a).1 (by omega)
 ·intro a h1;exact ⟨(h.2.2.2.2 a).2.1 (by omega),rfl⟩
theorem O8g (h:FifthJet.Local .d m b ν l y) (p:0<z→0≤y):Info Etj m b ν y z:=by
 have b0 (a:m=1) (c:b=0):=(h.2.2 a).1 (by omega)
 refine ⟨?_,fun _ _=>h.1,h.2.1,?_,fun _ _=>h.1,fun _ _=>h.1,
  fun a x _=>b0 a x,fun a x _=>b0 a x,fun a x _=>b0 a x,b0,
  ?_,fun _ _=>h.1,?_,?_,?_,fun _ _=>⟨h.1,rfl⟩,fun _ _=>h.1,Or.inl rfl,fun _ _ _=>by simpa [Etj] using h.1,
  fun a x _=>b0 a x⟩
 ·simpa [Etj] using h.1
 ·intro _ q;simpa [Etj] using p q
 ·intro a h1;exact (h.2.2 a).2.1 (by omega)
 ·intro a h1;exact (h.2.2 a).2.2 (by omega)
 ·intro a h1;exact (h.2.2 a).1 (by omega)
 ·intro a h1;exact (h.2.2 a).2.1 (by omega)
theorem FnY (h42:FifthJet.ABt.upE .WV m b ν y) (Qw:m=0→0<z→min 0 b≤y):Info Cxp m b ν y z:=by
 have h:=h42.1
 have lo (x:0≤b): -6≤y:=by have v:=h.1;omega
 refine ⟨?_,?_,fun a=>(h.2.2.1 a).1,?_,fun a=>(h.2.2.1 a).2.1,fun a=>(h.2.2.1 a).2.2,
  fun a x=>((h.2.2.2 a).2.2.2.2 x).1,fun a x=>((h.2.2.2 a).2.2.2.2 x).2.1,
  fun a x=>((h.2.2.2 a).2.2.2.2 x).2.2,fun _ x=>lo x.ge,fun _ x=>lo (by omega),
  fun _ x=>lo (by omega),fun a=>(h.2.2.2 a).1,fun a=>(h.2.2.2 a).2.1,
  fun a=>(h.2.2.2 a).2.2.1,fun a x=>⟨(h.2.2.2 a).2.2.2.1 x,rfl⟩,
  fun _ x=>lo (by omega),Or.inr rfl,
  fun a _ n=>by have:=h42.2 a n;simp only[Cxp];omega,
  fun a x n=>((h.2.2.2 a).2.2.2.2 x).2.1 (by omega)⟩
 ·simp[Cxp];have:=h.1;omega
 ·intro a x;have:=h.2.1 a;change -2≤y;omega
 ·intro hm hz;simpa [Cxp] using Qw hm hz
theorem HWl (h:FifthJet.ABt.upE .aux m b ν y):Info DPf m b ν y z:=by
 obtain ⟨a,c,rfl,hr,mr,hq⟩:=h
 simp only[FifthJet.ABt.Local,FifthJet.ABt.H99] at hr hq
 constructor<;>try simp[DPf]
 all_goals grind
theorem Dm9 (h:FifthJet.ABt.upE .skip m b ν y):Info C6M m b ν y z:=by
 simp only[FifthJet.ABt.upE,FifthJet.ABt.Local] at h
 constructor<;>simp[C6M,h.1]<;>exact h.2
variable {H G L h K r w a i:ℤ} {d:Spec}
def Zero (d:Spec) (H t z L X Y:ℤ):Prop:=
 (t=0∧0≤L∧0≤X∧0≤Y)∨(t=0∧0≤L∧0≤X∧H≤z∧d.zero*H≤Y)∨
 (4*t=H∧d.one*H≤Y)∨(4*t=H∧H≤z∧d.zero*H≤Y)∨(2*H≤4*t∧d.low*H≤Y)∨
 (4*t= -H∧ -H≤X∧d.minus*H≤Y)∨(4*t= -H∧H≤z∧d.zero*H≤Y)∨
 (4*t≤ -2*H∧d.low*H+d.penalty*(4*t)≤Y)
theorem DnE (t:ℤ) (hH:16≤H) (hz:0≤z) (hd:H∣z) (hb:H*b=4*(z+t))
  (hL0:b%2=0→0≤L) (SX:4∣b→0≤h) (hp:b= -1→ -1≤h)
  (p:Info d (0/H) b 0 y z):Zero d H t z L (H*h) (H*y):=by
 rw[Int.zero_ediv] at p
 obtain ⟨s,hs⟩:=hd
 let u:=b-4*s
 have hn:0≤s:=by by_contra! h;nlinarith only[h,hH,hs,hz]
 have hu:4*t=H*u:=by unfold u;linarith only[hs,hb]
 have hz':z=0∨H≤z:=by
  by_cases h:z=0
  ·exact .inl h
  ·exact .inr (Int.le_of_dvd (by omega) ⟨s,hs⟩)
 have hz0:z=0→s=0:=fun h=>(mul_eq_zero.mp (by omega:H*s=0)).resolve_left (by omega)
 have hz1:H≤z→1≤s:=fun h=>by
  have:s≠0:=by intro e;rw[e,mul_zero] at hs;omega
  omega
 have m0 (eq:0≤b):d.low*H≤H*y:=by
  have:=p.floor
  rw[min_eq_left eq,mul_zero,add_zero] at this
  nlinarith only[this,hH]
 have m1 (hh:H≤z) (eq:0≤b):d.zero*H≤H*y:=by
  have:=p.Qw rfl (by omega)
  rw[min_eq_left eq,mul_zero,add_zero] at this
  nlinarith only[this,hH]
 have types:u≤ -2∨u= -1∨u=0∨u=1∨2≤u:=by omega
 unfold Zero
 rcases types with hu'|hu'|hu'|hu'|hu'
 ·have l:d.low+d.penalty*u≤y:=by
   have:=p.floor
   rcases p.pos with h|h<;>rw[h] at this ⊢<;>unfold u at*<;>omega
  have q:d.low*H+d.penalty*(4*t)≤H*y:=by rw[hu];nlinarith only[l,hH]
  have:4*t≤ -2*H:=by nlinarith only[hu,hu',hH]
  omega
 ·rw[hu',mul_neg_one] at hu
  rcases hz' with h0|h1
  ·have he:b= -1:=by have:=hz0 h0;unfold u at hu';omega
   have: -H≤H*h:=by nlinarith only[hp he,hH]
   have:d.minus*H≤H*y:=by nlinarith only[p.left rfl he,hH]
   omega
  have:=m1 h1 (by have:=hz1 h1;unfold u at hu';omega)
  omega
 ·rw[hu',mul_zero] at hu
  have d4:4∣b:=⟨s,by unfold u at hu';omega⟩
  have l:=hL0 (by omega)
  have x:0≤H*h:=mul_nonneg (by omega) (SX d4)
  rcases hz' with h0|h1
  ·have he:b=0:=by have:=hz0 h0;unfold u at hu';omega
   have:0≤H*y:=mul_nonneg (by omega) (p.plain rfl he)
   lia
  have:=m1 h1 (by unfold u at hu';omega)
  lia
 ·rw[hu',mul_one] at hu
  rcases hz' with h0|h1
  ·have he:b=1:=by have:=hz0 h0;unfold u at hu';omega
   have:d.one*H≤H*y:=by nlinarith only[p.right rfl he,hH]
   lia
  have:=m1 h1 (by unfold u at hu';omega)
  lia
 ·have:=m0 (by unfold u at hu';omega)
  have:2*H≤4*t:=by nlinarith only[hu,hu',hH]
  omega
end
section
variable {m b ν y z H G L h K r w a i:ℤ} {d:Spec}
def BHH (d:Spec) (G H a r w i L X Y:ℤ):Prop:=
 ∃ M:ℤ,(4*(a+2*G-w-r)≤M∨4*G-2*(r+i)≤M)∧
 M-H≤L∧M-2*H≤X∧(4*G-H<M→4*G≤L∧4*G≤M)∧(G≠H→d.ADd*H+d.DQa*M≤Y)∧
 (G=H→((M≤H∧d.BdK*H≤Y)∨
   (M≤2*H∧2*H≤L∧0≤X∧d.CDK*H≤Y)∨
   (M≤3*H∧2*H≤L∧H≤X∧d.Dbw*H≤Y)∨
   (4*H≤L∧3*H≤X∧d.Doh*H≤Y)))
theorem CG4 (hH:16≤H) (hdiv:H∣G) (hg:G=H∨2*H≤G)
  (p:Info d (G/H) b ν y z) (hb:b=0) (hν:0<ν)
  (hM:4*(a+2*G-w-r)≤H*ν∨4*G-2*(r+i)≤H*ν)
  (hL:H*(ν-ν%2)≤L) (hx:ν-2≤h) (hx4:4≤ν→3≤h):
  BHH d G H a r w i L (H*h) (H*y):=by
 have AGG:0<H:=by omega
 refine ⟨H*ν,hM,?_,?_,?_,?_,?_⟩
 ·have hm:ν%2≤1:=by omega
  nlinarith only[hL,hm,hH]
 ·nlinarith only[hx,hH]
 ·intro hm
  obtain ⟨m,hm'⟩:=hdiv
  have a1:4*m-1<ν:=by
   by_contra! h'
   nlinarith only[h',hH,hm',hm]
  have a2:4*m≤ν-ν%2:=by omega
  constructor<;>nlinarith only[a2,hH,hm',hL,show 0≤ν%2 by omega]
 ·intro no
  have hq:2≤G/H:=(Int.le_ediv_iff_mul_le AGG).mpr (by omega)
  have pos:=mul_le_mul_of_nonneg_left (p.mn hq hb hν) (by omega:0≤H)
  linarith only[pos]
 intro hg'
 have one:G/H=1:=by rw[hg',Int.ediv_self (by omega:H≠0)]
 have types:ν=1∨ν=2∨ν=3∨4≤ν:=by omega
 rcases types with h1|h2|h3|h4
 ·exact .inl ⟨by rw[h1,mul_one],by nlinarith only[p.n1 one hb hν,hH]⟩
 ·have hp:2≤ν-ν%2:=by omega
  exact .inr (.inl ⟨by rw[h2,mul_comm],by nlinarith only[hL,hp,hH],
   by nlinarith only[hH,hx,h2],by nlinarith only[hH,p.n2 one hb (by omega)]⟩)
 ·have hp:2≤ν-ν%2:=by omega
  exact .inr (.inr (.inl ⟨by rw[h3,mul_comm],by nlinarith only[hL,hp,hH],
   by nlinarith only[hH,hx,h3],by nlinarith only[hH,p.n3 one hb (by omega)]⟩))
 ·have hp:4≤ν-ν%2:=by omega
  exact .inr (.inr (.inr ⟨by nlinarith only[hL,hp,hH],
   by nlinarith only[hH,hx4 h4],by nlinarith only[hH,p.n4 one hb h4]⟩))
def Main (d:Spec) (H t L X Y:ℤ):Prop:=
 (4*t=0*H∧0≤L∧ -H≤X∧d.FKb*H≤Y)∨
 (4*t=1*H∧0≤X∧d.FKc*H≤Y)∨
 (4*t=2*H∧0≤L∧d.FKd*H≤Y)∨
 (4*t=3*H∧d.FKe*H≤Y)∨
 (4*t=4*H∧0≤L∧ -H≤X∧d.FKf*H≤Y)∨
 (4*t=5*H∧0≤X∧d.FKg*H≤Y)∨
 (4*t=6*H∧0≤L∧d.FKh*H≤Y∧d.skip=false)∨
 (7*H≤4*t∧d.D29*H≤Y)
theorem Cp0 {t:ℤ} (hH:16≤H)
  (hb:H*b=4*t) (ht:0≤t)
  (hL0:b%2=0→0≤L)
  (SX:4∣b→ -1≤h)
  (mZ:0<b→b%4=1→0≤h)
  (p:Info d (G/H) b 0 y z) (hg:G=H):
  Main d H t L (H*h) (H*y):=by
 have hp:G/H=1:=by rw[hg,Int.ediv_self (by omega:H≠0)]
 have first:0≤b:=by by_contra! h';nlinarith only[hH,h',hb,ht]
 have types:b=0∨b=1∨b=2∨b=3∨b=4∨b=5∨b=6∨7≤b:=by omega
 rcases types with rfl|rfl|rfl|rfl|rfl|rfl|rfl|hi;exact .inl ⟨by linarith only[hb],hL0 (by decide),by nlinarith only[hH,SX (by decide)],by nlinarith only[hH,p.m0 hp rfl]⟩;exact .inr (.inl ⟨by linarith only[hb],mul_nonneg (by omega) (mZ (by decide) (by decide)),by nlinarith only[hH,p.m1 hp rfl]⟩);exact .inr (.inr (.inl ⟨by linarith only[hb],hL0 (by decide),by nlinarith only[hH,p.m2 hp rfl]⟩));exact .inr (.inr (.inr (.inl ⟨by linarith only[hb],by nlinarith only[hH,p.m3 hp rfl]⟩)));exact .inr (.inr (.inr (.inr (.inl ⟨by linarith only[hb],hL0 (by decide),by nlinarith only[hH,SX (by decide)],by nlinarith only[hH,p.m4 hp rfl]⟩))));exact .inr (.inr (.inr (.inr (.inr (.inl ⟨by linarith only[hb],mul_nonneg (by omega) (mZ (by decide) (by decide)),by nlinarith only[hH,p.m5 hp rfl]⟩)))));exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by linarith only[hb],hL0 (by decide),by nlinarith only[hH,(p.m6 hp rfl).1],(p.m6 hp rfl).2⟩))))));exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨by nlinarith only[hH,hi,hb],by nlinarith only[hH,p.m7 hp hi]⟩))))))
theorem EHN (hH:16≤H) (hb:H*b=4*(K-r+w)) (p:Info d m b 0 y z):
  d.low*H+d.penalty*min 0 (4*(K-r+w))≤H*y:=by
 have:=p.floor
 have h:min 0 (4*(K-r+w))=H*min 0 b:=by
  rw[←hb]
  obtain l|l:=le_total b 0
  ·rw[min_eq_right l,min_eq_right (mul_nonpos_of_nonneg_of_nonpos (by omega) l)]
  ·rw[min_eq_left l,min_eq_left (mul_nonneg (by omega) l),mul_zero]
 rw[h]
 nlinarith only[this,hH]
def Weight.localPrice (t:Weight) (K r w G e c L X Y z v i b joint:ℤ):ℤ:=
 t.A*K+t.B*r-t.C*w-t.D*G-t.F*e+t.E*c+t.L*L+t.X*X+(t.V+t.S)*Y+
  t.T*z-t.P*v+t.I*i-t.N*b+t.J*joint
structure Valid (t:BXH) (d:Spec) (P:Weight):Prop where
 zero:∀ {K r w e v i a H c L X Y b z:ℤ},AtH K r w e v i a H 0 c L X→
  t.bound H→0≤b→b≤ i→4*v-3*i+b≤2*K-w→(i=1→e=0)→0≤z→(t=.sp→z=0)→
  H%16=0→w≤r+i→(w<0→ -w≤K)→(v=1→e=0∧2≤r∧w≤0∧(w<0→1-w≤K))→
  Zero d H (K-r+w) z L X Y→0≤P.localPrice K r w 0 e c L X Y z v i b 0
 X4:∀ {K r w G e v i a H c L X Y b z:ℤ},AtH K r w e v i a H G c L X→
  t.bound H→0≤b→b≤ i→4*v-3*i+b≤2*K-w→(i=1→e=1)→0≤z→16∣H→H≤G→w≤r→
  (2*G-i≤r∨2*G+a≤w+r)→
  (4*(K-r+w)≤H∨(4*(K-r+w)=2*H∧0≤L)∨3*H≤4*(K-r+w))→
  d.low*H+d.penalty*min 0 (4*(K-r+w))≤Y→
  0≤P.localPrice K r w G e c L X Y z v i b e
 Wu:∀ {K r w G e v i a H c L X Y b z:ℤ},AtH K r w e v i a H G c L X→
  t.bound H→0≤b→b≤ i→4*v-3*i+b≤2*K-w→(i=1→e=1)→0≤z→
  (G=H∨(G=2*H∧c=G)∨(3*H≤G∧2*G≤3*c))→
  K=r-w→3*w≤2*r+3*i-4*v→(16∣H∧(v=1→2≤r∧e=1))→0≤L→ -H≤X→
  BHH d G H a r w i L X Y→0≤P.localPrice K r w G e c L X Y z v i b e
 main:∀ {K r w G e v i a H c L X Y b z:ℤ},AtH K r w e v i a H G c L X→
  t.bound H→0≤b→b≤ i→4*v-3*i+b≤2*K-w→(i=1→e=1)→0≤z→
  (G=H∨(G=2*H∧c=G)∨(G=3*H∧2*G≤3*c)∨(4*H≤G∧4*H≤c∧G-H≤c))→
  r<w→w=2*G+a-r→w≤2*r+i-4*v→5*w≤4*G+4*r-2*e+5*i+2→
  (2*H≤G→d.ADd*H≤Y)→
  (G=2*H→4*(K-r+w)≤9*H∨(4*(K-r+w)=10*H∧0≤L)∨11*H≤4*(K-r+w))→
  (G=3*H→(4*(K-r+w)≤15*H∧(4*(K-r+w)≤14*H∨4*(K-r+w)=15*H))∨(4*(K-r+w)=16*H∧0≤L∧ -H≤X)∨17*H≤4*(K-r+w))→
  (G=H→Main d H (K-r+w) L X Y)→
  0≤P.localPrice K r w G e c L X Y z v i b e
end
end ProximityPrize.SubmissionBinaryLower.ube.MY
end
end UnitGroupOfAlphaCost39

section UnitGroupOfJINative45
section
namespace ProximityPrize.SubmissionBinaryLower.FifthJet
open Polynomial ubQ ABt
set_option maxHeartbeats 1500000
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "φ" => algebraMap F[X] E
theorem ABt.uCZt (J e:F[X]) (hJ:J≠0) (he:e≠0)
  (ha:(J*e).derivative≠0)
  (WU:∀ x:F,(J.rootMultiplicity x:ℤ)=1→(e.rootMultiplicity x:ℤ)=0)
  (f:E) (fn:f≠0) (f1:f+1≠0) (fd:Ou f≠0)
  (H Z Y:ℤ) (hh:0<H) (hz:Z=H*(e.natDegree:ℤ)) (hy:0≤Y)
  (Kw:∀ i:ℕ,4*H*((e*hasseDeriv i J+J*hasseDeriv i e).natDegree:ℤ)≤8*Z+Y)
  (deg:e.natDegree≤J.natDegree):
  ∃ (mode:Branch) (oI:E),oI≠0∧H*Mb oI≤CyG mode Z Y∧
   (∀ x:F,FifthJet.Local mode (J.rootMultiplicity x:ℤ) (ord x f) (ord x (f+1))
    (ord x (Ou f/f)) (ord x oI)∧(1≤(e.rootMultiplicity x:ℤ)→0≤ord x oI))∧
   (∀ x:F,mode=.d→(ord x oI+2*(ord x f-(J.rootMultiplicity x:ℤ)+(e.rootMultiplicity x:ℤ)))%8=0)∧
  ∃ (d:ABt) (w:E),w≠0∧
   2*H*Mb w≤d.umu Z Y
    (H*(Mb f-4*((J.natDegree:ℤ)-(e.natDegree:ℤ))))∧
   (∀ x:F,ABt.upE d (J.rootMultiplicity x:ℤ) (ord x f) (ord x (f+1)) (ord x w)∧
    (d=.WV→(J.rootMultiplicity x:ℤ)=0→0<(e.rootMultiplicity x:ℤ)→min 0 (ord x f)≤ord x w))∧
  ∃ (r:E),r≠0∧4*H*Mb r≤3*(8*Z+Y)∧
   (mode ≠ .z→d= .skip→∀ x:F,D1k (J.rootMultiplicity x:ℤ) (ord x f)
    (ord x (f+1)) (ord x r)):=by
 obtain ⟨mode,oI,jetNZ,DP0,jetDiv72,jetLocal⟩:=
  Mr5 J e hJ he ha WU f fn fd H Z Y hh hz hy Kw
 have one:Mb (1:E)=0:=by
  have:=CG5 (infinity F)
  change -Mb (1:E)=0 at this
  omega
 have Dzg:4*H*Mb (1:E)≤3*(8*Z+Y):=by rw[one,mul_zero,hz];positivity
 obtain ⟨d,N⟩:=us7 F
 have hx:∀ P:F[X],P≠0→φ P≠0:=fun P hp=>
  (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr hp
 have ip (a:F[X]):(infinity F).ord (φ a)= -(a.natDegree:ℤ):=
  congrArg Neg.neg (AAJ a)
 have ep (x:F) (a:F[X]):(finite x).ord (φ a)=(a.rootMultiplicity x:ℤ):=
  AKm x a
 let u:=φ J/φ e
 let A:=φ ((J*e).derivative)
 have hn:A≠0:=hx _ ha
 have un:u≠0:=div_ne_zero (hx J hJ) (hx e he)
 obtain ⟨du,ns⟩:=N.u8P J e (hx e he) ha
 obtain ⟨s,hs⟩:=u1z (u4r ukv ns) (u/f)
 have hg:g s u≠0:=by rw[← hs];exact div_ne_zero un fn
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
 obtain ⟨q1,q2⟩:=N.Joe (infinity F) ukv ip s J e
  (hx J hJ) (hx e he) hg P hp deg Bbg
 have localcap (x:F):=N.Jm8 (finite x) ukv x (ep x)
  s J e (hx J hJ) (hx e he) hn du ns hg (fun t=>by rw[ep];rw[ep] at t;exact WU x t)
  f fn f1 hs.symm
 have multi42 (x:F):=N.Jm9 (finite x) ukv x (ep x)
  s J e (hx J hJ) (hx e he) hn du ns hg (fun t=>by rw[ep];rw[ep] at t;exact WU x t)
  f fn f1 hs.symm
 by_cases z:raw s u=0
 ·by_cases az:alt s u=0
  ·have Dm9:2*H*Mb (1:E)≤ABt.umu .skip Z Y (H*(Mb f -
     4*((J.natDegree:ℤ)-(e.natDegree:ℤ)))):=by rw[one,mul_zero];exact le_refl _
   have FEw:∀ x:F,ABt.upE .skip (J.rootMultiplicity x:ℤ) (ord x f) (ord x (f+1))
     (ord x (1:E))∧(ABt.skip=ABt.WV→(J.rootMultiplicity x:ℤ)=0→
      0<(e.rootMultiplicity x:ℤ)→min 0 (ord x f)≤ord x (1:E)):=by
    intro x
    rw[← ep x J]
    exact ⟨⟨CG5 (finite x),(localcap x).2.2 az⟩,fun h=>by cases h⟩
   by_cases null:g2 s u=0
   ·have EZz:g3 s u=0:=by
     unfold raw at z
     rw[null,zero_mul,add_zero] at z
     exact sq_eq_zero_iff.mp ((mul_eq_zero.mp z).resolve_left (pow_ne_zero 4 un))
    have dd:oA s u=0:=by unfold oA;rw[null,EZz,mul_zero,mul_zero,add_zero]
    refine ⟨.z,1,one_ne_zero,by rw[one,mul_zero];exact le_refl _,?_,(fun _ h=>by cases h),
     .skip,1,one_ne_zero,Dm9,FEw,1,one_ne_zero,Dzg,fun h=>False.elim (h rfl)⟩
    intro x
    have h1:ord x (1:E)=0:=CG5 (finite x)
    refine ⟨⟨h1,?_⟩,fun _=>h1.ge⟩
    intro hm
    have hd:(EGH F).dx (φ X)=1:=by
     change Ou (φ X)=1
     rw[ufU,derivative_X,map_one]
    have heq:d.d1 f=Ou f:=
     N.HeJ ukv (EGH F) hd f
    have pair:d.d1 (u*g s u)/(u*g s u)=Ou f/f:=by
     have hh:u*g s u*f=u^2:=by rw[←hs];field_simp
     have h:=congrArg d.d1 hh
     rw[d.m1,d.sq1,heq] at h
     apply (div_eq_div_iff (mul_ne_zero un hg) fn).mpr
     linear_combination h-CharTwo.two_eq_zero (R:=E)*(u*g s u*Ou f)
    have hl:=d.rules.normalized_log s u
    change d.d1 (u*g s u)/(u*g s u)=_ at hl
    rw[pair] at hl
    have hd':g s u+u*g1 s u≠0:=by
     intro h
     rw[h,zero_div,mul_zero] at hl
     exact div_ne_zero fd fn hl
    rw[hl]
    have unit:=(N.uye (finite x) ukv x (ep x) s J e
     (hx J hJ) (hx e he) hn hg).2.2.2.2.2.2
    obtain ⟨_,us,ds⟩:=unit (by rw[ep];exact hm) (by rw[ep];exact WU x hm)
    exact HTR (finite x) s u un du us ds hg dd hd'
   ·have tw:t2 s u A≠0:=div_ne_zero (mul_ne_zero (pow_ne_zero 3 hn) null) hg
    refine ⟨mode,oI,jetNZ,DP0,jetLocal,jetDiv72,.skip,1,one_ne_zero,Dm9,FEw,
     t2 s u A,tw,?_,?_⟩
    ·have high: -3*P≤ -Mb (t2 s u A):=
      (N.G2f (infinity F) ukv ip s J e
       (hx J hJ) (hx e he) hg P hp deg Bbg).resolve_left tw
     linarith only[mul_le_mul_of_nonneg_left high hh.le,cost]
    ·intro _ _ x
     rw[←ep x J]
     exact N.MxT (finite x) ukv x (ep x)
      s J e (hx J hJ) (hx e he) hn du ns hg (fun t=>by rw[ep];rw[ep] at t;exact WU x t)
      f fn f1 hs.symm az tw
  ·have wn:BHN s u A≠0:=div_ne_zero (mul_ne_zero (pow_ne_zero 6 hn) az)
    (mul_ne_zero (pow_ne_zero 2 un) (pow_ne_zero 2 hg))
   have nn:g2 s u≠0:=by
    intro null
    have EZz:g3 s u=0:=by
     unfold raw at z
     rw[null,zero_mul,add_zero] at z
     exact sq_eq_zero_iff.mp ((mul_eq_zero.mp z).resolve_left (pow_ne_zero 4 un))
    apply az
    rw[GXp,null,EZz]
    ring
   have tw:t2 s u A≠0:=div_ne_zero (mul_ne_zero (pow_ne_zero 3 hn) nn) hg
   refine ⟨mode,oI,jetNZ,DP0,jetLocal,jetDiv72,.aux,BHN s u A*t2 s u A,mul_ne_zero wn tw,
    ?_,?_,1,one_ne_zero,Dzg,fun _ h=>by cases h⟩
   ·have high: -6*P≤ -Mb (BHN s u A):=q2.resolve_left wn
    have hi: -3*P≤ -Mb (t2 s u A):=
     (N.G2f (infinity F) ukv ip s J e
      (hx J hJ) (hx e he) hg P hp deg Bbg).resolve_left tw
    change 2*H*Mb (BHN s u A*t2 s u A)≤36*Z+5*Y
    rw[uc8 wn tw]
    linarith only[mul_le_mul_of_nonneg_left high hh.le,mul_le_mul_of_nonneg_left hi hh.le,cost,hy]
   ·intro x
    rw[← ep x J]
    refine ⟨⟨(finite x).ord (BHN s u A),(finite x).ord (t2 s u A),
     (finite x).mul wn tw,(localcap x).2.1 z wn,?_,?_⟩,fun h=>by cases h⟩
    ·intro hm _
     exact ((multi42 x hm).2.resolve_left wn)
    ·exact N.JnA (finite x) ukv x (ep x)
      s J e (hx J hJ) (hx e he) hn du ns hg (fun t=>by rw[ep];rw[ep] at t;exact WU x t)
      f fn f1 hs.symm tw
 ·have wn:Aya s u A≠0:=div_ne_zero (mul_ne_zero (pow_ne_zero 10 hn) z)
   (mul_ne_zero (pow_ne_zero 4 un) (pow_ne_zero 2 hg))
  have den:=pow_ne_zero 6 (hx e he)
  refine ⟨mode,oI,jetNZ,DP0,jetLocal,jetDiv72,.WV,Aya s u A/(φ e)^6,div_ne_zero wn den,?_,?_,1,one_ne_zero,Dzg,fun _ h=>by cases h⟩
  ·have high: -10*P+min 0 ((infinity F).ord (u/g s u)-4*(infinity F).ord u)
     ≤ -Mb (Aya s u A):=q1.resolve_left wn
   have uf:u/g s u=f:=by rw[←hs];exact div_div_cancel₀ un
   have us:(infinity F).ord u= -(J.natDegree:ℤ)+(e.natDegree:ℤ):=by
    unfold u
    rw[(infinity F).div (hx J hJ) (hx e he),ip,ip];omega
   rw[uf,us] at high
   change -10*P+min 0 (-Mb f-4*(-(J.natDegree:ℤ)+(e.natDegree:ℤ)))
    ≤ -Mb (Aya s u A) at high
   have sub: -Mb (Aya s u A/(φ e)^6)= -Mb (Aya s u A)+6*(e.natDegree:ℤ):=by
    change (infinity F).ord (Aya s u A/(φ e)^6)=(infinity F).ord (Aya s u A)+6*(e.natDegree:ℤ)
    rw[(infinity F).div wn den,(infinity F).pow (hx e he),ip]
    norm_num
    <;>ring
   simp only[ABt.umu]
   rcases le_total (0:ℤ) (-Mb f-4*(-(J.natDegree:ℤ)+(e.natDegree:ℤ))) with v|v
   ·rw[min_eq_left v] at high
    linarith only[mul_le_mul_of_nonneg_left high hh.le,congrArg (H*·) sub,hz,cost,
     le_max_left (0:ℤ) (H*(Mb f-4*((J.natDegree:ℤ)-(e.natDegree:ℤ))))]
   ·rw[min_eq_right v] at high
    linarith only[mul_le_mul_of_nonneg_left high hh.le,congrArg (H*·) sub,hz,cost,
     le_max_right (0:ℤ) (H*(Mb f-4*((J.natDegree:ℤ)-(e.natDegree:ℤ))))]
  ·intro x
   rw[←ep x J]
   rw[←ep x e]
   change ABt.upE .WV _ _ _ ((finite x).ord _)∧(_→_→_→_≤(finite x).ord _)
   rw[(finite x).div wn den,(finite x).pow (hx e he)]
   norm_num only [Nat.cast_ofNat]
   refine ⟨⟨((localcap x).1 wn).1,?_⟩,fun _=>((localcap x).1 wn).2⟩
   intro hm _
   exact le_sub_iff_add_le.mpr ((multi42 x hm).1.resolve_left wn)
end ProximityPrize.SubmissionBinaryLower.FifthJet
namespace ProximityPrize.SubmissionBinaryLower.FifthJet.ABt
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000
noncomputable section
variable {F:Type*} [Field F] [CharP F 2]
section
variable (s:Coeff F) (u A:F)
def uoV:Coeff F:=⟨s.a,s.b+1,s.c,s.d,0,0,0,0⟩
def y4:F:=g (uoV s) u/u^4
def y5:F:=g1 (uoV s) u/u^4
def y6:F:=g2 (uoV s) u/u^4
theorem SPg:g (uoV s) u=BU9 s u+u:=by
 unfold g uoV c0 c1 c2 c3 BU9
 simp only[show (s.b+1)^8=s.b^8+1 by simpa using add_pow_char_pow s.b (1:F) 2 3,
  zero_pow (by decide:8≠0)]
 ring
theorem HhD (hu:u≠0):y4 s u=g4 s u+(g s u+u)/u^4:=by
 unfold y4
 rw[SPg,HaM]
 field_simp
 ring
def CMr:F:=
  g2 s u*y4 s u*y6 s u+g2 s u*(y5 s u)^2+(g3 s u)^2*y6 s u+(y4 s u)^3
def B1Y:F:=A^21*CMr s u/(g s u)^3
omit [CharP F 2] in
theorem M4D (hg:g s u≠0):
  B1Y s u A=A*t2 s u A*(A^7*y4 s u/g s u)*(A^10*y6 s u/g s u)+
   A^2*t2 s u A*(A^8*y5 s u/g s u)^2+A^3*(t3 s u A)^2*(A^10*y6 s u/g s u)+
   (A^7*y4 s u/g s u)^3:=by
 unfold B1Y CMr t2 t3
 field_simp
theorem F9o (hu:u≠0) (hg:g s u≠0):
  A^7*y4 s u/g s u=t4 s u A+A^3*(A/u)^4*(1+u/g s u):=by
 rw[HhD s u hu]
 unfold t4
 field_simp
variable (d:AEP F) (J e:F)
theorem Mvo (hu:u≠0) (he:e*u=J) {t:F} (hc:B85 d t):
  let a:=e*d.d1 J+J*d.d1 e
  let B:=Bzm d J e
  let z:=a^7*y4 s u
  a^8*y5 s u=e^2*d.d1 z∧
  a^10*y6 s u=a*e^4*d.d2 z+e^4*d.d2 a*z+e^3*B*d.d1 z:=by
 let a:=e*d.d1 J+J*d.d1 e
 have da:d.d1 a=0:=by
  have eq:a=d.d1 (e*J):=by unfold a;rw[d.m1,mul_comm (d.d1 e)]
  rw[eq,d.IDa hc]
 have dp:d.d1 (a^7)=0∧d.d2 (a^7)=a^6*d.d2 a:=by
  rw[show a^7=a^4*a^2*a by ring]
  simp only[d.m1,d.m2,(d.BSv a).1,(d.BSv a).2.1,d.sq1,d.sq2,da,
   zero_pow (by decide:2≠0),zero_mul,mul_zero,add_zero]
  constructor<;>first | trivial | ring
 have der:d.d1 (y4 s u)*u^4=d.d1 (g (uoV s) u)∧
   d.d2 (y4 s u)*u^4=d.d2 (g (uoV s) u):=by
  have hx:y4 s u*u^4=g (uoV s) u:=div_mul_cancel₀ _ (pow_ne_zero 4 hu)
  refine ⟨?_,?_⟩
  ·rw[← hx,d.m1,(d.BSv u).1,mul_zero,zero_add]
  ·rw[← hx,d.m2,(d.BSv u).1,(d.BSv u).2.1,mul_zero,mul_zero,zero_add,zero_add]
 have a1:a*y5 s u=e^2*d.d1 (y4 s u):=by
  apply mul_right_cancel₀ (pow_ne_zero 4 hu)
  rw[mul_assoc,mul_assoc,y5,div_mul_cancel₀ _ (pow_ne_zero 4 hu),der.1]
  exact (IBW (uoV s) u d J e he).1
 have a2:a^3*y6 s u=a*e^4*d.d2 (y4 s u)+e^3*Bzm d J e*d.d1 (y4 s u):=by
  apply mul_right_cancel₀ (pow_ne_zero 4 hu)
  rw[add_mul,mul_assoc _ (y6 s u),mul_assoc _ (d.d2 (y4 s u)),mul_assoc _ (d.d1 (y4 s u)),y6,div_mul_cancel₀ _ (pow_ne_zero 4 hu),der.1,der.2]
  exact (IBW (uoV s) u d J e he).2.1
 change a^8*y5 s u=e^2*d.d1 (a^7*y4 s u)∧
  a^10*y6 s u=a*e^4*d.d2 (a^7*y4 s u)+e^4*d.d2 a*(a^7*y4 s u)+e^3*Bzm d J e*d.d1 (a^7*y4 s u)
 rw[d.m1,d.m2,dp.1,dp.2]
 constructor
 ·linear_combination a^7*a1
 ·linear_combination a^7*a2-CharTwo.two_eq_zero (R:=F)*(e^4*d.d2 a*a^7*y4 s u)
end
section
variable (s:Coeff F) (u A:F)
def AlR (x0 x1 x2 x3 x6 x7:F):F:=
 x0*x0*x0+x0*x0*x1+x0*x0*x2+x0*x0*x3+x0*x1*x1+x0*x2*x6+x0*x2*x7+x0*x3*x6+x0*x3*x7+x1*x1*x1+x1*x1*x6+x1*x1*x7+x1*x2*x6+x1*x2*x7+x1*x3*x6+x1*x3*x7+x2*x2*x6+x2*x2*x7+x2*x7*x7+x3*x7*x7
private theorem K4 (x0 x1 x2 x3 x6 x7:F):
 (x2+x3+x6+x7)*(x0+x1+x2+x3)*(x2+x3)+(x2+x3+x6+x7)*(x1+x3)^2+
 (x3+x7)^2*(x2+x3)+(x0+x1+x2+x3)^3=AlR x0 x1 x2 x3 x6 x7:=by
 unfold AlR
 linear_combination CharTwo.two_eq_zero (R:=F)*(2*x1*x1*x2+2*x1*x1*x3+2*x1*x2*x2+5*x1*x2*x3+3*x1*x3*x3+x1*x3*x6+x1*x3*x7+x2*x2*x2+3*x2*x2*x3+4*x2*x3*x3+x2*x3*x6+2*x2*x3*x7+2*x3*x3*x3+x3*x3*x6+2*x3*x3*x7+2*x0*x2*x2+4*x0*x2*x3+2*x0*x3*x3+x0*x0*x1+x0*x0*x2+x0*x0*x3+x0*x1*x1+3*x0*x1*x2+3*x0*x1*x3)
theorem Jnx (hu:u≠0):
 u^12*CMr s u=AlR (s.a^8) (u*(s.b+1)^8) (u^2*s.c^8) (u^3*s.d^8) (u^6*s.i^8) (u^7*s.j^8):=by
 rw[← K4]
 unfold CMr y4 y5 y6 uoV g g1 g2 g3 c0 c1 c2 c3
 simp only[zero_pow (by decide:8≠0),mul_zero,add_zero]
 field_simp
 ring
omit [CharP F 2] in
private theorem many (p:AZk F) {x0 x1 x2 x3 x6 x7:F} {n0 n1 n2 n3 n6 n7 q:ℤ}
  (b0:p.lb x0 n0) (b1:p.lb x1 n1) (b2:p.lb x2 n2) (b3:p.lb x3 n3) (b6:p.lb x6 n6) (b7:p.lb x7 n7)
  (CfB:q≤n0+n0+n0∧
   q≤n0+n0+n1∧
   q≤n0+n0+n2∧
   q≤n0+n0+n3∧
   q≤n0+n1+n1∧
   q≤n0+n2+n6∧
   q≤n0+n2+n7∧
   q≤n0+n3+n6∧
   q≤n0+n3+n7∧
   q≤n1+n1+n1∧
   q≤n1+n1+n6∧
   q≤n1+n1+n7∧
   q≤n1+n2+n6∧
   q≤n1+n2+n7∧
   q≤n1+n3+n6∧
   q≤n1+n3+n7∧
   q≤n2+n2+n6∧
   q≤n2+n2+n7∧
   q≤n2+n7+n7∧
   q≤n3+n7+n7):p.lb (AlR x0 x1 x2 x3 x6 x7) q:=by
 unfold AlR
 obtain ⟨v000,v001,v002,v003,v011,v026,v027,v036,v037,v111,v116,v117,v126,v127,v136,v137,v226,v227,v277,v377⟩:=CfB
 exact ((((((((((((((((((((((b0.mul b0).mul b0).weaken v000).add
  (((b0.mul b0).mul b1).weaken v001)).add
  (((b0.mul b0).mul b2).weaken v002)).add
  (((b0.mul b0).mul b3).weaken v003)).add
  (((b0.mul b1).mul b1).weaken v011)).add
  (((b0.mul b2).mul b6).weaken v026)).add
  (((b0.mul b2).mul b7).weaken v027)).add
  (((b0.mul b3).mul b6).weaken v036)).add
  (((b0.mul b3).mul b7).weaken v037)).add
  (((b1.mul b1).mul b1).weaken v111)).add
  (((b1.mul b1).mul b6).weaken v116)).add
  (((b1.mul b1).mul b7).weaken v117)).add
  (((b1.mul b2).mul b6).weaken v126)).add
  (((b1.mul b2).mul b7).weaken v127)).add
  (((b1.mul b3).mul b6).weaken v136)).add
  (((b1.mul b3).mul b7).weaken v137)).add
  (((b2.mul b2).mul b6).weaken v226)).add
  (((b2.mul b2).mul b7).weaken v227)).add
  (((b2.mul b7).mul b7).weaken v277)).add
  (((b3.mul b7).mul b7).weaken v377))
variable (p:AZk F)
def ut5 (n q:ℤ):Prop:=
 q≤(n+(0-n)%8)+(n+(0-n)%8)+(n+(0-n)%8)∧
 q≤(n+(0-n)%8)+(n+(0-n)%8)+(n+(1-n)%8)∧
 q≤(n+(0-n)%8)+(n+(0-n)%8)+(n+(2-n)%8)∧
 q≤(n+(0-n)%8)+(n+(0-n)%8)+(n+(3-n)%8)∧
 q≤(n+(0-n)%8)+(n+(1-n)%8)+(n+(1-n)%8)∧
 q≤(n+(0-n)%8)+(n+(2-n)%8)+(n+(6-n)%8)∧
 q≤(n+(0-n)%8)+(n+(2-n)%8)+(n+(7-n)%8)∧
 q≤(n+(0-n)%8)+(n+(3-n)%8)+(n+(6-n)%8)∧
 q≤(n+(0-n)%8)+(n+(3-n)%8)+(n+(7-n)%8)∧
 q≤(n+(1-n)%8)+(n+(1-n)%8)+(n+(1-n)%8)∧
 q≤(n+(1-n)%8)+(n+(1-n)%8)+(n+(6-n)%8)∧
 q≤(n+(1-n)%8)+(n+(1-n)%8)+(n+(7-n)%8)∧
 q≤(n+(1-n)%8)+(n+(2-n)%8)+(n+(6-n)%8)∧
 q≤(n+(1-n)%8)+(n+(2-n)%8)+(n+(7-n)%8)∧
 q≤(n+(1-n)%8)+(n+(3-n)%8)+(n+(6-n)%8)∧
 q≤(n+(1-n)%8)+(n+(3-n)%8)+(n+(7-n)%8)∧
 q≤(n+(2-n)%8)+(n+(2-n)%8)+(n+(6-n)%8)∧
 q≤(n+(2-n)%8)+(n+(2-n)%8)+(n+(7-n)%8)∧
 q≤(n+(2-n)%8)+(n+(7-n)%8)+(n+(7-n)%8)∧
 q≤(n+(3-n)%8)+(n+(7-n)%8)+(n+(7-n)%8)
theorem M1M (hu:u≠0) (us:p.ord u=1) (hg:g s u≠0)
  (an:A≠0) (ao:p.ord A=0) (nn:B1Y s u A≠0) {n q:ℤ}
  (gp:p.lb (g s u+u) n) (X7:ut5 n q):
  q-12-3*p.ord (g s u)≤p.ord (B1Y s u A):=by
 rw[← C6b] at gp
 obtain ⟨k0,k1,k2,k3,_,_,k6,k7⟩:=p.uqY (A8O s) u hu (Or.inl us) n gp
 simp only[A8O,us,mul_one] at k0 k1 k2 k3 k6 k7
 have b0:p.lb (s.a^8) (n+(0-n)%8):=by
  apply AZG p k0
  omega
 have b1:p.lb (u*(s.b+1)^8) (n+(1-n)%8):=by
  have q0:=AZG p (b:=n-1+(1-n)%8) k1 (by omega)
  have pw:=p.Aze hu 1
  rw[us] at pw
  rw[pow_one] at pw
  exact (pw.mul q0).weaken (by omega)
 have b2:p.lb (u^2*s.c^8) (n+(2-n)%8):=by
  have q0:=AZG p (b:=n-2+(2-n)%8) k2 (by omega)
  have pw:=p.Aze hu 2
  rw[us] at pw
  exact (pw.mul q0).weaken (by omega)
 have b3:p.lb (u^3*s.d^8) (n+(3-n)%8):=by
  have q0:=AZG p (b:=n-3+(3-n)%8) k3 (by omega)
  have pw:=p.Aze hu 3
  rw[us] at pw
  exact (pw.mul q0).weaken (by omega)
 have b6:p.lb (u^6*s.i^8) (n+(6-n)%8):=by
  have q0:=AZG p (b:=n-6+(6-n)%8) k6 (by omega)
  have pw:=p.Aze hu 6
  rw[us] at pw
  exact (pw.mul q0).weaken (by omega)
 have b7:p.lb (u^7*s.j^8) (n+(7-n)%8):=by
  have q0:=AZG p (b:=n-7+(7-n)%8) k7 (by omega)
  have pw:=p.Aze hu 7
  rw[us] at pw
  exact (pw.mul q0).weaken (by omega)
 have bound:=many p b0 b1 b2 b3 b6 b7 X7
 rw[← Jnx s u hu] at bound
 unfold B1Y at nn ⊢
 have tn:CMr s u≠0:=by intro z;simp[z] at nn
 have h:=bound.resolve_left (mul_ne_zero (pow_ne_zero 12 hu) tn)
 rw[p.mul (pow_ne_zero 12 hu) tn,p.pow hu,us] at h
 rw[p.div (mul_ne_zero (pow_ne_zero 21 an) tn) (pow_ne_zero 3 hg),p.mul (pow_ne_zero 21 an) tn,p.pow an,ao,p.pow hg]
 omega
end
section
variable (s:Coeff F) (u A:F)
variable (p:AZk F)
def MtA (b ν T:ℤ):Prop:=
 -12+3*min 0 b≤T∧
 (b=2→ -9≤T)∧(b=3→ -6≤T)∧(b=4→ -3≤T)∧(b=5→0≤T)∧
 (b=6→ -4≤T)∧(b=7→ -8≤T)∧
 (b=0→(1≤ν→ -5≤T)∧(2≤ν→2≤T)∧(3≤ν→9≤T))
theorem Sla (hu:u≠0) (us:p.ord u=1) (hg:g s u≠0)
  (an:A≠0) (ao:p.ord A=0) (nn:B1Y s u A≠0) {f:F}
  (fn:f≠0) (fp:f+1≠0) (hf:g s u=u/f):
  MtA (p.ord f) (p.ord (f+1)) (p.ord (B1Y s u A)):=by
 have gp:p.ord (g s u)=1-p.ord f:=by rw[hf,p.div hu fn,us]
 have KX {n q:ℤ} (lb:n≤1-p.ord f) (lu:n≤1) (X7:ut5 n q):
   q-12-3*p.ord (g s u)≤p.ord (B1Y s u A):=
  M1M s u A p hu us hg an ao nn
   (AZk.lb.add (Or.inr (by omega)) (Or.inr (by omega))) X7
 have Wu {n q:ℤ} (b:p.ord f=0) (v:n≤1+p.ord (f+1)) (X7:ut5 n q):
   q-12-3*p.ord (g s u)≤p.ord (B1Y s u A):=by
  refine M1M s u A p hu us hg an ao nn (Or.inr ?_) X7
  rw[show g s u+u=u*(f+1)/f by rw[hf];field_simp;ring,
   p.div (mul_ne_zero hu fp) fn,p.mul hu fp,us,b]
  omega
 refine ⟨?_,?_,?_,?_,?_,?_,?_,fun b=>⟨?_,?_,?_⟩⟩
 ·let n:=min (1-p.ord f) 1
  have pr:ut5 n (3*n):=by
   unfold ut5
   refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩<;>omega
  have h:=KX (min_le_left _ _) (min_le_right _ _) pr
  unfold n at h
  omega
 ·intro hb
  have h:=KX (n:=-1) (q:=0) (by omega) (by omega) (by unfold ut5;decide)
  omega
 ·intro hb
  have h:=KX (n:=-2) (q:=0) (by omega) (by omega) (by unfold ut5;decide)
  omega
 ·intro hb
  have h:=KX (n:=-3) (q:=0) (by omega) (by omega) (by unfold ut5;decide)
  omega
 ·intro hb
  have h:=KX (n:=-4) (q:=0) (by omega) (by omega) (by unfold ut5;decide)
  omega
 ·intro hb
  have h:=KX (n:=-5) (q:=-7) (by omega) (by omega) (by unfold ut5;decide)
  omega
 ·intro hb
  have h:=KX (n:=-6) (q:=-14) (by omega) (by omega) (by unfold ut5;decide)
  omega
 ·intro hi
  have h:=Wu (n:=2) (q:=10) b (by omega) (by unfold ut5;decide)
  omega
 ·intro hi
  have h:=Wu (n:=3) (q:=17) b (by omega) (by unfold ut5;decide)
  omega
 ·intro hi
  have h:=Wu (n:=4) (q:=24) b (by omega) (by unfold ut5;decide)
  omega
end
section
variable (s y:Coeff F) (u:F) (d:AEP F)
def q4 (s:Coeff F) (u:F):=y4 (A8O s) u
def q5 (s:Coeff F) (u:F):=y5 (A8O s) u
def q6 (s:Coeff F) (u:F):=y6 (A8O s) u
theorem SlI:A8O (A8O s)=s:=by
 unfold A8O
 simp only[add_assoc,CharTwo.add_self_eq_zero,add_zero]
theorem Euh (hu:u≠0):q4 s u=g4 s u+g s u/u^4:=by
 rw[q4,HhD _ _ hu,C6b,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 rfl
theorem GAS (hu:u≠0):
  d.d1 (q4 s u)=d.d1 u*q5 s u∧
  d.d2 (q4 s u)=d.d2 u*q5 s u+d.d1 u^2*q6 s u:=by
 let l:=uoV (A8O s)
 have ht:=pow_ne_zero 4 hu
 have eq:q4 s u*u^4=g l u:=div_mul_cancel₀ _ ht
 have v:=congrArg d.d1 eq
 have w:=congrArg d.d2 eq
 rw[d.m1,(d.BSv u).1,mul_zero,zero_add,(d.chain l u).1] at v
 rw[d.m2,(d.BSv u).1,(d.BSv u).2.1,mul_zero,mul_zero,zero_add,zero_add,(d.chain l u).2.1] at w
 constructor
 ·apply mul_right_cancel₀ ht
  rw[v,mul_assoc,q5,y5,div_mul_cancel₀ _ ht]
 ·apply mul_right_cancel₀ ht
  rw[w,add_mul,mul_assoc _ (q5 s u),mul_assoc _ (q6 s u),q5,q6,y5,y6,div_mul_cancel₀ _ ht,div_mul_cancel₀ _ ht]
theorem F9z:
  d.d1 (g1 s u)=0∧d.d2 (g1 s u)=d.d1 u^2*g3 s u∧
  d.d1 (g2 s u)=d.d1 u*g3 s u∧d.d2 (g2 s u)=d.d2 u*g3 s u∧
  d.d1 (g3 s u)=0∧d.d2 (g3 s u)=0:=by
 have ZI (a b:F):
   d.d1 (a^8+u^4*b^8)=0∧d.d2 (a^8+u^4*b^8)=0:=by
  simp only[map_add,d.m1,d.m2,(d.D8s a).1,(d.D8s a).2.1,(d.D8s b).1,
   (d.D8s b).2.1,(d.BSv u).1,(d.BSv u).2.1,zero_mul,mul_zero,add_zero,and_self]
 have x:d.d1 (c1 s u)=0∧d.d2 (c1 s u)=0:=ZI _ _
 have y0:d.d1 (c2 s u)=0∧d.d2 (c2 s u)=0:=ZI _ _
 have z:d.d1 (c3 s u)=0∧d.d2 (c3 s u)=0:=ZI _ _
 simp only[g1,g2,g3,map_add,d.m1,d.m2,x.1,x.2,y0.1,y0.2,z.1,z.2,
  d.sq1,d.sq2,mul_zero,zero_mul,add_zero,zero_add,and_self]
theorem Jo5 (du:d.d1 u≠0) (inv:g s u*g y u=1) (hu:u≠0):
  q5 s u*g y u+q4 s u*g1 y u+g3 s u*g2 y u+g2 s u*g3 y u+g1 s u*q4 y u+g s u*q5 y u=0∧
  q6 s u*g y u+q5 s u*g1 y u+q4 s u*g2 y u+g3 s u*g3 y u+g2 s u*q4 y u+g1 s u*q5 y u+g s u*q6 y u=0:=by
 obtain ⟨_,_,_,h⟩:=LKE s y u d du inv
 have h4:q4 s u*g y u+g3 s u*g1 y u+g2 s u*g2 y u+g1 s u*g3 y u+g s u*q4 y u=0:=by
  rw[Euh _ _ hu,Euh _ _ hu]
  linear_combination h+CharTwo.two_eq_zero (R:=F)*(g s u*g y u/u^4)
 have a:=congrArg d.d1 h4
 have b:=congrArg d.d2 h4
 obtain ⟨s1,s2,s3,s4,s5,s6⟩:=F9z s u d
 obtain ⟨r1,r2,r3,r4,r5,r6⟩:=F9z y u d
 simp only[map_zero,map_add,d.m1,d.m2,s1,s2,s3,s4,s5,s6,r1,r2,r3,r4,r5,r6,
  (d.chain s u).1,(d.chain s u).2.1,(d.chain y u).1,(d.chain y u).2.1,
  (GAS s u d hu).1,(GAS s u d hu).2,
  (GAS y u d hu).1,(GAS y u d hu).2,zero_mul,mul_zero,add_zero,zero_add] at a b
 constructor
 ·apply mul_left_cancel₀ du
  linear_combination a
 ·apply mul_left_cancel₀ (pow_ne_zero 3 du)
  linear_combination d.d1 u*b-d.d2 u*a-CharTwo.two_eq_zero (R:=F)*(d.d1 u^3*g3 s u*g3 y u)
end
section
def u4f (P Q R S T U:F):F:=
 Q*R^2*S+Q^3*U+P^2*S*U+Q*S*U+P^2*T^2+Q*T^2+R^4+R^2*U+Q^2*S^2+S^3
private theorem K5 (a b c d e f P Q R S T U:F)
  (a1:a=P) (a2:b=P^2+Q) (a3:c=P^3+R)
  (a4:d=P^4+P^2*Q+Q^2+S)
  (a5:e+d*P+c*Q+b*R+a*S+T=0)
  (a6:f+e*P+d*Q+c*R+b*S+a*T+U=0):
  b*d*f+b*e^2+c^2*f+d^3=u4f P Q R S T U:=by
 subst a b c d
 have a5':e=P^5+P*Q^2+P^2*R+T:=by
  linear_combination a5-CharTwo.two_eq_zero (R:=F)*(P^5+P*Q^2+P^2*R+T+P^3*Q+P*S+Q*R)
 subst e
 have a6':f=P^6+P^4*Q+Q^3+R^2+P^2*S+U:=by
  linear_combination a6-CharTwo.two_eq_zero (R:=F)*(P^6+P^4*Q+Q^3+R^2+P^2*S+U+P^2*Q^2+P^3*R+P*T+Q*S)
 subst f
 unfold u4f
 linear_combination CharTwo.two_eq_zero (R:=F)*(2*P^12+4*P^10*Q+6*P^8*Q^2+7*P^6*Q^3+3*P^8*S+5*P^6*Q*S+5*P^4*Q^4+6*P^4*Q^2*S+3*P^2*Q^5+Q^6+4*P^2*Q^3*S+2*Q^4*S+2*P^6*R^2+2*P^4*Q*R^2+P^2*Q^2*R^2+Q^3*R^2+P^2*R^2*S+2*P^4*S^2+2*P^2*Q*S^2+P^6*U+P^4*Q*U+P^2*Q^2*U+2*P^9*R+2*P^7*Q*R+P^7*T+P^5*Q*T+P^5*Q^2*R+2*P^3*Q^3*R+P^3*Q^2*T+P*Q^3*T+P^4*R*T+P^2*Q*R*T+P^3*R^3+P^5*R*S+P^3*R*U+Q^2*S^2)
variable (s y:Coeff F) (u:F) (d:AEP F)
theorem SMv (du:d.d1 u≠0) (inv:g s u*g y u=1)
  (hu:u≠0) (hs:g s u≠0) (hy:g y u≠0):
  (g2 s u/g s u)*(q4 s u/g s u)*(q6 s u/g s u)+
   (g2 s u/g s u)*(q5 s u/g s u)^2+(g3 s u/g s u)^2*(q6 s u/g s u)+
    (q4 s u/g s u)^3=
  u4f (g1 y u/g y u) (g2 y u/g y u) (g3 y u/g y u) (q4 y u/g y u)
   (q5 y u/g y u) (q6 y u/g y u):=by
 obtain ⟨a,b,c,e⟩:=IcA s y u d du inv hs hy
 obtain ⟨p,q⟩:=Jo5 s y u d du inv hu
 apply K5 (g1 s u/g s u) _ _ _ _ _ _ _ _ _ _ _ a b c
 ·rw[Euh _ _ hu,Euh _ _ hu]
  rw[add_div,add_div,div_right_comm (g s u),div_right_comm (g y u),div_self hs,div_self hy]
  linear_combination e
 ·field_simp
  linear_combination p
 ·field_simp
  linear_combination q
theorem SMq (du:d.d1 u≠0) (inv:g (A8O s) u*g y u=1)
  (hu:u≠0) (hs:g s u≠0) (hs':g (A8O s) u≠0) (hy:g y u≠0) (A:F):
  B1Y s u A=(g (A8O s) u/g s u)^3*
   (A^21*u4f (g1 y u/g y u) (g2 y u/g y u) (g3 y u/g y u) (q4 y u/g y u)
     (q5 y u/g y u) (q6 y u/g y u)):=by
 rw[← SMv (A8O s) y u d du inv hu hs' hy,q4,q5,q6,SlI]
 have h2:g2 (A8O s) u=g2 s u:=rfl
 have h3:g3 (A8O s) u=g3 s u:=rfl
 rw[h2,h3,B1Y,CMr]
 field_simp
end
section
variable (p:AZk F)
omit [CharP F 2] in
theorem SMu {A P Q R S T U:F} {l:ℤ} (hl:0≤l)
  (a:p.lb A 0)
  (hP:p.lb (A*P) (-l))
  (hQ:p.lb (A^3*Q) (-l))
  (hR:p.lb (A^4*R) (-l))
  (hS:p.lb (A^7*S) (-l))
  (hT:p.lb (A^8*T) (-l))
  (hU:p.lb (A^10*U) (-l)):
  p.lb (A^21*u4f P Q R S T U) (-4*l):=by
 have eq:A^21*u4f P Q R S T U=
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
 rw[eq]
 have t0:=((((a.AEK 3 (by decide)).mul hQ).mul (hR.AEK 2 (by decide))).mul hS).weaken (m:= -4*l) (by omega)
 have t1:=(((a.AEK 2 (by decide)).mul (hQ.AEK 3 (by decide))).mul hU).weaken (m:= -4*l) (by omega)
 have t2:=((((a.AEK 2 (by decide)).mul (hP.AEK 2 (by decide))).mul hS).mul hU).weaken (m:= -4*l) (by omega)
 have t3:=(((a.mul hQ).mul hS).mul hU).weaken (m:= -4*l) (by omega)
 have t4:=(((a.AEK 3 (by decide)).mul (hP.AEK 2 (by decide))).mul (hT.AEK 2 (by decide))).weaken (m:= -4*l) (by omega)
 have t5:=(((a.AEK 2 (by decide)).mul hQ).mul (hT.AEK 2 (by decide))).weaken (m:= -4*l) (by omega)
 have t6:=((a.AEK 5 (by decide)).mul (hR.AEK 4 (by decide))).weaken (m:= -4*l) (by omega)
 have t7:=(((a.AEK 3 (by decide)).mul (hR.AEK 2 (by decide))).mul hU).weaken (m:= -4*l) (by omega)
 have t8:=((a.mul (hQ.AEK 2 (by decide))).mul (hS.AEK 2 (by decide))).weaken (m:= -4*l) (by omega)
 have t9:=(hS.AEK 3 (by decide)).weaken (m:= -4*l) (by omega)
 exact (((((((((t0.add t1).add t2).add t3).add t4).add t5).add t6).add t7).add t8).add t9)
variable (s:Coeff F) (u:F) (d:AEP F) (J e:F)
theorem ID8 {t:F} (hc:B85 d t) (ht:t≠0) (htv:p.ord t=1)
  (hu:e*u=J) (un:u≠0)
  (a:p.lb (e*d.d1 J+J*d.d1 e) 0) (b:p.lb (Bzm d J e) 0) (den:p.lb e 0)
  (z:p.lb ((e*d.d1 J+J*d.d1 e)^7*y4 s u) 0):
  let A:=e*d.d1 J+J*d.d1 e
  p.lb (A^8*y5 s u) 0∧p.lb (A^10*y6 s u) 0:=by
 obtain ⟨r1,r2,_,_⟩:=p.umY d hc ht htv _ z
 have a2:=(p.umY d hc ht htv _ a).2.1
 obtain ⟨x,y⟩:=Mvo s u d J e un hu hc
 dsimp only
 rw[x,y]
 have z1:=((den.AEK 2 (by decide)).mul r1).weaken (m:=0) (by decide)
 have z2:=((a.mul (den.AEK 4 (by decide))).mul r2).weaken (m:=0) (by decide)
 have z3:=(((den.AEK 4 (by decide)).mul a2).mul z).weaken (m:=0) (by decide)
 have z4:=(((den.AEK 3 (by decide)).mul b).mul r1).weaken (m:=0) (by decide)
 exact ⟨z1,(z2.add z3).add z4⟩
omit [CharP F 2] in
theorem Ha8 {x y:F} {l:ℤ} (hy:y≠0) (hv:p.ord y=l)
  (h:p.lb (x/y) (-l)):p.lb x 0:=by
 have yh:p.lb y l:=Or.inr hv.ge
 have h0:=h.mul yh
 rw[div_mul_cancel₀ _ hy] at h0
 exact h0.weaken (by omega)
end
section
variable (s:Coeff F) (u:F) (d:AEP F) (J e:F) (p:AZk F)
omit [CharP F 2] in
theorem G2s {A:F} (hg:g s u≠0)
  {a b c r x y m:ℤ} (ha:p.lb A a)
  (hb:p.lb (t2 s u A) b) (hc:p.lb (t3 s u A) c)
  (hr:p.lb (A^7*y4 s u/g s u) r)
  (hx:p.lb (A^8*y5 s u/g s u) x)
  (hy:p.lb (A^10*y6 s u/g s u) y)
  (Kw:m≤a+b+r+y∧m≤2*a+b+2*x∧m≤3*a+2*c+y∧m≤3*r):
  p.lb (B1Y s u A) m:=by
 rw[M4D s u A hg]
 have z1:=(((ha.mul hb).mul hr).mul hy).weaken (m:=m) (by omega)
 have z2:=(((ha.AEK 2 (by decide)).mul hb).mul (hx.AEK 2 (by decide))).weaken (m:=m) (by omega)
 have z3:=(((ha.AEK 3 (by decide)).mul (hc.AEK 2 (by decide))).mul hy).weaken (m:=m) (by omega)
 exact ((z1.add z2).add z3).add ((hr.AEK 3 (by decide)).weaken (by omega))
theorem SUi {t:F} (hc:B85 d t) (ht:t≠0) (htv:p.ord t=1)
  (hu:e*u=J) (un:u≠0) (du:d.d1 u≠0) (hg:g s u≠0)
  (ns:∀ z:F,z^2≠u) (us:p.ord u=0)
  (a:p.lb (e*d.d1 J+J*d.d1 e) 0) (b:p.lb (Bzm d J e) 0)
  (c:p.lb (CUH d J e) 0) (r:p.lb (DAS d J e) 0) (den:p.lb e 0)
  {k:ℤ} (go:p.ord (g s u)= -k):
  p.lb (B1Y s u (e*d.d1 J+J*d.d1 e)) (if k≤0 then 3*k else -4*k):=by
 let A:=e*d.d1 J+J*d.d1 e
 have v4:=p.pow un 4
 have a7:=(a.AEK 7 (by decide)).weaken (m:=0) (by decide)
 by_cases h:k≤0
 ·rw[ite_eq_left h]
  have gv:p.lb (g s u) 0:=Or.inr (by omega)
  have uv:p.lb u 0:=Or.inr us.ge
  obtain ⟨r1,r2,r3,r4⟩:=p.umY d hc ht htv _ gv
  obtain ⟨_,l2,l3,l4⟩:=B03 s u d J e p hu hg a b c r den r1 r2 r3 r4
   (BVu:=k) (BLa:=k) (BUM:=k) (BZh:=k) (by omega)
  have t4v:p.lb (A^7*g4 s u) 0:=
   Ha8 p hg go (l4.weaken (by omega))
  have Z:p.lb (A^7*y4 s u) 0:=by
   rw[HhD s u un,mul_add]
   exact t4v.add ((a7.mul ((gv.add uv).div (pow_ne_zero 4 un))).weaken (by omega))
  obtain ⟨Y5,Y6⟩:=ID8 p s u d J e hc ht htv hu un a b den Z
  exact G2s s u p hg a l2 l3 (Z.div hg) (Y5.div hg) (Y6.div hg) (by omega)
 rw[ite_eq_right h]
 obtain ⟨hs,gs⟩:=p.lt hg un (by omega)
 rw[←C6b] at hs gs
 obtain ⟨y,iy⟩:=u1z (u4r hc.split ns) (g (A8O s) u)⁻¹
 have yn:g y u≠0:=by rw[←iy];exact inv_ne_zero hs
 have inv:g (A8O s) u*g y u=1:=by rw[←iy,mul_inv_cancel₀ hs]
 have yo:p.ord (g y u)=k:=by
  have:=p.mul hs yn
  rw[inv,CG5] at this
  omega
 have yh:p.lb (g y u) 0:=Or.inr (by omega)
 obtain ⟨r1,r2,r3,r4⟩:=p.umY d hc ht htv _ yh
 obtain ⟨l1,l2,l3,l4⟩:=B03 y u d J e p hu yn a b c r den r1 r2 r3 r4
  (BVu:= -k) (BLa:= -k) (BUM:= -k) (BZh:= -k) (by omega)
 have t4v:p.lb (A^7*g4 y u) 0:=Ha8 p yn yo l4
 have Z:p.lb (A^7*y4 (A8O y) u) 0:=by
  change p.lb (A^7*q4 y u) 0
  rw[Euh y u un,mul_add]
  exact t4v.add ((a7.mul (yh.div (pow_ne_zero 4 un))).weaken (by omega))
 obtain ⟨Y5,Y6⟩:=ID8 p (A8O y) u d J e hc ht htv hu un a b den Z
 have ratio:p.lb (g (A8O s) u/g s u) 0:=Or.inr (by rw[p.div hs hg];omega)
 rw[SMq s y u d du inv un hg hs yn]
 have x:p.lb (A^21*u4f (g1 y u/g y u) (g2 y u/g y u)
   (g3 y u/g y u) (q4 y u/g y u) (q5 y u/g y u) (q6 y u/g y u)) (-4*k):=by
  apply SMu p (by omega) a
  ·rw[←mul_div_assoc];exact l1
  ·rw[←mul_div_assoc];exact l2
  ·rw[←mul_div_assoc];exact l3
  ·rw[←mul_div_assoc];exact (Z.div yn).weaken (by omega)
  ·rw[←mul_div_assoc];exact (Y5.div yn).weaken (by omega)
  ·rw[←mul_div_assoc];exact (Y6.div yn).weaken (by omega)
 exact ((ratio.AEK 3 (by decide)).mul x).weaken (by omega)
end
section
variable (s:Coeff F) (u:F) (d:AEP F) (J e:F) (p:AZk F)
theorem EsM {t:F} (hc:B85 d t) (ht:t≠0)
  (htv:p.ord t=1∨p.ord t= -1) (hu:e*u=J) (un:u≠0)
  (hg:g s u≠0) {a b k r x y:ℤ}
  (ha:p.lb (e*d.d1 J+J*d.d1 e) a) (hb:p.lb (Bzm d J e) b)
  (den:p.lb e k)
  (z:p.lb ((e*d.d1 J+J*d.d1 e)^7*y4 s u/g s u) r)
  (Kw:x≤2*k+r-p.ord t∧y≤a+4*k+r-2*p.ord t∧y≤3*k+b+r-p.ord t):
  let A:=e*d.d1 J+J*d.d1 e
  p.lb (A^8*y5 s u/g s u) x∧p.lb (A^10*y6 s u/g s u) y:=by
 let A:=e*d.d1 J+J*d.d1 e
 have gv:p.lb (g s u) (p.ord (g s u)):=Or.inr (le_refl _)
 have zg:=z.mul gv
 rw[div_mul_cancel₀ _ hg] at zg
 obtain ⟨r1,r2,_,_⟩:=p.Brb d hc ht htv _ _ zg
 have a2:=(p.Brb d hc ht htv _ _ ha).2.1
 obtain ⟨xx,yy⟩:=Mvo s u d J e un hu hc
 dsimp only
 rw[xx,yy]
 have z1:=((den.AEK 2 (by decide)).mul r1).div hg
 have z2:=((ha.mul (den.AEK 4 (by decide))).mul r2).weaken (m:=y+p.ord (g s u)) (by omega)
 have z3:=(((den.AEK 4 (by decide)).mul a2).mul zg).weaken (m:=y+p.ord (g s u)) (by omega)
 have z4:=(((den.AEK 3 (by decide)).mul hb).mul r1).weaken (m:=y+p.ord (g s u)) (by omega)
 exact ⟨z1.weaken (by omega),(((z2.add z3).add z4).div hg).weaken (by omega)⟩
theorem SQf {t:F} (hc:B85 d t) (ht:t≠0) (htv:p.ord t=1)
  (hu:e*u=J) (un:u≠0) (hg:g s u≠0)
  {f:F} (hf:u/g s u=f) (hp:f+1≠0)
  {m z:ℤ} (hm:2≤m) (hz:0≤z) (eo:p.ord e=z) (uo:p.ord u=m-z)
  (am:m-1≤p.ord (e*d.d1 J+J*d.d1 e))
  (b:p.lb (Bzm d J e) 0) (c:p.lb (CUH d J e) 0) (r:p.lb (DAS d J e) 0):
  let A:=e*d.d1 J+J*d.d1 e
  p.lb (B1Y s u A) (3*p.ord (f+1)-3):=by
 let A:=e*d.d1 J+J*d.d1 e
 let w:=A8O s
 have ratio:g w u/g s u=f+1:=by rw[C6b,add_div,div_self hg,hf,add_comm]
 have hw:g w u≠0:=by
  intro hn
  rw[hn,zero_div] at ratio
  exact hp ratio.symm
 have ac:p.lb A (m-1):=Or.inr am
 have den:p.lb e z:=Or.inr eo.ge
 have gv:p.lb (g w u) (p.ord (g w u)):=Or.inr (le_refl _)
 obtain ⟨a1,a2,a3,a4⟩:=p.Brb d hc ht (Or.inl htv) _ _ gv
 obtain ⟨_,q2,q3,q4⟩:=B03 w u d J e p hu hw ac b c r den a1 a2 a3 a4
  (BVu:= -1) (BLa:= -1) (BUM:= -2) (BZh:= -1) (by omega)
 have Bur:p.lb (g w u/g s u) (p.ord (f+1)):=Or.inr (by rw[ratio])
 have t2s:p.lb (t2 s u A) (p.ord (f+1)-1):=by
  have eq:t2 s u A=t2 w u A*(g w u/g s u):=by
   unfold t2
   rw[←mul_div_assoc,div_mul_cancel₀ _ hw]
   rfl
  rw[eq]
  exact (q2.mul Bur).weaken (by omega)
 have t3s:p.lb (t3 s u A) (p.ord (f+1)-2):=by
  have eq:t3 s u A=t3 w u A*(g w u/g s u):=by
   unfold t3
   rw[←mul_div_assoc,div_mul_cancel₀ _ hw]
   rfl
  rw[eq]
  exact (q3.mul Bur).weaken (by omega)
 have z4:p.lb (A^7*y4 s u/g s u) (p.ord (f+1)-1):=by
  rw[F9o _ _ _ un hg,hf,add_comm (1:F)]
  have eq:t4 s u A=t4 w u A*(g w u/g s u):=by
   unfold t4
   rw[←mul_div_assoc,div_mul_cancel₀ _ hw]
   rfl
  have ro:=congrArg p.ord ratio
  rw[eq,←ratio]
  exact ((q4.mul Bur).weaken (by omega)).add
   ((((ac.AEK 3 (by decide)).mul ((ac.div un).AEK 4 (by decide))).mul Bur).weaken (by omega))
 obtain ⟨y5,y6⟩:=EsM s u d J e p hc ht (Or.inl htv) hu un hg ac b den z4
  (x:=p.ord (f+1)-2) (y:=p.ord (f+1)-2) (by omega)
 exact G2s s u p hg ac t2s t3s z4 y5 y6 (by omega)
end
section
variable (s:Coeff F) (u:F) (d:AEP F) (J e:F) (p:AZk F)
theorem O3C {t:F} (hc:B85 d t) (ht:t≠0) (htv:p.ord t=1)
  (hu:e*u=J) (un:u≠0) (hg:g s u≠0)
  {z:ℤ} (hz:1≤z) (eo:p.ord e=z) (uo:p.ord u= -z)
  (a:p.lb (e*d.d1 J+J*d.d1 e) 0)
  (b:p.lb (Bzm d J e) 0) (c:p.lb (CUH d J e) 0) (r:p.lb (DAS d J e) 0):
  let A:=e*d.d1 J+J*d.d1 e
  p.lb (B1Y s u A) (3*min 0 (p.ord (u/g s u))):=by
 let A:=e*d.d1 J+J*d.d1 e
 let l:=min 0 (p.ord (u/g s u))
 have hl:l≤0:=min_le_left _ _
 have den:p.lb e z:=Or.inr eo.ge
 have gv:p.lb (g s u) (p.ord (g s u)):=Or.inr (le_refl _)
 obtain ⟨a1,a2,a3,a4⟩:=p.Brb d hc ht (Or.inl htv) _ _ gv
 obtain ⟨_,q2,q3,q4⟩:=B03 s u d J e p hu hg a b c r den a1 a2 a3 a4
  (BVu:=0) (BLa:=0) (BUM:=0) (BZh:=0) (by omega)
 have one:p.lb (1:F) l:=Or.inr (by rw[CG5];exact hl)
 have fv:p.lb (u/g s u) l:=Or.inr (min_le_right _ _)
 have z4:p.lb (A^7*y4 s u/g s u) l:=by
  rw[F9o _ _ _ un hg]
  exact (q4.weaken hl).add ((((a.AEK 3 (by decide)).mul
   ((a.div un).AEK 4 (by decide))).mul (one.add fv)).weaken (by omega))
 obtain ⟨y5,y6⟩:=EsM s u d J e p hc ht (Or.inl htv) hu un hg a b den z4
  (x:=l) (y:=l) (by omega)
 exact G2s s u p hg a q2 q3 z4 y5 y6 (by omega)
theorem SKF {t:F} (hc:B85 d t) (ht:t≠0) (htv:p.ord t= -1)
  (hu:e*u=J) (un:u≠0) (hg:g s u≠0) (u0:p.ord u≤0) {P z:ℤ}
  (hz:2*z≤P) (_z0:0≤z) (den:p.lb e (-z))
  (a:p.lb (e*d.d1 J+J*d.d1 e) (-P)) (b:p.lb (e*d.d2 J+J*d.d2 e) (-P))
  (c:p.lb (e*d.d3 J+J*d.d3 e) (-P)) (r:p.lb (e*d.d4 J+J*d.d4 e) (-P)):
  let A:=e*d.d1 J+J*d.d1 e
  p.lb (B1Y s u A) (-21*P+3*min 0 (p.ord (u/g s u)-4*p.ord u)):=by
 obtain ⟨e1,e2,e3,_⟩:=p.Brb d hc ht (Or.inr htv) e (-z) den
 obtain ⟨B,C,D⟩:=p.DZs d den (e1.weaken (by omega)) (e2.weaken (by omega))
  (e3.weaken (by omega)) a b c r
 have g0:p.lb (g s u) (p.ord (g s u)):=Or.inr (le_refl _)
 obtain ⟨g1',g2',g3',g4'⟩:=p.Brb d hc ht (Or.inr htv) _ _ g0
 obtain ⟨_,q2,q3,q4⟩:=B03 s u d J e p hu hg a B C D den g1' g2' g3' g4'
  (BVu:= -P) (BLa:= -3*P) (BUM:= -4*P) (BZh:= -7*P) (by omega)
 let A:=e*d.d1 J+J*d.d1 e
 let l:=min 0 (p.ord (u/g s u)-4*p.ord u)
 have hl:l≤0:=min_le_left _ _
 have one:p.lb (1:F) 0:=Or.inr (CG5 p).ge
 have fv:p.lb (u/g s u) (p.ord (u/g s u)):=Or.inr (le_refl _)
 have z4:p.lb (A^7*y4 s u/g s u) (-7*P+l):=by
  rw[F9o _ _ _ un hg]
  have v:=(one.weaken (m:=min 0 (p.ord (u/g s u))) (by omega)).add (fv.weaken (by omega))
  exact (q4.weaken (by omega)).add ((((a.AEK 3 (by decide)).mul
   ((a.div un).AEK 4 (by decide))).mul v).weaken (by omega))
 obtain ⟨y5,y6⟩:=EsM s u d J e p hc ht (Or.inr htv) hu un hg a B den z4
  (x:= -8*P+l) (y:= -10*P+l) (by omega)
 exact G2s s u p hg a q2 q3 z4 y5 y6 (by omega)
end
end
end ProximityPrize.SubmissionBinaryLower.FifthJet.ABt
namespace ProximityPrize.SubmissionBinaryLower.FifthJet
section
set_option maxHeartbeats 1500000
open Polynomial ubQ
noncomputable section
def ABt.un2 (m z b ν T:ℤ):Prop:=
 (m=0→z=0→(if b≤0 then 3*b else max (-4*b) (-12))≤T)∧
 (m=0→0<z→3*min 0 b≤T)∧
 (m=1→ABt.MtA b ν T)∧
 (2≤m→3*ν-3≤T)
namespace Native
open ABt
variable {F:Type*} [Field F] [CharP F 2]
local notation "E" => FractionRing F[X]
local notation "φ" => algebraMap F[X] E
variable {d:AEP (FractionRing F[X])}
variable (N:Native (F:=F) d)
include N
theorem SKL (p:AZk E)
  (src:∀ v:E,∃ a b:E,v=a^2+φ X*b^2)
  (infty:∀ a:F[X],p.ord (φ a)= -(a.natDegree:ℤ))
  (s:Coeff E) (J e:F[X]) (hJ:φ J≠0) (he:φ e≠0)
  (hg:g s (φ J/φ e)≠0) (P:ℤ)
  (hz:2*(e.natDegree:ℤ)≤P) (deg:e.natDegree≤J.natDegree)
  (Kw:∀ i:ℕ,((e*hasseDeriv i J+J*hasseDeriv i e).natDegree:ℤ)≤P):
  let A:=φ ((J*e).derivative)
  let u:=φ J/φ e
  p.lb (B1Y s u A) (-21*P+3*min 0 (p.ord (u/g s u)-4*p.ord u)):=by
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
 apply SKF s (φ J/φ e) d (φ J) (φ e) p (N.u9J src) xn xt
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
theorem SDj (p:AZk E)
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
  B1Y s u A≠0→un2 m (p.ord (φ e)) (p.ord f) (p.ord (f+1)) (p.ord (B1Y s u A)):=by
 dsimp only
 intro hn
 by_cases hm:p.ord (φ J)=1
 ·obtain ⟨av,us,_⟩:=(N.uye p src x BbG s J e hJ he ha hg).2.2.2.2.2.2 hm (WU hm)
  exact ⟨fun h=>by omega,fun h=>by omega,fun _=>
   Sla s (φ J/φ e) _ p (div_ne_zero hJ he) us hg ha av hn fn fp hf,fun h=>by omega⟩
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
 rw[←N.Brc] at hn ⊢
 let u:=φ J/φ e
 let A:=φ e*d.d1 (φ J)+φ J*d.d1 (φ e)
 have hc:=N.ulb src x
 have heq:φ e*u=φ J:=mul_div_cancel₀ _ he
 have un:=div_ne_zero hJ he
 have av:p.lb A 0:=Or.inr a0
 have B:=b.weaken (m:=0) (by decide)
 have C':=c.weaken (m:=0) (by decide)
 have D:=r.weaken (m:=0) (by decide)
 have uo:=p.div hJ he
 have go:=p.div un hg
 rw[fh] at go
 refine ⟨?_,?_,fun h=>False.elim (hm h),?_⟩
 ·intro j0 e0
  have us:p.ord u=0:=by unfold u;omega
  have os:p.ord (g s u)= -p.ord f:=by unfold u;omega
  have q:=(SUi s u d (φ J) (φ e) p hc xn xt heq un du hg ns us av B C' D den os).resolve_left hn
  by_cases h:p.ord f≤0
  ·simpa only [ite_eq_left h] using q
  ·rw[ite_eq_right h] at q ⊢
   apply max_le q
   have gv:p.lb (g s u) (p.ord (g s u)):=Or.inr (le_refl _)
   obtain ⟨a1,a2,a3,a4⟩:=p.Brb d hc xn (Or.inl xt) _ _ gv
   obtain ⟨_,q2,q3,q4⟩:=B03 s u d (φ J) (φ e) p heq hg av B C' D den a1 a2 a3 a4
    (BVu:= -1) (BLa:= -2) (BUM:= -3) (BZh:= -4) (by omega)
   have fv:p.lb (u/g s u) 0:=Or.inr (by rw[fh];omega)
   have one:p.lb (1:E) 0:=Or.inr (CG5 p).ge
   have z4:p.lb (A^7*y4 s u/g s u) (-4):=by
    rw[F9o _ _ _ un hg]
    exact q4.add ((((av.AEK 3 (by decide)).mul
     ((av.div un).AEK 4 (by decide))).mul (one.add fv)).weaken (by omega))
   obtain ⟨y5,y6⟩:=EsM s u d (φ J) (φ e) p hc xn (Or.inl xt) heq un hg av B den z4
    (x:= -5) (y:= -6) (by omega)
   exact (G2s s u p hg av q2 q3 z4 y5 y6 (m:= -12) (by decide)).resolve_left hn
 ·intro j0 ep
  have q:=(O3C s u d (φ J) (φ e) p hc xn xt heq un hg ep rfl
   (by unfold u;omega) av B C' D).resolve_left hn
  rw[fh] at q
  exact q
 ·intro hm2
  exact (SQf s u d (φ J) (φ e) p hc xn xt heq un hg fh fp hm2 z0 rfl uo am B C' D).resolve_left hn
end Native
end
end
section
open Polynomial ubQ ABt
set_option maxHeartbeats 1500000
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "φ" => algebraMap F[X] E
def ABt.CRY (J e:F[X]) (f:E):Prop:=
 ∃ s:Coeff E,g s (φ J/φ e)=(φ J/φ e)/f∧
  B1Y s (φ J/φ e) (φ ((J*e).derivative))=0
def ABt.uBRa (J e:F[X]) (f:E) (H Z Y δ:ℤ):Prop:=
 ∃ v:E,v≠0∧4*H*Mb v≤21*(8*Z+Y)+12*max 0 δ∧
  ∀ x:F,un2 (J.rootMultiplicity x:ℤ) (e.rootMultiplicity x:ℤ)
   (ord x f) (ord x (f+1)) (ord x v)
theorem ABt.uCZu (J e:F[X]) (hJ:J≠0) (he:e≠0)
  (ha:(J*e).derivative≠0)
  (WU:∀ x:F,(J.rootMultiplicity x:ℤ)=1→(e.rootMultiplicity x:ℤ)=0)
  (f:E) (fn:f≠0) (f1:f+1≠0)
  (H Z Y:ℤ) (hh:0<H) (hz:Z=H*(e.natDegree:ℤ)) (hy:0≤Y)
  (Kw:∀ i:ℕ,4*H*((e*hasseDeriv i J+J*hasseDeriv i e).natDegree:ℤ)≤8*Z+Y)
  (deg:e.natDegree≤J.natDegree):
  CRY J e f∨
  uBRa J e f H Z Y (H*(Mb f-4*((J.natDegree:ℤ)-(e.natDegree:ℤ)))):=by
 obtain ⟨d,N⟩:=us7 F
 have hx:∀ P:F[X],P≠0→φ P≠0:=fun P hp=>
  (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr hp
 have ip (a:F[X]):(infinity F).ord (φ a)= -(a.natDegree:ℤ):=
  congrArg Neg.neg (AAJ a)
 have ep (x:F) (a:F[X]):(finite x).ord (φ a)=(a.rootMultiplicity x:ℤ):=
  AKm x a
 let u:=φ J/φ e
 let A:=φ ((J*e).derivative)
 have hn:A≠0:=hx _ ha
 have un:u≠0:=div_ne_zero (hx J hJ) (hx e he)
 obtain ⟨du,ns⟩:=N.u8P J e (hx e he) ha
 obtain ⟨s,hs⟩:=u1z (u4r ukv ns) (u/f)
 have hg:g s u≠0:=by rw[← hs];exact div_ne_zero un fn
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
 by_cases z:B1Y s u A=0
 ·exact Or.inl ⟨s,hs.symm,z⟩
 refine Or.inr ⟨B1Y s u A,z,?_,?_⟩
 ·have q1:=N.SKL (infinity F) ukv ip s J e
   (hx J hJ) (hx e he) hg P hp deg Bbg
  have high: -21*P+3*min 0 ((infinity F).ord (u/g s u)-4*(infinity F).ord u)
    ≤ -Mb (B1Y s u A):=q1.resolve_left z
  have uf:u/g s u=f:=by rw[←hs];exact div_div_cancel₀ un
  have us:(infinity F).ord u= -(J.natDegree:ℤ)+(e.natDegree:ℤ):=by
   unfold u
   rw[(infinity F).div (hx J hJ) (hx e he),ip,ip];omega
  rw[uf,us] at high
  change -21*P+3*min 0 (-Mb f-4*(-(J.natDegree:ℤ)+(e.natDegree:ℤ)))
   ≤ -Mb (B1Y s u A) at high
  rcases le_total (0:ℤ) (-Mb f-4*(-(J.natDegree:ℤ)+(e.natDegree:ℤ))) with v|v
  ·rw[min_eq_left v] at high
   linarith only[mul_le_mul_of_nonneg_left high hh.le,cost,
    le_max_left (0:ℤ) (H*(Mb f-4*((J.natDegree:ℤ)-(e.natDegree:ℤ))))]
  ·rw[min_eq_right v] at high
   linarith only[mul_le_mul_of_nonneg_left high hh.le,cost,
    le_max_right (0:ℤ) (H*(Mb f-4*((J.natDegree:ℤ)-(e.natDegree:ℤ))))]
 ·intro x
  rw[←ep x J,←ep x e]
  exact N.SDj (finite x) ukv x (ep x)
   s J e (hx J hJ) (hx e he) hn du ns hg (fun t=>by rw[ep];rw[ep] at t;exact WU x t)
   f fn f1 hs.symm z
end
end ProximityPrize.SubmissionBinaryLower.FifthJet
end
end UnitGroupOfJINative45

section UnitPriceFacts50
namespace ProximityPrize.SubmissionBinaryLower.ube
set_option maxHeartbeats 1800000
variable {K r w e v i a H G c L X b:ℤ}
theorem uy9 (he:0≤e∧e≤1) (hi:0≤ i) (hv:0≤v∧i+v≤1) (b0:0≤b) (bi:b≤ i) (ie:i+v≤e) (va:v=1→a=1):
 (v=1∧a=1∧e=1∧i=0∧b=0)∨(v=0∧e=1∧i=1∧b=1)∨
 (v=0∧e=1∧i=1∧b=0)∨(v=0∧e=1∧i=0∧b=0)∨(v=0∧e=0∧i=0∧b=0):=by
 by_cases vv:v=1
 ·have:=va vv
  lia
 lia
theorem IvV (ha:0≤a):a=0∨a=1∨a=2∨a=3∨4≤a:=by omega
theorem CR0 (ha:0≤a):a=0∨a=1∨a=2∨a=3∨a=4∨a=5∨a=6∨7≤a:=by omega
theorem u7u (q:AtH K r w e v i a H G c L X)
 (hw:w≤r+i) (O1:e=1→w<r) (hn:w<0→ -w≤K) (hv3:v=1→e=0∧2≤r∧w≤0∧(w<0→1-w≤K)):
 (e+2*v≤r)∧(e+2*v-i≤r-w)∧(2*v-i≤K)∧(-i≤K+w):=by
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  have vre:e+2*v ≤ r:=by clear * - hr hp he hv hv3 hi; by_cases h:v=1<;>omega
  have vrw:e+2*v-i ≤ r-w:=by clear * - hi hv hw hv3 O1 he; by_cases h:v=1<;>omega
  have vk:2*v-i≤K:=by clear * - hi hK hv hv1 hv3; omega
  have vw : -i≤K+w:=by clear * - hi hK hn; omega
  exact ⟨vre,vrw,vk,vw⟩
theorem u0t (q:AtH K r w e v i a H G c L X)
 (b0:0≤b) (bi:b≤ i) (so:4*v-3*i+b≤2*K-w) (CqY:16∣H) (hG:H≤G) (hw:w≤r) (ATR:2*G-i≤r∨2*G+a≤w+r):
 (v≤a)∧(e≤2*K-w+4*i-4*v-b+r-w)∧(G≤r)∧(H+e≤r):=by
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  have va:v≤a:=by
   clear * - hv hi ha hv1
   by_cases v1:v=1
   ·have:=(hv1 v1).1
    omega
   omega
  have residual:e≤2*K-w+4*i-4*v-b+r-w:=by
   clear * - hw he so hp hi b0 bi
   by_cases iv:i=0<;>lia
  have rG:G≤ r:=by clear * - hw ATR ha hG hH hi hv; omega
  have re:H+e≤r:=by
   clear * - CqY hp he hG rG
   obtain ⟨l,hl⟩:=CqY
   omega
  exact ⟨va,residual,rG,re⟩
theorem u2X (q:AtH K r w e v i a H G c L X)
 (src:i=1→e=1) (hs3:3*w≤2*r+3*i-4*v) (hv3:16∣H∧(v=1→2≤r∧e=1)):
 (e≤r)∧(i≤r)∧(2*v≤r)∧(r=1→w≤ i):=by
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  have hre:e ≤ r:=by clear * - he hr hp; omega
  have hir:i ≤ r:=by clear * - hv hi hr hre src; omega
  have hrv:2*v ≤ r:=by clear * - hv hi hr hv3; omega
  have hw1:r=1 → w ≤ i:=by clear * - hs3 hv; omega
  exact ⟨hre,hir,hrv,hw1⟩
theorem u0u (q:AtH K r w e v i a H G c L X)
 (b0:0≤b) (bi:b≤ i) (so:4*v-3*i+b≤2*K-w) (src:i=1→e=1) (sv:v=1→e=1) (hwr:w=2*G+a-r) (h2r:w≤2*r+i-4*v) (h5:5*w≤4*G+4*r-2*e+5*i+2) (s y:ℤ) (se:s=2*K-w+3*i-4*v-b) (ye:y=3*r-2*G):
 (0≤s)∧(a-i+4*v≤y)∧(5*a+2*e-5*i-2≤3*y)∧((y-e)%2=0)∧(3*(a-i)+e≤2*y)∧(e+b≤s+a+i)∧(v=1→a=1)∧((s-e-a-i-b)%2=0)∧((y+2*G)%3=0)∧(i+v≤e):=by
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  subst s y
  let s:=2*K-w+3*i-4*v-b
  let y:=3*r-2*G
  have hs0:0≤s:=by unfold s;linarith
  have hy:a-i+4*v≤y:=by unfold y;linarith
  have hy':5*a+2*e-5*i-2≤3*y:=by unfold y;linarith
  have py:(y-e)%2=0:=by unfold y; clear * - hp; omega
  have hy3:3*(a-i)+e≤2*y:=by
   clear * - py hy hy' ha hi hv he src
   clear_value y
   by_cases h:i=1
   ·have:=src h
    have av:a=0∨a=1∨a=2∨a=3∨4≤a:=by omega
    rcases av with av|av|av|av|av<;>lia
   have iz:i=0:=by omega
   omega
  have ext:e+b≤s+a+i:=by
   have par:(s-e-a-i-b)%2=0:=by unfold s; clear * - hwr hp; lia
   clear * - par hs0 ha hi hv he b0 bi
   clear_value s
   omega
  have va:v=1→a=1:=fun h=>(hv1 h).1
  have sy:(s-e-a-i-b)%2=0:=by unfold s; clear * - hwr hp; omega
  have yi:(y+2*G)%3=0:=by unfold y;omega
  have ie:i+v≤e:=by
   clear * - he hi hv src sv
   by_cases vv:v=1
   ·have:=sv vv;omega
   by_cases ii:i=1
   ·have:=src ii;omega
   omega
  exact ⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩
end ProximityPrize.SubmissionBinaryLower.ube
end UnitPriceFacts50
