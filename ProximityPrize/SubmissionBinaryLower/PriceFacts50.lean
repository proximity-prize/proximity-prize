import ProximityPrize.SubmissionBinaryLower.GroupOfAlphaWallRows6436
import Mathlib.Tactic.Linarith
set_option Elab.async false
set_option linter.all false
section UnitGroupOfAlphaCost39
section
namespace ProximityPrize.SubmissionBinaryLower.Gj
set_option maxHeartbeats 1500000
noncomputable section
namespace KO
variable {F:Type*} [Field F] [CharP F 2]
variable (p:ael F) (s:agc F) (u:F)
def bAo (m b ν T:ℤ):Prop:=
 -2<=T/\(m=0->b=0->0<=T) ∧
 (m=1->(b=4 → -1<=T)/\(b=5->1<=T) ∧
  (b=0->(2<=ν->0<=T)/\(4<=ν->3<=T)))
lemma hSq {A f:F} (l:u≠0) (r:p.ord u=1) (B:g s u≠0)
  (P:A≠0) (Z:p.ord A=0) (D:f≠0) (G:f+1≠0)
  (H:g s u=u/f) (o:alt s u=0) (W:t2 s u A≠0):
  bAo 1 (p.ord f) (p.ord (f+1)) (p.ord (t2 s u A)):=by
 have M:p.ord (g s u)=1-p.ord f:=by rw[H,p.div l D,r]
 have e {n:ℤ} (N:p.lb (g2 s u) n):
   n-(1-p.ord f)<=p.ord (t2 s u A):=by
  have z:=(((p.alg P 3).mul N).div B).resolve_left W
  unfold t2
  omega
 have v:p.lb u 1:=Or.inr r.ge
 have X:=p.alg l 2
 have Y:=p.alg l 3
 have k:=p.alg l 4
 have a {n:ℤ} (lo: -4<=n) (y:p.lb (g s u) n):
   p.lb (c1 s u) (-4)/\p.lb (c2 s u) (-4)/\p.lb (c3 s u) (-4):=by
  obtain⟨_,b,c,d,_,t,i,j⟩:=p.uqY s u l (Or.inl r) n y
  have J:=aeh p (b:=0) b (by omega)
  have x:=aeh p (b:=0) c (by omega)
  have K:=aeh p (b:=0) d (by omega)
  have U:=aeh p (b:= -8) t (by omega)
  have Q:=aeh p (b:= -8) i (by omega)
  have S:=aeh p (b:= -8) j (by omega)
  exact⟨(J.weaken (by omega)).add ((k.mul U).weaken (by omega)),
   (x.weaken (by omega)).add ((k.mul Q).weaken (by omega)),
   (K.weaken (by omega)).add ((k.mul S).weaken (by omega))⟩
 refine⟨?_,fun h=> by omega,fun _=> ⟨?_,?_,?_⟩⟩
 ·obtain⟨_,_,c,d,_,_,i,j⟩:=p.uqY s u l (Or.inl r) (1-p.ord f) (Or.inr M.ge)
  have q:p.lb (c2 s u) (1-p.ord f-2):=(c.weaken (by omega)).add ((k.mul i).weaken (by omega))
  have w:p.lb (c3 s u) (1-p.ord f-3):=(d.weaken (by omega)).add ((k.mul j).weaken (by omega))
  have:=e (q.add ((v.mul w).weaken (by omega)))
  omega
 ·intro h
  obtain⟨_,c,d⟩:=a (n:=-4) (by omega) (Or.inr (by omega))
  have:=e (c.add ((v.mul d).weaken (by omega)))
  omega
 ·intro h
  obtain⟨b,c,d⟩:=a (n:=-4) (by omega) (Or.inr (by omega))
  have L:g s u*c2 s u=u^4*(c3 s u)^2+
    (u*c1 s u+u^2*c2 s u+u^3*c3 s u)*c2 s u:=by
   unfold g
   unfold alt at o
   linear_combination o-CharTwo.two_eq_zero (R:=F)*(u^4*(c3 s u)^2)
  have O:p.lb (g s u*c2 s u) (-7):=by
   rw[L]
   have V:=((v.mul b).add ((X.mul c).weaken (by omega))).add
    ((Y.mul d).weaken (by omega))
   exact((k.mul (d.QB 2 (by decide))).weaken (by omega)).add
    ((V.mul c).weaken (by omega))
  have q:p.lb (c2 s u) (-3):=by
   have I:=O.div B
   rw[mul_div_cancel_left₀ _ B] at I
   exact I.weaken (by omega)
  have:=e (q.add ((v.mul d).weaken (by omega)))
  omega
 ·intro h
  have C:p.lb (g (aop s) u) (1+p.ord (f+1)):=by
   rw[a9d,show g s u+u=u*(f+1)/f by rw[H];field_simp;ring]
   right
   rw[p.div (mul_ne_zero l G) D,p.mul l G,r,h];omega
  obtain⟨_,_,c,d,_,_,i,j⟩:=p.uqY (aop s) u l (Or.inl r) _ C
  simp only[aop] at c d i j
  constructor
  ·intro T
   have q:p.lb (c2 s u) 4:=((aeh p (b:=8) c (by omega)).weaken (by omega)).add
    ((k.mul (aeh p (b:=0) i (by omega))).weaken (by omega))
   have w:p.lb (c3 s u) 0:=(aeh p (b:=0) d (by omega)).add
    ((k.mul (aeh p (b:=0) j (by omega))).weaken (by omega))
   have:=e ((q.weaken (m:=1) (by omega)).add ((v.mul w).weaken (by omega)))
   omega
  ·intro T
   have q:p.lb (c2 s u) 4:=((aeh p (b:=8) c (by omega)).weaken (by omega)).add
    ((k.mul (aeh p (b:=0) i (by omega))).weaken (by omega))
   have w:p.lb (c3 s u) 4:=((aeh p (b:=8) d (by omega)).weaken (by omega)).add
    ((k.mul (aeh p (b:=0) j (by omega))).weaken (by omega))
   have:=e (q.add ((v.mul w).weaken (by omega)))
   omega
end KO
end
section
open Polynomial ubQ
noncomputable section
namespace KO
variable {F:Type*} [Field F] [CharP F 2]
variable (s:agc F) (u:F) (d:Om F) (J e:F) (p:ael F)
lemma lVR {t:F} (n:aLn d t) (o:t≠0) (h:p.ord t= -1)
  (G:e*u=J) (O:u≠0) (y:g s u≠0) (N:p.ord u<=0) {P z:ℤ}
  (I:2*z<=P) (Q:0<=z) (f:p.lb e (-z))
  (a:p.lb (e*d.d1 J+J*d.d1 e) (-P)) (b:p.lb (e*d.d2 J+J*d.d2 e) (-P))
  (c:p.lb (e*d.d3 J+J*d.d3 e) (-P)) (r:p.lb (e*d.d4 J+J*d.d4 e) (-P)):
  let A:=e*d.d1 J+J*d.d1 e
  p.lb (t2 s u A) (-3*P):=by
 obtain⟨q,v,w,_⟩:=p.aES d n o (Or.inr h) e (-z) f
 obtain⟨B,C,D⟩:=p.bmz d f (q.weaken (by omega)) (v.weaken (by omega))
  (w.weaken (by omega)) a b c r
 have x:p.lb (g s u) (p.ord (g s u)):=Or.inr (le_refl _)
 obtain⟨j,k,l,m⟩:=p.aES d n o (Or.inr h) _ _ x
 obtain⟨K,H,L,M⟩:=aIA s u d J e p G y a B C D f j k l m
  (j₁:= -P) (j₂:= -3*P) (j₃:= -4*P) (j₄:= -7*P) (by omega)
 exact H
end KO
namespace Ra
open KO
variable {F:Type*} [Field F] [CharP F 2]
local notation "E" => FractionRing F[X]
local notation "φ" => algebraMap F[X] E
variable {d:Om (FractionRing F[X])}
variable (N:Ra (F:=F) d)
include N
lemma diE (p:ael E)
  (h:∀ v:E,∃ a b:E,v=a^2+φ X*b^2)
  (c:∀ a:F[X],p.ord (φ a)= -(a.natDegree:ℤ))
  (s:agc E) (J e:F[X]) (j:φ J≠0) (f:φ e≠0)
  (k:g s (φ J/φ e)≠0) (P:ℤ)
  (l:2*(e.natDegree:ℤ)<=P) (deg:e.natDegree<=J.natDegree)
  (cap:∀ i:ℕ,((e*hasseDeriv i J+J*hasseDeriv i e).natDegree:ℤ)<=P):
  let A:=φ ((J*e).derivative)
  let u:=φ J/φ e
  p.lb (t2 s u A) (-3*P):=by
 have n:φ (X:F[X])≠0:=
  (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr X_ne_zero
 have o:p.ord (φ X)= -1:=by rw[c,natDegree_X];norm_num
 have q (i:ℕ):p.lb (φ e*φ (hasseDeriv i J)+φ J*φ (hasseDeriv i e)) (-P):=by
  right
  rw[← map_mul,← map_mul,← map_add,c]
  exact neg_le_neg (cap i)
 dsimp only
 rw[← N.aCG J e]
 have m:p.ord (φ J/φ e)<=0:=by rw[p.div j f,c,c];omega
 apply lVR s (φ J/φ e) d (φ J) (φ e) p (N.u9J h) n o
  (mul_div_cancel₀ _ f) (div_ne_zero j f) k m l (by omega)
 ·exact Or.inr (c e).ge
 ·rw[N.map1,N.map1]
  exact q 1
 ·rw[N.map2,N.map2]
  exact q 2
 ·rw[N.map3,N.map3]
  exact q 3
 ·rw[N.map4,N.map4]
  exact q 4
lemma hJh (p:ael E)
  (n:∀ v:E,∃ a b:E,v=a^2+φ X*b^2)
  (x:F) (k:∀ a:F[X],p.ord (φ a)=(a.rootMultiplicity x:ℤ))
  (s:agc E) (J e:F[X]) (K:φ J≠0) (D:φ e≠0)
  (i:φ ((J*e).derivative)≠0)
  (du:d.d1 (φ J/φ e)≠0) (ns:∀ z:E,z^2≠φ J/φ e)
  (G:g s (φ J/φ e)≠0) (R:p.ord (φ J)=1->p.ord (φ e)=0)
  (f:E) (Z:f≠0) (fp:f+1≠0) (hf:g s (φ J/φ e)=φ J/φ e/f):
  let A:=φ ((J*e).derivative)
  let u:=φ J/φ e
  let m:=p.ord (φ J)
  alt s u=0->t2 s u A≠0->bAo m (p.ord f) (p.ord (f+1)) (p.ord (t2 s u A)):=by
 dsimp only
 intro ah I
 by_cases L:p.ord (φ J)=1
 ·obtain⟨av,us,_⟩:=(N.uye p n x k s J e K D i G).2.2.2.2.2.2 L (R L)
  rw[L]
  exact hSq p s (φ J/φ e) (div_ne_zero K D) us G i av Z fp hf ah I
 classical
 have O:φ (X-C x)≠0:=
  (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr (X_sub_C_ne_zero _)
 have P:p.ord (φ (X-C x))=1:=by
  rw[k,rootMultiplicity_X_sub_C];simp
 have j (a:F[X]):0<=p.ord (φ a):=by rw[k];exact Int.natCast_nonneg _
 have t:p.lb (φ e) 0:=Or.inr (j _)
 have M:=p.umY d (N.ulb n x) O P (φ J) (Or.inr (j _))
 have w:=p.umY d (N.ulb n x) O P (φ e) t
 have B:p.lb (φ J) 0:=Or.inr (j _)
 have q {x y:E} (hx:p.lb x 0) (hy:p.lb y 0):
   p.lb (φ e*x+φ J*y) 0:=((t.mul hx).weaken (by decide)).add ((B.mul hy).weaken (by decide))
 obtain⟨b,c,r⟩:=p.bmz d t w.1 w.2.1 w.2.2.1 (q M.1 w.1)
  (q M.2.1 w.2.1) (q M.2.2.1 w.2.2.1) (q M.2.2.2 w.2.2.2)
 have Q:p.lb (φ e*d.d1 (φ J)+φ J*d.d1 (φ e)) (p.ord (φ ((J*e).derivative))):=by
  rw[N.aCG]
  exact Or.inr (le_refl _)
 let u:=φ J/φ e
 have gv:p.lb (g s u) (p.ord (g s u)):=Or.inr (le_refl _)
 have a0:=j ((J*e).derivative)
 have l:p.lb (φ e) (p.ord (φ e)):=Or.inr (le_refl _)
 have z0:=j e
 obtain⟨U,V,W,Y⟩:=p.aES d (N.ulb n x) O (Or.inl P) _ _ gv
 have S:φ e*u=φ J:=mul_div_cancel₀ _ D
 rw[←N.aCG] at I ⊢
 obtain⟨_,o,_,_⟩:=aIA s u d (φ J) (φ e) p S G Q b c r l U V W Y
  (j₁:= -1) (j₂:= -2) (j₃:= -3) (j₄:= -4) (by omega)
 refine⟨o.resolve_left I,?_,fun h=> False.elim (L h)⟩
 intro hz wa
 by_cases hp:1<=p.ord (φ e)
 ·obtain⟨_,H,_,_⟩:=aIA s u d (φ J) (φ e) p S G Q b c r l U V W Y
   (j₁:= -1) (j₂:= 0) (j₃:= -3) (j₄:= -4) (by omega)
  exact H.resolve_left I
 have gh:p.ord (g s u)=0:=by
  unfold u
  rw[hf,p.div (div_ne_zero K D) Z,p.div K D]
  omega
 obtain⟨r1,r2,r3,r4⟩:=p.umY d (N.ulb n x) O P (g s u)
  (Or.inr gh.ge)
 obtain⟨_,T,_,_⟩:=aIA s u d (φ J) (φ e) p S G Q b c r l r1 r2 r3 r4
  (j₁:= 0) (j₂:= 0) (j₃:= 0) (j₄:= 0) (by omega)
 exact T.resolve_left I
end Ra
end
end
noncomputable section
namespace KO
variable {F:Type*} [Field F] [CharP F 2]
variable (s:agc F) (u A:F)
lemma mm0 (d:u≠0) (b:g s u≠0) (c:g (aop s) u≠0):
  let r:=aop s
  let a:=g r u/g s u
  akQ s u A=(A^2*(t3 r u A)^2+t2 r u A*t4 r u A+
   t2 r u A*A^3*(A/u)^4)*a^2 ∧
  arl s u A=arl r u A*a^2:=by
 dsimp only
 constructor
 ·unfold akQ raw t2 t3 t4
  rw[dHc,← a9d]
  change A^10*(u^4*(g3 (aop s) u)^2+
   g2 (aop s) u*(g (aop s) u+u^4*g4 (aop s) u))/
   (u^4*g s u^2)=_
  field_simp
  ring
 ·unfold arl
  change A^6*alt (aop s) u/(u^2*g s u^2)=_
  field_simp
variable (d:Om F) (J e:F) (p:ael F)
lemma l4v {t:F} (T:aLn d t) (X:t≠0) (n:p.ord t=1)
  (Y:e*u=J) (C:u≠0) (D:g s u≠0)
  {f:F} (U:u/g s u=f) (W:f+1≠0)
  {m z:ℤ} (i:2<=m) (hz:0<=z) (P:p.ord e=z) (uo:p.ord u=m-z)
  (O:m-1<=p.ord (e*d.d1 J+J*d.d1 e))
  (b:p.lb (aIf d J e) 0) (c:p.lb (aUh d J e) 0) (r:p.lb (bbR d J e) 0):
  let A:=e*d.d1 J+J*d.d1 e
  p.lb (akQ s u A) (2*p.ord (f+1)-2+6*z) ∧
  p.lb (arl s u A) (2*p.ord (f+1)-2):=by
 let A:=e*d.d1 J+J*d.d1 e
 let w:=aop s
 have a:g w u/g s u=f+1:=by rw[a9d,add_div,div_self D,U,add_comm]
 have o:g w u≠0:=by
  intro V
  rw[V,zero_div] at a
  exact W a.symm
 have j:p.lb A (m-1):=Or.inr O
 have l:p.lb (A/u) (z-1):=(j.div C).weaken (by omega)
 have k:p.lb e z:=Or.inr P.ge
 have R:p.lb (g w u) (p.ord (g w u)):=Or.inr (le_refl _)
 obtain⟨K,L,M,N⟩:=p.aES d T X (Or.inl n) _ _ R
 obtain⟨Z,B,H,I⟩:=aIA w u d J e p Y o j b c r k K L M N
  (j₁:= -1) (j₂:=3*z-1) (j₃:=4*z-2) (j₄:=5*z-1) (by omega)
 have q:p.lb (A^2*(t3 w u A)^2+t2 w u A*t4 w u A+
   t2 w u A*A^3*(A/u)^4) (6*z-2):=
  ((((j.QB 2 (by decide)).mul (H.QB 2 (by decide))).weaken (by omega)).add
   ((B.mul I).weaken (by omega))).add
   (((B.mul (j.QB 3 (by decide))).mul (l.QB 4 (by decide))).weaken (by omega))
 have Q:p.lb (u/g w u) (p.ord (u/g w u)):=Or.inr (le_refl _)
 have S:=(u2W w u A p C o j l Q Z B H I
  (v:=min 0 (p.ord (u/g w u))-2) (w:= -2) (by omega)).2
 have h:p.lb (g w u/g s u) (p.ord (f+1)):=Or.inr (by rw[a])
 obtain⟨x,y⟩:=mm0 s u A C D o
 change p.lb (akQ s u A) _/\p.lb (arl s u A) _
 rw[x,y]
 have G:=h.QB 2 (by decide)
 exact⟨(q.mul G).weaken (by omega),(S.mul G).weaken (by omega)⟩
end KO
namespace KO
variable {F:Type*} [Field F] [CharP F 2]
variable (p:ael F) (s:agc F) (u:F)
def edq (m b ν T:ℤ):Prop:=
 -2<=T/\(m=0->b=0->0<=T) ∧
 (m=1->(b=4 → -1<=T)/\(b=5->0<=T) ∧
  (b=0->(2<=ν->0<=T)/\(3<=ν->3<=T)))
lemma mnB {A f:F} (k:u≠0) (o:p.ord u=1) (K:g s u≠0)
  (L:A≠0) (R:p.ord A=0) (B:f≠0) (C:f+1≠0)
  (D:g s u=u/f) (Q:t2 s u A≠0):
  edq 1 (p.ord f) (p.ord (f+1)) (p.ord (t2 s u A)):=by
 have I:p.ord (g s u)=1-p.ord f:=by rw[D,p.div k B,o]
 have e {n:ℤ} (J:p.lb (g2 s u) n):
   n-(1-p.ord f)<=p.ord (t2 s u A):=by
  have z:=(((p.alg L 3).mul J).div K).resolve_left Q
  unfold t2
  omega
 have v:p.lb u 1:=Or.inr o.ge
 have T:=p.alg k 2
 have U:=p.alg k 3
 have l:=p.alg k 4
 have a {n:ℤ} (S: -4<=n) (x:p.lb (g s u) n):
   p.lb (c1 s u) (-4)/\p.lb (c2 s u) (-4)/\p.lb (c3 s u) (-4):=by
  obtain⟨_,b,c,d,_,t,i,j⟩:=p.uqY s u k (Or.inl o) n x
  have G:=aeh p (b:=0) b (by omega)
  have w:=aeh p (b:=0) c (by omega)
  have H:=aeh p (b:=0) d (by omega)
  have P:=aeh p (b:= -8) t (by omega)
  have M:=aeh p (b:= -8) i (by omega)
  have N:=aeh p (b:= -8) j (by omega)
  exact⟨(G.weaken (by omega)).add ((l.mul P).weaken (by omega)),
   (w.weaken (by omega)).add ((l.mul M).weaken (by omega)),
   (H.weaken (by omega)).add ((l.mul N).weaken (by omega))⟩
 refine⟨?_,fun h=> by omega,fun _=> ⟨?_,?_,?_⟩⟩
 ·obtain⟨_,_,c,d,_,_,i,j⟩:=p.uqY s u k (Or.inl o) (1-p.ord f) (Or.inr I.ge)
  have q:p.lb (c2 s u) (1-p.ord f-2):=(c.weaken (by omega)).add ((l.mul i).weaken (by omega))
  have r:p.lb (c3 s u) (1-p.ord f-3):=(d.weaken (by omega)).add ((l.mul j).weaken (by omega))
  have:=e (q.add ((v.mul r).weaken (by omega)))
  omega
 ·intro h
  obtain⟨_,c,d⟩:=a (n:=-4) (by omega) (Or.inr (by omega))
  have:=e (c.add ((v.mul d).weaken (by omega)))
  omega
 ·intro h
  obtain⟨_,c,d⟩:=a (n:=-4) (by omega) (Or.inr (by omega))
  have:=e (c.add ((v.mul d).weaken (by omega)))
  omega
 ·intro h
  have y:p.lb (g (aop s) u) (1+p.ord (f+1)):=by
   rw[a9d,show g s u+u=u*(f+1)/f by rw[D];field_simp;ring]
   right
   rw[p.div (mul_ne_zero k C) B,p.mul k C,o,h];omega
  obtain⟨_,_,c,d,_,_,i,j⟩:=p.uqY (aop s) u k (Or.inl o) _ y
  simp only[aop] at c d i j
  constructor
  ·intro O
   have q:p.lb (c2 s u) 4:=((aeh p (b:=8) c (by omega)).weaken (by omega)).add
    ((l.mul (aeh p (b:=0) i (by omega))).weaken (by omega))
   have r:p.lb (c3 s u) 0:=(aeh p (b:=0) d (by omega)).add
    ((l.mul (aeh p (b:=0) j (by omega))).weaken (by omega))
   have:=e ((q.weaken (m:=1) (by omega)).add ((v.mul r).weaken (by omega)))
   omega
  ·intro O
   have q:p.lb (c2 s u) 4:=((aeh p (b:=8) c (by omega)).weaken (by omega)).add
    ((l.mul (aeh p (b:=0) i (by omega))).weaken (by omega))
   have r:p.lb (c3 s u) 4:=((aeh p (b:=8) d (by omega)).weaken (by omega)).add
    ((l.mul (aeh p (b:=0) j (by omega))).weaken (by omega))
   have:=e (q.add ((v.mul r).weaken (by omega)))
   omega
def upE (d:KO) (m b ν T:ℤ):Prop:=
 match d with
 | .psi=> KO.Local .psi m b ν T/\(2<=m->0<ν->2*ν-2<=T)
 | .aux=> ∃ a c:ℤ,T=a+c/\KO.Local .aux m b ν a ∧
    (2<=m->0<ν->2*ν-2<=a)/\edq m b ν c
 | .skip=> KO.Local .skip m b ν T
lemma upE.forget {k:KO} {m b ν T:ℤ}
  (h:upE k m b ν T):upE k m b 0 T:=by
 cases k
 ·exact⟨KO.Local.forget h.1,fun _ n=> by omega⟩
 ·obtain⟨a,c,w,x,_,y⟩:=h
  refine⟨a,c,w,KO.Local.forget x,fun _ n=> by omega,y.1,y.2.1,?_⟩
  exact fun d=> ⟨(y.2.2 d).1,(y.2.2 d).2.1,fun _=> by omega⟩
 ·exact KO.Local.forget (k:=.skip) (m:=m) (b:=b) (ν:=ν) (T:=T) h
def umu (d:KO) (Z Y δ:ℤ):ℤ:=
 match d with
 | .psi=> 28*Z+5*Y+2*max 0 δ
 | .aux=> 36*Z+5*Y
 | .skip=> 0
end KO
open Polynomial ubQ
namespace Ra
open KO
variable {F:Type*} [Field F] [CharP F 2]
local notation "E" => FractionRing F[X]
local notation "φ" => algebraMap F[X] E
variable {d:Om (FractionRing F[X])}
variable (N:Ra (F:=F) d)
include N
lemma frb (p:ael E)
  (n:∀ v:E,∃ a b:E,v=a^2+φ X*b^2)
  (x:F) (k:∀ a:F[X],p.ord (φ a)=(a.rootMultiplicity x:ℤ))
  (s:agc E) (J e:F[X]) (K:φ J≠0) (D:φ e≠0)
  (i:φ ((J*e).derivative)≠0)
  (du:d.d1 (φ J/φ e)≠0) (ns:∀ z:E,z^2≠φ J/φ e)
  (G:g s (φ J/φ e)≠0) (R:p.ord (φ J)=1->p.ord (φ e)=0)
  (f:E) (Z:f≠0) (fp:f+1≠0) (hf:g s (φ J/φ e)=φ J/φ e/f):
  let A:=φ ((J*e).derivative)
  let u:=φ J/φ e
  let m:=p.ord (φ J)
  t2 s u A≠0->edq m (p.ord f) (p.ord (f+1)) (p.ord (t2 s u A)):=by
 dsimp only
 intro I
 by_cases L:p.ord (φ J)=1
 ·obtain⟨av,us,_⟩:=(N.uye p n x k s J e K D i G).2.2.2.2.2.2 L (R L)
  rw[L]
  exact mnB p s (φ J/φ e) (div_ne_zero K D) us G i av Z fp hf I
 classical
 have O:φ (X-C x)≠0:=
  (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr (X_sub_C_ne_zero _)
 have P:p.ord (φ (X-C x))=1:=by
  rw[k,rootMultiplicity_X_sub_C];simp
 have j (a:F[X]):0<=p.ord (φ a):=by rw[k];exact Int.natCast_nonneg _
 have t:p.lb (φ e) 0:=Or.inr (j _)
 have M:=p.umY d (N.ulb n x) O P (φ J) (Or.inr (j _))
 have w:=p.umY d (N.ulb n x) O P (φ e) t
 have B:p.lb (φ J) 0:=Or.inr (j _)
 have q {x y:E} (hx:p.lb x 0) (hy:p.lb y 0):
   p.lb (φ e*x+φ J*y) 0:=((t.mul hx).weaken (by decide)).add ((B.mul hy).weaken (by decide))
 obtain⟨b,c,r⟩:=p.bmz d t w.1 w.2.1 w.2.2.1 (q M.1 w.1)
  (q M.2.1 w.2.1) (q M.2.2.1 w.2.2.1) (q M.2.2.2 w.2.2.2)
 have Q:p.lb (φ e*d.d1 (φ J)+φ J*d.d1 (φ e)) (p.ord (φ ((J*e).derivative))):=by
  rw[N.aCG]
  exact Or.inr (le_refl _)
 let u:=φ J/φ e
 have gv:p.lb (g s u) (p.ord (g s u)):=Or.inr (le_refl _)
 have a0:=j ((J*e).derivative)
 have l:p.lb (φ e) (p.ord (φ e)):=Or.inr (le_refl _)
 have z0:=j e
 obtain⟨U,V,W,Y⟩:=p.aES d (N.ulb n x) O (Or.inl P) _ _ gv
 have S:φ e*u=φ J:=mul_div_cancel₀ _ D
 rw[←N.aCG] at I ⊢
 obtain⟨_,o,_,_⟩:=aIA s u d (φ J) (φ e) p S G Q b c r l U V W Y
  (j₁:= -1) (j₂:= -2) (j₃:= -3) (j₄:= -4) (by omega)
 refine⟨o.resolve_left I,?_,fun h=> False.elim (L h)⟩
 intro hz wa
 by_cases hp:1<=p.ord (φ e)
 ·obtain⟨_,H,_,_⟩:=aIA s u d (φ J) (φ e) p S G Q b c r l U V W Y
   (j₁:= -1) (j₂:= 0) (j₃:= -3) (j₄:= -4) (by omega)
  exact H.resolve_left I
 have gh:p.ord (g s u)=0:=by
  unfold u
  rw[hf,p.div (div_ne_zero K D) Z,p.div K D]
  omega
 obtain⟨r1,r2,r3,r4⟩:=p.umY d (N.ulb n x) O P (g s u)
  (Or.inr gh.ge)
 obtain⟨_,T,_,_⟩:=aIA s u d (φ J) (φ e) p S G Q b c r l r1 r2 r3 r4
  (j₁:= 0) (j₂:= 0) (j₃:= 0) (j₄:= 0) (by omega)
 exact T.resolve_left I
lemma fra (p:ael E)
  (k:∀ v:E,∃ a b:E,v=a^2+φ X*b^2)
  (x:F) (j:∀ a:F[X],p.ord (φ a)=(a.rootMultiplicity x:ℤ))
  (s:agc E) (J e:F[X]) (w:φ J≠0) (t:φ e≠0)
  (K:φ ((J*e).derivative)≠0)
  (du:d.d1 (φ J/φ e)≠0) (Z:∀ z:E,z^2≠φ J/φ e)
  (S:g s (φ J/φ e)≠0) (H:p.ord (φ J)=1->p.ord (φ e)=0)
  (f:E) (P:f≠0) (Q:f+1≠0) (R:g s (φ J/φ e)=φ J/φ e/f):
  let A:=φ ((J*e).derivative)
  let u:=φ J/φ e
  let m:=p.ord (φ J)
  2<=m->p.lb (akQ s u A) (2*p.ord (f+1)-2+6*p.ord (φ e)) ∧
   p.lb (arl s u A) (2*p.ord (f+1)-2):=by
 dsimp only
 intro T
 clear du Z H P
 classical
 have D:φ (X-C x)≠0:=
  (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr (X_sub_C_ne_zero _)
 have G:p.ord (φ (X-C x))=1:=by
  rw[j,rootMultiplicity_X_sub_C];simp
 have h (a:F[X]):0<=p.ord (φ a):=by rw[j];exact Int.natCast_nonneg _
 have l:p.lb (φ e) 0:=Or.inr (h _)
 have B:=p.umY d (N.ulb k x) D G (φ J) (Or.inr (h _))
 have n:=p.umY d (N.ulb k x) D G (φ e) l
 have o:p.lb (φ J) 0:=Or.inr (h _)
 have q {x y:E} (U:p.lb x 0) (V:p.lb y 0):
   p.lb (φ e*x+φ J*y) 0:=((l.mul U).weaken (by decide)).add ((o.mul V).weaken (by decide))
 obtain⟨b,c,r⟩:=p.bmz d l n.1 n.2.1 n.2.2.1 (q B.1 n.1)
  (q B.2.1 n.2.1) (q B.2.2.1 n.2.2.1) (q B.2.2.2 n.2.2.2)
 have az:p.lb (φ e*d.d1 (φ J)+φ J*d.d1 (φ e)) (p.ord (φ ((J*e).derivative))):=by
  rw[N.aCG]
  exact Or.inr (le_refl _)
 have Y:=p.mul w t
 rw[← map_mul] at Y
 have L:=(p.aES d (N.ulb k x) D (Or.inl G)
   (φ (J*e)) (p.ord (φ (J*e))) (Or.inr (le_refl _))).1
 rw[N.map1,hasseDeriv_one] at L
 have W:=L.resolve_left K
 have i:=h e
 have I:p.ord (φ J)-1<=p.ord (φ ((J*e).derivative)):=by omega
 have O:φ J/φ e/g s (φ J/φ e)=f:=by
  rw[R]
  exact div_div_cancel₀ (div_ne_zero w t)
 rw[←N.aCG] at K I
 have M:=l4v s (φ J/φ e) d (φ J) (φ e) p (N.ulb k x) D G
  (mul_div_cancel₀ _ t) (div_ne_zero w t) S O Q T i rfl
  (p.div w t) I (b.weaken (by decide)) (c.weaken (by decide)) (r.weaken (by decide))
 rw[N.aCG] at M
 exact M
end Ra
end
end ProximityPrize.SubmissionBinaryLower.Gj
end
section
section
set_option maxHeartbeats 650000
namespace ProximityPrize.SubmissionBinaryLower.jZ
structure ahX (K r w e v i a H G c L X:ℤ):Prop where
 hH:16<=H
 hc:0<=c
 hL: -H<=L
 hX: -2*H<=X
 he:0<=e/\e<=1
 hi:0<=i
 hv:0<=v/\i+v<=1
 hr:0<=r
 ha:0<=a
 hK: -i<=K
 hs:2*w-r-6*i<=4*K
 hv1:v=1->a=1/\w+4<=2*K/\1<=r
 he1:i=0->e<=r
 hp:(r-e)%2=0
variable {K r w e v i a H G c L X:ℤ}
def ux4 (K r w e v i G c L X:ℤ):=
 104*K+95*r-57*w-54*G-38*e+15*c+6*L+10*X+260*i-260*v
lemma ahX.zero (q:ahX K r w e v i a H 0 c L X) (z:ℤ)
  (N:0<=z) (M:w<=r+i) (p:w<0 → -w<=K)
  (f:v=1->2<=r/\w<=0/\(w<0->1-w<=K))
  (b:(0<=K-r+w ∧ -104*(K-r+w)<=6*L+10*X) ∨
   (4*(K-r+w) ≤ -H/\64*(K-r+w)<=6*L+10*X+10*z)):
  0<=ux4 K r w e v i 0 c L X+10*z:=by
 unfold ux4
 rcases q with ⟨s,A,u,x,B,C,J,G,y,t,I,l,k,D⟩
 rcases b with h|h<;>by_cases g:v=1
 ·obtain⟨n,o,_⟩:=f g
  lia
 ·by_cases m:i=0
  ·have:=k m
   lia
  omega
 ·obtain⟨n,o,j⟩:=f g
  have:=l g
  by_cases d:w<0
  ·have:=j d
   lia
  omega
 ·by_cases d:w<0
  ·have:=p d
   lia
  omega
lemma ahX.HZ (q:ahX K r w e v i a H G c L X)
  (j:H<=G) (A:w<=r)
  (b:2*G-i<=r\/(2*G+a<=w+r/\(w<=2*K+3*i\/2*w<=r+2*i))):
  0<=ux4 K r w e v i G c L X:=by
 unfold ux4
 rcases q with ⟨k,p,m,n,s,t,z,x,o,l,y,d,g,u⟩
 by_cases f:v=1
 ·have:=d f
  rcases b with h|h<;>lia
 rcases b with h|h<;>lia
lemma ahX.KI (q:ahX K r w e v i a H G c L X)
  (m:H%2=0) (B:G=H\/(2*H<=G/\2*G<=3*c)) (S:K=r-w)
  (s:3*w<=2*r+3*i-4*v) (k:v=1->2<=r)
  (D:0<=L) (N: -H<=X)
  (J:∃ M:ℤ,(4*(a+2*G-w-r)<=M\/4*G-2*(r+i)<=M) ∧
   M-H<=L/\M-2*H<=X/\(2*H<M->2*H<=L/\H<=X) ∧
   (3*H<M->4*H<=L/\3*H<=X)):
  0<=ux4 K r w e v i G c L X:=by
 unfold ux4
 rcases q with ⟨C,hc,F,hX,O,R,U,hr,ha,Z,hs,u,g,T⟩
 obtain⟨M,I,n,o,b,d⟩:=J
 rcases B with h|h
 ·by_cases f:3*H<=4*r
  ·subst G;obtain⟨P,Q⟩:=O;obtain⟨t,p⟩:=U
   clear I n o b d k u g T
   by_cases l:H=16
   ·subst H
    by_cases j:r=12
    ·subst r;have V:w<=8+i-2*v:=by clear*-s t p R;omega
     linarith
    ·have x:13<=r:=by clear*-f j;omega
     linarith
   ·have z:18<=H:=by clear*-C m l;omega
    linarith
  by_cases Y:H-2<=2*r
  ·have:=b (by lia)
   lia
  have hm:2*r<=H-3:=by omega
  have:=d (by lia)
  by_cases A:v=1
  ·have:=k A
   lia
  by_cases y:i=0
  ·have:=g y
   lia
  omega
 ·by_cases f:3*G<=5*r
  ·lia
  have W:4*G-2*(r+i)<=M:=by lia
  lia
lemma ahX.main (q:ahX K r w e v i a H G c L X)
  (Q:G=H\/(G=2*H/\c=G)\/(3*H<=G/\2*G<=3*c))
  (hw:r<w) (f:w=2*G+a-r) (O:w<=2*r+i-4*v)
  (Y:w-3*i<=2*K) (h5:5*w<=4*G+4*r-2*e+5*i+2)
  (V:i=0->w%2=1->w+1<=2*K)
  (F:G=H →
   4*(K-r+w)<=3*H ∨
   (4*(K-r+w)=4*H/\0<=L ∧ -H<=X) ∨
   (4*(K-r+w)=5*H/\0<=X) ∨
   (4*(K-r+w)=6*H/\0<=L) ∨
   7*H<=4*(K-r+w)):
  0<=ux4 K r w e v i G c L X:=by
 unfold ux4
 rcases q with ⟨D,o,m,n,p,t,M,hr,J,hK,hs,y,Z,hp⟩
 let s:=2*K-w+3*i-4*v
 let z:=3*r-2*G
 have I:0<=s:=by
  unfold s
  by_cases R:v=1
  ·have:=y R
   lia
  omega
 have d:38*e<=72*s+55*a+44*i+28*v:=by
  have u:(s-e-a-i)%2=0:=by unfold s;omega
  clear*-I J t M u p
  lia
 have S:a-i+4*v<=z:=by unfold z;linarith only[O,f]
 have A:5*a+2*e-5*i-2<=3*z:=by unfold z;linarith only[h5,f]
 have B:161*a+38*e-260*i+260*v<=120*z:=by
  have T:(z-e)%2=0:=by unfold z;omega
  have W:v=1->a=1:=fun h=> (y h).1
  clear*-S A T J t M p W
  by_cases P:v=1
  ·have:=W P
   lia
  by_cases P:3<=a
  ·linarith only[P,A,t,p.1,show v=0 by omega]
  have C:a=0\/a=1\/a=2:=by omega
  have N:e=0\/e=1:=by lia
  have U:i=0\/i=1:=by omega
  rcases C with C|C|C<;>rcases N with N|N<;>rcases U with U|U<;>lia
 have j:104*K+95*r-57*w-54*G-38*e+15*c+6*L+10*X+260*i-260*v=
   72*s+56*G-40*(K-r+w)+55*a+44*i+28*v-38*e+15*c+6*L+10*X:=by
  unfold s
  linarith only[f]
 have k:104*K+95*r-57*w-54*G-38*e+15*c+6*L+10*X+260*i-260*v=
   104*(K-r+w)+120*z-136*G-161*a-38*e+15*c+6*L+10*X+260*i-260*v:=by
  unfold z
  linarith only[f]
 unfold s at I
 rcases Q with g|g|g
 ·rcases F g with b|⟨b,l,x⟩|⟨b,x⟩|⟨b,l⟩|b
  ·linarith only[j,d,g,b,m,n,o]
  ·linarith only[j,d,g,b,l,x,o,D]
  ·linarith only[j,d,g,b,m,x,o]
  ·linarith only[k,B,g,b,l,n,o]
  ·linarith only[k,B,g,b,m,n,o,D]
 ·linarith only[I,f,h5,g.1,g.2,D,m,n,p.2,t,M.2,J]
 ·linarith only[I,f,h5,g.1,g.2,D,m,n,p.2,t,M.2,J]
end ProximityPrize.SubmissionBinaryLower.jZ
end
namespace ProximityPrize.SubmissionBinaryLower.jZ
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 5000
inductive nua where
 | low
 | high
 | aYZ
end
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
end
section
set_option maxHeartbeats 800000
set_option maxRecDepth 5000
lemma upk {H G c:ℤ} (e:16<=H) (f:H∣G)
  (b:c=G-H*((G/H)%2)) (g:H<=G):
  G=H\/(G=2*H/\c=G)\/(G=3*H/\2*G<=3*c)\/(4*H<=G/\4*G<=5*c):=by
 obtain⟨m,rfl⟩:=f
 rw[Int.mul_ediv_cancel_left m (by omega:H≠0)] at b
 have k:1<=m:=by by_contra! h;nlinarith only[h,g,e]
 have a:m=1\/m=2\/m=3\/m=4\/5<=m:=by omega
 rcases a with rfl|rfl|rfl|rfl|j
 ·left;ring
 ·norm_num at b;right;left;omega
 ·norm_num at b;right;right;left;omega
 ·norm_num at b;right;right;right;omega
 have d:m%2<=1:=by omega
 right;right;right
 constructor<;>nlinarith only[e,j,d,b]
end
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
lemma uve {H b L h t:ℤ} (f:16<=H)
  (e:H*b=4*t)
  (g:b%2=0->0<=L)
  (j:4∣b → -1<=h):
  (4*t<=9*H\/(4*t=10*H/\0<=L)\/11*H<=4*t) ∧
  (4*t<=15*H\/(4*t=16*H/\0<=L ∧ -H<=H*h)\/17*H<=4*t):=by
 constructor
 ·have a:b<=9\/b=10\/11<=b:=by omega
  rcases a with d|rfl|c
  ·left;nlinarith only[e,d,f]
  ·exact .inr (.inl ⟨by linarith only[e],g (by decide)⟩)
  ·right;right;nlinarith only[e,c,f]
 ·have a:b<=15\/b=16\/17<=b:=by omega
  rcases a with d|rfl|c
  ·left;nlinarith only[e,d,f]
  ·exact .inr (.inl ⟨by linarith only[e],g (by decide),
    by nlinarith only[f,j (by decide)]⟩)
  ·right;right;nlinarith only[e,c,f]
end
section
set_option maxHeartbeats 850000
set_option maxRecDepth 5000
end
section
lemma uqu {H b K r w L:ℤ} (a:16<=H)
  (c:H*b=4*(K-r+w)) (d:b%2=0->0<=L):
  4*(K-r+w)<=H\/(4*(K-r+w)=2*H/\0<=L)\/3*H<=4*(K-r+w):=by
 rcases lt_trichotomy b 2 with l|m|g
 ·left
  rw[← c]
  nlinarith only[a,show b<=1 by omega]
 ·right
  left
  exact⟨by rw[← c,m,mul_comm],d (by omega)⟩
 ·right
  right
  rw[← c]
  nlinarith only[a,show 3<=b by omega]
end
end ProximityPrize.SubmissionBinaryLower.jZ
namespace ProximityPrize.SubmissionBinaryLower.jZ.jY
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
 Tj:ℤ
 skip:Bool
 near3:ℤ
 multi:ℤ
def cg8:Spec:=⟨-4,0,0,-4,-2,-4,-2,4,-4,0,-2,-2,-4,0,-2,-4,-2,false,-2,0⟩
def b4j:Spec:=⟨-2,0,0,-2,-2,2,2,2,2,0,-2,4,2,0,-2,-2,-2,false,2,0⟩
def a5I:Spec:=⟨-6,1,0,-2,-3,-4,0,6,-6,-6,-6,-4,-2,0,-3,-6,-2,false,0,2⟩
def bh7:Spec:=⟨-6,0,-6,-4,-4,-2,0,15,-6,-6,-6,0,3,-2,-6,-6,-4,false,3,2⟩
def a80:Spec:=⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,true,0,0⟩
structure Info (d:Spec) (m b ν y z:ℤ):Prop where
 floor:d.low+d.penalty*min 0 b<=y
 mult:2<=m->0<=b->d.Tj<=y
 plain:m=0->b=0->0<=y
 OY:m=0->0< z->d.zero+d.penalty*min 0 b<=y
 left:m=0->b= -1->d.minus<=y
 right:m=0->b=1->d.one<=y
 n1:m=1->b=0->1<=ν->d.near1<=y
 n2:m=1->b=0->2<=ν->d.near2<=y
 n4:m=1->b=0->4<=ν->d.near4<=y
 m0:m=1->b=0->d.main0<=y
 m1:m=1->b=1->d.main1<=y
 m2:m=1->b=2->d.main2<=y
 m3:m=1->b=3->d.main3<=y
 m4:m=1->b=4->d.main4<=y
 m5:m=1->b=5->d.main5<=y
 m6:m=1->b=6->d.main6<=y/\d.skip=false
 m7:m=1->7<=b->d.main7<=y
 pos:d.penalty=0\/d.penalty=1
 mn:2<=m->b=0->0<ν->d.Tj+d.multi*ν<=y
 n3:m=1->b=0->3<=ν->d.near3<=y
variable {m b ν y z l:ℤ}
lemma jmb (h:Gj.Local .e m b ν l y) (p:0< z->0<=y):Info cg8 m b ν y z:=by
 refine⟨?_,fun a _=> h.2.1 a,h.2.2.1,?_,fun _ _=> h.1,?_,fun _ _ _=> h.1,
  fun a=> (h.2.2.2.2 a).2.2.2.1,fun a=> (h.2.2.2.2 a).2.2.2.2,fun _ _=> h.1,
  ?_,?_,?_,fun _ _=> h.1,?_,?_,fun _ _=> h.1,Or.inl rfl,fun a _ _=> by simpa [cg8] using h.2.1 a,
  fun a x n=> (h.2.2.2.2 a).2.2.2.1 x (by omega)⟩
 ·simpa [cg8] using h.1
 ·intro _ q;simpa [cg8] using p q
 ·intro a c;exact h.2.2.2.1 a c.ge (by omega)
 ·intro a c;exact(h.2.2.2.2 a).1 (by omega)
 ·intro a c;exact(h.2.2.2.2 a).2.1 (by omega)
 ·intro a c;exact(h.2.2.2.2 a).2.2.1 (by omega)
 ·intro a c;exact(h.2.2.2.2 a).1 (by omega)
 ·intro a c;exact⟨(h.2.2.2.2 a).2.1 (by omega),rfl⟩
lemma jlP (h:Gj.Local .d m b ν l y) (p:0< z->0<=y):Info b4j m b ν y z:=by
 have e (a:m=1) (c:b=0):=(h.2.2 a).1 (by omega)
 refine⟨?_,fun _ _=> h.1,h.2.1,?_,fun _ _=> h.1,fun _ _=> h.1,
  fun a x _=> e a x,fun a x _=> e a x,fun a x _=> e a x,e,
  ?_,fun _ _=> h.1,?_,?_,?_,fun _ _=> ⟨h.1,rfl⟩,fun _ _=> h.1,Or.inl rfl,fun _ _ _=> by simpa [b4j] using h.1,
  fun a x _=> e a x⟩
 ·simpa [b4j] using h.1
 ·intro _ q;simpa [b4j] using p q
 ·intro a f;exact(h.2.2 a).2.1 (by omega)
 ·intro a f;exact(h.2.2 a).2.2 (by omega)
 ·intro a f;exact(h.2.2 a).1 (by omega)
 ·intro a f;exact(h.2.2 a).2.1 (by omega)
lemma cvO (h42:Gj.KO.upE .psi m b ν y) (c:m=0->0< z->min 0 b<=y):Info a5I m b ν y z:=by
 have h:=h42.1
 have d (x:0<=b): -6<=y:=by have v:=h.1;omega
 refine⟨?_,?_,fun a=> (h.2.2.1 a).1,?_,fun a=> (h.2.2.1 a).2.1,fun a=> (h.2.2.1 a).2.2,
  fun a x=> ((h.2.2.2 a).2.2.2.2 x).1,fun a x=> ((h.2.2.2 a).2.2.2.2 x).2.1,
  fun a x=> ((h.2.2.2 a).2.2.2.2 x).2.2,fun _ x=> d x.ge,fun _ x=> d (by omega),
  fun _ x=> d (by omega),fun a=> (h.2.2.2 a).1,fun a=> (h.2.2.2 a).2.1,
  fun a=> (h.2.2.2 a).2.2.1,fun a x=> ⟨(h.2.2.2 a).2.2.2.1 x,rfl⟩,
  fun _ x=> d (by omega),Or.inr rfl,
  fun a _ n=> by have:=h42.2 a n;simp only[a5I];omega,
  fun a x n=> ((h.2.2.2 a).2.2.2.2 x).2.1 (by omega)⟩
 ·simp[a5I];have:=h.1;omega
 ·intro a x;have:=h.2.1 a;change -2<=y;omega
 ·intro e f;simpa [a5I] using c e f
lemma dCR (h:Gj.KO.upE .aux m b ν y):Info bh7 m b ν y z:=by
 obtain⟨a,c,rfl,e,f,d⟩:=h
 simp only[Gj.KO.Local,Gj.KO.edq] at e d
 constructor<;>try simp[bh7]
 all_goals grind
lemma cNH (h:Gj.KO.upE .skip m b ν y):Info a80 m b ν y z:=by
 simp only[Gj.KO.upE,Gj.KO.Local] at h
 constructor<;>simp[a80,h.1]<;>exact h.2
variable {H G L h K r w a i:ℤ} {d:Spec}
def Zero (d:Spec) (H t z L X Y:ℤ):Prop:=
 (t=0/\0<=L/\0<=X/\0<=Y)\/(t=0/\0<=L/\0<=X/\H<=z/\d.zero*H<=Y) ∨
 (4*t=H/\d.one*H<=Y)\/(4*t=H/\H<=z/\d.zero*H<=Y)\/(2*H<=4*t/\d.low*H<=Y) ∨
 (4*t= -H ∧ -H<=X/\d.minus*H<=Y)\/(4*t= -H/\H<=z/\d.zero*H<=Y) ∨
 (4*t≤ -2*H/\d.low*H+d.penalty*(4*t)<=Y)
lemma bsS (t:ℤ) (c:16<=H) (K:0<=z) (I:H∣z) (G:H*b=4*(z+t))
  (w:b%2=0->0<=L) (A:4∣b->0<=h) (J:b= -1 → -1<=h)
  (p:Info d (0/H) b 0 y z):Zero d H t z L (H*h) (H*y):=by
 rw[Int.zero_ediv] at p
 obtain⟨s,r⟩:=I
 let u:=b-4*s
 have O:0<=s:=by by_contra! h;nlinarith only[h,c,r,K]
 have n:4*t=H*u:=by unfold u;linarith only[r,G]
 have f:z=0\/H<=z:=by
  by_cases h:z=0
  ·exact .inl h
  ·exact .inr (Int.le_of_dvd (by omega) ⟨s,r⟩)
 have g:z=0->s=0:=fun h=> (mul_eq_zero.mp (by omega:H*s=0)).resolve_left (by omega)
 have B:H<=z->1<=s:=fun h=> by
  have:s≠0:=by intro e;rw[e,mul_zero] at r;omega
  omega
 have M (v:0<=b):d.low*H<=H*y:=by
  have:=p.floor
  rw[min_eq_left v,mul_zero,add_zero] at this
  nlinarith only[this,c]
 have C (N:H<=z) (v:0<=b):d.zero*H<=H*y:=by
  have:=p.OY rfl (by omega)
  rw[min_eq_left v,mul_zero,add_zero] at this
  nlinarith only[this,c]
 have j:u≤ -2\/u= -1\/u=0\/u=1\/2<=u:=by omega
 unfold Zero
 rcases j with a|a|a|a|a
 ·have l:d.low+d.penalty*u<=y:=by
   have:=p.floor
   rcases p.pos with h|h<;>rw[h] at this ⊢<;>unfold u at *<;>omega
  have q:d.low*H+d.penalty*(4*t)<=H*y:=by rw[n];nlinarith only[l,c]
  have:4*t≤ -2*H:=by nlinarith only[n,a,c]
  omega
 ·rw[a,mul_neg_one] at n
  rcases f with o|k
  ·have m:b= -1:=by have:=g o;unfold u at a;omega
   have: -H<=H*h:=by nlinarith only[J m,c]
   have:d.minus*H<=H*y:=by nlinarith only[p.left rfl m,c]
   omega
  have:=C k (by have:=B k;unfold u at a;omega)
  omega
 ·rw[a,mul_zero] at n
  have D:4∣b:=⟨s,by unfold u at a;omega⟩
  have l:=w (by omega)
  have x:0<=H*h:=mul_nonneg (by omega) (A D)
  rcases f with o|k
  ·have m:b=0:=by have:=g o;unfold u at a;omega
   have:0<=H*y:=mul_nonneg (by omega) (p.plain rfl m)
   lia
  have:=C k (by unfold u at a;omega)
  lia
 ·rw[a,mul_one] at n
  rcases f with o|k
  ·have m:b=1:=by have:=g o;unfold u at a;omega
   have:d.one*H<=H*y:=by nlinarith only[p.right rfl m,c]
   lia
  have:=C k (by unfold u at a;omega)
  lia
 ·have:=M (by unfold u at a;omega)
  have:2*H<=4*t:=by nlinarith only[n,a,c]
  omega
end
section
variable {m b ν y z H G L h K r w a i:ℤ} {d:Spec}
def aqf (d:Spec) (G H a r w i L X Y:ℤ):Prop:=
 ∃ M:ℤ,(4*(a+2*G-w-r)<=M\/4*G-2*(r+i)<=M) ∧
 M-H<=L/\M-2*H<=X/\(4*G-H<M->4*G<=L/\4*G<=M)/\(G≠H->d.Tj*H+d.multi*M<=Y) ∧
 (G=H->((M<=H/\d.near1*H<=Y) ∨
   (M<=2*H/\2*H<=L/\0<=X/\d.near2*H<=Y) ∨
   (M<=3*H/\2*H<=L/\H<=X/\d.near3*H<=Y) ∨
   (4*H<=L/\3*H<=X/\d.near4*H<=Y)))
lemma aNd (c:16<=H) (k:H∣G) (O:G=H\/2*H<=G)
  (p:Info d (G/H) b ν y z) (j:b=0) (q:0<ν)
  (K:4*(a+2*G-w-r)<=H*ν\/4*G-2*(r+i)<=H*ν)
  (g:H*(ν-ν%2)<=L) (u:ν-2<=h) (v:4<=ν->3<=h):
  aqf d G H a r w i L (H*h) (H*y):=by
 have o:0<H:=by omega
 refine⟨H*ν,K,?_,?_,?_,?_,?_⟩
 ·have t:ν%2<=1:=by omega
  nlinarith only[g,t,c]
 ·nlinarith only[u,c]
 ·intro t
  obtain⟨m,l⟩:=k
  have N:4*m-1<ν:=by
   by_contra! I
   nlinarith only[I,c,l,t]
  have D:4*m<=ν-ν%2:=by omega
  constructor<;>nlinarith only[D,c,l,g,show 0<=ν%2 by omega]
 ·intro P
  have M:2<=G/H:=(Int.le_ediv_iff_mul_le o).mpr (by omega)
  have x:=mul_le_mul_of_nonneg_left (p.mn M j q) (by omega:0<=H)
  linarith only[x]
 intro s
 have e:G/H=1:=by rw[s,Int.ediv_self (by omega:H≠0)]
 have f:ν=1\/ν=2\/ν=3\/4<=ν:=by omega
 rcases f with J|A|B|C
 ·exact .inl ⟨by rw[J,mul_one],by nlinarith only[p.n1 e j q,c]⟩
 ·have n:2<=ν-ν%2:=by omega
  exact .inr (.inl ⟨by rw[A,mul_comm],by nlinarith only[g,n,c],
   by nlinarith only[c,u,A],by nlinarith only[c,p.n2 e j (by omega)]⟩)
 ·have n:2<=ν-ν%2:=by omega
  exact .inr (.inr (.inl ⟨by rw[B,mul_comm],by nlinarith only[g,n,c],
   by nlinarith only[c,u,B],by nlinarith only[c,p.n3 e j (by omega)]⟩))
 ·have n:4<=ν-ν%2:=by omega
  exact .inr (.inr (.inr ⟨by nlinarith only[g,n,c],
   by nlinarith only[c,v C],by nlinarith only[c,p.n4 e j C]⟩))
def ase (d:Spec) (H t L X Y:ℤ):Prop:=
 (4*t=0*H/\0<=L ∧ -H<=X/\d.main0*H<=Y) ∨
 (4*t=1*H/\0<=X/\d.main1*H<=Y) ∨
 (4*t=2*H/\0<=L/\d.main2*H<=Y) ∨
 (4*t=3*H/\d.main3*H<=Y) ∨
 (4*t=4*H/\0<=L ∧ -H<=X/\d.main4*H<=Y) ∨
 (4*t=5*H/\0<=X/\d.main5*H<=Y) ∨
 (4*t=6*H/\0<=L/\d.main6*H<=Y/\d.skip=false) ∨
 (7*H<=4*t/\d.main7*H<=Y)
lemma a2j {t:ℤ} (a:16<=H)
  (e:H*b=4*t) (o:0<=t)
  (c:b%2=0->0<=L)
  (k:4∣b → -1<=h)
  (j:0<b->b%4=1->0<=h)
  (p:Info d (G/H) b 0 y z) (n:G=H):
  ase d H t L (H*h) (H*y):=by
 have f:G/H=1:=by rw[n,Int.ediv_self (by omega:H≠0)]
 have first:0<=b:=by by_contra! m;nlinarith only[a,m,e,o]
 have g:b=0\/b=1\/b=2\/b=3\/b=4\/b=5\/b=6\/7<=b:=by omega
 rcases g with rfl|rfl|rfl|rfl|rfl|rfl|rfl|l;exact .inl ⟨by linarith only[e],c (by decide),by nlinarith only[a,k (by decide)],by nlinarith only[a,p.m0 f rfl]⟩;exact .inr (.inl ⟨by linarith only[e],mul_nonneg (by omega) (j (by decide) (by decide)),by nlinarith only[a,p.m1 f rfl]⟩);exact .inr (.inr (.inl ⟨by linarith only[e],c (by decide),by nlinarith only[a,p.m2 f rfl]⟩));exact .inr (.inr (.inr (.inl ⟨by linarith only[e],by nlinarith only[a,p.m3 f rfl]⟩)));exact .inr (.inr (.inr (.inr (.inl ⟨by linarith only[e],c (by decide),by nlinarith only[a,k (by decide)],by nlinarith only[a,p.m4 f rfl]⟩))));exact .inr (.inr (.inr (.inr (.inr (.inl ⟨by linarith only[e],mul_nonneg (by omega) (j (by decide) (by decide)),by nlinarith only[a,p.m5 f rfl]⟩)))));exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by linarith only[e],c (by decide),by nlinarith only[a,(p.m6 f rfl).1],(p.m6 f rfl).2⟩))))));exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨by nlinarith only[a,l,e],by nlinarith only[a,p.m7 f l]⟩))))))
lemma bG8 (a:16<=H) (c:H*b=4*(K-r+w)) (p:Info d m b 0 y z):
  d.low*H+d.penalty*min 0 (4*(K-r+w))<=H*y:=by
 have:=p.floor
 have h:min 0 (4*(K-r+w))=H*min 0 b:=by
  rw[←c]
  obtain l|l:=le_total b 0
  ·rw[min_eq_right l,min_eq_right (mul_nonpos_of_nonneg_of_nonpos (by omega) l)]
  ·rw[min_eq_left l,min_eq_left (mul_nonneg (by omega) l),mul_zero]
 rw[h]
 nlinarith only[this,a]
def Weight.afy (t:Weight) (K r w G e c L X Y z v i b a:ℤ):ℤ:=
 t.A*K+t.B*r-t.C*w-t.D*G-t.F*e+t.E*c+t.L*L+t.X*X+(t.V+t.S)*Y+
  t.T*z-t.P*v+t.I*i-t.N*b+t.J*a
structure Valid (t:asN) (d:Spec) (P:Weight):Prop where
 zero:∀ {K r w e v i a H c L X Y b z:ℤ},ahX K r w e v i a H 0 c L X →
  t.bound H->0<=b->b<=i->4*v-3*i+b<=2*K-w->(i=1->e=0)->0<=z->(t=.sp->z=0) →
  H%16=0->w<=r+i->(w<0 → -w<=K)->(v=1->e=0/\2<=r/\w<=0/\(w<0->1-w<=K)) →
  Zero d H (K-r+w) z L X Y->0<=P.afy K r w 0 e c L X Y z v i b 0
 HZ:∀ {K r w G e v i a H c L X Y b z:ℤ},ahX K r w e v i a H G c L X →
  t.bound H->0<=b->b<=i->4*v-3*i+b<=2*K-w->(i=1->e=1)->0<=z->16∣H->H<=G->w<=r →
  (2*G-i<=r\/2*G+a<=w+r) →
  (4*(K-r+w)<=H\/(4*(K-r+w)=2*H/\0<=L)\/3*H<=4*(K-r+w)) →
  d.low*H+d.penalty*min 0 (4*(K-r+w))<=Y →
  0<=P.afy K r w G e c L X Y z v i b e
 KI:∀ {K r w G e v i a H c L X Y b z:ℤ},ahX K r w e v i a H G c L X →
  t.bound H->0<=b->b<=i->4*v-3*i+b<=2*K-w->(i=1->e=1)->0<=z →
  (G=H\/(G=2*H/\c=G)\/(3*H<=G/\2*G<=3*c)) →
  K=r-w->3*w<=2*r+3*i-4*v->(16∣H/\(v=1->2<=r/\e=1))->0<=L → -H<=X →
  aqf d G H a r w i L X Y->0<=P.afy K r w G e c L X Y z v i b e
 main:∀ {K r w G e v i a H c L X Y b z:ℤ},ahX K r w e v i a H G c L X →
  t.bound H->0<=b->b<=i->4*v-3*i+b<=2*K-w->(i=1->e=1)->0<=z →
  (G=H\/(G=2*H/\c=G)\/(G=3*H/\2*G<=3*c)\/(4*H<=G/\4*H<=c/\G-H<=c)) →
  r< w->w=2*G+a-r->w<=2*r+i-4*v->5*w<=4*G+4*r-2*e+5*i+2 →
  (2*H<=G->d.Tj*H<=Y) →
  (G=2*H->4*(K-r+w)<=9*H\/(4*(K-r+w)=10*H/\0<=L)\/11*H<=4*(K-r+w)) →
  (G=3*H->(4*(K-r+w)<=15*H/\(4*(K-r+w)<=14*H\/4*(K-r+w)=15*H))\/(4*(K-r+w)=16*H/\0<=L ∧ -H<=X)\/17*H<=4*(K-r+w)) →
  (G=H->ase d H (K-r+w) L X Y) →
  0<=P.afy K r w G e c L X Y z v i b e
end
end ProximityPrize.SubmissionBinaryLower.jZ.jY
end
end UnitGroupOfAlphaCost39
section UnitGroupOfJINative45
section
namespace ProximityPrize.SubmissionBinaryLower.Gj
open Polynomial ubQ KO
set_option maxHeartbeats 1500000
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "φ" => algebraMap F[X] E
lemma KO.l5n (J e:F[X]) (S:J≠0) (D:e≠0)
  (ha:(J*e).derivative≠0)
  (O: ∀ x:F,(J.rootMultiplicity x:ℤ)=1->(e.rootMultiplicity x:ℤ)=0)
  (f:E) (V:f≠0) (f1:f+1≠0) (fd:rationalDerivative f≠0)
  (H Z Y:ℤ) (W:0<H) (hz:Z=H*(e.natDegree:ℤ)) (hy:0<=Y)
  (cap: ∀ i:ℕ,4*H*((e*hasseDeriv i J+J*hasseDeriv i e).natDegree:ℤ)<=8*Z+Y)
  (deg:e.natDegree<=J.natDegree):
  ∃ (mode:Branch) (y:E),y≠0/\H*jO y<=a6f mode Z Y ∧
   (∀ x:F,Gj.Local mode (J.rootMultiplicity x:ℤ) (ord x f) (ord x (f+1))
    (ord x (rationalDerivative f/f)) (ord x y)/\(1<=(e.rootMultiplicity x:ℤ)->0<=ord x y)) ∧
   (∀ x:F,mode=.d->(ord x y+2*(ord x f-(J.rootMultiplicity x:ℤ)+(e.rootMultiplicity x:ℤ)))%8=0) ∧
  ∃ (d:KO) (w:E),w≠0 ∧
   2*H*jO w<=d.umu Z Y
    (H*(jO f-4*((J.natDegree:ℤ)-(e.natDegree:ℤ)))) ∧
   (∀ x:F,KO.upE d (J.rootMultiplicity x:ℤ) (ord x f) (ord x (f+1)) (ord x w) ∧
    (d=.psi->(J.rootMultiplicity x:ℤ)=0->0<(e.rootMultiplicity x:ℤ)->min 0 (ord x f)<=ord x w)) ∧
  ∃ (r:E),r≠0/\4*H*jO r<=3*(8*Z+Y) ∧
   (mode ≠ .z->d= .skip → ∀ x:F,bAo (J.rootMultiplicity x:ℤ) (ord x f)
    (ord x (f+1)) (ord x r)):=by
 obtain⟨mode,y,G,B,k,l⟩:=
  hBY J e S D ha O f V fd H Z Y W hz hy cap
 have wb:jO (1:E)=0:=by
  have:=aO1 (infinity F)
  change -jO (1:E)=0 at this
  omega
 have b:4*H*jO (1:E)<=3*(8*Z+Y):=by rw[wb,mul_zero,hz];positivity
 obtain⟨d,N⟩:=us7 F
 have m: ∀ P:F[X],P≠0->φ P≠0:=fun P hp=>
  (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr hp
 have ip (a:F[X]):(infinity F).ord (φ a)= -(a.natDegree:ℤ):=
  congrArg Neg.neg (spatialDegree_algebraMap a)
 have o (x:F) (a:F[X]):(finite x).ord (φ a)=(a.rootMultiplicity x:ℤ):=
  ord_algebraMap x a
 let u:=φ J/φ e
 let A:=φ ((J*e).derivative)
 have T:A≠0:=m _ ha
 have un:u≠0:=div_ne_zero (m J S) (m e D)
 obtain⟨du,ns⟩:=N.u8P J e (m e D) ha
 obtain⟨s,hs⟩:=u1z (u4r ukv ns) (u/f)
 have L:g s u≠0:=by rw[← hs];exact div_ne_zero un V
 let P:=(8*Z+Y)/(4*H)
 have hp:2*(e.natDegree:ℤ)<=P:=by
  apply(Int.le_ediv_iff_mul_le (by omega:0<4*H)).mpr
  rw[hz]
  linarith
 have Q (i:ℕ):((e*hasseDeriv i J+J*hasseDeriv i e).natDegree:ℤ)<=P:=by
  apply(Int.le_ediv_iff_mul_le (by omega:0<4*H)).mpr
  rw[mul_comm]
  exact cap i
 have K:P*(4*H)<=8*Z+Y:=
  (Int.le_ediv_iff_mul_le (by omega:0<4*H)).mp (le_refl P)
 obtain⟨q1,q2⟩:=N.fs0 (infinity F) ukv ip s J e
  (m J S) (m e D) L P hp deg Q
 have c (x:F):=N.fq9 (finite x) ukv x (o x)
  s J e (m J S) (m e D) T du ns L (fun t=> by rw[o];rw[o] at t;exact O x t)
  f V f1 hs.symm
 have C (x:F):=N.fra (finite x) ukv x (o x)
  s J e (m J S) (m e D) T du ns L (fun t=> by rw[o];rw[o] at t;exact O x t)
  f V f1 hs.symm
 by_cases z:raw s u=0
 ·by_cases az:alt s u=0
  ·have q:2*H*jO (1:E)<=KO.umu .skip Z Y (H*(jO f -
     4*((J.natDegree:ℤ)-(e.natDegree:ℤ)))):=by rw[wb,mul_zero];exact le_refl _
   have n: ∀ x:F,KO.upE .skip (J.rootMultiplicity x:ℤ) (ord x f) (ord x (f+1))
     (ord x (1:E))/\(KO.skip=KO.psi->(J.rootMultiplicity x:ℤ)=0 →
      0<(e.rootMultiplicity x:ℤ)->min 0 (ord x f)<=ord x (1:E)):=by
    intro x
    rw[← o x J]
    exact⟨⟨aO1 (finite x),(c x).2.2 az⟩,fun h=> by cases h⟩
   by_cases p:g2 s u=0
   ·have I:g3 s u=0:=by
     unfold raw at z
     rw[p,zero_mul,add_zero] at z
     exact sq_eq_zero_iff.mp ((mul_eq_zero.mp z).resolve_left (pow_ne_zero 4 un))
    have dd:determinant s u=0:=by unfold determinant;rw[p,I,mul_zero,mul_zero,add_zero]
    refine⟨.z,1,one_ne_zero,by rw[wb,mul_zero];exact le_refl _,?_,(fun _ h=>by cases h),
     .skip,1,one_ne_zero,q,n,1,one_ne_zero,b,fun h=> False.elim (h rfl)⟩
    intro x
    have h1:ord x (1:E)=0:=aO1 (finite x)
    refine⟨⟨h1,?_⟩,fun _=> h1.ge⟩
    intro hm
    have hd:(bE8 F).dx (φ X)=1:=by
     change rationalDerivative (φ X)=1
     rw[ufU,derivative_X,map_one]
    have wg:d.d1 f=rationalDerivative f:=
     N.dLJ ukv (bE8 F) hd f
    have wc:d.d1 (u*g s u)/(u*g s u)=rationalDerivative f/f:=by
     have W:u*g s u*f=u^2:=by rw[←hs];field_simp
     have h:=congrArg d.d1 W
     rw[d.m1,d.sq1,wg] at h
     apply(div_eq_div_iff (mul_ne_zero un L) V).mpr
     linear_combination h-CharTwo.two_eq_zero (R:=E)*(u*g s u*rationalDerivative f)
    have hl:=d.rules.crl s u
    change d.d1 (u*g s u)/(u*g s u)=_ at hl
    rw[wc] at hl
    have wf:g s u+u*g1 s u≠0:=by
     intro h
     rw[h,zero_div,mul_zero] at hl
     exact div_ne_zero fd V hl
    rw[hl]
    have we:=(N.uye (finite x) ukv x (o x) s J e
     (m J S) (m e D) T L).2.2.2.2.2.2
    obtain⟨_,us,ds⟩:=we (by rw[o];exact hm) (by rw[o];exact O x hm)
    exact dyc (finite x) s u un du us ds L dd wf
   ·have U:t2 s u A≠0:=div_ne_zero (mul_ne_zero (pow_ne_zero 3 T) p) L
    refine⟨mode,y,G,B,l,k,.skip,1,one_ne_zero,q,n,
     t2 s u A,U,?_,?_⟩
    ·have j: -3*P ≤ -jO (t2 s u A):=
      (N.diE (infinity F) ukv ip s J e
       (m J S) (m e D) L P hp deg Q).resolve_left U
     linarith only[mul_le_mul_of_nonneg_left j W.le,K]
    ·intro _ _ x
     rw[←o x J]
     exact N.hJh (finite x) ukv x (o x)
      s J e (m J S) (m e D) T du ns L (fun t=> by rw[o];rw[o] at t;exact O x t)
      f V f1 hs.symm az U
  ·have M:arl s u A≠0:=div_ne_zero (mul_ne_zero (pow_ne_zero 6 T) az)
    (mul_ne_zero (pow_ne_zero 2 un) (pow_ne_zero 2 L))
   have nn:g2 s u≠0:=by
    intro p
    have I:g3 s u=0:=by
     unfold raw at z
     rw[p,zero_mul,add_zero] at z
     exact sq_eq_zero_iff.mp ((mul_eq_zero.mp z).resolve_left (pow_ne_zero 4 un))
    apply az
    rw[cU5,p,I]
    ring
   have U:t2 s u A≠0:=div_ne_zero (mul_ne_zero (pow_ne_zero 3 T) nn) L
   refine⟨mode,y,G,B,l,k,.aux,arl s u A*t2 s u A,mul_ne_zero M U,
    ?_,?_,1,one_ne_zero,b,fun _ h=> by cases h⟩
   ·have j: -6*P ≤ -jO (arl s u A):=q2.resolve_left M
    have hi: -3*P ≤ -jO (t2 s u A):=
     (N.diE (infinity F) ukv ip s J e
      (m J S) (m e D) L P hp deg Q).resolve_left U
    change 2*H*jO (arl s u A*t2 s u A)<=36*Z+5*Y
    rw[EU M U]
    linarith only[mul_le_mul_of_nonneg_left j W.le,mul_le_mul_of_nonneg_left hi W.le,K,hy]
   ·intro x
    rw[← o x J]
    refine⟨⟨(finite x).ord (arl s u A),(finite x).ord (t2 s u A),
     (finite x).mul M U,(c x).2.1 z M,?_,?_⟩,fun h=> by cases h⟩
    ·intro hm _
     exact((C x hm).2.resolve_left M)
    ·exact N.frb (finite x) ukv x (o x)
      s J e (m J S) (m e D) T du ns L (fun t=> by rw[o];rw[o] at t;exact O x t)
      f V f1 hs.symm U
 ·have M:akQ s u A≠0:=div_ne_zero (mul_ne_zero (pow_ne_zero 10 T) z)
   (mul_ne_zero (pow_ne_zero 4 un) (pow_ne_zero 2 L))
  have wa:=pow_ne_zero 6 (m e D)
  refine⟨mode,y,G,B,l,k,.psi,akQ s u A/(φ e)^6,div_ne_zero M wa,?_,?_,1,one_ne_zero,b,fun _ h=> by cases h⟩
  ·have j: -10*P+min 0 ((infinity F).ord (u/g s u)-4*(infinity F).ord u)
     ≤ -jO (akQ s u A):=q1.resolve_left M
   have uf:u/g s u=f:=by rw[←hs];exact div_div_cancel₀ un
   have us:(infinity F).ord u= -(J.natDegree:ℤ)+(e.natDegree:ℤ):=by
    unfold u
    rw[(infinity F).div (m J S) (m e D),ip,ip];omega
   rw[uf,us] at j
   change -10*P+min 0 (-jO f-4*(-(J.natDegree:ℤ)+(e.natDegree:ℤ)))
    ≤ -jO (akQ s u A) at j
   have wd: -jO (akQ s u A/(φ e)^6)= -jO (akQ s u A)+6*(e.natDegree:ℤ):=by
    change (infinity F).ord (akQ s u A/(φ e)^6)= (infinity F).ord (akQ s u A)+6*(e.natDegree:ℤ)
    rw[(infinity F).div M wa,(infinity F).pow (m e D),ip]
    norm_num
    <;> ring
   simp only[KO.umu]
   rcases le_total (0:ℤ) (-jO f-4*(-(J.natDegree:ℤ)+(e.natDegree:ℤ))) with v|v
   ·rw[min_eq_left v] at j
    linarith only[mul_le_mul_of_nonneg_left j W.le,congrArg (H*·) wd,hz,K,
     le_max_left (0:ℤ) (H*(jO f-4*((J.natDegree:ℤ)-(e.natDegree:ℤ))))]
   ·rw[min_eq_right v] at j
    linarith only[mul_le_mul_of_nonneg_left j W.le,congrArg (H*·) wd,hz,K,
     le_max_right (0:ℤ) (H*(jO f-4*((J.natDegree:ℤ)-(e.natDegree:ℤ))))]
  ·intro x
   rw[←o x J]
   rw[←o x e]
   change KO.upE .psi _ _ _ ((finite x).ord _)/\(_->_->_->_<=(finite x).ord _)
   rw[(finite x).div M wa,(finite x).pow (m e D)]
   norm_num only[Nat.cast_ofNat]
   refine⟨⟨((c x).1 M).1,?_⟩,fun _=> ((c x).1 M).2⟩
   intro hm _
   exact le_sub_iff_add_le.mpr ((C x hm).1.resolve_left M)
end ProximityPrize.SubmissionBinaryLower.Gj
namespace ProximityPrize.SubmissionBinaryLower.Gj.KO
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000
noncomputable section
variable {F:Type*} [Field F] [CharP F 2]
section
variable (s:agc F) (u A:F)
def uoV:agc F:=⟨s.a,s.b+1,s.c,s.d,0,0,0,0⟩
def y4:F:=g (uoV s) u/u^4
def y5:F:=g1 (uoV s) u/u^4
def y6:F:=g2 (uoV s) u/u^4
lemma l2j:g (uoV s) u=awm s u+u:=by
 unfold g uoV c0 c1 c2 c3 awm
 simp only[show (s.b+1)^8=s.b^8+1 by simpa using add_pow_char_pow s.b (1:F) 2 3,
  zero_pow (by decide:8≠0)]
 ring
lemma dOb (a:u≠0):y4 s u=g4 s u+(g s u+u)/u^4:=by
 unfold y4
 rw[l2j,dHc]
 field_simp
 ring
def aRC:F:=
  g2 s u*y4 s u*y6 s u+g2 s u*(y5 s u)^2+(g3 s u)^2*y6 s u+(y4 s u)^3
def aIQ:F:=A^21*aRC s u/(g s u)^3
omit [CharP F 2] in
lemma hQT (a:g s u≠0):
  aIQ s u A=A*t2 s u A*(A^7*y4 s u/g s u)*(A^10*y6 s u/g s u)+
   A^2*t2 s u A*(A^8*y5 s u/g s u)^2+A^3*(t3 s u A)^2*(A^10*y6 s u/g s u)+
   (A^7*y4 s u/g s u)^3:=by
 unfold aIQ aRC t2 t3
 field_simp
lemma cLr (a:u≠0) (b:g s u≠0):
  A^7*y4 s u/g s u=t4 s u A+A^3*(A/u)^4*(1+u/g s u):=by
 rw[dOb s u a]
 unfold t4
 field_simp
variable (d:Om F) (J e:F)
lemma hHg (c:u≠0) (h:e*u=J) {t:F} (o:aLn d t):
  let a:=e*d.d1 J+J*d.d1 e
  let B:=aIf d J e
  let z:=a^7*y4 s u
  a^8*y5 s u=e^2*d.d1 z ∧
  a^10*y6 s u=a*e^4*d.d2 z+e^4*d.d2 a*z+e^3*B*d.d1 z:=by
 let a:=e*d.d1 J+J*d.d1 e
 have m:d.d1 a=0:=by
  have n:a=d.d1 (e*J):=by unfold a;rw[d.m1,mul_comm (d.d1 e)]
  rw[n,d.ehF o]
 have f:d.d1 (a^7)=0/\d.d2 (a^7)=a^6*d.d2 a:=by
  rw[show a^7=a^4*a^2*a by ring]
  simp only[d.m1,d.m2,(d.awO a).1,(d.awO a).2.1,d.sq1,d.sq2,m,
   zero_pow (by decide:2≠0),zero_mul,mul_zero,add_zero]
  constructor<;>first | trivial | ring
 have b:d.d1 (y4 s u)*u^4=d.d1 (g (uoV s) u) ∧
   d.d2 (y4 s u)*u^4=d.d2 (g (uoV s) u):=by
  have j:y4 s u*u^4=g (uoV s) u:=div_mul_cancel₀ _ (pow_ne_zero 4 c)
  refine⟨?_,?_⟩
  ·rw[← j,d.m1,(d.awO u).1,mul_zero,zero_add]
  ·rw[← j,d.m2,(d.awO u).1,(d.awO u).2.1,mul_zero,mul_zero,zero_add,zero_add]
 have k:a*y5 s u=e^2*d.d1 (y4 s u):=by
  apply mul_right_cancel₀ (pow_ne_zero 4 c)
  rw[mul_assoc,mul_assoc,y5,div_mul_cancel₀ _ (pow_ne_zero 4 c),b.1]
  exact(eeL (uoV s) u d J e h).1
 have l:a^3*y6 s u=a*e^4*d.d2 (y4 s u)+e^3*aIf d J e*d.d1 (y4 s u):=by
  apply mul_right_cancel₀ (pow_ne_zero 4 c)
  rw[add_mul,mul_assoc _ (y6 s u),mul_assoc _ (d.d2 (y4 s u)),mul_assoc _ (d.d1 (y4 s u)),y6,div_mul_cancel₀ _ (pow_ne_zero 4 c),b.1,b.2]
  exact(eeL (uoV s) u d J e h).2.1
 change a^8*y5 s u=e^2*d.d1 (a^7*y4 s u) ∧
  a^10*y6 s u=a*e^4*d.d2 (a^7*y4 s u)+e^4*d.d2 a*(a^7*y4 s u)+e^3*aIf d J e*d.d1 (a^7*y4 s u)
 rw[d.m1,d.m2,f.1,f.2]
 constructor
 ·linear_combination a^7*k
 ·linear_combination a^7*l-CharTwo.two_eq_zero (R:=F)*(e^4*d.d2 a*a^7*y4 s u)
end
section
variable (s:agc F) (u A:F)
def biI (x0 x1 x2 x3 x6 x7:F):F:=
 x0*x0*x0+x0*x0*x1+x0*x0*x2+x0*x0*x3+x0*x1*x1+x0*x2*x6+x0*x2*x7+x0*x3*x6+x0*x3*x7+x1*x1*x1+x1*x1*x6+x1*x1*x7+x1*x2*x6+x1*x2*x7+x1*x3*x6+x1*x3*x7+x2*x2*x6+x2*x2*x7+x2*x7*x7+x3*x7*x7
private lemma iMZ (x0 x1 x2 x3 x6 x7:F):
 (x2+x3+x6+x7)*(x0+x1+x2+x3)*(x2+x3)+(x2+x3+x6+x7)*(x1+x3)^2+
 (x3+x7)^2*(x2+x3)+(x0+x1+x2+x3)^3=biI x0 x1 x2 x3 x6 x7:=by
 unfold biI
 linear_combination CharTwo.two_eq_zero (R:=F)*(2*x1*x1*x2+2*x1*x1*x3+2*x1*x2*x2+5*x1*x2*x3+3*x1*x3*x3+x1*x3*x6+x1*x3*x7+x2*x2*x2+3*x2*x2*x3+4*x2*x3*x3+x2*x3*x6+2*x2*x3*x7+2*x3*x3*x3+x3*x3*x6+2*x3*x3*x7+2*x0*x2*x2+4*x0*x2*x3+2*x0*x3*x3+x0*x0*x1+x0*x0*x2+x0*x0*x3+x0*x1*x1+3*x0*x1*x2+3*x0*x1*x3)
lemma fsi (e:u≠0):
 u^12*aRC s u=biI (s.a^8) (u*(s.b+1)^8) (u^2*s.c^8) (u^3*s.d^8) (u^6*s.i^8) (u^7*s.j^8):=by
 rw[← iMZ]
 unfold aRC y4 y5 y6 uoV g g1 g2 g3 c0 c1 c2 c3
 simp only[zero_pow (by decide:8≠0),mul_zero,add_zero]
 field_simp
 ring
omit [CharP F 2] in
private lemma many (p:ael F) {x0 x1 x2 x3 x6 x7:F} {n0 n1 c n3 g d q:ℤ}
  (a:p.lb x0 n0) (b:p.lb x1 n1) (e:p.lb x2 c) (h:p.lb x3 n3) (j:p.lb x6 g) (f:p.lb x7 d)
  (k:q<=n0+n0+n0 ∧
   q<=n0+n0+n1 ∧
   q<=n0+n0+c ∧
   q<=n0+n0+n3 ∧
   q<=n0+n1+n1 ∧
   q<=n0+c+g ∧
   q<=n0+c+d ∧
   q<=n0+n3+g ∧
   q<=n0+n3+d ∧
   q<=n1+n1+n1 ∧
   q<=n1+n1+g ∧
   q<=n1+n1+d ∧
   q<=n1+c+g ∧
   q<=n1+c+d ∧
   q<=n1+n3+g ∧
   q<=n1+n3+d ∧
   q<=c+c+g ∧
   q<=c+c+d ∧
   q<=c+d+d ∧
   q<=n3+d+d):p.lb (biI x0 x1 x2 x3 x6 x7) q:=by
 unfold biI
 obtain⟨l,m,n,o,r,s,t,u,v,w,x,y,z,A,B,C,D,G,H,I⟩:=k
 exact((((((((((((((((((((((a.mul a).mul a).weaken l).add
  (((a.mul a).mul b).weaken m)).add
  (((a.mul a).mul e).weaken n)).add
  (((a.mul a).mul h).weaken o)).add
  (((a.mul b).mul b).weaken r)).add
  (((a.mul e).mul j).weaken s)).add
  (((a.mul e).mul f).weaken t)).add
  (((a.mul h).mul j).weaken u)).add
  (((a.mul h).mul f).weaken v)).add
  (((b.mul b).mul b).weaken w)).add
  (((b.mul b).mul j).weaken x)).add
  (((b.mul b).mul f).weaken y)).add
  (((b.mul e).mul j).weaken z)).add
  (((b.mul e).mul f).weaken A)).add
  (((b.mul h).mul j).weaken B)).add
  (((b.mul h).mul f).weaken C)).add
  (((e.mul e).mul j).weaken D)).add
  (((e.mul e).mul f).weaken G)).add
  (((e.mul f).mul f).weaken H)).add
  (((h.mul f).mul f).weaken I))
variable (p:ael F)
def ut5 (n q:ℤ):Prop:=
 q<=(n+(0-n)%8)+(n+(0-n)%8)+(n+(0-n)%8) ∧
 q<=(n+(0-n)%8)+(n+(0-n)%8)+(n+(1-n)%8) ∧
 q<=(n+(0-n)%8)+(n+(0-n)%8)+(n+(2-n)%8) ∧
 q<=(n+(0-n)%8)+(n+(0-n)%8)+(n+(3-n)%8) ∧
 q<=(n+(0-n)%8)+(n+(1-n)%8)+(n+(1-n)%8) ∧
 q<=(n+(0-n)%8)+(n+(2-n)%8)+(n+(6-n)%8) ∧
 q<=(n+(0-n)%8)+(n+(2-n)%8)+(n+(7-n)%8) ∧
 q<=(n+(0-n)%8)+(n+(3-n)%8)+(n+(6-n)%8) ∧
 q<=(n+(0-n)%8)+(n+(3-n)%8)+(n+(7-n)%8) ∧
 q<=(n+(1-n)%8)+(n+(1-n)%8)+(n+(1-n)%8) ∧
 q<=(n+(1-n)%8)+(n+(1-n)%8)+(n+(6-n)%8) ∧
 q<=(n+(1-n)%8)+(n+(1-n)%8)+(n+(7-n)%8) ∧
 q<=(n+(1-n)%8)+(n+(2-n)%8)+(n+(6-n)%8) ∧
 q<=(n+(1-n)%8)+(n+(2-n)%8)+(n+(7-n)%8) ∧
 q<=(n+(1-n)%8)+(n+(3-n)%8)+(n+(6-n)%8) ∧
 q<=(n+(1-n)%8)+(n+(3-n)%8)+(n+(7-n)%8) ∧
 q<=(n+(2-n)%8)+(n+(2-n)%8)+(n+(6-n)%8) ∧
 q<=(n+(2-n)%8)+(n+(2-n)%8)+(n+(7-n)%8) ∧
 q<=(n+(2-n)%8)+(n+(7-n)%8)+(n+(7-n)%8) ∧
 q<=(n+(3-n)%8)+(n+(7-n)%8)+(n+(7-n)%8)
lemma hND (k:u≠0) (m:p.ord u=1) (w:g s u≠0)
  (t:A≠0) (I:p.ord A=0) (H:aIQ s u A≠0) {n q:ℤ}
  (v:p.lb (g s u+u) n) (o:ut5 n q):
  q-12-3*p.ord (g s u)<=p.ord (aIQ s u A):=by
 rw[← a9d] at v
 obtain⟨x,y,B,C,_,_,D,G⟩:=p.uqY (aop s) u k (Or.inl m) n v
 simp only[aop,m,mul_one] at x y B C D G
 have J:p.lb (s.a^8) (n+(0-n)%8):=by
  apply aeh p x
  omega
 have K:p.lb (u*(s.b+1)^8) (n+(1-n)%8):=by
  have l:=aeh p (b:=n-1+(1-n)%8) y (by omega)
  have e:=p.alg k 1
  rw[m] at e
  rw[pow_one] at e
  exact(e.mul l).weaken (by omega)
 have L:p.lb (u^2*s.c^8) (n+(2-n)%8):=by
  have l:=aeh p (b:=n-2+(2-n)%8) B (by omega)
  have e:=p.alg k 2
  rw[m] at e
  exact(e.mul l).weaken (by omega)
 have M:p.lb (u^3*s.d^8) (n+(3-n)%8):=by
  have l:=aeh p (b:=n-3+(3-n)%8) C (by omega)
  have e:=p.alg k 3
  rw[m] at e
  exact(e.mul l).weaken (by omega)
 have N:p.lb (u^6*s.i^8) (n+(6-n)%8):=by
  have l:=aeh p (b:=n-6+(6-n)%8) D (by omega)
  have e:=p.alg k 6
  rw[m] at e
  exact(e.mul l).weaken (by omega)
 have O:p.lb (u^7*s.j^8) (n+(7-n)%8):=by
  have l:=aeh p (b:=n-7+(7-n)%8) G (by omega)
  have e:=p.alg k 7
  rw[m] at e
  exact(e.mul l).weaken (by omega)
 have f:=many p J K L M N O o
 rw[← fsi s u k] at f
 unfold aIQ at H ⊢
 have r:aRC s u≠0:=by intro z;simp[z] at H
 have h:=f.resolve_left (mul_ne_zero (pow_ne_zero 12 k) r)
 rw[p.mul (pow_ne_zero 12 k) r,p.pow k,m] at h
 rw[p.div (mul_ne_zero (pow_ne_zero 21 t) r) (pow_ne_zero 3 w),p.mul (pow_ne_zero 21 t) r,p.pow t,I,p.pow w]
 omega
end
section
variable (s:agc F) (u A:F)
variable (p:ael F)
def hEo (b ν T:ℤ):Prop:=
 -12+3*min 0 b<=T ∧
 (b=2 → -9<=T)/\(b=3 → -6<=T)/\(b=4 → -3<=T)/\(b=5->0<=T) ∧
 (b=6 → -4<=T)/\(b=7 → -8<=T) ∧
 (b=0->(1<=ν → -5<=T)/\(2<=ν->2<=T)/\(3<=ν->9<=T))
lemma mnv (j:u≠0) (k:p.ord u=1) (w:g s u≠0)
  (l:A≠0) (m:p.ord A=0) (y:aIQ s u A≠0) {f:F}
  (o:f≠0) (r:f+1≠0) (t:g s u=u/f):
  hEo (p.ord f) (p.ord (f+1)) (p.ord (aIQ s u A)):=by
 have B:p.ord (g s u)=1-p.ord f:=by rw[t,p.div j o,k]
 have a {n q:ℤ} (lb:n<=1-p.ord f) (C:n<=1) (c:ut5 n q):
   q-12-3*p.ord (g s u)<=p.ord (aIQ s u A):=
  hND s u A p j k w l m y
   (ael.lb.add (Or.inr (by omega)) (Or.inr (by omega))) c
 have d {n q:ℤ} (b:p.ord f=0) (v:n<=1+p.ord (f+1)) (c:ut5 n q):
   q-12-3*p.ord (g s u)<=p.ord (aIQ s u A):=by
  refine hND s u A p j k w l m y (Or.inr ?_) c
  rw[show g s u +u=u*(f+1)/f by rw[t];field_simp;ring,
   p.div (mul_ne_zero j r) o,p.mul j r,k,b]
  omega
 refine⟨?_,?_,?_,?_,?_,?_,?_,fun b=> ⟨?_,?_,?_⟩⟩
 ·let n:=min (1-p.ord f) 1
  have z:ut5 n (3*n):=by
   unfold ut5
   refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩<;>omega
  have h:=a (min_le_left _ _) (min_le_right _ _) z
  unfold n at h
  omega
 ·intro e
  have h:=a (n:=-1) (q:=0) (by omega) (by omega) (by unfold ut5;decide)
  omega
 ·intro e
  have h:=a (n:=-2) (q:=0) (by omega) (by omega) (by unfold ut5;decide)
  omega
 ·intro e
  have h:=a (n:=-3) (q:=0) (by omega) (by omega) (by unfold ut5;decide)
  omega
 ·intro e
  have h:=a (n:=-4) (q:=0) (by omega) (by omega) (by unfold ut5;decide)
  omega
 ·intro e
  have h:=a (n:=-5) (q:=-7) (by omega) (by omega) (by unfold ut5;decide)
  omega
 ·intro e
  have h:=a (n:=-6) (q:=-14) (by omega) (by omega) (by unfold ut5;decide)
  omega
 ·intro x
  have h:=d (n:=2) (q:=10) b (by omega) (by unfold ut5;decide)
  omega
 ·intro x
  have h:=d (n:=3) (q:=17) b (by omega) (by unfold ut5;decide)
  omega
 ·intro x
  have h:=d (n:=4) (q:=24) b (by omega) (by unfold ut5;decide)
  omega
end
section
variable (s y:agc F) (u:F) (d:Om F)
def q4 (s:agc F) (u:F):=y4 (aop s) u
def q5 (s:agc F) (u:F):=y5 (aop s) u
def q6 (s:agc F) (u:F):=y6 (aop s) u
lemma mmY:aop (aop s)=s:=by
 unfold aop
 simp only[add_assoc,CharTwo.add_self_eq_zero,add_zero]
lemma b4U (a:u≠0):q4 s u=g4 s u+g s u/u^4:=by
 rw[q4,dOb _ _ a,a9d,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 rfl
lemma cLY (c:u≠0):
  d.d1 (q4 s u)=d.d1 u*q5 s u ∧
  d.d2 (q4 s u)=d.d2 u*q5 s u+d.d1 u^2*q6 s u:=by
 let l:=uoV (aop s)
 have a:=pow_ne_zero 4 c
 have b:q4 s u*u^4=g l u:=div_mul_cancel₀ _ a
 have v:=congrArg d.d1 b
 have w:=congrArg d.d2 b
 rw[d.m1,(d.awO u).1,mul_zero,zero_add,(d.chain l u).1] at v
 rw[d.m2,(d.awO u).1,(d.awO u).2.1,mul_zero,mul_zero,zero_add,zero_add,(d.chain l u).2.1] at w
 constructor
 ·apply mul_right_cancel₀ a
  rw[v,mul_assoc,q5,y5,div_mul_cancel₀ _ a]
 ·apply mul_right_cancel₀ a
  rw[w,add_mul,mul_assoc _ (q5 s u),mul_assoc _ (q6 s u),q5,q6,y5,y6,div_mul_cancel₀ _ a,div_mul_cancel₀ _ a]
lemma cLF:
  d.d1 (g1 s u)=0/\d.d2 (g1 s u)=d.d1 u^2*g3 s u ∧
  d.d1 (g2 s u)=d.d1 u*g3 s u/\d.d2 (g2 s u)=d.d2 u*g3 s u ∧
  d.d1 (g3 s u)=0/\d.d2 (g3 s u)=0:=by
 have c (a b:F):
   d.d1 (a^8+u^4*b^8)=0/\d.d2 (a^8+u^4*b^8)=0:=by
  simp only[map_add,d.m1,d.m2,(d.bEH a).1,(d.bEH a).2.1,(d.bEH b).1,
   (d.bEH b).2.1,(d.awO u).1,(d.awO u).2.1,zero_mul,mul_zero,add_zero,and_self]
 have x:d.d1 (c1 s u)=0/\d.d2 (c1 s u)=0:=c _ _
 have e:d.d1 (c2 s u)=0/\d.d2 (c2 s u)=0:=c _ _
 have z:d.d1 (c3 s u)=0/\d.d2 (c3 s u)=0:=c _ _
 simp only[g1,g2,g3,map_add,d.m1,d.m2,x.1,x.2,e.1,e.2,z.1,z.2,
  d.sq1,d.sq2,mul_zero,zero_mul,add_zero,zero_add,and_self]
lemma ftm (du:d.d1 u≠0) (e:g s u*g y u=1) (c:u≠0):
  q5 s u*g y u+q4 s u*g1 y u+g3 s u*g2 y u+g2 s u*g3 y u+g1 s u*q4 y u+g s u*q5 y u=0 ∧
  q6 s u*g y u+q5 s u*g1 y u+q4 s u*g2 y u+g3 s u*g3 y u+g2 s u*q4 y u+g1 s u*q5 y u+g s u*q6 y u=0:=by
 obtain⟨_,_,_,h⟩:=fTg s y u d du e
 have f:q4 s u*g y u+g3 s u*g1 y u+g2 s u*g2 y u+g1 s u*g3 y u+g s u*q4 y u=0:=by
  rw[b4U _ _ c,b4U _ _ c]
  linear_combination h+CharTwo.two_eq_zero (R:=F)*(g s u*g y u/u^4)
 have a:=congrArg d.d1 f
 have b:=congrArg d.d2 f
 obtain⟨p,q,r,t,v,w⟩:=cLF s u d
 obtain⟨j,k,l,m,n,o⟩:=cLF y u d
 simp only[map_zero,map_add,d.m1,d.m2,p,q,r,t,v,w,j,k,l,m,n,o,
  (d.chain s u).1,(d.chain s u).2.1,(d.chain y u).1,(d.chain y u).2.1,
  (cLY s u d c).1,(cLY s u d c).2,
  (cLY y u d c).1,(cLY y u d c).2,zero_mul,mul_zero,add_zero,zero_add] at a b
 constructor
 ·apply mul_left_cancel₀ du
  linear_combination a
 ·apply mul_left_cancel₀ (pow_ne_zero 3 du)
  linear_combination d.d1 u*b-d.d2 u*a-CharTwo.two_eq_zero (R:=F)*(d.d1 u^3*g3 s u*g3 y u)
end
section
def u4f (P Q R S T U:F):F:=
 Q*R^2*S+Q^3*U+P^2*S*U+Q*S*U+P^2*T^2+Q*T^2+R^4+R^2*U+Q^2*S^2+S^3
private lemma lYL (a b c d e f P Q R S T U:F)
  (l:a=P) (m:b=P^2+Q) (n:c=P^3+R)
  (o:d=P^4+P^2*Q+Q^2+S)
  (g:e+d*P+c*Q+b*R+a*S+T=0)
  (j:f+e*P+d*Q+c*R+b*S+a*T+U=0):
  b*d*f+b*e^2+c^2*f+d^3=u4f P Q R S T U:=by
 subst a b c d
 have h:e=P^5+P*Q^2+P^2*R+T:=by
  linear_combination g-CharTwo.two_eq_zero (R:=F)*(P^5+P*Q^2+P^2*R+T+P^3*Q+P*S+Q*R)
 subst e
 have k:f=P^6+P^4*Q+Q^3+R^2+P^2*S+U:=by
  linear_combination j-CharTwo.two_eq_zero (R:=F)*(P^6+P^4*Q+Q^3+R^2+P^2*S+U+P^2*Q^2+P^3*R+P*T+Q*S)
 subst f
 unfold u4f
 linear_combination CharTwo.two_eq_zero (R:=F)*(2*P^12+4*P^10*Q+6*P^8*Q^2+7*P^6*Q^3+3*P^8*S+5*P^6*Q*S+5*P^4*Q^4+6*P^4*Q^2*S+3*P^2*Q^5+Q^6+4*P^2*Q^3*S+2*Q^4*S+2*P^6*R^2+2*P^4*Q*R^2+P^2*Q^2*R^2+Q^3*R^2+P^2*R^2*S+2*P^4*S^2+2*P^2*Q*S^2+P^6*U+P^4*Q*U+P^2*Q^2*U+2*P^9*R+2*P^7*Q*R+P^7*T+P^5*Q*T+P^5*Q^2*R+2*P^3*Q^3*R+P^3*Q^2*T+P*Q^3*T+P^4*R*T+P^2*Q*R*T+P^3*R^3+P^5*R*S+P^3*R*U+Q^2*S^2)
variable (s y:agc F) (u:F) (d:Om F)
lemma lYM (du:d.d1 u≠0) (f:g s u*g y u=1)
  (h:u≠0) (j:g s u≠0) (k:g y u≠0):
  (g2 s u/g s u)*(q4 s u/g s u)*(q6 s u/g s u)+
   (g2 s u/g s u)*(q5 s u/g s u)^2+(g3 s u/g s u)^2*(q6 s u/g s u)+
    (q4 s u/g s u)^3=
  u4f (g1 y u/g y u) (g2 y u/g y u) (g3 y u/g y u) (q4 y u/g y u)
   (q5 y u/g y u) (q6 y u/g y u):=by
 obtain⟨a,b,c,e⟩:=epm s y u d du f j k
 obtain⟨p,q⟩:=ftm s y u d du f h
 apply lYL (g1 s u/g s u) _ _ _ _ _ _ _ _ _ _ _ a b c
 ·rw[b4U _ _ h,b4U _ _ h]
  rw[add_div,add_div,div_right_comm (g s u),div_right_comm (g y u),div_self j,div_self k]
  linear_combination e
 ·field_simp
  linear_combination p
 ·field_simp
  linear_combination q
lemma lYG (du:d.d1 u≠0) (b:g (aop s) u*g y u=1)
  (f:u≠0) (j:g s u≠0) (a:g (aop s) u≠0) (h:g y u≠0) (A:F):
  aIQ s u A=(g (aop s) u/g s u)^3 *
   (A^21*u4f (g1 y u/g y u) (g2 y u/g y u) (g3 y u/g y u) (q4 y u/g y u)
     (q5 y u/g y u) (q6 y u/g y u)):=by
 rw[← lYM (aop s) y u d du b f a h,q4,q5,q6,mmY]
 have c:g2 (aop s) u=g2 s u:=rfl
 have e:g3 (aop s) u=g3 s u:=rfl
 rw[c,e,aIQ,aRC]
 field_simp
end
section
variable (p:ael F)
omit [CharP F 2] in
lemma lYK {A P Q R S T U:F} {l:ℤ} (w:0<=l)
  (a:p.lb A 0)
  (f:p.lb (A*P) (-l))
  (b:p.lb (A^3*Q) (-l))
  (e:p.lb (A^4*R) (-l))
  (c:p.lb (A^7*S) (-l))
  (g:p.lb (A^8*T) (-l))
  (d:p.lb (A^10*U) (-l)):
  p.lb (A^21*u4f P Q R S T U) (-4*l):=by
 have h:A^21*u4f P Q R S T U=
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
 rw[h]
 have j:=((((a.QB 3 (by decide)).mul b).mul (e.QB 2 (by decide))).mul c).weaken (m:= -4*l) (by omega)
 have k:=(((a.QB 2 (by decide)).mul (b.QB 3 (by decide))).mul d).weaken (m:= -4*l) (by omega)
 have n:=((((a.QB 2 (by decide)).mul (f.QB 2 (by decide))).mul c).mul d).weaken (m:= -4*l) (by omega)
 have o:=(((a.mul b).mul c).mul d).weaken (m:= -4*l) (by omega)
 have q:=(((a.QB 3 (by decide)).mul (f.QB 2 (by decide))).mul (g.QB 2 (by decide))).weaken (m:= -4*l) (by omega)
 have r:=(((a.QB 2 (by decide)).mul b).mul (g.QB 2 (by decide))).weaken (m:= -4*l) (by omega)
 have s:=((a.QB 5 (by decide)).mul (e.QB 4 (by decide))).weaken (m:= -4*l) (by omega)
 have t:=(((a.QB 3 (by decide)).mul (e.QB 2 (by decide))).mul d).weaken (m:= -4*l) (by omega)
 have u:=((a.mul (b.QB 2 (by decide))).mul (c.QB 2 (by decide))).weaken (m:= -4*l) (by omega)
 have v:=(c.QB 3 (by decide)).weaken (m:= -4*l) (by omega)
 exact(((((((((j.add k).add n).add o).add q).add r).add s).add t).add u).add v)
variable (s:agc F) (u:F) (d:Om F) (J e:F)
lemma eih {t:F} (g:aLn d t) (h:t≠0) (f:p.ord t=1)
  (l:e*u=J) (o:u≠0)
  (a:p.lb (e*d.d1 J+J*d.d1 e) 0) (b:p.lb (aIf d J e) 0) (c:p.lb e 0)
  (z:p.lb ((e*d.d1 J+J*d.d1 e)^7*y4 s u) 0):
  let A:=e*d.d1 J+J*d.d1 e
  p.lb (A^8*y5 s u) 0/\p.lb (A^10*y6 s u) 0:=by
 obtain⟨j,n,_,_⟩:=p.umY d g h f _ z
 have k:=(p.umY d g h f _ a).2.1
 obtain⟨x,y⟩:=hHg s u d J e o l g
 dsimp only
 rw[x,y]
 have q:=((c.QB 2 (by decide)).mul j).weaken (m:=0) (by decide)
 have r:=((a.mul (c.QB 4 (by decide))).mul n).weaken (m:=0) (by decide)
 have v:=(((c.QB 4 (by decide)).mul k).mul z).weaken (m:=0) (by decide)
 have w:=(((c.QB 3 (by decide)).mul b).mul j).weaken (m:=0) (by decide)
 exact⟨q,(r.add v).add w⟩
omit [CharP F 2] in
lemma dIc {x y:F} {l:ℤ} (c:y≠0) (b:p.ord y=l)
  (h:p.lb (x/y) (-l)):p.lb x 0:=by
 have d:p.lb y l:=Or.inr b.ge
 have a:=h.mul d
 rw[div_mul_cancel₀ _ c] at a
 exact a.weaken (by omega)
end
section
variable (s:agc F) (u:F) (d:Om F) (J e:F) (p:ael F)
omit [CharP F 2] in
lemma diP {A:F} (k:g s u≠0)
  {a b c r x y m:ℤ} (d:p.lb A a)
  (e:p.lb (t2 s u A) b) (j:p.lb (t3 s u A) c)
  (f:p.lb (A^7*y4 s u/g s u) r)
  (l:p.lb (A^8*y5 s u/g s u) x)
  (h:p.lb (A^10*y6 s u/g s u) y)
  (cap:m<=a+b+r+y/\m<=2*a+b+2*x/\m<=3*a+2*c+y/\m<=3*r):
  p.lb (aIQ s u A) m:=by
 rw[hQT s u A k]
 have n:=(((d.mul e).mul f).mul h).weaken (m:=m) (by omega)
 have o:=(((d.QB 2 (by decide)).mul e).mul (l.QB 2 (by decide))).weaken (m:=m) (by omega)
 have q:=(((d.QB 3 (by decide)).mul (j.QB 2 (by decide))).mul h).weaken (m:=m) (by omega)
 exact((n.add o).add q).add ((f.QB 3 (by decide)).weaken (by omega))
lemma l8j {t:F} (B:aLn d t) (D:t≠0) (l:p.ord t=1)
  (G:e*u=J) (n:u≠0) (du:d.d1 u≠0) (j:g s u≠0)
  (Y: ∀ z:F,z^2≠u) (i:p.ord u=0)
  (a:p.lb (e*d.d1 J+J*d.d1 e) 0) (b:p.lb (aIf d J e) 0)
  (c:p.lb (aUh d J e) 0) (r:p.lb (bbR d J e) 0) (f:p.lb e 0)
  {k:ℤ} (V:p.ord (g s u)= -k):
  p.lb (aIQ s u (e*d.d1 J+J*d.d1 e)) (if k<=0 then 3*k else -4*k):=by
 let A:=e*d.d1 J+J*d.d1 e
 have v4:=p.pow n 4
 have R:=(a.QB 7 (by decide)).weaken (m:=0) (by decide)
 by_cases h:k<=0
 ·rw[ite_eq_left h]
  have S:p.lb (g s u) 0:=Or.inr (by omega)
  have uv:p.lb u 0:=Or.inr i.ge
  obtain⟨N,O,P,Q⟩:=p.umY d B D l _ S
  obtain⟨_,K,L,M⟩:=aIA s u d J e p G j a b c r f N O P Q
   (j₁:=k) (j₂:=k) (j₃:=k) (j₄:=k) (by omega)
  have q:p.lb (A^7*g4 s u) 0:=
   dIc p j V (M.weaken (by omega))
  have Z:p.lb (A^7*y4 s u) 0:=by
   rw[dOb s u n,mul_add]
   exact q.add ((R.mul ((S.add uv).div (pow_ne_zero 4 n))).weaken (by omega))
  obtain⟨H,I⟩:=eih p s u d J e B D l G n a b f Z
  exact diP s u p j a K L (Z.div j) (H.div j) (I.div j) (by omega)
 rw[ite_eq_right h]
 obtain⟨w,W⟩:=p.lt j n (by omega)
 rw[←a9d] at w W
 obtain⟨y,T⟩:=u1z (u4r B.split Y) (g (aop s) u)⁻¹
 have v:g y u≠0:=by rw[←T];exact inv_ne_zero w
 have C:g (aop s) u*g y u=1:=by rw[←T,mul_inv_cancel₀ w]
 have yo:p.ord (g y u)=k:=by
  have:=p.mul w v
  rw[C,aO1] at this
  omega
 have U:p.lb (g y u) 0:=Or.inr (by omega)
 obtain⟨N,O,P,Q⟩:=p.umY d B D l _ U
 obtain⟨X,K,L,M⟩:=aIA y u d J e p G v a b c r f N O P Q
  (j₁:= -k) (j₂:= -k) (j₃:= -k) (j₄:= -k) (by omega)
 have q:p.lb (A^7*g4 y u) 0:=dIc p v yo M
 have Z:p.lb (A^7*y4 (aop y) u) 0:=by
  change p.lb (A^7*q4 y u) 0
  rw[b4U y u n,mul_add]
  exact q.add ((R.mul (U.div (pow_ne_zero 4 n))).weaken (by omega))
 obtain⟨H,I⟩:=eih p (aop y) u d J e B D l G n a b f Z
 have o:p.lb (g (aop s) u/g s u) 0:=Or.inr (by rw[p.div w j];omega)
 rw[lYG s y u d du C n j w v]
 have x:p.lb (A^21*u4f (g1 y u/g y u) (g2 y u/g y u)
   (g3 y u/g y u) (q4 y u/g y u) (q5 y u/g y u) (q6 y u/g y u)) (-4*k):=by
  apply lYK p (by omega) a
  ·rw[←mul_div_assoc];exact X
  ·rw[←mul_div_assoc];exact K
  ·rw[←mul_div_assoc];exact L
  ·rw[←mul_div_assoc];exact(Z.div v).weaken (by omega)
  ·rw[←mul_div_assoc];exact(H.div v).weaken (by omega)
  ·rw[←mul_div_assoc];exact(I.div v).weaken (by omega)
 exact((o.QB 3 (by decide)).mul x).weaken (by omega)
end
section
variable (s:agc F) (u:F) (d:Om F) (J e:F) (p:ael F)
lemma b2F {t:F} (h:aLn d t) (o:t≠0)
  (f:p.ord t=1\/p.ord t= -1) (C:e*u=J) (G:u≠0)
  (j:g s u≠0) {a b k r x y:ℤ}
  (n:p.lb (e*d.d1 J+J*d.d1 e) a) (B:p.lb (aIf d J e) b)
  (c:p.lb e k)
  (z:p.lb ((e*d.d1 J+J*d.d1 e)^7*y4 s u/g s u) r)
  (cap:x<=2*k+r-p.ord t/\y<=a+4*k+r-2*p.ord t/\y<=3*k+b+r-p.ord t):
  let A:=e*d.d1 J+J*d.d1 e
  p.lb (A^8*y5 s u/g s u) x/\p.lb (A^10*y6 s u/g s u) y:=by
 let A:=e*d.d1 J+J*d.d1 e
 have w:p.lb (g s u) (p.ord (g s u)):=Or.inr (le_refl _)
 have l:=z.mul w
 rw[div_mul_cancel₀ _ j] at l
 obtain⟨q,D,_,_⟩:=p.aES d h o f _ _ l
 have v:=(p.aES d h o f _ _ n).2.1
 obtain⟨H,I⟩:=hHg s u d J e G C h
 dsimp only
 rw[H,I]
 have K:=((c.QB 2 (by decide)).mul q).div j
 have L:=((n.mul (c.QB 4 (by decide))).mul D).weaken (m:=y+p.ord (g s u)) (by omega)
 have M:=(((c.QB 4 (by decide)).mul v).mul l).weaken (m:=y+p.ord (g s u)) (by omega)
 have N:=(((c.QB 3 (by decide)).mul B).mul q).weaken (m:=y+p.ord (g s u)) (by omega)
 exact⟨K.weaken (by omega),(((L.add M).add N).div j).weaken (by omega)⟩
lemma l3y {t:F} (D:aLn d t) (H:t≠0) (n:p.ord t=1)
  (I:e*u=J) (C:u≠0) (o:g s u≠0)
  {f:F} (G:u/g s u=f) (T:f+1≠0)
  {m z:ℤ} (Z:2<=m) (i:0<=z) (Q:p.ord e=z) (uo:p.ord u=m-z)
  (P:m-1<=p.ord (e*d.d1 J+J*d.d1 e))
  (b:p.lb (aIf d J e) 0) (c:p.lb (aUh d J e) 0) (r:p.lb (bbR d J e) 0):
  let A:=e*d.d1 J+J*d.d1 e
  p.lb (aIQ s u A) (3*p.ord (f+1)-3):=by
 let A:=e*d.d1 J+J*d.d1 e
 let w:=aop s
 have h:g w u/g s u=f+1:=by rw[a9d,add_div,div_self o,G,add_comm]
 have q:g w u≠0:=by
  intro S
  rw[S,zero_div] at h
  exact T h.symm
 have j:p.lb A (m-1):=Or.inr P
 have k:p.lb e z:=Or.inr Q.ge
 have R:p.lb (g w u) (p.ord (g w u)):=Or.inr (le_refl _)
 obtain⟨L,M,N,O⟩:=p.aES d D H (Or.inl n) _ _ R
 obtain⟨_,U,V,W⟩:=aIA w u d J e p I q j b c r k L M N O
  (j₁:= -1) (j₂:= -1) (j₃:= -2) (j₄:= -1) (by omega)
 have a:p.lb (g w u/g s u) (p.ord (f+1)):=Or.inr (by rw[h])
 have v:p.lb (t2 s u A) (p.ord (f+1)-1):=by
  have l:t2 s u A=t2 w u A*(g w u/g s u):=by
   unfold t2
   rw[←mul_div_assoc,div_mul_cancel₀ _ q]
   rfl
  rw[l]
  exact(U.mul a).weaken (by omega)
 have B:p.lb (t3 s u A) (p.ord (f+1)-2):=by
  have l:t3 s u A=t3 w u A*(g w u/g s u):=by
   unfold t3
   rw[←mul_div_assoc,div_mul_cancel₀ _ q]
   rfl
  rw[l]
  exact(V.mul a).weaken (by omega)
 have K:p.lb (A^7*y4 s u/g s u) (p.ord (f+1)-1):=by
  rw[cLr _ _ _ C o,G,add_comm (1:F)]
  have l:t4 s u A=t4 w u A*(g w u/g s u):=by
   unfold t4
   rw[←mul_div_assoc,div_mul_cancel₀ _ q]
   rfl
  have ro:=congrArg p.ord h
  rw[l,←h]
  exact((W.mul a).weaken (by omega)).add
   ((((j.QB 3 (by decide)).mul ((j.div C).QB 4 (by decide))).mul a).weaken (by omega))
 obtain⟨X,Y⟩:=b2F s u d J e p D H (Or.inl n) I C o j b k K
  (x:=p.ord (f+1)-2) (y:=p.ord (f+1)-2) (by omega)
 exact diP s u p o j v B K X Y (by omega)
end
section
variable (s:agc F) (u:F) (d:Om F) (J e:F) (p:ael F)
lemma jaJ {t:F} (n:aLn d t) (q:t≠0) (h:p.ord t=1)
  (v:e*u=J) (m:u≠0) (j:g s u≠0)
  {z:ℤ} (Q:1<=z) (H:p.ord e=z) (R:p.ord u= -z)
  (a:p.lb (e*d.d1 J+J*d.d1 e) 0)
  (b:p.lb (aIf d J e) 0) (c:p.lb (aUh d J e) 0) (r:p.lb (bbR d J e) 0):
  let A:=e*d.d1 J+J*d.d1 e
  p.lb (aIQ s u A) (3*min 0 (p.ord (u/g s u))):=by
 let A:=e*d.d1 J+J*d.d1 e
 let l:=min 0 (p.ord (u/g s u))
 have o:l<=0:=min_le_left _ _
 have f:p.lb e z:=Or.inr H.ge
 have K:p.lb (g s u) (p.ord (g s u)):=Or.inr (le_refl _)
 obtain⟨B,C,D,G⟩:=p.aES d n q (Or.inl h) _ _ K
 obtain⟨_,L,M,N⟩:=aIA s u d J e p v j a b c r f B C D G
  (j₁:=0) (j₂:=0) (j₃:=0) (j₄:=0) (by omega)
 have k:p.lb (1:F) l:=Or.inr (by rw[aO1];exact o)
 have I:p.lb (u/g s u) l:=Or.inr (min_le_right _ _)
 have w:p.lb (A^7*y4 s u/g s u) l:=by
  rw[cLr _ _ _ m j]
  exact(N.weaken o).add ((((a.QB 3 (by decide)).mul
   ((a.div m).QB 4 (by decide))).mul (k.add I)).weaken (by omega))
 obtain⟨O,P⟩:=b2F s u d J e p n q (Or.inl h) v m j a b f w
  (x:=l) (y:=l) (by omega)
 exact diP s u p j a L M w O P (by omega)
lemma lVS {t:F} (w:aLn d t) (G:t≠0) (h:p.ord t= -1)
  (K:e*u=J) (I:u≠0) (j:g s u≠0) (Z:p.ord u<=0) {P z:ℤ}
  (Y:2*z<=P) (_z0:0<=z) (f:p.lb e (-z))
  (a:p.lb (e*d.d1 J+J*d.d1 e) (-P)) (b:p.lb (e*d.d2 J+J*d.d2 e) (-P))
  (c:p.lb (e*d.d3 J+J*d.d3 e) (-P)) (r:p.lb (e*d.d4 J+J*d.d4 e) (-P)):
  let A:=e*d.d1 J+J*d.d1 e
  p.lb (aIQ s u A) (-21*P+3*min 0 (p.ord (u/g s u)-4*p.ord u)):=by
 obtain⟨M,N,O,_⟩:=p.aES d w G (Or.inr h) e (-z) f
 obtain⟨B,C,D⟩:=p.bmz d f (M.weaken (by omega)) (N.weaken (by omega))
  (O.weaken (by omega)) a b c r
 have R:p.lb (g s u) (p.ord (g s u)):=Or.inr (le_refl _)
 obtain⟨k,n,o,q⟩:=p.aES d w G (Or.inr h) _ _ R
 obtain⟨_,S,T,U⟩:=aIA s u d J e p K j a B C D f k n o q
  (j₁:= -P) (j₂:= -3*P) (j₃:= -4*P) (j₄:= -7*P) (by omega)
 let A:=e*d.d1 J+J*d.d1 e
 let l:=min 0 (p.ord (u/g s u)-4*p.ord u)
 have X:l<=0:=min_le_left _ _
 have H:p.lb (1:F) 0:=Or.inr (aO1 p).ge
 have Q:p.lb (u/g s u) (p.ord (u/g s u)):=Or.inr (le_refl _)
 have L:p.lb (A^7*y4 s u/g s u) (-7*P+l):=by
  rw[cLr _ _ _ I j]
  have v:=(H.weaken (m:=min 0 (p.ord (u/g s u))) (by omega)).add (Q.weaken (by omega))
  exact(U.weaken (by omega)).add ((((a.QB 3 (by decide)).mul
   ((a.div I).QB 4 (by decide))).mul v).weaken (by omega))
 obtain⟨V,W⟩:=b2F s u d J e p w G (Or.inr h) K I j a B f L
  (x:= -8*P+l) (y:= -10*P+l) (by omega)
 exact diP s u p j a S T L V W (by omega)
end
end
end ProximityPrize.SubmissionBinaryLower.Gj.KO
namespace ProximityPrize.SubmissionBinaryLower.Gj
section
set_option maxHeartbeats 1500000
open Polynomial ubQ
noncomputable section
def KO.un2 (m z b ν T:ℤ):Prop:=
 (m=0->z=0->(if b<=0 then 3*b else max (-4*b) (-12))<=T) ∧
 (m=0->0< z->3*min 0 b<=T) ∧
 (m=1->KO.hEo b ν T) ∧
 (2<=m->3*ν-3<=T)
namespace Ra
open KO
variable {F:Type*} [Field F] [CharP F 2]
local notation "E" => FractionRing F[X]
local notation "φ" => algebraMap F[X] E
variable {d:Om (FractionRing F[X])}
variable (N:Ra (F:=F) d)
include N
lemma lVY (p:ael E)
  (h: ∀ v:E,∃ a b:E,v=a^2+φ X*b^2)
  (c: ∀ a:F[X],p.ord (φ a)= -(a.natDegree:ℤ))
  (s:agc E) (J e:F[X]) (j:φ J≠0) (f:φ e≠0)
  (k:g s (φ J/φ e)≠0) (P:ℤ)
  (l:2*(e.natDegree:ℤ)<=P) (deg:e.natDegree<=J.natDegree)
  (cap: ∀ i:ℕ,((e*hasseDeriv i J+J*hasseDeriv i e).natDegree:ℤ)<=P):
  let A:=φ ((J*e).derivative)
  let u:=φ J/φ e
  p.lb (aIQ s u A) (-21*P+3*min 0 (p.ord (u/g s u)-4*p.ord u)):=by
 have n:φ (X:F[X])≠0:=
  (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr X_ne_zero
 have o:p.ord (φ X)= -1:=by rw[c,natDegree_X];norm_num
 have q (i:ℕ):p.lb (φ e*φ (hasseDeriv i J)+φ J*φ (hasseDeriv i e)) (-P):=by
  right
  rw[← map_mul,← map_mul,← map_add,c]
  exact neg_le_neg (cap i)
 dsimp only
 rw[← N.aCG J e]
 have m:p.ord (φ J/φ e)<=0:=by rw[p.div j f,c,c];omega
 apply lVS s (φ J/φ e) d (φ J) (φ e) p (N.u9J h) n o
  (mul_div_cancel₀ _ f) (div_ne_zero j f) k m l (by omega)
 ·exact Or.inr (c e).ge
 ·rw[N.map1,N.map1]
  exact q 1
 ·rw[N.map2,N.map2]
  exact q 2
 ·rw[N.map3,N.map3]
  exact q 3
 ·rw[N.map4,N.map4]
  exact q 4
lemma lO4 (p:ael E)
  (o: ∀ v:E,∃ a b:E,v=a^2+φ X*b^2)
  (x:F) (k: ∀ a:F[X],p.ord (φ a)=(a.rootMultiplicity x:ℤ))
  (s:agc E) (J e:F[X]) (M:φ J≠0) (K:φ e≠0)
  (T:φ ((J*e).derivative)≠0)
  (du:d.d1 (φ J/φ e)≠0) (ns: ∀ z:E,z^2≠φ J/φ e)
  (t:g s (φ J/φ e)≠0) (V:p.ord (φ J)=1->p.ord (φ e)=0)
  (f:E) (fn:f≠0) (fp:f+1≠0) (hf:g s (φ J/φ e)=φ J/φ e/f):
  let A:=φ ((J*e).derivative)
  let u:=φ J/φ e
  let m:=p.ord (φ J)
  aIQ s u A≠0->un2 m (p.ord (φ e)) (p.ord f) (p.ord (f+1)) (p.ord (aIQ s u A)):=by
 dsimp only
 intro O
 by_cases W:p.ord (φ J)=1
 ·obtain⟨w,i,_⟩:=(N.uye p o x k s J e M K T t).2.2.2.2.2.2 W (V W)
  exact⟨fun h=> by omega,fun h=> by omega,fun _=>
   mnv s (φ J/φ e) _ p (div_ne_zero M K) i t T w O fn fp hf,fun h=> by omega⟩
 classical
 have G:φ (X-C x)≠0:=
  (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr (X_sub_C_ne_zero _)
 have H:p.ord (φ (X-C x))=1:=by
  rw[k,rootMultiplicity_X_sub_C];simp
 have j (a:F[X]):0<=p.ord (φ a):=by rw[k];exact Int.natCast_nonneg _
 have l:p.lb (φ e) 0:=Or.inr (j _)
 have U:=p.umY d (N.ulb o x) G H (φ J) (Or.inr (j _))
 have I:=p.umY d (N.ulb o x) G H (φ e) l
 have P:p.lb (φ J) 0:=Or.inr (j _)
 have q {x y:E} (hx:p.lb x 0) (hy:p.lb y 0):
   p.lb (φ e*x+φ J*y) 0:=((l.mul hx).weaken (by decide)).add ((P.mul hy).weaken (by decide))
 obtain⟨b,c,r⟩:=p.bmz d l I.1 I.2.1 I.2.2.1 (q U.1 I.1)
  (q U.2.1 I.2.1) (q U.2.2.1 I.2.2.1) (q U.2.2.2 I.2.2.2)
 have az:p.lb (φ e*d.d1 (φ J)+φ J*d.d1 (φ e)) (p.ord (φ ((J*e).derivative))):=by
  rw[N.aCG]
  exact Or.inr (le_refl _)
 have mt:=p.mul M K
 rw[← map_mul] at mt
 have hd:=(p.aES d (N.ulb o x) G (Or.inl H)
   (φ (J*e)) (p.ord (φ (J*e))) (Or.inr (le_refl _))).1
 rw[N.map1,hasseDeriv_one] at hd
 have wa:=hd.resolve_left T
 have z0:=j e
 have am:p.ord (φ J)-1<=p.ord (φ ((J*e).derivative)):=by omega
 have S:φ J/φ e/g s (φ J/φ e)=f:=by
  rw[hf]
  exact div_div_cancel₀ (div_ne_zero M K)
 rw[←N.aCG] at T am
 have a0:=j ((J*e).derivative)
 rw[←N.aCG] at a0
 rw[←N.aCG] at O ⊢
 let u:=φ J/φ e
 let A:=φ e*d.d1 (φ J)+φ J*d.d1 (φ e)
 have Q:=N.ulb o x
 have n:φ e*u=φ J:=mul_div_cancel₀ _ K
 have L:=div_ne_zero M K
 have w:p.lb A 0:=Or.inr a0
 have B:=b.weaken (m:=0) (by decide)
 have R:=c.weaken (m:=0) (by decide)
 have D:=r.weaken (m:=0) (by decide)
 have uo:=p.div M K
 have go:=p.div L t
 rw[S] at go
 refine⟨?_,?_,fun h=> False.elim (W h),?_⟩
 ·intro j0 e0
  have i:p.ord u=0:=by unfold u;omega
  have os:p.ord (g s u)= -p.ord f:=by unfold u;omega
  have q:=(l8j s u d (φ J) (φ e) p Q G H n L du t ns i w B R D l os).resolve_left O
  by_cases h:p.ord f<=0
  ·simpa only[ite_eq_left h] using q
  ·rw[ite_eq_right h] at q ⊢
   apply max_le q
   have gv:p.lb (g s u) (p.ord (g s u)):=Or.inr (le_refl _)
   obtain⟨a1,a2,a3,a4⟩:=p.aES d Q G (Or.inl H) _ _ gv
   obtain⟨_,q2,q3,q4⟩:=aIA s u d (φ J) (φ e) p n t w B R D l a1 a2 a3 a4
    (j₁:= -1) (j₂:= -2) (j₃:= -3) (j₄:= -4) (by omega)
   have fv:p.lb (u/g s u) 0:=Or.inr (by rw[S];omega)
   have Z:p.lb (1:E) 0:=Or.inr (aO1 p).ge
   have z4:p.lb (A^7*y4 s u/g s u) (-4):=by
    rw[cLr _ _ _ L t]
    exact q4.add ((((w.QB 3 (by decide)).mul
     ((w.div L).QB 4 (by decide))).mul (Z.add fv)).weaken (by omega))
   obtain⟨y5,y6⟩:=b2F s u d (φ J) (φ e) p Q G (Or.inl H) n L t w B l z4
    (x:= -5) (y:= -6) (by omega)
   exact(diP s u p t w q2 q3 z4 y5 y6 (m:= -12) (by decide)).resolve_left O
 ·intro j0 ep
  have q:=(jaJ s u d (φ J) (φ e) p Q G H n L t ep rfl
   (by unfold u;omega) w B R D).resolve_left O
  rw[S] at q
  exact q
 ·intro Y
  exact(l3y s u d (φ J) (φ e) p Q G H n L t S fp Y z0 rfl uo am B R D).resolve_left O
end Ra
end
end
section
open Polynomial ubQ KO
set_option maxHeartbeats 1500000
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "φ" => algebraMap F[X] E
def KO.aS9 (J e:F[X]) (f:E):Prop:=
 ∃ s:agc E,g s (φ J/φ e)=(φ J/φ e)/f ∧
  aIQ s (φ J/φ e) (φ ((J*e).derivative))=0
def KO.lfP (J e:F[X]) (f:E) (H Z Y δ:ℤ):Prop:=
 ∃ v:E,v≠0/\4*H*jO v<=21*(8*Z+Y)+12*max 0 δ ∧
  ∀ x:F,un2 (J.rootMultiplicity x:ℤ) (e.rootMultiplicity x:ℤ)
   (ord x f) (ord x (f+1)) (ord x v)
lemma KO.l5o (J e:F[X]) (m:J≠0) (l:e≠0)
  (w:(J*e).derivative≠0)
  (o: ∀ x:F,(J.rootMultiplicity x:ℤ)=1->(e.rootMultiplicity x:ℤ)=0)
  (f:E) (r:f≠0) (I:f+1≠0)
  (H Z Y:ℤ) (B:0<H) (L:Z=H*(e.natDegree:ℤ)) (R:0<=Y)
  (cap: ∀ i:ℕ,4*H*((e*hasseDeriv i J+J*hasseDeriv i e).natDegree:ℤ)<=8*Z+Y)
  (deg:e.natDegree<=J.natDegree):
  aS9 J e f ∨
  lfP J e f H Z Y (H*(jO f-4*((J.natDegree:ℤ)-(e.natDegree:ℤ)))):=by
 obtain⟨d,N⟩:=us7 F
 have c: ∀ P:F[X],P≠0->φ P≠0:=fun P p=>
  (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr p
 have q (a:F[X]):(infinity F).ord (φ a)= -(a.natDegree:ℤ):=
  congrArg Neg.neg (spatialDegree_algebraMap a)
 have k (x:F) (a:F[X]):(finite x).ord (φ a)=(a.rootMultiplicity x:ℤ):=
  ord_algebraMap x a
 let u:=φ J/φ e
 let A:=φ ((J*e).derivative)
 have K:A≠0:=c _ w
 have D:u≠0:=div_ne_zero (c J m) (c e l)
 obtain⟨G,C⟩:=N.u8P J e (c e l) w
 obtain⟨s,n⟩:=u1z (u4r ukv C) (u/f)
 have y:g s u≠0:=by rw[← n];exact div_ne_zero D r
 let P:=(8*Z+Y)/(4*H)
 have p:2*(e.natDegree:ℤ)<=P:=by
  apply(Int.le_ediv_iff_mul_le (by omega:0<4*H)).mpr
  rw[L]
  linarith
 have j (i:ℕ):((e*hasseDeriv i J+J*hasseDeriv i e).natDegree:ℤ)<=P:=by
  apply(Int.le_ediv_iff_mul_le (by omega:0<4*H)).mpr
  rw[mul_comm]
  exact cap i
 have h:P*(4*H)<=8*Z+Y:=
  (Int.le_ediv_iff_mul_le (by omega:0<4*H)).mp (le_refl P)
 by_cases z:aIQ s u A=0
 ·exact Or.inl ⟨s,n.symm,z⟩
 refine Or.inr ⟨aIQ s u A,z,?_,?_⟩
 ·have M:=N.lVY (infinity F) ukv q s J e
   (c J m) (c e l) y P p deg j
  have b: -21*P+3*min 0 ((infinity F).ord (u/g s u)-4*(infinity F).ord u)
    ≤ -jO (aIQ s u A):=M.resolve_left z
  have O:u/g s u=f:=by rw[←n];exact div_div_cancel₀ D
  have Q:(infinity F).ord u= -(J.natDegree:ℤ)+(e.natDegree:ℤ):=by
   unfold u
   rw[(infinity F).div (c J m) (c e l),q,q];omega
  rw[O,Q] at b
  change -21*P+3*min 0 (-jO f-4*(-(J.natDegree:ℤ)+(e.natDegree:ℤ)))
   ≤ -jO (aIQ s u A) at b
  rcases le_total (0:ℤ) (-jO f-4*(-(J.natDegree:ℤ)+(e.natDegree:ℤ))) with v|v
  ·rw[min_eq_left v] at b
   linarith only[mul_le_mul_of_nonneg_left b B.le,h,
    le_max_left (0:ℤ) (H*(jO f-4*((J.natDegree:ℤ)-(e.natDegree:ℤ))))]
  ·rw[min_eq_right v] at b
   linarith only[mul_le_mul_of_nonneg_left b B.le,h,
    le_max_right (0:ℤ) (H*(jO f-4*((J.natDegree:ℤ)-(e.natDegree:ℤ))))]
 ·intro x
  rw[←k x J,←k x e]
  exact N.lO4 (finite x) ukv x (k x)
   s J e (c J m) (c e l) K G C y (fun t=> by rw[k];rw[k] at t;exact o x t)
   f r I n.symm z
end
end ProximityPrize.SubmissionBinaryLower.Gj
end
end UnitGroupOfJINative45
section UnitPriceFacts50
namespace ProximityPrize.SubmissionBinaryLower.jZ
set_option maxHeartbeats 1800000
variable {K r w e v i a H G c L X b:ℤ}
lemma uy9 (h:0<=e/\e<=1) (j:0<=i) (k:0<=v/\i+v<=1) (f:0<=b) (g:b<=i) (l:i+v<=e) (c:v=1->a=1):
 (v=1/\a=1/\e=1/\i=0/\b=0)\/(v=0/\e=1/\i=1/\b=1) ∨
 (v=0/\e=1/\i=1/\b=0)\/(v=0/\e=1/\i=0/\b=0)\/(v=0/\e=0/\i=0/\b=0):=by
 by_cases d:v=1
 ·have:=c d
  lia
 lia
lemma gyK (b:0<=a):a=0\/a=1\/a=2\/a=3\/4<=a:=by omega
lemma aXt (b:0<=a):a=0\/a=1\/a=2\/a=3\/a=4\/a=5\/a=6\/7<=a:=by omega
lemma u7u (q:ahX K r w e v i a H G c L X)
 (u:w<=r+i) (f:e=1->w< r) (p:w<0 → -w<=K) (b:v=1->e=0/\2<=r/\w<=0/\(w<0->1-w<=K)):
 (e+2*v<=r)/\(e+2*v-i<=r-w)/\(2*v-i<=K)/\(-i<=K+w):=by
  rcases q with ⟨z,D,A,B,n,d,g,t,C,m,I,j,o,s⟩
  have k:e+2*v<=r:=by clear*-t s n g b d;by_cases h:v=1<;>omega
  have l:e+2*v-i<=r-w:=by clear*-d g u b f n;by_cases h:v=1<;>omega
  have x:2*v-i<=K:=by clear*-d m g j b;omega
  have y: -i<=K+w:=by clear*-d m p;omega
  exact⟨k,l,x,y⟩
lemma u0t (q:ahX K r w e v i a H G c L X)
 (u:0<=b) (x:b<=i) (B:4*v-3*i+b<=2*K-w) (f:16∣H) (k:H<=G) (s:w<=r) (g:2*G-i<=r\/2*G+a<=w+r):
 (v<=a)/\(e<=2*K-w+4*i-4*v-b+r-w)/\(G<=r)/\(H+e<=r):=by
  rcases q with ⟨y,N,J,M,n,j,p,P,m,I,Q,h,z,o⟩
  have D:v<=a:=by
   clear*-p j m h
   by_cases C:v=1
   ·have:=(h C).1
    omega
   omega
  have d:e<=2*K-w+4*i-4*v-b+r-w:=by
   clear*-s n B o j u x
   by_cases R:i=0<;>lia
  have t:G<=r:=by clear*-s g m k y j p;omega
  have A:H+e<=r:=by
   clear*-f o n k t
   obtain⟨l,O⟩:=f
   omega
  exact⟨D,d,t,A⟩
lemma u2X (q:ahX K r w e v i a H G c L X)
 (m:i=1->e=1) (h:3*w<=2*r+3*i-4*v) (k:16∣H/\(v=1->2<=r/\e=1)):
 (e<=r)/\(i<=r)/\(2*v<=r)/\(r=1->w<=i):=by
  rcases q with ⟨u,B,y,z,o,n,j,f,A,x,C,t,p,s⟩
  have b:e<=r:=by clear*-o f s;omega
  have d:i<=r:=by clear*-j n f b m;omega
  have g:2*v<=r:=by clear*-j n f k;omega
  have l:r=1->w<=i:=by clear*-h j;omega
  exact⟨b,d,g,l⟩
lemma u0u (q:ahX K r w e v i a H G c L X)
 (C:0<=b) (D:b<=i) (so:4*v-3*i+b<=2*K-w) (d:i=1->e=1) (B:v=1->e=1) (j:w=2*G+a-r) (I:w<=2*r+i-4*v) (h5:5*w<=4*G+4*r-2*e+5*i+2) (s y:ℤ) (se:s=2*K-w+3*i-4*v-b) (ye:y=3*r-2*G):
 (0<=s)/\(a-i+4*v<=y)/\(5*a+2*e-5*i-2<=3*y)/\((y-e)%2=0)/\(3*(a-i)+e<=2*y)/\(e+b<=s+a+i)/\(v=1->a=1)/\((s-e-a-i-b)%2=0)/\((y+2*G)%3=0)/\(i+v<=e):=by
  rcases q with ⟨S,W,U,V,l,m,o,Y,x,T,Z,p,J,n⟩
  subst s y
  let s:=2*K-w+3*i-4*v-b
  let y:=3*r-2*G
  have g:0<=s:=by unfold s;linarith
  have z:a-i+4*v<=y:=by unfold y;linarith
  have k:5*a+2*e-5*i-2<=3*y:=by unfold y;linarith
  have A:(y-e)%2=0:=by unfold y;clear*-n;omega
  have t:3*(a-i)+e<=2*y:=by
   clear*-A z k x m o l d
   clear_value y
   by_cases h:i=1
   ·have:=d h
    have f:a=0\/a=1\/a=2\/a=3\/4<=a:=by omega
    rcases f with f|f|f|f|f<;>lia
   have F:i=0:=by omega
   omega
  have ext:e+b<=s+a+i:=by
   have u:(s-e-a-i-b)%2=0:=by unfold s;clear*-j n;lia
   clear*-u g x m o l C D
   clear_value s
   omega
  have P:v=1->a=1:=fun h=> (p h).1
  have O:(s-e-a-i-b)%2=0:=by unfold s;clear*-j n;omega
  have R:(y+2*G)%3=0:=by unfold y;omega
  have M:i+v<=e:=by
   clear*-l m o d B
   by_cases Q:v=1
   ·have:=B Q;omega
   by_cases N:i=1
   ·have:=d N;omega
   omega
  exact⟨g,z,k,A,t,ext,P,O,R,M⟩
