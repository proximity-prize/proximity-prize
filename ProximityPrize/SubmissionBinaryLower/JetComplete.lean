import Mathlib.Tactic
set_option Elab.async false
set_option linter.all false
section UnitJetInterface
namespace ProximityPrize.SubmissionBinaryLower.Gj
inductive Branch where
 | e
 | d
 | z
def Local (k:Branch) (m b ν L V:ℤ):Prop:=
 match k with
 | .e=> -4≤V/\(2≤m → -2≤V)/\(m=0->b=0->0≤V) ∧
   (m=0->1≤b->b≤2 → -2≤V) ∧
   (m=1->(b%4=1->0≤V)/\(b%4=2 → -2≤V) ∧
    (b%4=3 → -2≤V)/\(b=0->2≤ν → -2≤V)/\(b=0->4≤ν->4≤V))
 | .d=> -2≤V/\(m=0->b=0->0≤V) ∧
   (m=1->(b%4=0->2≤V)/\(b%4=1->0≤V)/\(b%4=3->4≤V))
 | .z=> V=0/\(m=1->(0≤L->2≤L)/\(4≤L->6≤L))
def a6f (k:Branch) (Z Y:ℤ):ℤ:=
 match k with
 | .e=> 16*Z+2*Y
 | .d=> 8*Z+Y
 | .z=> 0
end ProximityPrize.SubmissionBinaryLower.Gj
end UnitJetInterface

section UnitJetComplete
namespace ProximityPrize.SubmissionBinaryLower.Gj
set_option maxHeartbeats 1500000
variable {F:Type*} [Field F] [CharP F 2]
section
structure agc (F:Type*) where
 a:F
 b:F
 c:F
 d:F
 e:F
 h:F
 i:F
 j:F
variable (s:agc F) (u:F)
def c0:F:=s.a ^ 8+u ^ 4*s.e ^ 8
def c1:F:=s.b ^ 8+u ^ 4*s.h ^ 8
def c2:F:=s.c ^ 8+u ^ 4*s.i ^ 8
def c3:F:=s.d ^ 8+u ^ 4*s.j ^ 8
def g:F:=c0 s u+u*c1 s u+u ^ 2*c2 s u+u ^ 3*c3 s u
def g1:F:=c1 s u+u ^ 2*c3 s u
def g2:F:=c2 s u+u*c3 s u
def g3:F:=c3 s u
def g4:F:=s.e ^ 8+u*s.h ^ 8+u ^ 2*s.i ^ 8+u ^ 3*s.j ^ 8
def g5:F:=s.h ^ 8+u ^ 2*s.j ^ 8
def determinant:F:=g s u*g3 s u+g1 s u*g2 s u
def aze:F:=g s u*g5 s u+g1 s u*g4 s u
def middle:F:=s.a*s.j+s.b*s.i+s.c*s.h+s.d*s.e
private lemma eUs (x y:F):(x+y)^8=x^8+y^8:=by
 simpa only[show (2:ℕ)^3=8 by decide] using add_pow_char_pow x y 2 3
lemma dsd:
  determinant s u=c0 s u*c3 s u+c1 s u*c2 s u:=by
 unfold determinant g g1 g2 g3
 linear_combination CharTwo.two_eq_zero (R:=F) *
  (u*c1 s u*c3 s u+u ^ 2*c2 s u*c3 s u+u ^ 3*c3 s u ^ 2)
lemma hIG:
  determinant s u=
   (s.a*s.d+s.b*s.c+u*(s.e*s.j+s.h*s.i)) ^ 8 +
   u ^ 4*middle s ^ 8:=by
 rw[dsd]
 unfold c0 c1 c2 c3 middle
 simp only[eUs,mul_pow]
 ring
lemma edS:
  aze s u=
   (s.a*s.h+s.b*s.e) ^ 8+u ^ 2*middle s ^ 8 +
   u ^ 4*(s.c*s.j+s.d*s.i) ^ 8:=by
 unfold aze g g1 g4 g5 c0 c1 c2 c3 middle
 simp only[eUs,mul_pow]
 linear_combination CharTwo.two_eq_zero (R:=F) *
  ((u*s.b^8+u^3*s.d^8)*(s.h^8+u^2*s.j^8) +
   u^4*(s.e^8+u*s.h^8+u^2*s.i^8+u^3*s.j^8) *
    (s.h^8+u^2*s.j^8))
lemma hAL {x m y u:F} (e:∀ z:F,z^2≠u)
  (h:x^8+u^2*m^8+u^4*y^8=0):m=0:=by
 have d:(x^4+u*m^4+u^2*y^4)^2=0:=by
  rw[add_pow_char _ _ 2,add_pow_char _ _ 2]
  convert h using 1;ring
 have a:x^4+u*m^4+u^2*y^4=0:=by
  by_contra c
  exact(pow_ne_zero 2 c) d
 by_contra b
 apply e ((x^2+u*y^2)/m^2)
 rw[div_pow,add_pow_char _ _ 2]
 apply(div_eq_iff (pow_ne_zero 2 (pow_ne_zero 2 b))).mpr
 linear_combination a-CharTwo.two_eq_zero (R:=F)*(u*m^4)
lemma dhT
  (g:∀ z:F,z^2≠u) (h:aze s u=0):
  ∃ z:F,determinant s u=z ^ 8:=by
 have f:middle s=0:=hAL g
  ((edS s u).symm.trans h)
 refine⟨s.a*s.d+s.b*s.c+u*(s.e*s.j+s.h*s.i), ?_⟩
 rw[hIG,f,zero_pow (by decide:8≠0),mul_zero,add_zero]
end
section
private lemma cxX (u x y:F):x ^ 8+u ^ 4*y ^ 8=(x ^ 2+u*y ^ 2)^4:=by
 rw[show (x ^ 2+u*y ^ 2)^4=(x ^ 2)^4+(u*y ^ 2)^4 from
  add_pow_char_pow _ _ 2 2]
 ring
variable (s:agc F) (u:F)
lemma lM3 (k:determinant s u=0) (m:g1 s u≠0):
  ∃ z:F,(g s u+u*g1 s u)/g1 s u=z ^ 4:=by
 rw[dsd] at k
 have p:g s u+u*g1 s u=c0 s u+u ^ 2*c2 s u:=by
  unfold g g1
  linear_combination CharTwo.two_eq_zero (R:=F)*(u*c1 s u+u ^ 3*c3 s u)
 rw[p]
 by_cases f:c1 s u=0
 ·have n:c3 s u≠0:=by
   intro l
   apply m
   simp only[g1,f,l,mul_zero,add_zero]
  have o:c0 s u=0:=by
   rw[f,zero_mul,add_zero] at k
   exact(mul_eq_zero.mp k).resolve_right n
  refine⟨(s.c ^ 2+u*s.i ^ 2)/(s.d ^ 2+u*s.j ^ 2), ?_⟩
  rw[div_pow,← cxX,← cxX]
  change _=c2 s u/c3 s u
  apply(div_eq_div_iff m n).mpr
  rw[o]
  unfold g1
  rw[f]
  ring
 ·refine⟨(s.a ^ 2+u*s.e ^ 2)/(s.b ^ 2+u*s.h ^ 2), ?_⟩
  rw[div_pow,← cxX,← cxX]
  change _=c0 s u/c1 s u
  apply(div_eq_div_iff m f).mpr
  unfold g1
  linear_combination u^2*k -
   CharTwo.two_eq_zero (R:=F)*(u^2*c0 s u*c3 s u)
lemma izQ (d:determinant s u=0) (c:g1 s u≠0):
  ∃ z:F,(g s u+u*g1 s u)/(u*g s u)=z ^ 4/(u*(u+z ^ 4)):=by
 obtain⟨z,e⟩:=lM3 s u d c
 refine⟨z, ?_⟩
 have a:g s u+u*g1 s u=z ^ 4*g1 s u:=(div_eq_iff c).mp e
 have b:u*g s u=(u*(u+z ^ 4))*g1 s u:=by
  linear_combination u*a-CharTwo.two_eq_zero (R:=F)*(u ^ 2*g1 s u)
 rw[a,b]
 exact mul_div_mul_right _ _ c
lemma izP (m L:ℤ)
  (h:L=4*m-(1+min 1 (4*m))):
  (0≤L->2≤L)/\(4≤L->6≤L):=by
 omega
end
section
lemma u4r {x u:F}
  (source:∀ f:F,∃ a b:F,f=a^2+x*b^2)
  (k:∀ z:F,z^2≠u) (f:F):
  ∃ a b:F,f=a^2+u*b^2:=by
 obtain⟨a,b,g⟩:=source f
 obtain⟨c,d,e⟩:=source u
 have j:d≠0:=by
  intro h
  apply k c
  simpa [h] using e.symm
 let z:=b/d
 have l:d*z=b:=by unfold z;exact mul_div_cancel₀ _ j
 refine⟨a+c*z,z,?_⟩
 rw[g,e,add_pow_char _ _ 2,← l]
 linear_combination -CharTwo.two_eq_zero (R:=F)*(c^2*z^2)
lemma hPd {u:F}
  (e:∀ f:F,∃ a b:F,f=a^2+u*b^2) (f:F):
  ∃ a b c d:F,f=a^4+u*b^4+u^2*c^4+u^3*d^4:=by
 obtain⟨x,y,h⟩:=e f
 obtain⟨a,c,g⟩:=e x
 obtain⟨b,d,j⟩:=e y
 refine⟨a,b,c,d,?_⟩
 rw[h,g,j,add_pow_char _ _ 2,add_pow_char _ _ 2]
 ring
lemma u1z {u:F}
  (k:∀ f:F,∃ a b:F,f=a^2+u*b^2) (f:F):
  ∃ s:agc F,f=g s u:=by
 obtain⟨x,y,h⟩:=k f
 obtain⟨a,c,e,i,l⟩:=hPd k x
 obtain⟨b,d,t,j,m⟩:=hPd k y
 refine⟨⟨a,b,c,d,e,t,i,j⟩,?_⟩
 rw[h,l,m]
 simp only[add_pow_char _ _ 2,g,c0,c1,c2,c3]
 ring
lemma uBCc {x u:F}
  (source:∀ f:F,∃ a b:F,f=a^2+x*b^2)
  (c:∀ z:F,z^2≠u) (f:F):
  ∃ s:agc F,f=u*g s u:=by
 have d:u≠0:=by
  intro h
  apply c 0
  simp[h]
 obtain⟨s,e⟩:=u1z (u4r source c) (f/u)
 exact⟨s,by rw[← e,mul_div_cancel₀ _ d]⟩
def awm (s:agc F) (u:F):F:=
 s.a^8+u*s.b^8+u^2*s.c^8+u^3*s.d^8
def bnw (s:agc F) (u:F):F:=s.b^8+u^2*s.d^8
omit [CharP F 2] in
lemma dDa (s:agc F) (u:F):
  g s u=awm s u+u^4*g4 s u:=by
 unfold g awm g4 c0 c1 c2 c3
 ring
omit [CharP F 2] in
lemma lSb (s:agc F) (u:F):
  g1 s u=bnw s u+u^4*g5 s u:=by
 unfold g1 bnw g5 c1 c3
 ring
lemma dhS (s:agc F) (u:F):
  aze s u=awm s u*g5 s u+bnw s u*g4 s u:=by
 unfold aze
 rw[dDa,lSb]
 linear_combination CharTwo.two_eq_zero (R:=F)*(u^4*g4 s u*g5 s u)
lemma lvw (s:agc F) (u:F):∃ z:F,aze s u=z ^ 2:=by
 refine⟨(s.a*s.h+s.b*s.e)^4+u*middle s ^ 4 +
  u^2*(s.c*s.j+s.d*s.i)^4, ?_⟩
 rw[edS,add_pow_char _ _ 2,add_pow_char _ _ 2]
 ring
lemma lvz (b r d:ℤ)
  (a:d=8*r-2*(b-1)) (h: -2≤d):
  (b%4=0->2≤d)/\(b%4=1->0≤d)/\(b%4=2 → -2≤d) ∧
   (b%4=3->4≤d):=by
 omega
lemma mnA (b a h r:ℤ)
  (c:a%8≤3) (e:4≤h%8) (d:b-1=min a h)
  (f:a+h-5-2*(b-1)≤2*r):
  (b%4=0 → -4≤2*r)/\(b%4=1->0≤2*r) ∧
  (b%4=2 → -2≤2*r)/\(b%4=3 → -2≤2*r):=by
 omega
end
section
structure ael (F:Type*) [Field F] where
 ord:F->ℤ
 mul:∀ {x y:F},x≠0->y≠0->ord (x*y)=ord x+ord y
 pow:∀ {x:F},x≠0 → ∀ n:ℕ,ord (x^n)=n*ord x
 div:∀ {x y:F},x≠0->y≠0->ord (x/y)=ord x-ord y
 add:∀ {x y:F},x≠0->y≠0->x+y≠0 →
  min (ord x) (ord y)≤ord (x+y)
 lt:∀ {x y:F},x≠0->y≠0->ord x<ord y →
  x+y≠0/\ord (x+y)=ord x
variable (p:ael F) (s:agc F) (u:F)
omit [CharP F 2] in
lemma ael.distinct {x y:F} (a:x≠0) (b:y≠0)
  (h:p.ord x≠p.ord y):x+y≠0/\p.ord (x+y)=min (p.ord x) (p.ord y):=by
 rcases lt_or_gt_of_ne h with h|h
 ·rw[min_eq_left h.le]
  exact p.lt a b h
 ·rw[min_eq_right h.le,add_comm x y]
  exact p.lt b a h
lemma dyc {du:F}
  (a:u≠0) (d:du≠0) (h1:p.ord u=1) (h0:p.ord du=0)
  (c:g s u≠0) (n:determinant s u=0)
  (j:g s u+u*g1 s u≠0):
  let l:=p.ord (du*((g s u+u*g1 s u)/(u*g s u)))
  (0≤l->2≤l)/\(4≤l->6≤l):=by
 dsimp only
 rw[p.mul d (div_ne_zero j (mul_ne_zero a c)),h0,zero_add]
 by_cases k:g1 s u=0
 ·rw[k,mul_zero,add_zero,p.div c (mul_ne_zero a c),p.mul a c,h1]
  omega
 obtain⟨z,m⟩:=izQ s u n k
 have h:z≠0:=by
  intro f
  apply div_ne_zero j (mul_ne_zero a c)
  simpa [f] using m
 have o:p.ord (z^4)=4*p.ord z:=by simpa using p.pow h 4
 have b:p.ord u≠p.ord (z^4):=by omega
 have e:=p.distinct a (pow_ne_zero 4 h) b
 rw[m,p.div (pow_ne_zero 4 h) (mul_ne_zero a e.1),p.mul a e.1,
  e.2,o,h1]
 exact izP (p.ord z) _ rfl
lemma hIH {A:F}
  (n:∀ z:F,z^2≠u) (m:u≠0) (a:A≠0)
  (h1:p.ord u=1) (h0:p.ord A=0) (f:g s u≠0)
  (l:aze s u=0) (c:determinant s u≠0)
  (j: -3≤p.ord (A^4*determinant s u/(g s u)^2)):
  let b:=p.ord (u*g s u)
  let d:=p.ord (A^4*determinant s u/(g s u)^2)
  (b%4=0->2≤d)/\(b%4=1->0≤d)/\(b%4=2 → -2≤d) ∧
   (b%4=3->4≤d):=by
 obtain⟨z,k⟩:=dhT s u n l
 have o:z≠0:=by
  intro h
  apply c
  rw[k,h,zero_pow (by decide:8≠0)]
 have e:p.ord (A^4*determinant s u/(g s u)^2)=
   8*p.ord z-2*(p.ord (u*g s u)-1):=by
  rw[p.div (mul_ne_zero (pow_ne_zero 4 a) c) (pow_ne_zero 2 f),
   p.mul (pow_ne_zero 4 a) c,p.pow a,p.pow f,k,p.pow o,p.mul m f,h1,h0]
  norm_num
 exact lvz _ _ _ e (by omega)
end
section
structure biN (F:Type*) [Field F] where
 dx:F->F
 add:∀ a b,dx (a+b)=dx a+dx b
 mul:∀ a b,dx (a*b)=dx a*b+a*dx b
 sq:∀ a,dx (a^2)=0
 div:∀ a b,b≠0->dx (a/b)=(dx a*b+a*dx b)/b^2
variable (d:biN F) (s:agc F) (u:F)
omit [CharP F 2] in
lemma biN.four (x:F):d.dx (x^4)=0:=by
 rw[show (4:ℕ)=2*2 by decide,pow_mul,d.sq]
omit [CharP F 2] in
lemma biN.aaD (x:F):d.dx (x^8)=0:=by
 rw[show (8:ℕ)=4*2 by decide,pow_mul,d.sq]
omit [CharP F 2] in
lemma biN.three (x:F):d.dx (x^3)=x^2*d.dx x:=by
 rw[pow_succ,d.mul,d.sq,zero_mul,zero_add]
omit [CharP F 2] in
lemma biN.fId:
  d.dx (g s u)=d.dx u*g1 s u:=by
 unfold g g1 c0 c1 c2 c3
 simp only[d.add,d.mul,d.three,d.sq,d.four,d.aaD]
 ring
omit [CharP F 2] in
lemma biN.lSg:
  d.dx (g4 s u)=d.dx u*g5 s u:=by
 unfold g4 g5
 simp only[d.add,d.mul,d.three,d.sq,d.aaD]
 ring
omit [CharP F 2] in
lemma biN.crl:
  d.dx (u*g s u)/(u*g s u)=
  d.dx u*((g s u+u*g1 s u)/(u*g s u)):=by
 rw[d.mul,d.fId]
 ring
omit [CharP F 2] in
lemma biN.i6i (a:g s u≠0):
  d.dx (g4 s u/g s u)=d.dx u*aze s u/(g s u)^2:=by
 rw[d.div _ _ a,d.lSg,d.fId]
 unfold aze
 ring
omit [CharP F 2] in
lemma biN.icy {A e:F} (c:g s u≠0) (f:e≠0)
  (du:d.dx u=A/e^2) (a:d.dx A=0):
  e^2*d.dx (A^7*(g4 s u/g s u))=
  A^8*aze s u/(g s u)^2:=by
 have b:d.dx (A^7)=0:=by
  rw[show (7:ℕ)=3*2+1 by decide,pow_succ,pow_mul,d.mul,d.sq,a]
  ring
 rw[d.mul,b,zero_mul,zero_add,d.i6i _ _ c,du]
 field_simp
lemma lpK {A e c d f a b:F} (l:e≠0)
  (h1:c=A/e^2*g1 s u)
  (h2:d=a*g1 s u+(A/e^2)^2*g2 s u)
  (h3:f=b*g1 s u+(A/e^2)^3*g3 s u):
  A^4*determinant s u=e^6*A*(g s u*f+c*d) +
   e^8*(b*g s u*c+a*c^2):=by
 rw[h1,h2,h3]
 unfold determinant
 have j:∀ x:F,x+x=0:=fun x=> by
  rw[← two_mul,CharTwo.two_eq_zero,zero_mul]
 have h:e^6*A*(g s u*(b*g1 s u)+A/e^2*g1 s u*(a*g1 s u))=
   e^8*(b*g s u*(A/e^2*g1 s u)+a*(A/e^2*g1 s u)^2):=by
  field_simp
 rw[← h]
 have z:=j (e^6*A*(g s u*(b*g1 s u)+A/e^2*g1 s u*(a*g1 s u)))
 have k:e^6*A*((A/e^2)^3*(g s u*g3 s u+g1 s u*g2 s u))=
   A^4*(g s u*g3 s u+g1 s u*g2 s u):=by
  field_simp
 linear_combination -z-k
end
section
lemma lpL (s:agc F) (u:F)
  {A B C D e a b c d:F}
  (h1:e^2*a=A*g1 s u)
  (h2:e^4*b=e*B*g1 s u+A^2*g2 s u)
  (h3:e^6*c=e^2*C*g1 s u+A^3*g3 s u)
  (h4:e^8*d=e^3*D*g1 s u+e^2*B^2*g2 s u +
          e*A^2*B*g3 s u+A^4*g4 s u):
  A^7*g4 s u=
    A^3*e^8*d+A^2*e^7*B*c+A*e^6*B^2*b +
    e^5*(A^2*D+B^3+A*B*C)*a:=by
 linear_combination -A^3*h4-A^2*e*B*h3-A*e^2*B^2*h2 -
  e^3*(A^2*D+B^3+A*B*C)*h1-CharTwo.two_eq_zero (R:=F) *
  (A^5*e*B*g3 s u+A^3*e^2*B^2*g2 s u +
   A*e^3*(A^2*D+B^3+A*B*C)*g1 s u)
end
namespace ael
variable (p:ael F)
omit [CharP F 2]
def lb (x:F) (n:ℤ):=x=0\/n≤p.ord x
lemma lb.add {p:ael F} {x y:F} {n:ℤ}
  (a:p.lb x n) (b:p.lb y n):p.lb (x+y) n:=by
 by_cases c:x=0
 ·simpa only[c,zero_add] using b
 by_cases d:y=0
 ·simpa only[d,add_zero] using a
 by_cases h:x+y=0
 ·exact Or.inl h
 exact Or.inr ((le_min (a.resolve_left c) (b.resolve_left d)).trans (p.add c d h))
lemma lb.mul {p:ael F} {x y:F} {n m:ℤ}
  (a:p.lb x n) (b:p.lb y m):p.lb (x*y) (n+m):=by
 by_cases c:x=0
 ·exact Or.inl (by rw[c,zero_mul])
 by_cases d:y=0
 ·exact Or.inl (by rw[d,mul_zero])
 exact Or.inr (by rw[p.mul c d];exact add_le_add (a.resolve_left c) (b.resolve_left d))
lemma lb.weaken {p:ael F} {x:F} {n m:ℤ} (a:p.lb x n) (b:m≤n):p.lb x m:=
 a.imp_right (b.trans ·)
def pair (u a b:F):F:=a^8+u^2*b^8
def block (u a b c d:F):F:=pair u a c+u*pair u b d
lemma cuO {u:F} (d:u≠0) (h1:p.ord u=1) (a b:F)
  (f:pair u a b≠0):
  p.ord (pair u a b) % 8=0\/p.ord (pair u a b) % 8=2:=by
 unfold pair at *
 by_cases e:a=0
 ·rw[e,zero_pow (by decide:8≠0),zero_add] at f ⊢
  have c:b≠0:=by intro h;simp[h] at f
  rw[p.mul (pow_ne_zero 2 d) (pow_ne_zero 8 c),p.pow d,p.pow c,h1]
  omega
 by_cases c:b=0
 ·rw[c,zero_pow (by decide:8≠0),mul_zero,add_zero,p.pow e]
  omega
 have j:=p.pow e 8
 have k:p.ord (u^2*b^8)=2+8*p.ord b:=by
  rw[p.mul (pow_ne_zero 2 d) (pow_ne_zero 8 c),p.pow d,p.pow c,h1]
  norm_num
 have g:=p.distinct (pow_ne_zero 8 e) (mul_ne_zero (pow_ne_zero 2 d) (pow_ne_zero 8 c))
  (by omega)
 rw[g.2]
 omega
lemma ctD {u:F} (f:u≠0) (h1:p.ord u=1) (a b c d:F):
  let v:=block u a b c d
  (v=0/\pair u a c=0/\pair u b d=0) ∨
  (v≠0/\p.ord v % 8≤3/\p.lb (pair u a c) (p.ord v) ∧
    p.lb (pair u b d) (p.ord v-1)):=by
 dsimp only[block]
 by_cases g:pair u a c=0
 ·by_cases e:pair u b d=0
  ·exact Or.inl ⟨by rw[g,e,mul_zero,add_zero],g,e⟩
  rw[g,zero_add]
  have m:=p.cuO f h1 _ _ e
  have l:=p.mul f e
  exact Or.inr ⟨mul_ne_zero f e,by omega,Or.inl rfl,Or.inr (by omega)⟩
 have h:=p.cuO f h1 _ _ g
 by_cases e:pair u b d=0
 ·rw[e,mul_zero,add_zero]
  exact Or.inr ⟨g,by omega,Or.inr (le_refl _),Or.inl rfl⟩
 have j:=p.cuO f h1 _ _ e
 have l:=p.mul f e
 have k:=p.distinct g (mul_ne_zero f e) (by omega)
 exact Or.inr ⟨k.1,by omega,Or.inr (by omega),Or.inr (by omega)⟩
end ael
variable (p:ael F) (s:agc F) (u:F)
omit [CharP F 2] in
lemma dyJ:awm s u=ael.block u s.a s.b s.c s.d:=by
 unfold awm ael.block ael.pair
 ring
omit [CharP F 2] in
lemma dxJ:g4 s u=ael.block u s.e s.h s.i s.j:=by
 unfold g4 ael.block ael.pair
 ring
lemma fo1 (o:u≠0) (h1:p.ord u=1)
  (q:aze s u≠0):
  let a:=p.ord (awm s u)
  let h:=p.ord (g4 s u)
  a%8≤3/\h%8≤3/\p.ord (g s u)=min a (4+h) ∧
   a+h-1≤p.ord (aze s u):=by
 have m:=p.ctD o h1 s.a s.b s.c s.d
 have f:=p.ctD o h1 s.e s.h s.i s.j
 dsimp only at m f
 rw[← dyJ s u] at m
 rw[← dxJ s u] at f
 rw[dhS] at q ⊢
 rcases m with ⟨m,_,n⟩ | ⟨l,x,_,z⟩
 ·change bnw s u=0 at n
  rw[m,n,zero_mul,zero_mul,zero_add] at q
  contradiction
 rcases f with ⟨f,_,k⟩ | ⟨h,w,_,y⟩
 ·change g5 s u=0 at k
  rw[f,k,mul_zero,mul_zero,zero_add] at q
  contradiction
 have t:=p.mul (pow_ne_zero 4 o) h
 rw[p.pow o,h1] at t
 have v:=p.distinct l (mul_ne_zero (pow_ne_zero 4 o) h) (by omega)
 refine⟨x,w,?_,?_⟩
 ·rw[dDa,v.2,t]
  norm_num
 have B:p.lb (awm s u) (p.ord (awm s u)):=Or.inr (le_refl _)
 have A:p.lb (g4 s u) (p.ord (g4 s u)):=Or.inr (le_refl _)
 have r:p.lb (awm s u*g5 s u+bnw s u*g4 s u)
   (p.ord (awm s u)+p.ord (g4 s u)-1):=
  ((B.mul y).weaken (by omega)).add ((z.mul A).weaken (by omega))
 exact r.resolve_left q
lemma hIE {A:F}
  (j:u≠0) (c:A≠0) (h1:p.ord u=1) (h0:p.ord A=0)
  (e:g s u≠0) (a:aze s u≠0):
  let b:=p.ord (u*g s u)
  let d:=p.ord (A^8*aze s u/(g s u)^2)
  (b%4=0 → -4≤d)/\(b%4=1->0≤d) ∧
  (b%4=2 → -2≤d)/\(b%4=3 → -2≤d):=by
 obtain⟨n,r,q,o⟩:=fo1 p s u j h1 a
 obtain⟨z,k⟩:=lvw s u
 have m:z≠0:=by intro h;rw[k,h,zero_pow (by decide:2≠0)] at a;contradiction
 have f:=p.pow m 2
 rw[← k] at f
 have l:p.ord (A^8*aze s u/(g s u)^2)=2*(p.ord z-p.ord (g s u)):=by
  rw[p.div (mul_ne_zero (pow_ne_zero 8 c) a) (pow_ne_zero 2 e),
   p.mul (pow_ne_zero 8 c) a,p.pow c,p.pow e,f,h0]
  omega
 dsimp only
 rw[l,p.mul j e,h1]
 apply mnA _ (p.ord (awm s u)) (4+p.ord (g4 s u)) _ n
 all_goals omega
section
variable (p:ael F) (s:agc F) (u:F)
lemma lvv:
  aze s u=ael.pair u s.a s.c*g5 s u +
   bnw s u*ael.pair u s.e s.i:=by
 rw[dhS,dyJ,dxJ]
 unfold ael.block
 change (ael.pair u s.a s.c+u*bnw s u)*g5 s u +
   bnw s u*(ael.pair u s.e s.i+u*g5 s u)=_
 linear_combination CharTwo.two_eq_zero (R:=F)*(u*bnw s u*g5 s u)
lemma mm3 (a:u≠0):
  u*g s u+1=u*awm s u +
   u^5*ael.block u s.e s.h s.i (s.j+u⁻¹):=by
 rw[dDa,dxJ]
 unfold ael.block ael.pair
 rw[eUs]
 field_simp;ring
lemma iNz (k:u≠0) (h1:p.ord u=1)
  (o:aze s u≠0):
  p.ord (u*g s u+1)≤1+p.ord (awm s u):=by
 have w:=(fo1 p s u k h1 o).1
 have m:=p.ctD k h1 s.a s.b s.c s.d
 dsimp only at m
 rw[← dyJ s u] at m
 have r:awm s u≠0:=by
  rcases m with ⟨m,_,n⟩ | ⟨l,_⟩
  ·change bnw s u=0 at n
   rw[dhS,m,n,zero_mul,zero_mul,zero_add] at o
   contradiction
  exact l
 have t:=p.mul k r
 rw[mm3 _ _ k]
 have q:=p.ctD k h1 s.e s.h s.i (s.j+u⁻¹)
 dsimp only at q
 rcases q with ⟨h,_,_⟩ | ⟨h,x,_⟩
 ·rw[h,mul_zero,add_zero,t,h1]
 have v:=p.mul (pow_ne_zero 5 k) h
 rw[p.pow k,h1] at v
 have f:=p.distinct (mul_ne_zero k r) (mul_ne_zero (pow_ne_zero 5 k) h) (by omega)
 rw[f.2,t,h1]
 exact min_le_left _ _
lemma l5B (k:u≠0) (h1:p.ord u=1)
  (C:g s u≠0) (l:aze s u≠0) (B:p.ord (u*g s u)=0):
  let ν:=p.ord (u*g s u+1)
  (2≤ν → -4≤p.ord (aze s u))/\(4≤ν->2≤p.ord (aze s u)):=by
 have J:=iNz p s u k h1 l
 have I:=(fo1 p s u k h1 l).2.2.1
 rw[p.mul k C,h1] at B
 have q:=p.ctD k h1 s.a s.b s.c s.d
 have n:=p.ctD k h1 s.e s.h s.i s.j
 dsimp only at q n
 rw[← dyJ s u] at q
 rw[← dxJ s u] at n
 rcases q with ⟨q,_,r⟩ | ⟨_,_,x,z⟩
 ·change bnw s u=0 at r
  rw[dhS,q,r,zero_mul,zero_mul,zero_add] at l
  contradiction
 rcases n with ⟨n,_,o⟩ | ⟨_,_,A,H⟩
 ·change g5 s u=0 at o
  rw[dhS,n,o,mul_zero,mul_zero,zero_add] at l
  contradiction
 have m:p.lb (ael.pair u s.e s.i) 0:=by
  by_cases h:ael.pair u s.e s.i=0
  ·exact Or.inl h
  have:=A.resolve_left h
  have y:=p.cuO k h1 _ _ h
  exact Or.inr (by omega)
 have t:p.lb (g5 s u) (-6):=H.weaken (by omega)
 rw[lvv] at l ⊢
 constructor
 ·intro D
  have v:p.lb (ael.pair u s.a s.c) 2:=by
   by_cases h:ael.pair u s.a s.c=0
   ·exact Or.inl h
   have:=x.resolve_left h
   have y:=p.cuO k h1 _ _ h
   exact Or.inr (by omega)
  have f:p.lb (ael.pair u s.a s.c*g5 s u+bnw s u*ael.pair u s.e s.i) (-4):=
   ((v.mul t).weaken (by decide)).add ((z.mul m).weaken (by omega))
  exact f.resolve_left l
 ·intro G
  have w:p.lb (ael.pair u s.a s.c) 8:=by
   by_cases h:ael.pair u s.a s.c=0
   ·exact Or.inl h
   have:=x.resolve_left h
   have y:=p.cuO k h1 _ _ h
   exact Or.inr (by omega)
  have f:p.lb (ael.pair u s.a s.c*g5 s u+bnw s u*ael.pair u s.e s.i) 2:=
   ((w.mul t).weaken (by decide)).add ((z.mul m).weaken (by omega))
  exact f.resolve_left l
lemma eg2 {A:F}
  (f:u≠0) (b:A≠0) (h1:p.ord u=1) (h0:p.ord A=0)
  (a:g s u≠0) (c:aze s u≠0) (e:p.ord (u*g s u)=0):
  let ν:=p.ord (u*g s u+1)
  let d:=p.ord (A^8*aze s u/(g s u)^2)
  (2≤ν → -2≤d)/\(4≤ν->4≤d):=by
 have h:=l5B p s u f h1 a c e
 rw[p.mul f a,h1] at e
 dsimp only at h ⊢
 rw[p.div (mul_ne_zero (pow_ne_zero 8 b) c) (pow_ne_zero 2 a),
  p.mul (pow_ne_zero 8 b) c,p.pow b,p.pow a,h0]
 omega
end
end ProximityPrize.SubmissionBinaryLower.Gj
namespace ProximityPrize.SubmissionBinaryLower.Gj
set_option maxHeartbeats 1500000
open Polynomial
noncomputable section
section
structure Om (F:Type*) [CommRing F] where
 d1:F →+ F
 d2:F →+ F
 d3:F →+ F
 d4:F →+ F
 m1:∀ a b,d1 (a*b)=a*d1 b+d1 a*b
 m2:∀ a b,d2 (a*b)=a*d2 b+d1 a*d1 b+d2 a*b
 m3:∀ a b,d3 (a*b)=a*d3 b+d1 a*d2 b+d2 a*d1 b+d3 a*b
 m4:∀ a b,d4 (a*b)=a*d4 b+d1 a*d3 b+d2 a*d2 b+d3 a*d1 b+d4 a*b
namespace Om
variable {F:Type*} [CommRing F] [CharP F 2] (d:Om F)
lemma sq1 (a:F):d.d1 (a^2)=0:=by
 rw[sq,d.m1,mul_comm a (d.d1 a),CharTwo.add_self_eq_zero]
lemma sq2 (a:F):d.d2 (a^2)=d.d1 a ^ 2:=by
 rw[sq,d.m2]
 linear_combination CharTwo.two_eq_zero (R:=F)*(a*d.d2 a)
lemma sq3 (a:F):d.d3 (a^2)=0:=by
 rw[sq,d.m3]
 linear_combination CharTwo.two_eq_zero (R:=F)*(a*d.d3 a+d.d1 a*d.d2 a)
lemma sq4 (a:F):d.d4 (a^2)=d.d2 a ^ 2:=by
 rw[sq,d.m4]
 linear_combination CharTwo.two_eq_zero (R:=F)*(a*d.d4 a+d.d1 a*d.d3 a)
lemma awO (a:F):d.d1 (a^4)=0/\d.d2 (a^4)=0 ∧
  d.d3 (a^4)=0/\d.d4 (a^4)=d.d1 a ^ 4:=by
 rw[show (4:ℕ)=2*2 by decide]
 simp only[pow_mul,d.sq1,d.sq2,d.sq3,d.sq4,zero_pow (by decide:2≠0),and_self]
lemma bEH (a:F):d.d1 (a^8)=0/\d.d2 (a^8)=0 ∧
  d.d3 (a^8)=0/\d.d4 (a^8)=0:=by
 rw[show (8:ℕ)=4*2 by decide]
 simp only[pow_mul,d.sq1,d.sq2,d.sq3,d.sq4,(d.awO a).1,(d.awO a).2.1,zero_pow (by decide:2≠0),and_self]
lemma cu1 (a:F):d.d1 (a^3)=a^2*d.d1 a:=by
 rw[pow_succ,d.m1,d.sq1,zero_mul,add_zero]
lemma cu2 (a:F):d.d2 (a^3)=a^2*d.d2 a+d.d1 a^2*a:=by
 rw[pow_succ,d.m2,d.sq1,d.sq2,zero_mul,add_zero]
lemma cu3 (a:F):d.d3 (a^3)=a^2*d.d3 a+d.d1 a^3:=by
 rw[pow_succ,d.m3,d.sq1,d.sq2,d.sq3,zero_mul,add_zero,zero_mul,add_zero,pow_succ (d.d1 a) 2]
lemma cu4 (a:F):d.d4 (a^3)=a^2*d.d4 a+d.d1 a^2*d.d2 a+d.d2 a^2*a:=by
 rw[pow_succ,d.m4,d.sq1,d.sq2,d.sq3,d.sq4,zero_mul,add_zero,zero_mul,add_zero]
end Om
end
namespace Om
def polynomial (F:Type*) [Field F]:Om F[X] where
 d1:=(hasseDeriv 1).toAddMonoidHom
 d2:=(hasseDeriv 2).toAddMonoidHom
 d3:=(hasseDeriv 3).toAddMonoidHom
 d4:=(hasseDeriv 4).toAddMonoidHom
 m1 a b:=by
  simp only[LinearMap.toAddMonoidHom_coe,hasseDeriv_mul,Finset.Nat.sum_antidiagonal_succ,
   Finset.Nat.antidiagonal_zero,Finset.sum_singleton,hasseDeriv_zero,LinearMap.id_apply]
 m2 a b:=by
  simp only[LinearMap.toAddMonoidHom_coe,hasseDeriv_mul,Finset.Nat.sum_antidiagonal_succ,
   Finset.Nat.antidiagonal_zero,Finset.sum_singleton,hasseDeriv_zero,LinearMap.id_apply]
  ring
 m3 a b:=by
  simp only[LinearMap.toAddMonoidHom_coe,hasseDeriv_mul,Finset.Nat.sum_antidiagonal_succ,
   Finset.Nat.antidiagonal_zero,Finset.sum_singleton,hasseDeriv_zero,LinearMap.id_apply]
  ring
 m4 a b:=by
  simp only[LinearMap.toAddMonoidHom_coe,hasseDeriv_mul,Finset.Nat.sum_antidiagonal_succ,
   Finset.Nat.antidiagonal_zero,Finset.sum_singleton,hasseDeriv_zero,LinearMap.id_apply]
  ring
variable {R:Type*} [CommRing R] [IsDomain R] [CharP R 2]
variable (K:Type*) [Field K] [Algebra R K] [IsFractionRing R K]
local notation "φ" => algebraMap R K
omit [CharP R 2] in
lemma dhZ (x:K):
  ∃ a b:R,φ b≠0/\x=φ a/(φ b)^8:=by
 obtain⟨a,b,c,e⟩:=IsFractionRing.div_surjective R x
 have d:φ b≠0:=(_root_.map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr
  (nonZeroDivisors.ne_zero c)
 refine⟨a*b^7,b,d,?_⟩
 rw[← e,map_mul,map_pow]
 field_simp
omit [CharP R 2] in
lemma egh (D:R →+ R) (e:∀ a b:R,D (a*b^8)=D a*b^8):
  ∃ f:K →+ K,∀ a b:R,φ b≠0->f (φ a/(φ b)^8)=φ (D a)/(φ b)^8:=by
 choose p q hn he using dhZ (R:=R) K
 let L:K->K:=fun x=> φ (D (p x))/(φ (q x))^8
 have k (a b:R) (j:φ b≠0):L (φ a/(φ b)^8)=φ (D a)/(φ b)^8:=by
  let x:=φ a/(φ b)^8
  have o:p x*b^8=a*(q x)^8:=by
   apply IsFractionRing.injective R K
   rw[map_mul,map_mul,map_pow,map_pow]
   exact(div_eq_div_iff (pow_ne_zero 8 (hn x)) (pow_ne_zero 8 j)).mp (he x).symm
  have g:=congrArg D o
  rw[e,e] at g
  have h:=congrArg (algebraMap R K) g
  rw[map_mul,map_mul,map_pow,map_pow] at h
  exact(div_eq_div_iff (pow_ne_zero 8 (hn x)) (pow_ne_zero 8 j)).mpr h
 have s:L 0=0:=by
  simpa using k 0 1 (by simp)
 have r (x y:K):L (x+y)=L x+L y:=by
  obtain⟨a,b,j,rfl⟩:=dhZ (R:=R) K x
  obtain⟨c,d,n,rfl⟩:=dhZ (R:=R) K y
  have l:φ (b*d)≠0:=by rw[map_mul];exact mul_ne_zero j n
  have m:φ a/(φ b)^8+φ c/(φ d)^8=φ (a*d^8+c*b^8)/(φ (b*d))^8:=by
   rw[map_add,map_mul,map_mul,map_mul,map_pow,map_pow,mul_pow]
   field_simp
  rw[k a b j,k c d n,m,k _ _ l,map_add,e,e,map_add,
   map_mul,map_mul,map_mul,map_pow,map_pow,mul_pow]
  field_simp
 exact⟨⟨⟨L,s⟩,r⟩,k⟩
variable (d:Om R)
omit [IsDomain R] in
lemma lMl (a b:R):d.d1 (a*b^8)=d.d1 a*b^8:=by
 obtain⟨c,e,f,g⟩:=d.bEH b
 simp only[d.m1,c,mul_zero,zero_add]
omit [IsDomain R] in
lemma lMm (a b:R):d.d2 (a*b^8)=d.d2 a*b^8:=by
 obtain⟨c,e,f,g⟩:=d.bEH b
 simp only[d.m2,c,e,mul_zero,add_zero,zero_add]
omit [IsDomain R] in
lemma lMn (a b:R):d.d3 (a*b^8)=d.d3 a*b^8:=by
 obtain⟨c,e,f,g⟩:=d.bEH b
 simp only[d.m3,c,e,f,mul_zero,add_zero,zero_add]
omit [IsDomain R] in
lemma lMo (a b:R):d.d4 (a*b^8)=d.d4 a*b^8:=by
 obtain⟨c,e,f,g⟩:=d.bEH b
 simp only[d.m4,c,e,f,g,mul_zero,add_zero,zero_add]
lemma lNR:
  ∃ h:Om K,∀ a b:R,φ b≠0 →
   h.d1 (φ a/(φ b)^8)=φ (d.d1 a)/(φ b)^8 ∧
   h.d2 (φ a/(φ b)^8)=φ (d.d2 a)/(φ b)^8 ∧
   h.d3 (φ a/(φ b)^8)=φ (d.d3 a)/(φ b)^8 ∧
   h.d4 (φ a/(φ b)^8)=φ (d.d4 a)/(φ b)^8:=by
 obtain⟨p,j⟩:=egh K d.d1 d.lMl
 obtain⟨q,k⟩:=egh K d.d2 d.lMm
 obtain⟨r,l⟩:=egh K d.d3 d.lMn
 obtain⟨s,m⟩:=egh K d.d4 d.lMo
 refine⟨⟨p,q,r,s,?_,?_,?_,?_⟩,fun a b f=> ⟨j a b f,k a b f,l a b f,m a b f⟩⟩
 all_goals
  intro x y
  obtain⟨a,b,f,rfl⟩:=dhZ (R:=R) K x
  obtain⟨c,e,g,rfl⟩:=dhZ (R:=R) K y
  have n:φ (b*e)≠0:=by rw[map_mul];exact mul_ne_zero f g
  have o:φ a/(φ b)^8*(φ c/(φ e)^8)=φ (a*c)/(φ (b*e))^8:=by
   rw[map_mul,map_mul,mul_pow,div_mul_div_comm]
  rw[o]
 ·rw[j _ _ n]
  simp only[d.m1,j a b f,j c e g,map_add,map_mul,mul_pow]
  field_simp
 ·rw[k _ _ n]
  simp only[d.m2,j a b f,j c e g,k a b f,k c e g,map_add,map_mul,mul_pow]
  field_simp
 ·rw[l _ _ n]
  simp only[d.m3,j a b f,j c e g,k a b f,k c e g,l a b f,l c e g,map_add,map_mul,mul_pow]
  field_simp
 ·rw[m _ _ n]
  simp only[d.m4,j a b f,j c e g,k a b f,k c e g,l a b f,l c e g,m a b f,m c e g,map_add,map_mul,mul_pow]
  field_simp
end Om
end
end ProximityPrize.SubmissionBinaryLower.Gj
namespace ProximityPrize.SubmissionBinaryLower.Gj
set_option maxHeartbeats 1500000
section
variable {F:Type*} [Field F] [CharP F 2] (d:Om F) (s:agc F) (u:F)
namespace Om
lemma chain:
  d.d1 (g s u)=d.d1 u*g1 s u ∧
  d.d2 (g s u)=d.d2 u*g1 s u+d.d1 u^2*g2 s u ∧
  d.d3 (g s u)=d.d3 u*g1 s u+d.d1 u^3*g3 s u ∧
  d.d4 (g s u)=d.d4 u*g1 s u+d.d2 u^2*g2 s u +
          d.d1 u^2*d.d2 u*g3 s u+d.d1 u^4*g4 s u:=by
 have f (a b:F):
   d.d1 (a^8+u^4*b^8)=0/\d.d2 (a^8+u^4*b^8)=0 ∧
   d.d3 (a^8+u^4*b^8)=0/\d.d4 (a^8+u^4*b^8)=d.d1 u^4*b^8:=by
  obtain⟨k,l,m,n⟩:=d.bEH a
  obtain⟨o,p,q,r⟩:=d.bEH b
  obtain⟨C,D,G,H⟩:=d.awO u
  simp only[map_add,d.m1,d.m2,d.m3,d.m4,k,l,m,n,o,p,q,r,C,D,G,H,
   zero_mul,mul_zero,add_zero,zero_add,and_self]
 obtain⟨k,l,m,n⟩:=f s.a s.e
 obtain⟨o,p,q,r⟩:=f s.b s.h
 obtain⟨t,v,w,x⟩:=f s.c s.i
 obtain⟨y,z,A,B⟩:=f s.d s.j
 unfold g g1 g2 g3 g4 c0 c1 c2 c3
 simp only[map_add,d.m1,d.m2,d.m3,d.m4,d.cu1,d.cu2,d.cu3,d.cu4,d.sq1,d.sq2,d.sq3,d.sq4,
  k,l,m,n,o,p,q,r,t,v,w,x,y,z,A,B,zero_mul,mul_zero,add_zero,zero_add]
 exact⟨by ring,by ring,by ring,by ring⟩
end Om
end
namespace ael
variable {F:Type*} [Field F] (p:ael F)
def cua (x:F) (m:ℤ):=x≠0->p.ord x % m=0
lemma node {x y u:F} {m n:ℤ} {k:ℕ} (g:u≠0)
  (o:p.ord u=1\/p.ord u= -1)
  (d:k=1\/k=2\/k=4) (s:m=(k:ℤ))
  (j:p.cua x (2*m)) (q:p.cua y (2*m)):
  p.cua (x+u^k*y) m ∧
  (p.lb (x+u^k*y) n->p.lb x n/\p.lb y (n-m*p.ord u)):=by
 unfold cua lb at *
 subst m
 have e:=pow_ne_zero k g
 by_cases z:y=0
 ·rw[z,mul_zero,add_zero]
  constructor
  ·intro h
   specialize j h
   rcases d with rfl|rfl|rfl<;>omega
  ·exact fun h=> ⟨h,Or.inl rfl⟩
 have l:=q z
 have c:=p.mul e z
 rw[p.pow g] at c
 by_cases t:x=0
 ·rw[t,zero_add]
  refine⟨fun _=> ?_,fun h=> ⟨Or.inl rfl,Or.inr ?_⟩⟩
  ·rcases d with rfl|rfl|rfl<;>omega
  ·have r:=h.resolve_left (mul_ne_zero e z)
   omega
 specialize j t
 have b:p.ord x≠p.ord (u^k*y):=by
  rcases d with rfl|rfl|rfl<;>omega
 have a:=p.distinct t (mul_ne_zero e z) b
 constructor
 ·intro _
  rw[a.2]
  rcases d with rfl|rfl|rfl<;>omega
 ·intro h
  have f:=h.resolve_left a.1
  rw[a.2] at f
  exact⟨Or.inr (by omega),Or.inr (by omega)⟩
lemma eeD (x:F):p.cua (x^8) 8:=by
 intro a
 have b:x≠0:=by intro h;simp[h] at a
 rw[p.pow b]
 omega
lemma u1s (u:F) (d:u≠0)
  (c:p.ord u=1\/p.ord u= -1) (a b:F) (n:ℤ):
  p.cua (a^8+u^4*b^8) 4 ∧
  (p.lb (a^8+u^4*b^8) n->p.lb (a^8) n/\p.lb (b^8) (n-4*p.ord u)):=by
 exact p.node (k:=4) (m:=4) d c (Or.inr (Or.inr rfl)) (by decide)
  (p.eeD a) (p.eeD b)
lemma uqY (s:agc F) (u:F) (l:u≠0)
  (f:p.ord u=1\/p.ord u= -1) (n:ℤ) (w:p.lb (g s u) n):
  p.lb (s.a^8) n/\p.lb (s.b^8) (n-p.ord u) ∧
  p.lb (s.c^8) (n-2*p.ord u)/\p.lb (s.d^8) (n-3*p.ord u) ∧
  p.lb (s.e^8) (n-4*p.ord u)/\p.lb (s.h^8) (n-5*p.ord u) ∧
  p.lb (s.i^8) (n-6*p.ord u)/\p.lb (s.j^8) (n-7*p.ord u):=by
 have a:=(p.u1s u l f s.a s.e n).1
 have b:=(p.u1s u l f s.b s.h n).1
 have c:=(p.u1s u l f s.c s.i n).1
 have d:=(p.u1s u l f s.d s.j n).1
 have t:=p.node (k:=2) (m:=2) (n:=n) l f (Or.inr (Or.inl rfl)) (by decide) a c
 have v:=p.node (k:=2) (m:=2) (n:=n-p.ord u) l f (Or.inr (Or.inl rfl)) (by decide) b d
 have o:=p.node (k:=1) (m:=1) (n:=n) l f (Or.inl rfl) (by decide) t.1 v.1
 have r:g s u=(c0 s u+u^2*c2 s u)+u^1*(c1 s u+u^2*c3 s u):=by
  unfold g
  ring
 rw[r] at w
 obtain⟨H,L⟩:=o.2 w
 obtain⟨y,B⟩:=t.2 H
 obtain⟨A,D⟩:=v.2 (L.weaken (by omega))
 obtain⟨x,G⟩:=(p.u1s u l f s.a s.e _).2 y
 obtain⟨z,I⟩:=(p.u1s u l f s.b s.h _).2 A
 obtain⟨q,J⟩:=(p.u1s u l f s.c s.i _).2 B
 obtain⟨C,K⟩:=(p.u1s u l f s.d s.j _).2 D
 exact⟨x,z,q,C.weaken (by omega),G,I.weaken (by omega),
  J.weaken (by omega),K.weaken (by omega)⟩
lemma alg {u:F} (a:u≠0) (k:ℕ):
  p.lb (u^k) ((k:ℤ)*p.ord u):=Or.inr ((p.pow a k).symm.le)
lemma lpe (s:agc F) (u:F) (l:u≠0) (n:ℤ)
  (b:p.lb (s.b^8) (n-p.ord u))
  (c:p.lb (s.c^8) (n-2*p.ord u)) (d:p.lb (s.d^8) (n-3*p.ord u))
  (e:p.lb (s.e^8) (n-4*p.ord u)) (h:p.lb (s.h^8) (n-5*p.ord u))
  (i:p.lb (s.i^8) (n-6*p.ord u)) (j:p.lb (s.j^8) (n-7*p.ord u)):
  p.lb (g1 s u) (n-p.ord u)/\p.lb (g2 s u) (n-2*p.ord u) ∧
  p.lb (g3 s u) (n-3*p.ord u)/\p.lb (g4 s u) (n-4*p.ord u):=by
 have f:p.lb u (p.ord u):=Or.inr (le_refl _)
 have g:=p.alg l 2
 have m:=p.alg l 3
 have a:=p.alg l 4
 have o:p.lb (c1 s u) (n-p.ord u):=b.add ((a.mul h).weaken (by omega))
 have q:p.lb (c2 s u) (n-2*p.ord u):=c.add ((a.mul i).weaken (by omega))
 have k:p.lb (c3 s u) (n-3*p.ord u):=d.add ((a.mul j).weaken (by omega))
 exact⟨o.add ((g.mul k).weaken (by omega)),q.add ((f.mul k).weaken (by omega)),
  k,((e.add ((f.mul h).weaken (by omega))).add
   ((g.mul i).weaken (by omega))).add ((m.mul j).weaken (by omega))⟩
lemma u8U (x:F) (n:ℤ) (a: -7≤n) (h:p.lb (x^8) n):
  p.lb (x^8) 0:=by
 by_cases z:x^8=0
 ·exact Or.inl z
 have b:=p.eeD x z
 have c:=h.resolve_left z
 exact Or.inr (by omega)
lemma mjp (s:agc F) (u:F) (l:u≠0) (h1:p.ord u=1)
  (B:p.lb (g s u) 0):
  p.lb (g1 s u) 0/\p.lb (g2 s u) 0/\p.lb (g3 s u) 0/\p.lb (g4 s u) 0:=by
 obtain⟨_,b,c,d,e,h,i,j⟩:=p.uqY s u l (Or.inl h1) 0 B
 have f:p.lb u 0:=Or.inr (by omega)
 have k:=(p.alg l 2).weaken (m:=0) (by omega)
 have o:=(p.alg l 3).weaken (m:=0) (by omega)
 have a:=(p.alg l 4).weaken (m:=0) (by omega)
 have x:=p.u8U _ _ (by omega) b
 have y:=p.u8U _ _ (by omega) c
 have z:=p.u8U _ _ (by omega) d
 have A:=p.u8U _ _ (by omega) e
 have q:=p.u8U _ _ (by omega) h
 have r:=p.u8U _ _ (by omega) i
 have t:=p.u8U _ _ (by omega) j
 have v:p.lb (c1 s u) 0:=x.add ((a.mul q).weaken (by decide))
 have w:p.lb (c2 s u) 0:=y.add ((a.mul r).weaken (by decide))
 have n:p.lb (c3 s u) 0:=z.add ((a.mul t).weaken (by decide))
 exact⟨v.add ((k.mul n).weaken (by decide)),w.add ((f.mul n).weaken (by decide)),
  n,((A.add ((f.mul q).weaken (by decide))).add
   ((k.mul r).weaken (by decide))).add ((o.mul t).weaken (by decide))⟩
end ael
section
variable {F:Type*} [Field F] [CharP F 2]
structure aLn (d:Om F) (t:F):Prop where
 d1:d.d1 t=1
 d2:d.d2 t=0
 d3:d.d3 t=0
 d4:d.d4 t=0
 split:∀ x:F,∃ a b:F,x=a^2+t*b^2
namespace ael
variable (p:ael F) (d:Om F)
lemma aES {t:F} (a:aLn d t) (g:t≠0)
  (f:p.ord t=1\/p.ord t= -1) (x:F) (n:ℤ)
  (h:p.lb x n):
  p.lb (d.d1 x) (n-p.ord t)/\p.lb (d.d2 x) (n-2*p.ord t) ∧
  p.lb (d.d3 x) (n-3*p.ord t)/\p.lb (d.d4 x) (n-4*p.ord t):=by
 obtain⟨s,rfl⟩:=u1z a.split x
 obtain⟨_,b,c,k,e,l,i,j⟩:=p.uqY s t g f n h
 obtain⟨m,o,q,r⟩:=d.chain s t
 rw[m,o,q,r,a.d1,a.d2,a.d3,a.d4]
 simp only[one_pow,one_mul,zero_pow (by decide:2≠0),zero_mul,mul_zero,zero_add]
 exact p.lpe s t g n b c k e l i j
lemma umY {t:F} (a:aLn d t) (c:t≠0)
  (b:p.ord t=1) (x:F) (h:p.lb x 0):
  p.lb (d.d1 x) 0/\p.lb (d.d2 x) 0/\p.lb (d.d3 x) 0/\p.lb (d.d4 x) 0:=by
 obtain⟨s,rfl⟩:=u1z a.split x
 obtain⟨e,f,g,j⟩:=d.chain s t
 rw[e,f,g,j,a.d1,a.d2,a.d3,a.d4]
 simp only[one_pow,one_mul,zero_pow (by decide:2≠0),zero_mul,mul_zero,zero_add]
 exact p.mjp s t c b h
end ael
def aIf (d:Om F) (J e:F):F:=
  e*(e*d.d2 J+J*d.d2 e)+d.d1 e*(e*d.d1 J+J*d.d1 e)
def aUh (d:Om F) (J e:F):F:=
  e^2*(e*d.d3 J+J*d.d3 e)+e*d.d2 e*(e*d.d1 J+J*d.d1 e) +
   d.d1 e*aIf d J e
def bbR (d:Om F) (J e:F):F:=
  e^3*(e*d.d4 J+J*d.d4 e)+e^2*d.d3 e*(e*d.d1 J+J*d.d1 e) +
   e*d.d2 e*aIf d J e+d.d1 e*aUh d J e
lemma uzI (d:Om F) (J e u:F) (f:e*u=J):
  e^2*d.d1 u=e*d.d1 J+J*d.d1 e ∧
  e^3*d.d2 u=aIf d J e/\e^4*d.d3 u=aUh d J e ∧
   e^5*d.d4 u=bbR d J e:=by
 subst J
 have a:e^2*d.d1 u=e*d.d1 (e*u)+e*u*d.d1 e:=by
  rw[d.m1]
  linear_combination -CharTwo.two_eq_zero (R:=F)*(e*u*d.d1 e)
 have b:e^3*d.d2 u=aIf d (e*u) e:=by
  unfold aIf
  rw[←a,d.m2]
  linear_combination -CharTwo.two_eq_zero (R:=F)*(e^2*u*d.d2 e+e^2*d.d1 e*d.d1 u)
 have c:e^4*d.d3 u=aUh d (e*u) e:=by
  unfold aUh
  rw[←a,←b,d.m3]
  linear_combination -CharTwo.two_eq_zero (R:=F) *
   (e^3*u*d.d3 e+e^3*d.d2 e*d.d1 u+e^3*d.d1 e*d.d2 u)
 refine⟨a,b,c,?_⟩
 unfold bbR
 rw[←a,←b,←c,d.m4]
 linear_combination -CharTwo.two_eq_zero (R:=F) *
  (e^4*u*d.d4 e+e^4*d.d3 e*d.d1 u+e^4*d.d2 e*d.d2 u+e^4*d.d1 e*d.d3 u)
lemma lRi (d:Om F) (J e u:F) (h:e*u=J) (s:agc F):
  let A:=e*d.d1 J+J*d.d1 e
  let B:=aIf d J e
  let C:=aUh d J e
  let D:=bbR d J e
  let f:=g s u
  A^7*g4 s u=
    A^3*e^8*d.d4 f+A^2*e^7*B*d.d3 f+A*e^6*B^2*d.d2 f +
    e^5*(A^2*D+B^3+A*B*C)*d.d1 f:=by
 dsimp only
 obtain⟨a,b,c,r⟩:=uzI d J e u h
 obtain⟨j,k,l,m⟩:=d.chain s u
 apply lpL
 ·rw[←a,j];ring
 ·rw[←a,←b,k];ring
 ·rw[←a,←c,l];ring
 ·rw[←a,←b,←r,m];ring
lemma lvy (d:Om F) (J e u:F) (n:e*u=J) (m:e≠0) (s:agc F):
  let A:=e*d.d1 J+J*d.d1 e
  let B:=aIf d J e
  let C:=aUh d J e
  let f:=g s u
  A^4*determinant s u=e^6*A*(f*d.d3 f+d.d1 f*d.d2 f) +
   (e^4*C*f*d.d1 f+e^5*B*(d.d1 f)^2):=by
 dsimp only
 obtain⟨a,b,c,_⟩:=uzI d J e u n
 obtain⟨h,j,k,_⟩:=d.chain s u
 have l:d.d1 u=(e*d.d1 J+J*d.d1 e)/e^2:=by rw[←a];field_simp
 rw[l] at h j k
 rw[lpK s u m h j k,←b,←c]
 ring
end
namespace ael
variable {F:Type*} [Field F] [CharP F 2]
variable (p:ael F) (d:Om F)
omit [CharP F 2] in
lemma lb.QB {p:ael F} {x:F} {m:ℤ} (h:p.lb x m) (k:ℕ) (b:k≠0):
  p.lb (x^k) (k*m):=by
 by_cases a:x=0
 ·exact Or.inl (by rw[a,zero_pow b])
 exact Or.inr (by rw[p.pow a];exact mul_le_mul_of_nonneg_left (h.resolve_left a) (by positivity))
omit [CharP F 2] in
lemma bmz {J e:F} {P t:ℤ}
  (g:p.lb e t) (h1:p.lb (d.d1 e) t) (h2:p.lb (d.d2 e) t) (h3:p.lb (d.d3 e) t)
  (a:p.lb (e*d.d1 J+J*d.d1 e) P) (b:p.lb (e*d.d2 J+J*d.d2 e) P)
  (c:p.lb (e*d.d3 J+J*d.d3 e) P) (f:p.lb (e*d.d4 J+J*d.d4 e) P):
  p.lb (aIf d J e) (P+t)/\p.lb (aUh d J e) (P+2*t)/\p.lb (bbR d J e) (P+3*t):=by
 have B:p.lb (aIf d J e) (P+t):=
  ((g.mul b).weaken (by omega)).add ((h1.mul a).weaken (by omega))
 have C:p.lb (aUh d J e) (P+2*t):=
  ((((g.QB 2 (by decide)).mul c).weaken (by omega)).add
   (((g.mul h2).mul a).weaken (by omega))).add ((h1.mul B).weaken (by omega))
 exact⟨B,C,(((((g.QB 3 (by decide)).mul f).weaken (by omega)).add
   ((((g.QB 2 (by decide)).mul h3).mul a).weaken (by omega))).add
   (((g.mul h2).mul B).weaken (by omega))).add ((h1.mul C).weaken (by omega))⟩
lemma cQH (s:agc F) (J e u:F) (v:e*u=J)
  {a b c r t n₁ f n₃ h k:ℤ}
  (j:p.lb (e*d.d1 J+J*d.d1 e) a) (l:p.lb (aIf d J e) b)
  (o:p.lb (aUh d J e) c) (q:p.lb (bbR d J e) r) (m:p.lb e t)
  (h1:p.lb (d.d1 (g s u)) n₁) (h2:p.lb (d.d2 (g s u)) f)
  (h3:p.lb (d.d3 (g s u)) n₃) (h4:p.lb (d.d4 (g s u)) h)
  (cap:k≤3*a+8*t+h/\k≤2*a+7*t+b+n₃/\k≤a+6*t+2*b+f ∧
    k≤5*t+2*a+r+n₁/\k≤5*t+3*b+n₁/\k≤5*t+a+b+c+n₁):
  p.lb ((e*d.d1 J+J*d.d1 e)^7*g4 s u) k:=by
 rw[lRi d J e u v]
 have n:p.lb ((e*d.d1 J+J*d.d1 e)^2*bbR d J e+(aIf d J e)^3+
   (e*d.d1 J+J*d.d1 e)*aIf d J e*aUh d J e) (k-5*t-n₁):=
  ((((j.QB 2 (by decide)).mul q).weaken (by omega)).add
   ((l.QB 3 (by decide)).weaken (by omega))).add (((j.mul l).mul o).weaken (by omega))
 refine lb.add (lb.add (lb.add ?_ ?_) ?_) ?_
 ·exact((((j.QB 3 (by decide)).mul (m.QB 8 (by decide))).mul h4).weaken (by omega))
 ·exact(((((j.QB 2 (by decide)).mul (m.QB 7 (by decide))).mul l).mul h3).weaken (by omega))
 ·exact((((j.mul (m.QB 6 (by decide))).mul (l.QB 2 (by decide))).mul h2).weaken (by omega))
 ·exact((((m.QB 5 (by decide)).mul n).mul h1).weaken (by omega))
lemma fo3 (s:agc F) (J e u:F) (v:e*u=J) (r:e≠0)
  {a b c t n n₁ f n₃ k:ℤ}
  (m:p.lb (e*d.d1 J+J*d.d1 e) a) (o:p.lb (aIf d J e) b)
  (q:p.lb (aUh d J e) c) (h:p.lb e t)
  (l:p.lb (g s u) n) (h1:p.lb (d.d1 (g s u)) n₁)
  (h2:p.lb (d.d2 (g s u)) f) (h3:p.lb (d.d3 (g s u)) n₃)
  (cap:k≤6*t+a+n+n₃/\k≤6*t+a+n₁+f/\k≤4*t+c+n+n₁/\k≤5*t+b+2*n₁):
  p.lb ((e*d.d1 J+J*d.d1 e)^4*determinant s u) k:=by
 rw[lvy d J e u v r]
 have j:p.lb (g s u*d.d3 (g s u)+d.d1 (g s u)*d.d2 (g s u)) (k-6*t-a):=
  ((l.mul h3).weaken (by omega)).add ((h1.mul h2).weaken (by omega))
 refine lb.add ?_ (lb.add ?_ ?_)
 ·exact((((h.QB 6 (by decide)).mul m).mul j).weaken (by omega))
 ·exact(((((h.QB 4 (by decide)).mul q).mul l).mul h1).weaken (by omega))
 ·exact((((h.QB 5 (by decide)).mul o).mul (h1.QB 2 (by decide))).weaken (by omega))
end ael
section
variable {F:Type*} [Field F] [CharP F 2]
namespace Om
variable (d:Om F)
def rules:biN F where
 dx:=d.d1
 add:=map_add _
 mul:=fun a b=> by rw[d.m1,add_comm]
 sq:=d.sq1
 div:=fun a b hb=> by
  have h:=d.m1 (a/b) b
  rw[div_mul_cancel₀ _ hb] at h
  apply(eq_div_iff (pow_ne_zero 2 hb)).mpr
  rw[h]
  have eq:a/b*d.d1 b*b=a*d.d1 b:=by field_simp
  linear_combination -eq-CharTwo.two_eq_zero (R:=F)*(a*d.d1 b)
lemma ehF {t:F} (c:aLn d t) (x:F):d.d1 (d.d1 x)=0:=by
 obtain⟨a,b,rfl⟩:=c.split x
 rw[map_add,d.sq1,d.m1,d.sq1,c.d1,mul_zero,one_mul,zero_add,zero_add,d.sq1]
lemma normalized {t:F} (f:aLn d t) (J e u:F) (k:e*u=J)
  (h:e≠0) (s:agc F) (j:g s u≠0):
  let A:=e*d.d1 J+J*d.d1 e
  e^2*d.d1 ((A^7*g4 s u)/g s u)=A^8*aze s u/(g s u)^2:=by
 have b:d.d1 u=(e*d.d1 J+J*d.d1 e)/e^2:=by
  rw[← (uzI d J e u k).1]
  field_simp
 have a:d.d1 (e*d.d1 J+J*d.d1 e)=0:=by
  have c:e*d.d1 J+J*d.d1 e=d.d1 (e*J):=by rw[d.m1,mul_comm (d.d1 e)]
  rw[c,d.ehF f]
 dsimp only
 rw[mul_div_assoc]
 exact d.rules.icy s u j h b a
end Om
namespace ael
variable (p:ael F) (d:Om F)
omit [CharP F 2] in
lemma lb.div {p:ael F} {x y:F} {m:ℤ} (h:p.lb x m) (b:y≠0):
  p.lb (x/y) (m-p.ord y):=by
 by_cases a:x=0
 ·exact Or.inl (by rw[a,zero_div])
 right
 rw[p.div a b]
 have:=h.resolve_left a
 omega
lemma lVX {t:F} (q:aLn d t) (x:t≠0)
  (h:p.ord t= -1) (s:agc F) (J e u:F) (y:e*u=J)
  (H:e≠0) (v:g s u≠0) {P z:ℤ} (N:2*z≤P)
  (f:p.lb e (-z))
  (a:p.lb (e*d.d1 J+J*d.d1 e) (-P)) (b:p.lb (e*d.d2 J+J*d.d2 e) (-P))
  (c:p.lb (e*d.d3 J+J*d.d3 e) (-P)) (r:p.lb (e*d.d4 J+J*d.d4 e) (-P)):
  let A:=e*d.d1 J+J*d.d1 e
  p.lb (A^8*aze s u/(g s u)^2) (-(8*P)) ∧
  p.lb (A^4*determinant s u/(g s u)^2) (-(4*P)):=by
 obtain⟨I,K,L,_⟩:=p.aES d q x (Or.inr h) e (-z) f
 obtain⟨B,C,D⟩:=p.bmz d f (I.weaken (by omega)) (K.weaken (by omega))
  (L.weaken (by omega)) a b c r
 have G:p.lb (g s u) (p.ord (g s u)):=Or.inr (le_refl _)
 obtain⟨j,l,o,w⟩:=p.aES d q x (Or.inr h) _ _ G
 dsimp only
 constructor
 ·rw[← d.normalized q J e u y H s v]
  have n:=p.cQH d s J e u y a B C D f j l o w
   (k:=p.ord (g s u)-7*P) (by omega)
  have M:=(p.aES d q x (Or.inr h) _ _ (n.div v)).1
  exact((f.QB 2 (by decide)).mul M).weaken (by omega)
 ·have m:=p.fo3 d s J e u y H a B C f G j l o
   (k:=2*p.ord (g s u)-4*P) (by omega)
  exact(m.div (pow_ne_zero 2 v)).weaken (by rw[p.pow v];omega)
lemma izO {t:F} (r:aLn d t) (K:t≠0)
  (m:p.ord t=1) (s:agc F) (J e u:F) (w:e*u=J)
  (v:e≠0) (o:g s u≠0) {a z:ℤ} (ha:0≤a) (hz:0≤z)
  (j:p.lb e z)
  (G:p.lb (e*d.d1 J+J*d.d1 e) a) (B:p.lb (aIf d J e) 0)
  (C:p.lb (aUh d J e) 0) (D:p.lb (bbR d J e) 0):
  let A:=e*d.d1 J+J*d.d1 e
  let x:=A^8*aze s u/(g s u)^2
  let y:=A^4*determinant s u/(g s u)^2
  p.lb x (-4)/\p.lb y (-3)/\(1≤ a->p.lb x (-2)) ∧
  (1≤ z->p.lb x 0/\p.lb y 0) ∧
  (p.ord (g s u)=0->p.lb x 0/\p.lb y 0) ∧
  (1≤ p.ord (g s u)->p.ord (g s u)≤2->p.lb x (-2)):=by
 let A:=e*d.d1 J+J*d.d1 e
 let f:=g s u
 let X:=A^8*aze s u/f^2
 let Y:=A^4*determinant s u/f^2
 have H:p.lb f (p.ord f):=Or.inr (le_refl _)
 obtain⟨T,U,V,i⟩:=p.aES d r K (Or.inl m) _ _ H
 have l (k:ℤ) (even:k%2=0) (q:p.lb (A^7*g4 s u/f) (k-2*z)):p.lb X k:=by
  have P:=(p.aES d r K (Or.inl m) _ _ q).1
  have rx:X=e^2*d.d1 (A^7*g4 s u/f):=(d.normalized r J e u w v s o).symm
  rw[rx]
  by_cases zero:d.d1 (A^7*g4 s u/f)=0
  ·exact Or.inl (by rw[zero,mul_zero])
  have ev:p.ord (d.d1 (A^7*g4 s u/f)) % 2=0:=by
   obtain⟨a',R,I⟩:=r.split (A^7*g4 s u/f)
   have S:d.d1 (A^7*g4 s u/f)=R^2:=by
    rw[I,map_add,d.sq1,d.m1,d.sq1,r.d1,mul_zero,one_mul,zero_add,zero_add]
   have W:R≠0:=fun h=> zero (by rw[S,h,zero_pow (by decide:2≠0)])
   rw[S,p.pow W]
   omega
  have:=P.resolve_left zero
  exact Or.inr (by rw[p.mul (pow_ne_zero 2 v) zero,p.pow v];have:=j.resolve_left v;omega)
 have b (k:ℤ) (even:k%2=0)
   (cap:k≤3*a+10*z-4/\k≤2*a+9*z-3/\k≤ a+8*z-2/\k≤7*z-1):p.lb X k:=by
  apply l k even
  have n:=p.cQH d s J e u w G B C D j T U V i (k:=k-2*z+p.ord f) (by omega)
  exact(n.div o).weaken (by unfold f;omega)
 have c (k:ℤ) (cap:k≤6*z+a-3/\k≤4*z-1/\k≤5*z-2):p.lb Y k:=by
  have n:=p.fo3 d s J e u w v G B C j H T U V
   (k:=k+2*p.ord f) (by omega)
  exact(n.div (pow_ne_zero 2 o)).weaken (by rw[p.pow o];unfold f;omega)
 change p.lb X (-4)/\p.lb Y (-3)/\(1≤ a->p.lb X (-2)) ∧
  (1≤ z->p.lb X 0/\p.lb Y 0) ∧
  (p.ord f=0->p.lb X 0/\p.lb Y 0)/\(1≤ p.ord f->p.ord f≤2->p.lb X (-2))
 refine⟨b _ (by decide) (by omega),c _ (by omega),
  fun _=> b _ (by decide) (by omega),
  fun _=> ⟨b _ (by decide) (by omega),c _ (by omega)⟩,?_,?_⟩
 ·intro O
  obtain⟨L,M,N,Q⟩:=p.umY d r K m f (H.weaken O.ge)
  constructor
  ·apply l 0 (by decide)
   have n:=p.cQH d s J e u w G B C D j L M N Q (k:=0) (by omega)
   exact(n.div o).weaken (by unfold f at O;omega)
  ·have n:=p.fo3 d s J e u w v G B C j H L M N (k:=0) (by omega)
   exact(n.div (pow_ne_zero 2 o)).weaken (by rw[p.pow o];unfold f at O;omega)
 ·intro lo hi
  obtain⟨L,M,N,Q⟩:=p.umY d r K m f (H.weaken (by omega))
  apply l (-2) (by decide)
  have n:=p.cQH d s J e u w G B C D j L M N Q (k:=0) (by omega)
  exact(n.div o).weaken (by unfold f at hi;omega)
end ael
end
section
open Polynomial
noncomputable section
section
variable {F:Type*} [Field F] [CharP F 2]
local notation "E" => FractionRing F[X]
local notation "φ" => algebraMap F[X] E
structure Ra (d:Om E):Prop where
 map1:∀ a:F[X],d.d1 (φ a)=φ (hasseDeriv 1 a)
 map2:∀ a:F[X],d.d2 (φ a)=φ (hasseDeriv 2 a)
 map3:∀ a:F[X],d.d3 (φ a)=φ (hasseDeriv 3 a)
 map4:∀ a:F[X],d.d4 (φ a)=φ (hasseDeriv 4 a)
lemma us7 (F:Type*) [Field F] [CharP F 2]:
  ∃ d:Om (FractionRing F[X]),Ra d:=by
 obtain⟨d,h⟩:=Om.lNR (FractionRing F[X]) (Om.polynomial F)
 refine⟨d, ?_⟩
 have b (a:F[X]):=h a 1 (by simp)
 simp only[map_one,one_pow,div_one] at b
 exact⟨fun a=> (b a).1,fun a=> (b a).2.1,fun a=> (b a).2.2.1,
  fun a=> (b a).2.2.2⟩
namespace Ra
variable {d:Om (FractionRing F[X])}
variable (N:Ra (F:=F) d)
include N
lemma ulb
  (c:∀ v:E,∃ a b:E,v=a^2+φ X*b^2) (x:F):
  aLn d (φ (X-C x)):=by
 refine⟨?_,?_,?_,?_,?_⟩
 ·rw[N.map1,hasseDeriv_one,derivative_X_sub_C,map_one]
 ·rw[N.map2,map_sub,hasseDeriv_X _ (by decide),hasseDeriv_C _ _ (by decide),sub_zero,map_zero]
 ·rw[N.map3,map_sub,hasseDeriv_X _ (by decide),hasseDeriv_C _ _ (by decide),sub_zero,map_zero]
 ·rw[N.map4,map_sub,hasseDeriv_X _ (by decide),hasseDeriv_C _ _ (by decide),sub_zero,map_zero]
 ·apply u4r c
  intro z h
  have e:=congrArg d.d1 h
  rw[d.sq1,N.map1,hasseDeriv_one,derivative_X_sub_C,map_one] at e
  exact zero_ne_one e
lemma u9J (c:∀ v:E,∃ a b:E,v=a^2+φ X*b^2):
  aLn d (φ X):=by
 simpa only[map_zero,sub_zero] using N.ulb c 0
lemma dLJ (c:∀ v:E,∃ a b:E,v=a^2+φ X*b^2)
  (D:biN E) (dx:D.dx (φ X)=1) (f:E):d.d1 f=D.dx f:=by
 obtain⟨a,b,rfl⟩:=c f
 rw[map_add,d.sq1,d.m1,d.sq1,N.map1,hasseDeriv_one,derivative_X,map_one,
  D.add,D.sq,D.mul,D.sq,dx]
 ring
omit [CharP F 2] in
lemma aCG (J e:F[X]):
  φ e*d.d1 (φ J)+φ J*d.d1 (φ e)=φ ((J*e).derivative):=by
 rw[N.map1,N.map1,hasseDeriv_one,derivative_mul,map_add,map_mul,map_mul]
 ring
lemma u8P (J e:F[X]) (g:φ e≠0) (j:(J*e).derivative≠0):
  d.d1 (φ J/φ e)≠0∧∀ z:E,z^2≠φ J/φ e:=by
 have f:φ ((J*e).derivative)≠0:=
  (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr j
 have a:=(uzI d (φ J) (φ e) (φ J/φ e) (mul_div_cancel₀ _ g)).1
 rw[N.aCG J e] at a
 have b:d.d1 (φ J/φ e)≠0:=by
  intro h
  rw[h,mul_zero] at a
  exact f a.symm
 exact⟨b,fun z c=> b (by rw[← c,d.sq1])⟩
lemma hNC (p:ael E)
  (f:∀ v:E,∃ a b:E,v=a^2+φ X*b^2)
  (c:∀ a:F[X],p.ord (φ a)= -(a.natDegree:ℤ))
  (s:agc E) (J e:F[X]) (h:φ e≠0)
  (j:g s (φ J/φ e)≠0) (P:ℤ)
  (k:2*(e.natDegree:ℤ)≤P)
  (cap:∀ i:ℕ,((e*hasseDeriv i J+J*hasseDeriv i e).natDegree:ℤ)≤P):
  let A:=φ ((J*e).derivative)
  let u:=φ J/φ e
  p.lb (A^8*aze s u/(g s u)^2) (-(8*P)) ∧
  p.lb (A^4*determinant s u/(g s u)^2) (-(4*P)):=by
 have l:φ (X:F[X])≠0:=
  (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr X_ne_zero
 have m:p.ord (φ X)= -1:=by rw[c,natDegree_X];norm_num
 have q (i:ℕ):p.lb (φ e*φ (hasseDeriv i J)+φ J*φ (hasseDeriv i e)) (-P):=by
  right
  rw[← map_mul,← map_mul,← map_add,c]
  exact neg_le_neg (cap i)
 dsimp only
 rw[← N.aCG J e]
 apply p.lVX d (N.u9J f) l m s (φ J) (φ e) (φ J/φ e)
  (mul_div_cancel₀ _ h) h j k
 ·exact Or.inr (c e).ge
 ·rw[N.map1,N.map1]
  exact q 1
 ·rw[N.map2,N.map2]
  exact q 2
 ·rw[N.map3,N.map3]
  exact q 3
 ·rw[N.map4,N.map4]
  exact q 4
end Ra
end
namespace ael
variable {F:Type*} [Field F] [CharP F 2] (p:ael F) (d:Om F)
lemma fuf {t x:F} (j:aLn d t) (l:t≠0)
  (g:p.ord t=1) (m:x≠0) (k:p.ord x % 2=1):
  d.d1 x≠0/\p.ord (d.d1 x)=p.ord x-1:=by
 obtain⟨a,b,rfl⟩:=j.split x
 have e:b≠0:=by
  intro h
  rw[h,zero_pow (by decide:2≠0),mul_zero,add_zero] at m k
  have c:a≠0:=by intro h;simp[h] at m
  rw[p.pow c] at k
  omega
 rw[map_add,d.sq1,d.m1,d.sq1,j.d1,mul_zero,one_mul,zero_add,zero_add]
 have n:=p.pow e 2
 have f:=p.mul l (pow_ne_zero 2 e)
 refine⟨pow_ne_zero 2 e,?_⟩
 by_cases c:a=0
 ·rw[c,zero_pow (by decide:2≠0),zero_add,f,g]
  omega
 have q:=p.pow c 2
 have o:=p.distinct (pow_ne_zero 2 c) (mul_ne_zero l (pow_ne_zero 2 e)) (by omega)
 omega
end ael
variable {F:Type*} [Field F] [CharP F 2]
local notation "E" => FractionRing F[X]
local notation "φ" => algebraMap F[X] E
namespace Ra
variable {d:Om (FractionRing F[X])}
variable (N:Ra (F:=F) d)
include N
lemma uye (p:ael E)
  (n:∀ v:E,∃ a b:E,v=a^2+φ X*b^2)
  (x:F) (l:∀ a:F[X],p.ord (φ a)=(a.rootMultiplicity x:ℤ))
  (s:agc E) (J e:F[X]) (I:φ J≠0) (t:φ e≠0)
  (P:φ ((J*e).derivative)≠0)
  (R:g s (φ J/φ e)≠0):
  let A:=φ ((J*e).derivative)
  let u:=φ J/φ e
  let a:=p.ord A
  let z:=p.ord (φ e)
  let m:=p.ord (φ J)
  let j:=A^8*aze s u/(g s u)^2
  let k:=A^4*determinant s u/(g s u)^2
  p.lb j (-4)/\p.lb k (-3)/\(2≤ m->p.lb j (-2)) ∧
  (1≤ z->p.lb j 0/\p.lb k 0) ∧
  (m=0->p.ord (u*g s u)=0->p.lb j 0/\p.lb k 0) ∧
  (m=0->1≤ p.ord (u*g s u)->p.ord (u*g s u)≤2->p.lb j (-2)) ∧
  (m=1->z=0->a=0/\p.ord u=1/\p.ord (d.d1 u)=0):=by
 classical
 have G:φ (X-C x)≠0:=
  (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr (X_sub_C_ne_zero _)
 have H:p.ord (φ (X-C x))=1:=by
  rw[l,rootMultiplicity_X_sub_C];simp
 have f (a:F[X]):0≤p.ord (φ a):=by rw[l];exact Int.natCast_nonneg _
 have w:p.lb (φ e) 0:=Or.inr (f _)
 have K:=p.umY d (N.ulb n x) G H (φ J) (Or.inr (f _))
 have B:=p.umY d (N.ulb n x) G H (φ e) w
 have D:p.lb (φ J) 0:=Or.inr (f _)
 have q {x y:E} (hx:p.lb x 0) (hy:p.lb y 0):
   p.lb (φ e*x+φ J*y) 0:=((w.mul hx).weaken (by decide)).add ((D.mul hy).weaken (by decide))
 obtain⟨b,c,r⟩:=p.bmz d w B.1 B.2.1 B.2.2.1 (q K.1 B.1)
  (q K.2.1 B.2.1) (q K.2.2.1 B.2.2.1) (q K.2.2.2 B.2.2.2)
 have U:p.lb (φ e*d.d1 (φ J)+φ J*d.d1 (φ e)) (p.ord (φ ((J*e).derivative))):=by
  rw[N.aCG]
  exact Or.inr (le_refl _)
 have o:=p.izO d (N.ulb n x) G H s (φ J) (φ e)
  (φ J/φ e) (mul_div_cancel₀ _ t) t R (f _) (f _) (Or.inr (le_refl _)) U
   (b.weaken (by decide)) (c.weaken (by decide)) (r.weaken (by decide))
 dsimp only at o ⊢
 rw[N.aCG] at o
 have hz:=f e
 have T:=p.div I t
 have uf:=p.mul (div_ne_zero I t) R
 have mt:=p.mul I t
 rw[← map_mul] at mt
 refine⟨o.1,o.2.1,?_,o.2.2.2.1,?_,?_,?_⟩
 ·intro L
  have Q:=(p.aES d (N.ulb n x) G (Or.inl H)
   (φ (J*e)) (p.ord (φ (J*e))) (Or.inr (le_refl _))).1
  rw[N.map1,hasseDeriv_one] at Q
  have:=Q.resolve_left P
  exact o.2.2.1 (by omega)
 ·intro L hb
  by_cases h:1≤p.ord (φ e)
  ·exact o.2.2.2.1 h
  exact o.2.2.2.2.1 (by omega)
 ·intro L hb hc
  by_cases h:1≤p.ord (φ e)
  ·exact(o.2.2.2.1 h).1.weaken (by decide)
  exact o.2.2.2.2.2 (by omega) (by omega)
 ·intro L i
  have M:φ (J*e)≠0:=by rw[map_mul];exact mul_ne_zero I t
  have V:=(p.fuf d (N.ulb n x) G H M (by omega)).2
  rw[N.map1,hasseDeriv_one] at V
  have S:p.ord (φ ((J*e).derivative))=0:=by omega
  have O:=(uzI d (φ J) (φ e) (φ J/φ e) (mul_div_cancel₀ _ t)).1
  rw[N.aCG] at O
  have W:d.d1 (φ J/φ e)=φ ((J*e).derivative)/(φ e)^2:=by rw[←O];field_simp
  refine⟨S,by omega,?_⟩
  rw[W,p.div P (pow_ne_zero 2 t),p.pow t,i,S]
  ring
end Ra
section
variable {F:Type*} [Field F] [CharP F 2]
local notation "E" => FractionRing F[X]
local notation "φ" => algebraMap F[X] E
namespace Ra
variable {d:Om (FractionRing F[X])}
variable (N:Ra (F:=F) d)
include N
