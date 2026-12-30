import Mathlib.Tactic
set_option Elab.async false
set_option linter.all false
section UnitJetInterface
namespace ProximityPrize.SubmissionBinaryLower.FifthJet
inductive Branch where
 | e
 | d
 | z
def Local (k:Branch) (m b ν L V:ℤ):Prop:=
 match k with
 | .e=> -4≤V∧(2≤m→ -2≤V)∧(m=0→b=0→0≤V)∧
   (m=0→1≤b→b≤2→ -2≤V)∧
   (m=1→(b%4=1→0≤V)∧(b%4=2→ -2≤V)∧
    (b%4=3→ -2≤V)∧(b=0→2≤ν→ -2≤V)∧(b=0→4≤ν→4≤V))
 | .d=> -2≤V∧(m=0→b=0→0≤V)∧
   (m=1→(b%4=0→2≤V)∧(b%4=1→0≤V)∧(b%4=3→4≤V))
 | .z=>V=0∧(m=1→(0≤L→2≤L)∧(4≤L→6≤L))
def CyG (k:Branch) (Z Y:ℤ):ℤ:=
 match k with
 | .e=>16*Z+2*Y
 | .d=>8*Z+Y
 | .z=>0
end ProximityPrize.SubmissionBinaryLower.FifthJet
end UnitJetInterface

section UnitJetComplete
namespace ProximityPrize.SubmissionBinaryLower.FifthJet
set_option maxHeartbeats 1500000
variable {F:Type*} [Field F] [CharP F 2]
section
structure Coeff (F:Type*) where
 a:F
 b:F
 c:F
 d:F
 e:F
 h:F
 i:F
 j:F
variable (s:Coeff F) (u:F)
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
def oA:F:=g s u*g3 s u+g1 s u*g2 s u
def Bcm:F:=g s u*g5 s u+g1 s u*g4 s u
def middle:F:=s.a*s.j+s.b*s.i+s.c*s.h+s.d*s.e
private theorem K4 (x y:F):(x+y)^8=x^8+y^8:=by
 simpa only [show (2:ℕ)^3=8 by decide] using add_pow_char_pow x y 2 3
theorem HC6:
  oA s u=c0 s u*c3 s u+c1 s u*c2 s u:=by
 unfold oA g g1 g2 g3
 linear_combination CharTwo.two_eq_zero (R:=F)*
  (u*c1 s u*c3 s u+u ^ 2*c2 s u*c3 s u+u ^ 3*c3 s u ^ 2)
theorem Mww:
  oA s u=
   (s.a*s.d+s.b*s.c+u*(s.e*s.j+s.h*s.i)) ^ 8+
   u ^ 4*middle s ^ 8:=by
 rw[HC6]
 unfold c0 c1 c2 c3 middle
 simp only[K4,mul_pow]
 ring
theorem IAZ:
  Bcm s u=
   (s.a*s.h+s.b*s.e) ^ 8+u ^ 2*middle s ^ 8+
   u ^ 4*(s.c*s.j+s.d*s.i) ^ 8:=by
 unfold Bcm g g1 g4 g5 c0 c1 c2 c3 middle
 simp only[K4,mul_pow]
 linear_combination CharTwo.two_eq_zero (R:=F)*
  ((u*s.b^8+u^3*s.d^8)*(s.h^8+u^2*s.j^8)+
   u^4*(s.e^8+u*s.h^8+u^2*s.i^8+u^3*s.j^8)*
    (s.h^8+u^2*s.j^8))
theorem Mq7 {x m y u:F} (hu:∀ z:F,z^2≠u)
  (h:x^8+u^2*m^8+u^4*y^8=0):m=0:=by
 have hs:(x^4+u*m^4+u^2*y^4)^2=0:=by
  rw[add_pow_char _ _ 2,add_pow_char _ _ 2]
  convert h using 1;ring
 have he:x^4+u*m^4+u^2*y^4=0:=by
  by_contra hn
  exact (pow_ne_zero 2 hn) hs
 by_contra hm
 apply hu ((x^2+u*y^2)/m^2)
 rw[div_pow,add_pow_char _ _ 2]
 apply (div_eq_iff (pow_ne_zero 2 (pow_ne_zero 2 hm))).mpr
 linear_combination he-CharTwo.two_eq_zero (R:=F)*(u*m^4)
theorem G2E
  (hu:∀ z:F,z^2≠u) (h:Bcm s u=0):
  ∃ z:F,oA s u=z ^ 8:=by
 have hm:middle s=0:=Mq7 hu
  ((IAZ s u).symm.trans h)
 refine ⟨s.a*s.d+s.b*s.c+u*(s.e*s.j+s.h*s.i),?_⟩
 rw[Mww,hm,zero_pow (by decide:8≠0),mul_zero,add_zero]
end
section
private theorem FIF (u x y:F):x ^ 8+u ^ 4*y ^ 8=(x ^ 2+u*y ^ 2)^4:=by
 rw[show (x ^ 2+u*y ^ 2)^4=(x ^ 2)^4+(u*y ^ 2)^4 from
  add_pow_char_pow _ _ 2 2]
 ring
variable (s:Coeff F) (u:F)
theorem SB5 (hd:oA s u=0) (hn:g1 s u≠0):
  ∃ z:F,(g s u+u*g1 s u)/g1 s u=z ^ 4:=by
 rw[HC6] at hd
 have he:g s u+u*g1 s u=c0 s u+u ^ 2*c2 s u:=by
  unfold g g1
  linear_combination CharTwo.two_eq_zero (R:=F)*(u*c1 s u+u ^ 3*c3 s u)
 rw[he]
 by_cases hb:c1 s u=0
 ·have hj:c3 s u≠0:=by
   intro heq
   apply hn
   simp only[g1,hb,heq,mul_zero,add_zero]
  have ha:c0 s u=0:=by
   rw[hb,zero_mul,add_zero] at hd
   exact (mul_eq_zero.mp hd).resolve_right hj
  refine ⟨(s.c ^ 2+u*s.i ^ 2)/(s.d ^ 2+u*s.j ^ 2),?_⟩
  rw[div_pow,← FIF,← FIF]
  change _=c2 s u/c3 s u
  apply (div_eq_div_iff hn hj).mpr
  rw[ha]
  unfold g1
  rw[hb]
  ring
 ·refine ⟨(s.a ^ 2+u*s.e ^ 2)/(s.b ^ 2+u*s.h ^ 2),?_⟩
  rw[div_pow,← FIF,← FIF]
  change _=c0 s u/c1 s u
  apply (div_eq_div_iff hn hb).mpr
  unfold g1
  linear_combination u^2*hd -
   CharTwo.two_eq_zero (R:=F)*(u^2*c0 s u*c3 s u)
theorem Oer (hd:oA s u=0) (hn:g1 s u≠0):
  ∃ z:F,(g s u+u*g1 s u)/(u*g s u)=z ^ 4/(u*(u+z ^ 4)):=by
 obtain ⟨z,hz⟩:=SB5 s u hd hn
 refine ⟨z,?_⟩
 have eq1:g s u+u*g1 s u=z ^ 4*g1 s u:=(div_eq_iff hn).mp hz
 have eq2:u*g s u=(u*(u+z ^ 4))*g1 s u:=by
  linear_combination u*eq1-CharTwo.two_eq_zero (R:=F)*(u ^ 2*g1 s u)
 rw[eq1,eq2]
 exact mul_div_mul_right _ _ hn
theorem Oeq (m L:ℤ)
  (h:L=4*m-(1+min 1 (4*m))):
  (0≤L→2≤L)∧(4≤L→6≤L):=by
 omega
end
section
theorem u4r {x u:F}
  (source:∀ f:F,∃ a b:F,f=a^2+x*b^2)
  (hu:∀ z:F,z^2≠u) (f:F):
  ∃ a b:F,f=a^2+u*b^2:=by
 obtain ⟨a,b,hf⟩:=source f
 obtain ⟨c,d,he⟩:=source u
 have hn:d≠0:=by
  intro h
  apply hu c
  simpa [h] using he.symm
 let z:=b/d
 have hz:d*z=b:=by unfold z;exact mul_div_cancel₀ _ hn
 refine ⟨a+c*z,z,?_⟩
 rw[hf,he,add_pow_char _ _ 2,← hz]
 linear_combination -CharTwo.two_eq_zero (R:=F)*(c^2*z^2)
theorem M2g {u:F}
  (src:∀ f:F,∃ a b:F,f=a^2+u*b^2) (f:F):
  ∃ a b c d:F,f=a^4+u*b^4+u^2*c^4+u^3*d^4:=by
 obtain ⟨x,y,h⟩:=src f
 obtain ⟨a,c,hx⟩:=src x
 obtain ⟨b,d,hy⟩:=src y
 refine ⟨a,b,c,d,?_⟩
 rw[h,hx,hy,add_pow_char _ _ 2,add_pow_char _ _ 2]
 ring
theorem u1z {u:F}
  (src:∀ f:F,∃ a b:F,f=a^2+u*b^2) (f:F):
  ∃ s:Coeff F,f=g s u:=by
 obtain ⟨x,y,h⟩:=src f
 obtain ⟨a,c,e,i,hx⟩:=M2g src x
 obtain ⟨b,d,t,j,hy⟩:=M2g src y
 refine ⟨⟨a,b,c,d,e,t,i,j⟩,?_⟩
 rw[h,hx,hy]
 simp only[add_pow_char _ _ 2,g,c0,c1,c2,c3]
 ring
theorem M2i {x u:F}
  (source:∀ f:F,∃ a b:F,f=a^2+x*b^2)
  (hu:∀ z:F,z^2≠u) (f:F):
  ∃ s:Coeff F,f=u*g s u:=by
 have hn:u≠0:=by
  intro h
  apply hu 0
  simp[h]
 obtain ⟨s,hs⟩:=u1z (u4r source hu) (f/u)
 exact ⟨s,by rw[← hs,mul_div_cancel₀ _ hn]⟩
def BU9 (s:Coeff F) (u:F):F:=
 s.a^8+u*s.b^8+u^2*s.c^8+u^3*s.d^8
def Da8 (s:Coeff F) (u:F):F:=s.b^8+u^2*s.d^8
omit [CharP F 2] in
theorem HW6 (s:Coeff F) (u:F):
  g s u=BU9 s u+u^4*g4 s u:=by
 unfold g BU9 g4 c0 c1 c2 c3
 ring
omit [CharP F 2] in
theorem SGm (s:Coeff F) (u:F):
  g1 s u=Da8 s u+u^4*g5 s u:=by
 unfold g1 Da8 g5 c1 c3
 ring
theorem G2D (s:Coeff F) (u:F):
  Bcm s u=BU9 s u*g5 s u+Da8 s u*g4 s u:=by
 unfold Bcm
 rw[HW6,SGm]
 linear_combination CharTwo.two_eq_zero (R:=F)*(u^4*g4 s u*g5 s u)
theorem Rtj (s:Coeff F) (u:F):∃ z:F,Bcm s u=z ^ 2:=by
 refine ⟨(s.a*s.h+s.b*s.e)^4+u*middle s ^ 4+
  u^2*(s.c*s.j+s.d*s.i)^4,?_⟩
 rw[IAZ,add_pow_char _ _ 2,add_pow_char _ _ 2]
 ring
theorem Rtm (b r d:ℤ)
  (hd:d=8*r-2*(b-1)) (h: -2≤d):
  (b%4=0→2≤d)∧(b%4=1→0≤d)∧(b%4=2→ -2≤d)∧
   (b%4=3→4≤d):=by
 omega
theorem Sle (b a h r:ℤ)
  (ha:a%8≤3) (hh:4≤h%8) (hb:b-1=min a h)
  (hr:a+h-5-2*(b-1)≤2*r):
  (b%4=0→ -4≤2*r)∧(b%4=1→0≤2*r)∧
  (b%4=2→ -2≤2*r)∧(b%4=3→ -2≤2*r):=by
 omega
end
section
structure AZk (F:Type*) [Field F] where
 ord:F→ℤ
 mul:∀ {x y:F},x≠0→y≠0→ ord (x*y)=ord x+ord y
 pow:∀ {x:F},x≠0→∀ n:ℕ,ord (x^n)=n*ord x
 div:∀ {x y:F},x≠0→y≠0→ ord (x/y)=ord x-ord y
 add:∀ {x y:F},x≠0→y≠0→x+y≠0→
  min (ord x) (ord y)≤ord (x+y)
 lt:∀ {x y:F},x≠0→y≠0→ ord x<ord y→
  x+y≠0∧ord (x+y)=ord x
variable (p:AZk F) (s:Coeff F) (u:F)
omit [CharP F 2] in
theorem AZk.distinct {x y:F} (hx:x≠0) (hy:y≠0)
  (h:p.ord x≠p.ord y):x+y≠0∧p.ord (x+y)=min (p.ord x) (p.ord y):=by
 rcases lt_or_gt_of_ne h with h|h
 ·rw[min_eq_left h.le]
  exact p.lt hx hy h
 ·rw[min_eq_right h.le,add_comm x y]
  exact p.lt hy hx h
theorem HTR {du:F}
  (hu:u≠0) (hdu:du≠0) (h1:p.ord u=1) (h0:p.ord du=0)
  (hg:g s u≠0) (hd:oA s u=0)
  (hf:g s u+u*g1 s u≠0):
  let l:=p.ord (du*((g s u+u*g1 s u)/(u*g s u)))
  (0≤l→2≤l)∧(4≤l→6≤l):=by
 dsimp only
 rw[p.mul hdu (div_ne_zero hf (mul_ne_zero hu hg)),h0,zero_add]
 by_cases hn:g1 s u=0
 ·rw[hn,mul_zero,add_zero,p.div hg (mul_ne_zero hu hg),p.mul hu hg,h1]
  omega
 obtain ⟨z,hz⟩:=Oer s u hd hn
 have zh:z≠0:=by
  intro hz0
  apply div_ne_zero hf (mul_ne_zero hu hg)
  simpa [hz0] using hz
 have pz:p.ord (z^4)=4*p.ord z:=by simpa using p.pow zh 4
 have diff:p.ord u≠p.ord (z^4):=by omega
 have hs:=p.distinct hu (pow_ne_zero 4 zh) diff
 rw[hz,p.div (pow_ne_zero 4 zh) (mul_ne_zero hu hs.1),p.mul hu hs.1,
  hs.2,pz,h1]
 exact Oeq (p.ord z) _ rfl
theorem Mwx {A:F}
  (ns:∀ z:F,z^2≠u) (hu:u≠0) (hA:A≠0)
  (h1:p.ord u=1) (h0:p.ord A=0) (hg:g s u≠0)
  (he:Bcm s u=0) (hd:oA s u≠0)
  (lower: -3≤p.ord (A^4*oA s u/(g s u)^2)):
  let b:=p.ord (u*g s u)
  let d:=p.ord (A^4*oA s u/(g s u)^2)
  (b%4=0→2≤d)∧(b%4=1→0≤d)∧(b%4=2→ -2≤d)∧
   (b%4=3→4≤d):=by
 obtain ⟨z,hz⟩:=G2E s u ns he
 have zh:z≠0:=by
  intro h
  apply hd
  rw[hz,h,zero_pow (by decide:8≠0)]
 have heq:p.ord (A^4*oA s u/(g s u)^2)=
   8*p.ord z-2*(p.ord (u*g s u)-1):=by
  rw[p.div (mul_ne_zero (pow_ne_zero 4 hA) hd) (pow_ne_zero 2 hg),
   p.mul (pow_ne_zero 4 hA) hd,p.pow hA,p.pow hg,hz,p.pow zh,p.mul hu hg,h1,h0]
  norm_num
 exact Rtm _ _ _ heq (by omega)
end
section
structure DQJ (F:Type*) [Field F] where
 dx:F→F
 add:∀ a b,dx (a+b)=dx a+dx b
 mul:∀ a b,dx (a*b)=dx a*b+a*dx b
 sq:∀ a,dx (a^2)=0
 div:∀ a b,b≠0→dx (a/b)=(dx a*b+a*dx b)/b^2
variable (d:DQJ F) (s:Coeff F) (u:F)
omit [CharP F 2] in
theorem DQJ.four (x:F):d.dx (x^4)=0:=by
 rw[show (4:ℕ)=2*2 by decide,pow_mul,d.sq]
omit [CharP F 2] in
theorem DQJ.eight (x:F):d.dx (x^8)=0:=by
 rw[show (8:ℕ)=4*2 by decide,pow_mul,d.sq]
omit [CharP F 2] in
theorem DQJ.three (x:F):d.dx (x^3)=x^2*d.dx x:=by
 rw[pow_succ,d.mul,d.sq,zero_mul,zero_add]
omit [CharP F 2] in
theorem DQJ.g_derivative:
  d.dx (g s u)=d.dx u*g1 s u:=by
 unfold g g1 c0 c1 c2 c3
 simp only[d.add,d.mul,d.three,d.sq,d.four,d.eight]
 ring
omit [CharP F 2] in
theorem DQJ.uCHh:
  d.dx (g4 s u)=d.dx u*g5 s u:=by
 unfold g4 g5
 simp only[d.add,d.mul,d.three,d.sq,d.eight]
 ring
omit [CharP F 2] in
theorem DQJ.normalized_log:
  d.dx (u*g s u)/(u*g s u)=
  d.dx u*((g s u+u*g1 s u)/(u*g s u)):=by
 rw[d.mul,d.g_derivative]
 ring
omit [CharP F 2] in
theorem DQJ.detect (hg:g s u≠0):
  d.dx (g4 s u/g s u)=d.dx u*Bcm s u/(g s u)^2:=by
 rw[d.div _ _ hg,d.uCHh,d.g_derivative]
 unfold Bcm
 ring
omit [CharP F 2] in
theorem DQJ.cleared_detector {A e:F} (hg:g s u≠0) (he:e≠0)
  (du:d.dx u=A/e^2) (dA:d.dx A=0):
  e^2*d.dx (A^7*(g4 s u/g s u))=
  A^8*Bcm s u/(g s u)^2:=by
 have ha:d.dx (A^7)=0:=by
  rw[show (7:ℕ)=3*2+1 by decide,pow_succ,pow_mul,d.mul,d.sq,dA]
  ring
 rw[d.mul,ha,zero_mul,zero_add,d.detect _ _ hg,du]
 field_simp
theorem Ro8 {A e ALm ANG Aye Dcm U₃:F} (he:e≠0)
  (h1:ALm=A/e^2*g1 s u)
  (h2:ANG=Dcm*g1 s u+(A/e^2)^2*g2 s u)
  (h3:Aye=U₃*g1 s u+(A/e^2)^3*g3 s u):
  A^4*oA s u=e^6*A*(g s u*Aye+ALm*ANG)+
   e^8*(U₃*g s u*ALm+Dcm*ALm^2):=by
 rw[h1,h2,h3]
 unfold oA
 have dup:∀ x:F,x+x=0:=fun x=>by
  rw[← two_mul,CharTwo.two_eq_zero,zero_mul]
 have h:e^6*A*(g s u*(U₃*g1 s u)+A/e^2*g1 s u*(Dcm*g1 s u))=
   e^8*(U₃*g s u*(A/e^2*g1 s u)+Dcm*(A/e^2*g1 s u)^2):=by
  field_simp
 rw[← h]
 have z:=dup (e^6*A*(g s u*(U₃*g1 s u)+A/e^2*g1 s u*(Dcm*g1 s u)))
 have eq:e^6*A*((A/e^2)^3*(g s u*g3 s u+g1 s u*g2 s u))=
   A^4*(g s u*g3 s u+g1 s u*g2 s u):=by
  field_simp
 linear_combination -z-eq
end
section
theorem Ro9 (s:Coeff F) (u:F)
  {A B C D e ALm ANG Aye x₄:F}
  (h1:e^2*ALm=A*g1 s u)
  (h2:e^4*ANG=e*B*g1 s u+A^2*g2 s u)
  (h3:e^6*Aye=e^2*C*g1 s u+A^3*g3 s u)
  (h4:e^8*x₄=e^3*D*g1 s u+e^2*B^2*g2 s u+
          e*A^2*B*g3 s u+A^4*g4 s u):
  A^7*g4 s u=
    A^3*e^8*x₄+A^2*e^7*B*Aye+A*e^6*B^2*ANG+
    e^5*(A^2*D+B^3+A*B*C)*ALm:=by
 linear_combination -A^3*h4-A^2*e*B*h3-A*e^2*B^2*h2 -
  e^3*(A^2*D+B^3+A*B*C)*h1-CharTwo.two_eq_zero (R:=F)*
  (A^5*e*B*g3 s u+A^3*e^2*B^2*g2 s u+
   A*e^3*(A^2*D+B^3+A*B*C)*g1 s u)
end
namespace AZk
variable (p:AZk F)
omit [CharP F 2]
def lb (x:F) (n:ℤ):=x=0∨n≤p.ord x
theorem lb.add {p:AZk F} {x y:F} {n:ℤ}
  (a:p.lb x n) (b:p.lb y n):p.lb (x+y) n:=by
 by_cases hx:x=0
 ·simpa only [hx,zero_add] using b
 by_cases hy:y=0
 ·simpa only [hy,add_zero] using a
 by_cases h:x+y=0
 ·exact Or.inl h
 exact Or.inr ((le_min (a.resolve_left hx) (b.resolve_left hy)).trans (p.add hx hy h))
theorem lb.mul {p:AZk F} {x y:F} {n m:ℤ}
  (a:p.lb x n) (b:p.lb y m):p.lb (x*y) (n+m):=by
 by_cases hx:x=0
 ·exact Or.inl (by rw[hx,zero_mul])
 by_cases hy:y=0
 ·exact Or.inl (by rw[hy,mul_zero])
 exact Or.inr (by rw[p.mul hx hy];exact add_le_add (a.resolve_left hx) (b.resolve_left hy))
theorem lb.weaken {p:AZk F} {x:F} {n m:ℤ} (a:p.lb x n) (le:m≤n):p.lb x m:=
 a.imp_right (le.trans ·)
def pair (u a b:F):F:=a^8+u^2*b^8
def block (u a b c d:F):F:=pair u a c+u*pair u b d
theorem Fl7 {u:F} (hu:u≠0) (h1:p.ord u=1) (a b:F)
  (hn:pair u a b≠0):
  p.ord (pair u a b) % 8=0∨p.ord (pair u a b) % 8=2:=by
 unfold pair at*
 by_cases ha:a=0
 ·rw[ha,zero_pow (by decide:8≠0),zero_add] at hn ⊢
  have hb:b≠0:=by intro h;simp[h] at hn
  rw[p.mul (pow_ne_zero 2 hu) (pow_ne_zero 8 hb),p.pow hu,p.pow hb,h1]
  omega
 by_cases hb:b=0
 ·rw[hb,zero_pow (by decide:8≠0),mul_zero,add_zero,p.pow ha]
  omega
 have xa:=p.pow ha 8
 have xb:p.ord (u^2*b^8)=2+8*p.ord b:=by
  rw[p.mul (pow_ne_zero 2 hu) (pow_ne_zero 8 hb),p.pow hu,p.pow hb,h1]
  norm_num
 have ex:=p.distinct (pow_ne_zero 8 ha) (mul_ne_zero (pow_ne_zero 2 hu) (pow_ne_zero 8 hb))
  (by omega)
 rw[ex.2]
 omega
theorem Fk4 {u:F} (hu:u≠0) (h1:p.ord u=1) (a b c d:F):
  let v:=block u a b c d
  (v=0∧pair u a c=0∧pair u b d=0)∨
  (v≠0∧p.ord v % 8≤3∧p.lb (pair u a c) (p.ord v)∧
    p.lb (pair u b d) (p.ord v-1)):=by
 dsimp only[block]
 by_cases he:pair u a c=0
 ·by_cases ho:pair u b d=0
  ·exact Or.inl ⟨by rw[he,ho,mul_zero,add_zero],he,ho⟩
  rw[he,zero_add]
  have hm:=p.Fl7 hu h1 _ _ ho
  have hw:=p.mul hu ho
  exact Or.inr ⟨mul_ne_zero hu ho,by omega,Or.inl rfl,Or.inr (by omega)⟩
 have hem:=p.Fl7 hu h1 _ _ he
 by_cases ho:pair u b d=0
 ·rw[ho,mul_zero,add_zero]
  exact Or.inr ⟨he,by omega,Or.inr (le_refl _),Or.inl rfl⟩
 have hom:=p.Fl7 hu h1 _ _ ho
 have hw:=p.mul hu ho
 have hs:=p.distinct he (mul_ne_zero hu ho) (by omega)
 exact Or.inr ⟨hs.1,by omega,Or.inr (by omega),Or.inr (by omega)⟩
end AZk
variable (p:AZk F) (s:Coeff F) (u:F)
omit [CharP F 2] in
theorem HTg:BU9 s u=AZk.block u s.a s.b s.c s.d:=by
 unfold BU9 AZk.block AZk.pair
 ring
omit [CharP F 2] in
theorem HSz:g4 s u=AZk.block u s.e s.h s.i s.j:=by
 unfold g4 AZk.block AZk.pair
 ring
theorem Jky (hu:u≠0) (h1:p.ord u=1)
  (he:Bcm s u≠0):
  let a:=p.ord (BU9 s u)
  let h:=p.ord (g4 s u)
  a%8≤3∧h%8≤3∧p.ord (g s u)=min a (4+h)∧
   a+h-1≤p.ord (Bcm s u):=by
 have hl:=p.Fk4 hu h1 s.a s.b s.c s.d
 have hh:=p.Fk4 hu h1 s.e s.h s.i s.j
 dsimp only at hl hh
 rw[← HTg s u] at hl
 rw[← HSz s u] at hh
 rw[G2D] at he ⊢
 rcases hl with ⟨hl,_,hlo⟩ | ⟨l,ml,_,ol⟩
 ·change Da8 s u=0 at hlo
  rw[hl,hlo,zero_mul,zero_mul,zero_add] at he
  contradiction
 rcases hh with ⟨hh,_,hho⟩ | ⟨h,mh,_,oh⟩
 ·change g5 s u=0 at hho
  rw[hh,hho,mul_zero,mul_zero,zero_add] at he
  contradiction
 have hp:=p.mul (pow_ne_zero 4 hu) h
 rw[p.pow hu,h1] at hp
 have hb:=p.distinct l (mul_ne_zero (pow_ne_zero 4 hu) h) (by omega)
 refine ⟨ml,mh,?_,?_⟩
 ·rw[HW6,hb.2,hp]
  norm_num
 have xl:p.lb (BU9 s u) (p.ord (BU9 s u)):=Or.inr (le_refl _)
 have xh:p.lb (g4 s u) (p.ord (g4 s u)):=Or.inr (le_refl _)
 have sum:p.lb (BU9 s u*g5 s u+Da8 s u*g4 s u)
   (p.ord (BU9 s u)+p.ord (g4 s u)-1):=
  ((xl.mul oh).weaken (by omega)).add ((ol.mul xh).weaken (by omega))
 exact sum.resolve_left he
theorem Mwu {A:F}
  (hu:u≠0) (hA:A≠0) (h1:p.ord u=1) (h0:p.ord A=0)
  (hg:g s u≠0) (he:Bcm s u≠0):
  let b:=p.ord (u*g s u)
  let d:=p.ord (A^8*Bcm s u/(g s u)^2)
  (b%4=0→ -4≤d)∧(b%4=1→0≤d)∧
  (b%4=2→ -2≤d)∧(b%4=3→ -2≤d):=by
 obtain ⟨ma,mh,hm,hb⟩:=Jky p s u hu h1 he
 obtain ⟨z,hz⟩:=Rtj s u
 have hn:z≠0:=by intro h;rw[hz,h,zero_pow (by decide:2≠0)] at he;contradiction
 have hE:=p.pow hn 2
 rw[← hz] at hE
 have hD:p.ord (A^8*Bcm s u/(g s u)^2)=2*(p.ord z-p.ord (g s u)):=by
  rw[p.div (mul_ne_zero (pow_ne_zero 8 hA) he) (pow_ne_zero 2 hg),
   p.mul (pow_ne_zero 8 hA) he,p.pow hA,p.pow hg,hE,h0]
  omega
 dsimp only
 rw[hD,p.mul hu hg,h1]
 apply Sle _ (p.ord (BU9 s u)) (4+p.ord (g4 s u)) _ ma
 all_goals omega
section
variable (p:AZk F) (s:Coeff F) (u:F)
theorem Rti:
  Bcm s u=AZk.pair u s.a s.c*g5 s u+
   Da8 s u*AZk.pair u s.e s.i:=by
 rw[G2D,HTg,HSz]
 unfold AZk.block
 change (AZk.pair u s.a s.c+u*Da8 s u)*g5 s u+
   Da8 s u*(AZk.pair u s.e s.i+u*g5 s u)=_
 linear_combination CharTwo.two_eq_zero (R:=F)*(u*Da8 s u*g5 s u)
theorem SlM (hu:u≠0):
  u*g s u+1=u*BU9 s u+
   u^5*AZk.block u s.e s.h s.i (s.j+u⁻¹):=by
 rw[HW6,HSz]
 unfold AZk.block AZk.pair
 rw[K4]
 field_simp;ring
theorem On6 (hu:u≠0) (h1:p.ord u=1)
  (he:Bcm s u≠0):
  p.ord (u*g s u+1)≤1+p.ord (BU9 s u):=by
 have hm:=(Jky p s u hu h1 he).1
 have hl:=p.Fk4 hu h1 s.a s.b s.c s.d
 dsimp only at hl
 rw[← HTg s u] at hl
 have hn:BU9 s u≠0:=by
  rcases hl with ⟨hl,_,hlo⟩ | ⟨l,_⟩
  ·change Da8 s u=0 at hlo
   rw[G2D,hl,hlo,zero_mul,zero_mul,zero_add] at he
   contradiction
  exact l
 have hp:=p.mul hu hn
 rw[SlM _ _ hu]
 have hh:=p.Fk4 hu h1 s.e s.h s.i (s.j+u⁻¹)
 dsimp only at hh
 rcases hh with ⟨h,_,_⟩ | ⟨h,mh,_⟩
 ·rw[h,mul_zero,add_zero,hp,h1]
 have hw:=p.mul (pow_ne_zero 5 hu) h
 rw[p.pow hu,h1] at hw
 have K7:=p.distinct (mul_ne_zero hu hn) (mul_ne_zero (pow_ne_zero 5 hu) h) (by omega)
 rw[K7.2,hp,h1]
 exact min_le_left _ _
theorem SSZ (hu:u≠0) (h1:p.ord u=1)
  (hg:g s u≠0) (he:Bcm s u≠0) (hf:p.ord (u*g s u)=0):
  let ν:=p.ord (u*g s u+1)
  (2≤ν→ -4≤p.ord (Bcm s u))∧(4≤ν→2≤p.ord (Bcm s u)):=by
 have hn:=On6 p s u hu h1 he
 have hb:=(Jky p s u hu h1 he).2.2.1
 rw[p.mul hu hg,h1] at hf
 have hl:=p.Fk4 hu h1 s.a s.b s.c s.d
 have hh:=p.Fk4 hu h1 s.e s.h s.i s.j
 dsimp only at hl hh
 rw[← HTg s u] at hl
 rw[← HSz s u] at hh
 rcases hl with ⟨hl,_,hlo⟩ | ⟨_,_,el,ol⟩
 ·change Da8 s u=0 at hlo
  rw[G2D,hl,hlo,zero_mul,zero_mul,zero_add] at he
  contradiction
 rcases hh with ⟨hh,_,hho⟩ | ⟨_,_,eh,oh⟩
 ·change g5 s u=0 at hho
  rw[G2D,hh,hho,mul_zero,mul_zero,zero_add] at he
  contradiction
 have K5:p.lb (AZk.pair u s.e s.i) 0:=by
  by_cases h:AZk.pair u s.e s.i=0
  ·exact Or.inl h
  have:=eh.resolve_left h
  have hx:=p.Fl7 hu h1 _ _ h
  exact Or.inr (by omega)
 have K6:p.lb (g5 s u) (-6):=oh.weaken (by omega)
 rw[Rti] at he ⊢
 constructor
 ·intro hn2
  have K8:p.lb (AZk.pair u s.a s.c) 2:=by
   by_cases h:AZk.pair u s.a s.c=0
   ·exact Or.inl h
   have:=el.resolve_left h
   have hx:=p.Fl7 hu h1 _ _ h
   exact Or.inr (by omega)
  have ACa:p.lb (AZk.pair u s.a s.c*g5 s u+Da8 s u*AZk.pair u s.e s.i) (-4):=
   ((K8.mul K6).weaken (by decide)).add ((ol.mul K5).weaken (by omega))
  exact ACa.resolve_left he
 ·intro hn4
  have K9:p.lb (AZk.pair u s.a s.c) 8:=by
   by_cases h:AZk.pair u s.a s.c=0
   ·exact Or.inl h
   have:=el.resolve_left h
   have hx:=p.Fl7 hu h1 _ _ h
   exact Or.inr (by omega)
  have ACa:p.lb (AZk.pair u s.a s.c*g5 s u+Da8 s u*AZk.pair u s.e s.i) 2:=
   ((K9.mul K6).weaken (by decide)).add ((ol.mul K5).weaken (by omega))
  exact ACa.resolve_left he
theorem ICt {A:F}
  (hu:u≠0) (hA:A≠0) (h1:p.ord u=1) (h0:p.ord A=0)
  (hg:g s u≠0) (he:Bcm s u≠0) (hf:p.ord (u*g s u)=0):
  let ν:=p.ord (u*g s u+1)
  let d:=p.ord (A^8*Bcm s u/(g s u)^2)
  (2≤ν→ -2≤d)∧(4≤ν→4≤d):=by
 have hn:=SSZ p s u hu h1 hg he hf
 rw[p.mul hu hg,h1] at hf
 dsimp only at hn ⊢
 rw[p.div (mul_ne_zero (pow_ne_zero 8 hA) he) (pow_ne_zero 2 hg),
  p.mul (pow_ne_zero 8 hA) he,p.pow hA,p.pow hg,h0]
 omega
end
end ProximityPrize.SubmissionBinaryLower.FifthJet
namespace ProximityPrize.SubmissionBinaryLower.FifthJet
set_option maxHeartbeats 1500000
open Polynomial
noncomputable section
section
structure AEP (F:Type*) [CommRing F] where
 d1:F→+F
 d2:F→+F
 d3:F→+F
 d4:F→+F
 m1:∀ a b,d1 (a*b)=a*d1 b+d1 a*b
 m2:∀ a b,d2 (a*b)=a*d2 b+d1 a*d1 b+d2 a*b
 m3:∀ a b,d3 (a*b)=a*d3 b+d1 a*d2 b+d2 a*d1 b+d3 a*b
 m4:∀ a b,d4 (a*b)=a*d4 b+d1 a*d3 b+d2 a*d2 b+d3 a*d1 b+d4 a*b
namespace AEP
variable {F:Type*} [CommRing F] [CharP F 2] (d:AEP F)
theorem sq1 (a:F):d.d1 (a^2)=0:=by
 rw[sq,d.m1,mul_comm a (d.d1 a),CharTwo.add_self_eq_zero]
theorem sq2 (a:F):d.d2 (a^2)=d.d1 a ^ 2:=by
 rw[sq,d.m2]
 linear_combination CharTwo.two_eq_zero (R:=F)*(a*d.d2 a)
theorem sq3 (a:F):d.d3 (a^2)=0:=by
 rw[sq,d.m3]
 linear_combination CharTwo.two_eq_zero (R:=F)*(a*d.d3 a+d.d1 a*d.d2 a)
theorem sq4 (a:F):d.d4 (a^2)=d.d2 a ^ 2:=by
 rw[sq,d.m4]
 linear_combination CharTwo.two_eq_zero (R:=F)*(a*d.d4 a+d.d1 a*d.d3 a)
theorem BSv (a:F):d.d1 (a^4)=0∧d.d2 (a^4)=0∧
  d.d3 (a^4)=0∧d.d4 (a^4)=d.d1 a ^ 4:=by
 rw[show (4:ℕ)=2*2 by decide]
 simp only[pow_mul,d.sq1,d.sq2,d.sq3,d.sq4,zero_pow (by decide:2≠0),and_self]
theorem D8s (a:F):d.d1 (a^8)=0∧d.d2 (a^8)=0∧
  d.d3 (a^8)=0∧d.d4 (a^8)=0:=by
 rw[show (8:ℕ)=4*2 by decide]
 simp only[pow_mul,d.sq1,d.sq2,d.sq3,d.sq4,(d.BSv a).1,(d.BSv a).2.1,zero_pow (by decide:2≠0),and_self]
theorem cu1 (a:F):d.d1 (a^3)=a^2*d.d1 a:=by
 rw[pow_succ,d.m1,d.sq1,zero_mul,add_zero]
theorem cu2 (a:F):d.d2 (a^3)=a^2*d.d2 a+d.d1 a^2*a:=by
 rw[pow_succ,d.m2,d.sq1,d.sq2,zero_mul,add_zero]
theorem cu3 (a:F):d.d3 (a^3)=a^2*d.d3 a+d.d1 a^3:=by
 rw[pow_succ,d.m3,d.sq1,d.sq2,d.sq3,zero_mul,add_zero,zero_mul,add_zero,pow_succ (d.d1 a) 2]
theorem cu4 (a:F):d.d4 (a^3)=a^2*d.d4 a+d.d1 a^2*d.d2 a+d.d2 a^2*a:=by
 rw[pow_succ,d.m4,d.sq1,d.sq2,d.sq3,d.sq4,zero_mul,add_zero,zero_mul,add_zero]
end AEP
end
namespace AEP
def polynomial (F:Type*) [Field F]:AEP F[X] where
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
theorem G2J (x:K):
  ∃ a b:R,φ b≠0∧x=φ a/(φ b)^8:=by
 obtain ⟨a,b,hb,e⟩:=IsFractionRing.div_surjective R x
 have hn:φ b≠0:=(_root_.map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr
  (nonZeroDivisors.ne_zero hb)
 refine ⟨a*b^7,b,hn,?_⟩
 rw[← e,map_mul,map_pow]
 field_simp
omit [CharP R 2] in
theorem ICA (D:R→+R) (ZI:∀ a b:R,D (a*b^8)=D a*b^8):
  ∃ f:K→+K,∀ a b:R,φ b≠0→f (φ a/(φ b)^8)=φ (D a)/(φ b)^8:=by
 choose p q hn he using G2J (R:=R) K
 let L:K→K:=fun x=>φ (D (p x))/(φ (q x))^8
 have hl (a b:R) (hb:φ b≠0):L (φ a/(φ b)^8)=φ (D a)/(φ b)^8:=by
  let x:=φ a/(φ b)^8
  have eq:p x*b^8=a*(q x)^8:=by
   apply IsFractionRing.injective R K
   rw[map_mul,map_mul,map_pow,map_pow]
   exact (div_eq_div_iff (pow_ne_zero 8 (hn x)) (pow_ne_zero 8 hb)).mp (he x).symm
  have deq:=congrArg D eq
  rw[ZI,ZI] at deq
  have h:=congrArg (algebraMap R K) deq
  rw[map_mul,map_mul,map_pow,map_pow] at h
  exact (div_eq_div_iff (pow_ne_zero 8 (hn x)) (pow_ne_zero 8 hb)).mpr h
 have hz:L 0=0:=by
  simpa using hl 0 1 (by simp)
 have ha (x y:K):L (x+y)=L x+L y:=by
  obtain ⟨a,b,hb,rfl⟩:=G2J (R:=R) K x
  obtain ⟨c,d,hd,rfl⟩:=G2J (R:=R) K y
  have hn':φ (b*d)≠0:=by rw[map_mul];exact mul_ne_zero hb hd
  have sum:φ a/(φ b)^8+φ c/(φ d)^8=φ (a*d^8+c*b^8)/(φ (b*d))^8:=by
   rw[map_add,map_mul,map_mul,map_mul,map_pow,map_pow,mul_pow]
   field_simp
  rw[hl a b hb,hl c d hd,sum,hl _ _ hn',map_add,ZI,ZI,map_add,
   map_mul,map_mul,map_mul,map_pow,map_pow,mul_pow]
  field_simp
 exact ⟨⟨⟨L,hz⟩,ha⟩,hl⟩
variable (d:AEP R)
omit [IsDomain R] in
theorem SBY (a b:R):d.d1 (a*b^8)=d.d1 a*b^8:=by
 obtain ⟨h1,h2,h3,h4⟩:=d.D8s b
 simp only[d.m1,h1,mul_zero,zero_add]
omit [IsDomain R] in
theorem SBZ (a b:R):d.d2 (a*b^8)=d.d2 a*b^8:=by
 obtain ⟨h1,h2,h3,h4⟩:=d.D8s b
 simp only[d.m2,h1,h2,mul_zero,add_zero,zero_add]
omit [IsDomain R] in
theorem SBa (a b:R):d.d3 (a*b^8)=d.d3 a*b^8:=by
 obtain ⟨h1,h2,h3,h4⟩:=d.D8s b
 simp only[d.m3,h1,h2,h3,mul_zero,add_zero,zero_add]
omit [IsDomain R] in
theorem SBb (a b:R):d.d4 (a*b^8)=d.d4 a*b^8:=by
 obtain ⟨h1,h2,h3,h4⟩:=d.D8s b
 simp only[d.m4,h1,h2,h3,h4,mul_zero,add_zero,zero_add]
theorem SCq:
  ∃ h:AEP K,∀ a b:R,φ b≠0→
   h.d1 (φ a/(φ b)^8)=φ (d.d1 a)/(φ b)^8∧
   h.d2 (φ a/(φ b)^8)=φ (d.d2 a)/(φ b)^8∧
   h.d3 (φ a/(φ b)^8)=φ (d.d3 a)/(φ b)^8∧
   h.d4 (φ a/(φ b)^8)=φ (d.d4 a)/(φ b)^8:=by
 obtain ⟨f1,h1⟩:=ICA K d.d1 d.SBY
 obtain ⟨f2,h2⟩:=ICA K d.d2 d.SBZ
 obtain ⟨f3,h3⟩:=ICA K d.d3 d.SBa
 obtain ⟨f4,h4⟩:=ICA K d.d4 d.SBb
 refine ⟨⟨f1,f2,f3,f4,?_,?_,?_,?_⟩,fun a b hb=>⟨h1 a b hb,h2 a b hb,h3 a b hb,h4 a b hb⟩⟩
 all_goals
  intro x y
  obtain ⟨a,b,hb,rfl⟩:=G2J (R:=R) K x
  obtain ⟨c,e,he,rfl⟩:=G2J (R:=R) K y
  have hn:φ (b*e)≠0:=by rw[map_mul];exact mul_ne_zero hb he
  have mul:φ a/(φ b)^8*(φ c/(φ e)^8)=φ (a*c)/(φ (b*e))^8:=by
   rw[map_mul,map_mul,mul_pow,div_mul_div_comm]
  rw[mul]
 ·rw[h1 _ _ hn]
  simp only[d.m1,h1 a b hb,h1 c e he,map_add,map_mul,mul_pow]
  field_simp
 ·rw[h2 _ _ hn]
  simp only[d.m2,h1 a b hb,h1 c e he,h2 a b hb,h2 c e he,map_add,map_mul,mul_pow]
  field_simp
 ·rw[h3 _ _ hn]
  simp only[d.m3,h1 a b hb,h1 c e he,h2 a b hb,h2 c e he,h3 a b hb,h3 c e he,map_add,map_mul,mul_pow]
  field_simp
 ·rw[h4 _ _ hn]
  simp only[d.m4,h1 a b hb,h1 c e he,h2 a b hb,h2 c e he,h3 a b hb,h3 c e he,h4 a b hb,h4 c e he,map_add,map_mul,mul_pow]
  field_simp
end AEP
end
end ProximityPrize.SubmissionBinaryLower.FifthJet
namespace ProximityPrize.SubmissionBinaryLower.FifthJet
set_option maxHeartbeats 1500000
section
variable {F:Type*} [Field F] [CharP F 2] (d:AEP F) (s:Coeff F) (u:F)
namespace AEP
theorem chain:
  d.d1 (g s u)=d.d1 u*g1 s u∧
  d.d2 (g s u)=d.d2 u*g1 s u+d.d1 u^2*g2 s u∧
  d.d3 (g s u)=d.d3 u*g1 s u+d.d1 u^3*g3 s u∧
  d.d4 (g s u)=d.d4 u*g1 s u+d.d2 u^2*g2 s u+
          d.d1 u^2*d.d2 u*g3 s u+d.d1 u^4*g4 s u:=by
 have ZI (a b:F):
   d.d1 (a^8+u^4*b^8)=0∧d.d2 (a^8+u^4*b^8)=0∧
   d.d3 (a^8+u^4*b^8)=0∧d.d4 (a^8+u^4*b^8)=d.d1 u^4*b^8:=by
  obtain ⟨a1,a2,a3,a4⟩:=d.D8s a
  obtain ⟨b1,b2,b3,b4⟩:=d.D8s b
  obtain ⟨u1,u2,u3,u4⟩:=d.BSv u
  simp only[map_add,d.m1,d.m2,d.m3,d.m4,a1,a2,a3,a4,b1,b2,b3,b4,u1,u2,u3,u4,
   zero_mul,mul_zero,add_zero,zero_add,and_self]
 obtain ⟨a1,a2,a3,a4⟩:=ZI s.a s.e
 obtain ⟨b1,b2,b3,b4⟩:=ZI s.b s.h
 obtain ⟨c1',c2',c3',c4'⟩:=ZI s.c s.i
 obtain ⟨d1',d2',d3',d4'⟩:=ZI s.d s.j
 unfold g g1 g2 g3 g4 c0 c1 c2 c3
 simp only[map_add,d.m1,d.m2,d.m3,d.m4,d.cu1,d.cu2,d.cu3,d.cu4,d.sq1,d.sq2,d.sq3,d.sq4,
  a1,a2,a3,a4,b1,b2,b3,b4,c1',c2',c3',c4',d1',d2',d3',d4',zero_mul,mul_zero,add_zero,zero_add]
 exact ⟨by ring,by ring,by ring,by ring⟩
end AEP
end
namespace AZk
variable {F:Type*} [Field F] (p:AZk F)
def FEh (x:F) (m:ℤ):=x≠0→p.ord x % m=0
theorem node {x y u:F} {m n:ℤ} {k:ℕ} (hu:u≠0)
  (huv:p.ord u=1∨p.ord u= -1)
  (hk:k=1∨k=2∨k=4) (hm:m=(k:ℤ))
  (hx:p.FEh x (2*m)) (hy:p.FEh y (2*m)):
  p.FEh (x+u^k*y) m∧
  (p.lb (x+u^k*y) n→p.lb x n∧p.lb y (n-m*p.ord u)):=by
 unfold FEh lb at*
 subst m
 have hn:=pow_ne_zero k hu
 by_cases z:y=0
 ·rw[z,mul_zero,add_zero]
  constructor
  ·intro h
   specialize hx h
   rcases hk with rfl|rfl|rfl<;>omega
  ·exact fun h=>⟨h,Or.inl rfl⟩
 have Kj:=hy z
 have hmul:=p.mul hn z
 rw[p.pow hu] at hmul
 by_cases t:x=0
 ·rw[t,zero_add]
  refine ⟨fun _=>?_,fun h=>⟨Or.inl rfl,Or.inr ?_⟩⟩
  ·rcases hk with rfl|rfl|rfl<;>omega
  ·have h':=h.resolve_left (mul_ne_zero hn z)
   omega
 specialize hx t
 have diff:p.ord x≠p.ord (u^k*y):=by
  rcases hk with rfl|rfl|rfl<;>omega
 have res:=p.distinct t (mul_ne_zero hn z) diff
 constructor
 ·intro _
  rw[res.2]
  rcases hk with rfl|rfl|rfl<;>omega
 ·intro h
  have low:=h.resolve_left res.1
  rw[res.2] at low
  exact ⟨Or.inr (by omega),Or.inr (by omega)⟩
theorem IBS (x:F):p.FEh (x^8) 8:=by
 intro hn
 have hx:x≠0:=by intro h;simp[h] at hn
 rw[p.pow hx]
 omega
theorem u1s (u:F) (hu:u≠0)
  (huv:p.ord u=1∨p.ord u= -1) (a b:F) (n:ℤ):
  p.FEh (a^8+u^4*b^8) 4∧
  (p.lb (a^8+u^4*b^8) n→p.lb (a^8) n∧p.lb (b^8) (n-4*p.ord u)):=by
 exact p.node (k:=4) (m:=4) hu huv (Or.inr (Or.inr rfl)) (by decide)
  (p.IBS a) (p.IBS b)
theorem uqY (s:Coeff F) (u:F) (hu:u≠0)
  (huv:p.ord u=1∨p.ord u= -1) (n:ℤ) (hg:p.lb (g s u) n):
  p.lb (s.a^8) n∧p.lb (s.b^8) (n-p.ord u)∧
  p.lb (s.c^8) (n-2*p.ord u)∧p.lb (s.d^8) (n-3*p.ord u)∧
  p.lb (s.e^8) (n-4*p.ord u)∧p.lb (s.h^8) (n-5*p.ord u)∧
  p.lb (s.i^8) (n-6*p.ord u)∧p.lb (s.j^8) (n-7*p.ord u):=by
 have a:=(p.u1s u hu huv s.a s.e n).1
 have b:=(p.u1s u hu huv s.b s.h n).1
 have c:=(p.u1s u hu huv s.c s.i n).1
 have d:=(p.u1s u hu huv s.d s.j n).1
 have ac:=p.node (k:=2) (m:=2) (n:=n) hu huv (Or.inr (Or.inl rfl)) (by decide) a c
 have bd:=p.node (k:=2) (m:=2) (n:=n-p.ord u) hu huv (Or.inr (Or.inl rfl)) (by decide) b d
 have all:=p.node (k:=1) (m:=1) (n:=n) hu huv (Or.inl rfl) (by decide) ac.1 bd.1
 have hg':g s u=(c0 s u+u^2*c2 s u)+u^1*(c1 s u+u^2*c3 s u):=by
  unfold g
  ring
 rw[hg'] at hg
 obtain ⟨ea,ob⟩:=all.2 hg
 obtain ⟨aa,cc⟩:=ac.2 ea
 obtain ⟨bb,dd⟩:=bd.2 (ob.weaken (by omega))
 obtain ⟨a1,e1⟩:=(p.u1s u hu huv s.a s.e _).2 aa
 obtain ⟨b1,h1⟩:=(p.u1s u hu huv s.b s.h _).2 bb
 obtain ⟨c1',i1⟩:=(p.u1s u hu huv s.c s.i _).2 cc
 obtain ⟨d1,j1⟩:=(p.u1s u hu huv s.d s.j _).2 dd
 exact ⟨a1,b1,c1',d1.weaken (by omega),e1,h1.weaken (by omega),
  i1.weaken (by omega),j1.weaken (by omega)⟩
theorem Aze {u:F} (hu:u≠0) (k:ℕ):
  p.lb (u^k) ((k:ℤ)*p.ord u):=Or.inr ((p.pow hu k).symm.le)
theorem Rog (s:Coeff F) (u:F) (hu:u≠0) (n:ℤ)
  (b:p.lb (s.b^8) (n-p.ord u))
  (c:p.lb (s.c^8) (n-2*p.ord u)) (d:p.lb (s.d^8) (n-3*p.ord u))
  (e:p.lb (s.e^8) (n-4*p.ord u)) (h:p.lb (s.h^8) (n-5*p.ord u))
  (i:p.lb (s.i^8) (n-6*p.ord u)) (j:p.lb (s.j^8) (n-7*p.ord u)):
  p.lb (g1 s u) (n-p.ord u)∧p.lb (g2 s u) (n-2*p.ord u)∧
  p.lb (g3 s u) (n-3*p.ord u)∧p.lb (g4 s u) (n-4*p.ord u):=by
 have hu1:p.lb u (p.ord u):=Or.inr (le_refl _)
 have hu2:=p.Aze hu 2
 have hu3:=p.Aze hu 3
 have K2:=p.Aze hu 4
 have bh:p.lb (c1 s u) (n-p.ord u):=b.add ((K2.mul h).weaken (by omega))
 have ci:p.lb (c2 s u) (n-2*p.ord u):=c.add ((K2.mul i).weaken (by omega))
 have dj:p.lb (c3 s u) (n-3*p.ord u):=d.add ((K2.mul j).weaken (by omega))
 exact ⟨bh.add ((hu2.mul dj).weaken (by omega)),ci.add ((hu1.mul dj).weaken (by omega)),
  dj,((e.add ((hu1.mul h).weaken (by omega))).add
   ((hu2.mul i).weaken (by omega))).add ((hu3.mul j).weaken (by omega))⟩
theorem u8U (x:F) (n:ℤ) (low: -7≤n) (h:p.lb (x^8) n):
  p.lb (x^8) 0:=by
 by_cases z:x^8=0
 ·exact Or.inl z
 have hd:=p.IBS x z
 have hn:=h.resolve_left z
 exact Or.inr (by omega)
theorem Sil (s:Coeff F) (u:F) (hu:u≠0) (h1:p.ord u=1)
  (hg:p.lb (g s u) 0):
  p.lb (g1 s u) 0∧p.lb (g2 s u) 0∧p.lb (g3 s u) 0∧p.lb (g4 s u) 0:=by
 obtain ⟨_,b,c,d,e,h,i,j⟩:=p.uqY s u hu (Or.inl h1) 0 hg
 have hu1:p.lb u 0:=Or.inr (by omega)
 have hu2:=(p.Aze hu 2).weaken (m:=0) (by omega)
 have hu3:=(p.Aze hu 3).weaken (m:=0) (by omega)
 have K2:=(p.Aze hu 4).weaken (m:=0) (by omega)
 have hb:=p.u8U _ _ (by omega) b
 have hc:=p.u8U _ _ (by omega) c
 have hd:=p.u8U _ _ (by omega) d
 have he:=p.u8U _ _ (by omega) e
 have hh:=p.u8U _ _ (by omega) h
 have hi:=p.u8U _ _ (by omega) i
 have hj:=p.u8U _ _ (by omega) j
 have bh:p.lb (c1 s u) 0:=hb.add ((K2.mul hh).weaken (by decide))
 have ci:p.lb (c2 s u) 0:=hc.add ((K2.mul hi).weaken (by decide))
 have dj:p.lb (c3 s u) 0:=hd.add ((K2.mul hj).weaken (by decide))
 exact ⟨bh.add ((hu2.mul dj).weaken (by decide)),ci.add ((hu1.mul dj).weaken (by decide)),
  dj,((he.add ((hu1.mul hh).weaken (by decide))).add
   ((hu2.mul hi).weaken (by decide))).add ((hu3.mul hj).weaken (by decide))⟩
end AZk
section
variable {F:Type*} [Field F] [CharP F 2]
structure B85 (d:AEP F) (t:F):Prop where
 d1:d.d1 t=1
 d2:d.d2 t=0
 d3:d.d3 t=0
 d4:d.d4 t=0
 split:∀ x:F,∃ a b:F,x=a^2+t*b^2
namespace AZk
variable (p:AZk F) (d:AEP F)
theorem Brb {t:F} (hc:B85 d t) (ht:t≠0)
  (htv:p.ord t=1∨p.ord t= -1) (x:F) (n:ℤ)
  (h:p.lb x n):
  p.lb (d.d1 x) (n-p.ord t)∧p.lb (d.d2 x) (n-2*p.ord t)∧
  p.lb (d.d3 x) (n-3*p.ord t)∧p.lb (d.d4 x) (n-4*p.ord t):=by
 obtain ⟨s,rfl⟩:=u1z hc.split x
 obtain ⟨_,b,c,g',e,h',i,j⟩:=p.uqY s t ht htv n h
 obtain ⟨q1,q2,q3,q4⟩:=d.chain s t
 rw[q1,q2,q3,q4,hc.d1,hc.d2,hc.d3,hc.d4]
 simp only[one_pow,one_mul,zero_pow (by decide:2≠0),zero_mul,mul_zero,zero_add]
 exact p.Rog s t ht n b c g' e h' i j
theorem umY {t:F} (hc:B85 d t) (ht:t≠0)
  (htv:p.ord t=1) (x:F) (h:p.lb x 0):
  p.lb (d.d1 x) 0∧p.lb (d.d2 x) 0∧p.lb (d.d3 x) 0∧p.lb (d.d4 x) 0:=by
 obtain ⟨s,rfl⟩:=u1z hc.split x
 obtain ⟨q1,q2,q3,q4⟩:=d.chain s t
 rw[q1,q2,q3,q4,hc.d1,hc.d2,hc.d3,hc.d4]
 simp only[one_pow,one_mul,zero_pow (by decide:2≠0),zero_mul,mul_zero,zero_add]
 exact p.Sil s t ht htv h
end AZk
def Bzm (d:AEP F) (J e:F):F:=
  e*(e*d.d2 J+J*d.d2 e)+d.d1 e*(e*d.d1 J+J*d.d1 e)
def CUH (d:AEP F) (J e:F):F:=
  e^2*(e*d.d3 J+J*d.d3 e)+e*d.d2 e*(e*d.d1 J+J*d.d1 e)+
   d.d1 e*Bzm d J e
def DAS (d:AEP F) (J e:F):F:=
  e^3*(e*d.d4 J+J*d.d4 e)+e^2*d.d3 e*(e*d.d1 J+J*d.d1 e)+
   e*d.d2 e*Bzm d J e+d.d1 e*CUH d J e
theorem uzI (d:AEP F) (J e u:F) (hu:e*u=J):
  e^2*d.d1 u=e*d.d1 J+J*d.d1 e∧
  e^3*d.d2 u=Bzm d J e∧e^4*d.d3 u=CUH d J e∧
   e^5*d.d4 u=DAS d J e:=by
 subst J
 have a:e^2*d.d1 u=e*d.d1 (e*u)+e*u*d.d1 e:=by
  rw[d.m1]
  linear_combination -CharTwo.two_eq_zero (R:=F)*(e*u*d.d1 e)
 have b:e^3*d.d2 u=Bzm d (e*u) e:=by
  unfold Bzm
  rw[←a,d.m2]
  linear_combination -CharTwo.two_eq_zero (R:=F)*(e^2*u*d.d2 e+e^2*d.d1 e*d.d1 u)
 have c:e^4*d.d3 u=CUH d (e*u) e:=by
  unfold CUH
  rw[←a,←b,d.m3]
  linear_combination -CharTwo.two_eq_zero (R:=F)*
   (e^3*u*d.d3 e+e^3*d.d2 e*d.d1 u+e^3*d.d1 e*d.d2 u)
 refine ⟨a,b,c,?_⟩
 unfold DAS
 rw[←a,←b,←c,d.m4]
 linear_combination -CharTwo.two_eq_zero (R:=F)*
  (e^4*u*d.d4 e+e^4*d.d3 e*d.d1 u+e^4*d.d2 e*d.d2 u+e^4*d.d1 e*d.d3 u)
theorem SF2 (d:AEP F) (J e u:F) (hu:e*u=J) (s:Coeff F):
  let A:=e*d.d1 J+J*d.d1 e
  let B:=Bzm d J e
  let C:=CUH d J e
  let D:=DAS d J e
  let f:=g s u
  A^7*g4 s u=
    A^3*e^8*d.d4 f+A^2*e^7*B*d.d3 f+A*e^6*B^2*d.d2 f+
    e^5*(A^2*D+B^3+A*B*C)*d.d1 f:=by
 dsimp only
 obtain ⟨a,b,c,r⟩:=uzI d J e u hu
 obtain ⟨x1,x2,x3,x4⟩:=d.chain s u
 apply Ro9
 ·rw[←a,x1];ring
 ·rw[←a,←b,x2];ring
 ·rw[←a,←c,x3];ring
 ·rw[←a,←b,←r,x4];ring
theorem Rtl (d:AEP F) (J e u:F) (hu:e*u=J) (he:e≠0) (s:Coeff F):
  let A:=e*d.d1 J+J*d.d1 e
  let B:=Bzm d J e
  let C:=CUH d J e
  let f:=g s u
  A^4*oA s u=e^6*A*(f*d.d3 f+d.d1 f*d.d2 f)+
   (e^4*C*f*d.d1 f+e^5*B*(d.d1 f)^2):=by
 dsimp only
 obtain ⟨a,b,c,_⟩:=uzI d J e u hu
 obtain ⟨x1,x2,x3,_⟩:=d.chain s u
 have eq:d.d1 u=(e*d.d1 J+J*d.d1 e)/e^2:=by rw[←a];field_simp
 rw[eq] at x1 x2 x3
 rw[Ro8 s u he x1 x2 x3,←b,←c]
 ring
end
namespace AZk
variable {F:Type*} [Field F] [CharP F 2]
variable (p:AZk F) (d:AEP F)
omit [CharP F 2] in
theorem lb.AEK {p:AZk F} {x:F} {m:ℤ} (h:p.lb x m) (k:ℕ) (hk:k≠0):
  p.lb (x^k) (k*m):=by
 by_cases hn:x=0
 ·exact Or.inl (by rw[hn,zero_pow hk])
 exact Or.inr (by rw[p.pow hn];exact mul_le_mul_of_nonneg_left (h.resolve_left hn) (by positivity))
omit [CharP F 2] in
theorem DZs {J e:F} {P t:ℤ}
  (ht:p.lb e t) (h1:p.lb (d.d1 e) t) (h2:p.lb (d.d2 e) t) (h3:p.lb (d.d3 e) t)
  (a:p.lb (e*d.d1 J+J*d.d1 e) P) (b:p.lb (e*d.d2 J+J*d.d2 e) P)
  (c:p.lb (e*d.d3 J+J*d.d3 e) P) (f:p.lb (e*d.d4 J+J*d.d4 e) P):
  p.lb (Bzm d J e) (P+t)∧p.lb (CUH d J e) (P+2*t)∧p.lb (DAS d J e) (P+3*t):=by
 have B:p.lb (Bzm d J e) (P+t):=
  ((ht.mul b).weaken (by omega)).add ((h1.mul a).weaken (by omega))
 have C:p.lb (CUH d J e) (P+2*t):=
  ((((ht.AEK 2 (by decide)).mul c).weaken (by omega)).add
   (((ht.mul h2).mul a).weaken (by omega))).add ((h1.mul B).weaken (by omega))
 exact ⟨B,C,(((((ht.AEK 3 (by decide)).mul f).weaken (by omega)).add
   ((((ht.AEK 2 (by decide)).mul h3).mul a).weaken (by omega))).add
   (((ht.mul h2).mul B).weaken (by omega))).add ((h1.mul C).weaken (by omega))⟩
theorem GTb (s:Coeff F) (J e u:F) (hu:e*u=J)
  {a b c r t LG AyX Lc Ata k:ℤ}
  (ha:p.lb (e*d.d1 J+J*d.d1 e) a) (hb:p.lb (Bzm d J e) b)
  (hc:p.lb (CUH d J e) c) (hr:p.lb (DAS d J e) r) (ht:p.lb e t)
  (h1:p.lb (d.d1 (g s u)) LG) (h2:p.lb (d.d2 (g s u)) AyX)
  (h3:p.lb (d.d3 (g s u)) Lc) (h4:p.lb (d.d4 (g s u)) Ata)
  (Kw:k≤3*a+8*t+Ata∧k≤2*a+7*t+b+Lc∧k≤a+6*t+2*b+AyX∧
    k≤5*t+2*a+r+LG∧k≤5*t+3*b+LG∧k≤5*t+a+b+c+LG):
  p.lb ((e*d.d1 J+J*d.d1 e)^7*g4 s u) k:=by
 rw[SF2 d J e u hu]
 have low:p.lb ((e*d.d1 J+J*d.d1 e)^2*DAS d J e+(Bzm d J e)^3+
   (e*d.d1 J+J*d.d1 e)*Bzm d J e*CUH d J e) (k-5*t-LG):=
  ((((ha.AEK 2 (by decide)).mul hr).weaken (by omega)).add
   ((hb.AEK 3 (by decide)).weaken (by omega))).add (((ha.mul hb).mul hc).weaken (by omega))
 refine lb.add (lb.add (lb.add ?_ ?_) ?_) ?_
 ·exact ((((ha.AEK 3 (by decide)).mul (ht.AEK 8 (by decide))).mul h4).weaken (by omega))
 ·exact (((((ha.AEK 2 (by decide)).mul (ht.AEK 7 (by decide))).mul hb).mul h3).weaken (by omega))
 ·exact ((((ha.mul (ht.AEK 6 (by decide))).mul (hb.AEK 2 (by decide))).mul h2).weaken (by omega))
 ·exact ((((ht.AEK 5 (by decide)).mul low).mul h1).weaken (by omega))
theorem Jkz (s:Coeff F) (J e u:F) (hu:e*u=J) (he:e≠0)
  {a b c t n LG AyX Lc k:ℤ}
  (ha:p.lb (e*d.d1 J+J*d.d1 e) a) (hb:p.lb (Bzm d J e) b)
  (hc:p.lb (CUH d J e) c) (ht:p.lb e t)
  (hg:p.lb (g s u) n) (h1:p.lb (d.d1 (g s u)) LG)
  (h2:p.lb (d.d2 (g s u)) AyX) (h3:p.lb (d.d3 (g s u)) Lc)
  (Kw:k≤6*t+a+n+Lc∧k≤6*t+a+LG+AyX∧k≤4*t+c+n+LG∧k≤5*t+b+2*LG):
  p.lb ((e*d.d1 J+J*d.d1 e)^4*oA s u) k:=by
 rw[Rtl d J e u hu he]
 have low:p.lb (g s u*d.d3 (g s u)+d.d1 (g s u)*d.d2 (g s u)) (k-6*t-a):=
  ((hg.mul h3).weaken (by omega)).add ((h1.mul h2).weaken (by omega))
 refine lb.add ?_ (lb.add ?_ ?_)
 ·exact ((((ht.AEK 6 (by decide)).mul ha).mul low).weaken (by omega))
 ·exact (((((ht.AEK 4 (by decide)).mul hc).mul hg).mul h1).weaken (by omega))
 ·exact ((((ht.AEK 5 (by decide)).mul hb).mul (h1.AEK 2 (by decide))).weaken (by omega))
end AZk
section
variable {F:Type*} [Field F] [CharP F 2]
namespace AEP
variable (d:AEP F)
def rules:DQJ F where
 dx:=d.d1
 add:=map_add _
 mul:=fun a b=>by rw[d.m1,add_comm]
 sq:=d.sq1
 div:=fun a b hb=>by
  have h:=d.m1 (a/b) b
  rw[div_mul_cancel₀ _ hb] at h
  apply (eq_div_iff (pow_ne_zero 2 hb)).mpr
  rw[h]
  have eq:a/b*d.d1 b*b=a*d.d1 b:=by field_simp
  linear_combination -eq-CharTwo.two_eq_zero (R:=F)*(a*d.d1 b)
theorem IDa {t:F} (hc:B85 d t) (x:F):d.d1 (d.d1 x)=0:=by
 obtain ⟨a,b,rfl⟩:=hc.split x
 rw[map_add,d.sq1,d.m1,d.sq1,hc.d1,mul_zero,one_mul,zero_add,zero_add,d.sq1]
theorem normalized {t:F} (hc:B85 d t) (J e u:F) (hu:e*u=J)
  (he:e≠0) (s:Coeff F) (hg:g s u≠0):
  let A:=e*d.d1 J+J*d.d1 e
  e^2*d.d1 ((A^7*g4 s u)/g s u)=A^8*Bcm s u/(g s u)^2:=by
 have du:d.d1 u=(e*d.d1 J+J*d.d1 e)/e^2:=by
  rw[← (uzI d J e u hu).1]
  field_simp
 have da:d.d1 (e*d.d1 J+J*d.d1 e)=0:=by
  have eq:e*d.d1 J+J*d.d1 e=d.d1 (e*J):=by rw[d.m1,mul_comm (d.d1 e)]
  rw[eq,d.IDa hc]
 dsimp only
 rw[mul_div_assoc]
 exact d.rules.cleared_detector s u hg he du da
end AEP
namespace AZk
variable (p:AZk F) (d:AEP F)
omit [CharP F 2] in
theorem lb.div {p:AZk F} {x y:F} {m:ℤ} (h:p.lb x m) (hy:y≠0):
  p.lb (x/y) (m-p.ord y):=by
 by_cases hx:x=0
 ·exact Or.inl (by rw[hx,zero_div])
 right
 rw[p.div hx hy]
 have:=h.resolve_left hx
 omega
theorem SKK {t:F} (hc:B85 d t) (ht:t≠0)
  (htv:p.ord t= -1) (s:Coeff F) (J e u:F) (hu:e*u=J)
  (he:e≠0) (hg:g s u≠0) {P z:ℤ} (hz:2*z≤P)
  (den:p.lb e (-z))
  (a:p.lb (e*d.d1 J+J*d.d1 e) (-P)) (b:p.lb (e*d.d2 J+J*d.d2 e) (-P))
  (c:p.lb (e*d.d3 J+J*d.d3 e) (-P)) (r:p.lb (e*d.d4 J+J*d.d4 e) (-P)):
  let A:=e*d.d1 J+J*d.d1 e
  p.lb (A^8*Bcm s u/(g s u)^2) (-(8*P))∧
  p.lb (A^4*oA s u/(g s u)^2) (-(4*P)):=by
 obtain ⟨e1,e2,e3,_⟩:=p.Brb d hc ht (Or.inr htv) e (-z) den
 obtain ⟨B,C,D⟩:=p.DZs d den (e1.weaken (by omega)) (e2.weaken (by omega))
  (e3.weaken (by omega)) a b c r
 have g0:p.lb (g s u) (p.ord (g s u)):=Or.inr (le_refl _)
 obtain ⟨g1',g2',g3',g4'⟩:=p.Brb d hc ht (Or.inr htv) _ _ g0
 dsimp only
 constructor
 ·rw[← d.normalized hc J e u hu he s hg]
  have n:=p.GTb d s J e u hu a B C D den g1' g2' g3' g4'
   (k:=p.ord (g s u)-7*P) (by omega)
  have j1:=(p.Brb d hc ht (Or.inr htv) _ _ (n.div hg)).1
  exact ((den.AEK 2 (by decide)).mul j1).weaken (by omega)
 ·have m:=p.Jkz d s J e u hu he a B C den g0 g1' g2' g3'
   (k:=2*p.ord (g s u)-4*P) (by omega)
  exact (m.div (pow_ne_zero 2 hg)).weaken (by rw[p.pow hg];omega)
theorem Oeo {t:F} (hc:B85 d t) (ht:t≠0)
  (htv:p.ord t=1) (s:Coeff F) (J e u:F) (hu:e*u=J)
  (he:e≠0) (hg:g s u≠0) {a z:ℤ} (ha:0≤a) (hz:0≤z)
  (den:p.lb e z)
  (A0:p.lb (e*d.d1 J+J*d.d1 e) a) (B:p.lb (Bzm d J e) 0)
  (C:p.lb (CUH d J e) 0) (D:p.lb (DAS d J e) 0):
  let A:=e*d.d1 J+J*d.d1 e
  let x:=A^8*Bcm s u/(g s u)^2
  let y:=A^4*oA s u/(g s u)^2
  p.lb x (-4)∧p.lb y (-3)∧(1≤a→p.lb x (-2))∧
  (1≤z→p.lb x 0∧p.lb y 0)∧
  (p.ord (g s u)=0→p.lb x 0∧p.lb y 0)∧
  (1≤p.ord (g s u)→p.ord (g s u)≤2→p.lb x (-2)):=by
 let A:=e*d.d1 J+J*d.d1 e
 let f:=g s u
 let X:=A^8*Bcm s u/f^2
 let Y:=A^4*oA s u/f^2
 have g0:p.lb f (p.ord f):=Or.inr (le_refl _)
 obtain ⟨h1,h2,h3,h4⟩:=p.Brb d hc ht (Or.inl htv) _ _ g0
 have lift (k:ℤ) (even:k%2=0) (q:p.lb (A^7*g4 s u/f) (k-2*z)):p.lb X k:=by
  have low:=(p.Brb d hc ht (Or.inl htv) _ _ q).1
  have rx:X=e^2*d.d1 (A^7*g4 s u/f):=(d.normalized hc J e u hu he s hg).symm
  rw[rx]
  by_cases zero:d.d1 (A^7*g4 s u/f)=0
  ·exact Or.inl (by rw[zero,mul_zero])
  have ev:p.ord (d.d1 (A^7*g4 s u/f)) % 2=0:=by
   obtain ⟨a',b',repr⟩:=hc.split (A^7*g4 s u/f)
   have dd:d.d1 (A^7*g4 s u/f)=b'^2:=by
    rw[repr,map_add,d.sq1,d.m1,d.sq1,hc.d1,mul_zero,one_mul,zero_add,zero_add]
   have bn:b'≠0:=fun h=>zero (by rw[dd,h,zero_pow (by decide:2≠0)])
   rw[dd,p.pow bn]
   omega
  have:=low.resolve_left zero
  exact Or.inr (by rw[p.mul (pow_ne_zero 2 he) zero,p.pow he];have:=den.resolve_left he;omega)
 have xbound (k:ℤ) (even:k%2=0)
   (Kw:k≤3*a+10*z-4∧k≤2*a+9*z-3∧k≤a+8*z-2∧k≤7*z-1):p.lb X k:=by
  apply lift k even
  have n:=p.GTb d s J e u hu A0 B C D den h1 h2 h3 h4 (k:=k-2*z+p.ord f) (by omega)
  exact (n.div hg).weaken (by unfold f;omega)
 have HbC (k:ℤ) (Kw:k≤6*z+a-3∧k≤4*z-1∧k≤5*z-2):p.lb Y k:=by
  have n:=p.Jkz d s J e u hu he A0 B C den g0 h1 h2 h3
   (k:=k+2*p.ord f) (by omega)
  exact (n.div (pow_ne_zero 2 hg)).weaken (by rw[p.pow hg];unfold f;omega)
 change p.lb X (-4)∧p.lb Y (-3)∧(1≤a→p.lb X (-2))∧
  (1≤z→p.lb X 0∧p.lb Y 0)∧
  (p.ord f=0→p.lb X 0∧p.lb Y 0)∧(1≤p.ord f→p.ord f≤2→p.lb X (-2))
 refine ⟨xbound _ (by decide) (by omega),HbC _ (by omega),
  fun _=>xbound _ (by decide) (by omega),
  fun _=>⟨xbound _ (by decide) (by omega),HbC _ (by omega)⟩,?_,?_⟩
 ·intro hn
  obtain ⟨r1,r2,r3,r4⟩:=p.umY d hc ht htv f (g0.weaken hn.ge)
  constructor
  ·apply lift 0 (by decide)
   have n:=p.GTb d s J e u hu A0 B C D den r1 r2 r3 r4 (k:=0) (by omega)
   exact (n.div hg).weaken (by unfold f at hn;omega)
  ·have n:=p.Jkz d s J e u hu he A0 B C den g0 r1 r2 r3 (k:=0) (by omega)
   exact (n.div (pow_ne_zero 2 hg)).weaken (by rw[p.pow hg];unfold f at hn;omega)
 ·intro lo hi
  obtain ⟨r1,r2,r3,r4⟩:=p.umY d hc ht htv f (g0.weaken (by omega))
  apply lift (-2) (by decide)
  have n:=p.GTb d s J e u hu A0 B C D den r1 r2 r3 r4 (k:=0) (by omega)
  exact (n.div hg).weaken (by unfold f at hi;omega)
end AZk
end
section
open Polynomial
noncomputable section
section
variable {F:Type*} [Field F] [CharP F 2]
local notation "E" => FractionRing F[X]
local notation "φ" => algebraMap F[X] E
structure Native (d:AEP E):Prop where
 ApW:∀ a:F[X],d.d1 (φ a)=φ (hasseDeriv 1 a)
 map2:∀ a:F[X],d.d2 (φ a)=φ (hasseDeriv 2 a)
 D8p:∀ a:F[X],d.d3 (φ a)=φ (hasseDeriv 3 a)
 D8q:∀ a:F[X],d.d4 (φ a)=φ (hasseDeriv 4 a)
theorem us7 (F:Type*) [Field F] [CharP F 2]:
  ∃ d:AEP (FractionRing F[X]),Native d:=by
 obtain ⟨d,h⟩:=AEP.SCq (FractionRing F[X]) (AEP.polynomial F)
 refine ⟨d,?_⟩
 have he (a:F[X]):=h a 1 (by simp)
 simp only[map_one,one_pow,div_one] at he
 exact ⟨fun a=>(he a).1,fun a=>(he a).2.1,fun a=>(he a).2.2.1,
  fun a=>(he a).2.2.2⟩
namespace Native
variable {d:AEP (FractionRing F[X])}
variable (N:Native (F:=F) d)
include N
theorem ulb
  (src:∀ v:E,∃ a b:E,v=a^2+φ X*b^2) (x:F):
  B85 d (φ (X-C x)):=by
 refine ⟨?_,?_,?_,?_,?_⟩
 ·rw[N.ApW,hasseDeriv_one,derivative_X_sub_C,map_one]
 ·rw[N.map2,map_sub,hasseDeriv_X _ (by decide),hasseDeriv_C _ _ (by decide),sub_zero,map_zero]
 ·rw[N.D8p,map_sub,hasseDeriv_X _ (by decide),hasseDeriv_C _ _ (by decide),sub_zero,map_zero]
 ·rw[N.D8q,map_sub,hasseDeriv_X _ (by decide),hasseDeriv_C _ _ (by decide),sub_zero,map_zero]
 ·apply u4r src
  intro z h
  have hz:=congrArg d.d1 h
  rw[d.sq1,N.ApW,hasseDeriv_one,derivative_X_sub_C,map_one] at hz
  exact zero_ne_one hz
theorem u9J (src:∀ v:E,∃ a b:E,v=a^2+φ X*b^2):
  B85 d (φ X):=by
 simpa only [map_zero,sub_zero] using N.ulb src 0
theorem HeJ (src:∀ v:E,∃ a b:E,v=a^2+φ X*b^2)
  (D:DQJ E) (dx:D.dx (φ X)=1) (f:E):d.d1 f=D.dx f:=by
 obtain ⟨a,b,rfl⟩:=src f
 rw[map_add,d.sq1,d.m1,d.sq1,N.ApW,hasseDeriv_one,derivative_X,map_one,
  D.add,D.sq,D.mul,D.sq,dx]
 ring
omit [CharP F 2] in
theorem Brc (J e:F[X]):
  φ e*d.d1 (φ J)+φ J*d.d1 (φ e)=φ ((J*e).derivative):=by
 rw[N.ApW,N.ApW,hasseDeriv_one,derivative_mul,map_add,map_mul,map_mul]
 ring
theorem u8P (J e:F[X]) (he:φ e≠0) (hn:(J*e).derivative≠0):
  d.d1 (φ J/φ e)≠0∧∀ z:E,z^2≠φ J/φ e:=by
 have ha:φ ((J*e).derivative)≠0:=
  (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr hn
 have hu:=(uzI d (φ J) (φ e) (φ J/φ e) (mul_div_cancel₀ _ he)).1
 rw[N.Brc J e] at hu
 have hh:d.d1 (φ J/φ e)≠0:=by
  intro h
  rw[h,mul_zero] at hu
  exact ha hu.symm
 exact ⟨hh,fun z eq=>hh (by rw[← eq,d.sq1])⟩
theorem M1L (p:AZk E)
  (src:∀ v:E,∃ a b:E,v=a^2+φ X*b^2)
  (infty:∀ a:F[X],p.ord (φ a)= -(a.natDegree:ℤ))
  (s:Coeff E) (J e:F[X]) (he:φ e≠0)
  (hg:g s (φ J/φ e)≠0) (P:ℤ)
  (hz:2*(e.natDegree:ℤ)≤P)
  (Kw:∀ i:ℕ,((e*hasseDeriv i J+J*hasseDeriv i e).natDegree:ℤ)≤P):
  let A:=φ ((J*e).derivative)
  let u:=φ J/φ e
  p.lb (A^8*Bcm s u/(g s u)^2) (-(8*P))∧
  p.lb (A^4*oA s u/(g s u)^2) (-(4*P)):=by
 have xn:φ (X:F[X])≠0:=
  (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr X_ne_zero
 have xt:p.ord (φ X)= -1:=by rw[infty,natDegree_X];norm_num
 have q (i:ℕ):p.lb (φ e*φ (hasseDeriv i J)+φ J*φ (hasseDeriv i e)) (-P):=by
  right
  rw[← map_mul,← map_mul,← map_add,infty]
  exact neg_le_neg (Kw i)
 dsimp only
 rw[← N.Brc J e]
 apply p.SKK d (N.u9J src) xn xt s (φ J) (φ e) (φ J/φ e)
  (mul_div_cancel₀ _ he) he hg hz
 ·exact Or.inr (infty e).ge
 ·rw[N.ApW,N.ApW]
  exact q 1
 ·rw[N.map2,N.map2]
  exact q 2
 ·rw[N.D8p,N.D8p]
  exact q 3
 ·rw[N.D8q,N.D8q]
  exact q 4
end Native
end
namespace AZk
variable {F:Type*} [Field F] [CharP F 2] (p:AZk F) (d:AEP F)
theorem Jp0 {t x:F} (hc:B85 d t) (ht:t≠0)
  (htv:p.ord t=1) (hx:x≠0) (ho:p.ord x % 2=1):
  d.d1 x≠0∧p.ord (d.d1 x)=p.ord x-1:=by
 obtain ⟨a,b,rfl⟩:=hc.split x
 have hn:b≠0:=by
  intro h
  rw[h,zero_pow (by decide:2≠0),mul_zero,add_zero] at hx ho
  have ha:a≠0:=by intro h;simp[h] at hx
  rw[p.pow ha] at ho
  omega
 rw[map_add,d.sq1,d.m1,d.sq1,hc.d1,mul_zero,one_mul,zero_add,zero_add]
 have hb:=p.pow hn 2
 have ht':=p.mul ht (pow_ne_zero 2 hn)
 refine ⟨pow_ne_zero 2 hn,?_⟩
 by_cases ha:a=0
 ·rw[ha,zero_pow (by decide:2≠0),zero_add,ht',htv]
  omega
 have hv:=p.pow ha 2
 have hm:=p.distinct (pow_ne_zero 2 ha) (mul_ne_zero ht (pow_ne_zero 2 hn)) (by omega)
 omega
end AZk
variable {F:Type*} [Field F] [CharP F 2]
local notation "E" => FractionRing F[X]
local notation "φ" => algebraMap F[X] E
namespace Native
variable {d:AEP (FractionRing F[X])}
variable (N:Native (F:=F) d)
include N
theorem uye (p:AZk E)
  (src:∀ v:E,∃ a b:E,v=a^2+φ X*b^2)
  (x:F) (BbG:∀ a:F[X],p.ord (φ a)=(a.rootMultiplicity x:ℤ))
  (s:Coeff E) (J e:F[X]) (hJ:φ J≠0) (he:φ e≠0)
  (ha:φ ((J*e).derivative)≠0)
  (hg:g s (φ J/φ e)≠0):
  let A:=φ ((J*e).derivative)
  let u:=φ J/φ e
  let a:=p.ord A
  let z:=p.ord (φ e)
  let m:=p.ord (φ J)
  let K3:=A^8*Bcm s u/(g s u)^2
  let FNT:=A^4*oA s u/(g s u)^2
  p.lb K3 (-4)∧p.lb FNT (-3)∧(2≤m→p.lb K3 (-2))∧
  (1≤z→p.lb K3 0∧p.lb FNT 0)∧
  (m=0→p.ord (u*g s u)=0→p.lb K3 0∧p.lb FNT 0)∧
  (m=0→1≤p.ord (u*g s u)→p.ord (u*g s u)≤2→p.lb K3 (-2))∧
  (m=1→z=0→a=0∧p.ord u=1∧p.ord (d.d1 u)=0):=by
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
 have hv:=p.Oeo d (N.ulb src x) xn xt s (φ J) (φ e)
  (φ J/φ e) (mul_div_cancel₀ _ he) he hg (regular _) (regular _) (Or.inr (le_refl _)) az
   (b.weaken (by decide)) (c.weaken (by decide)) (r.weaken (by decide))
 dsimp only at hv ⊢
 rw[N.Brc] at hv
 have hz:=regular e
 have A6w:=p.div hJ he
 have uf:=p.mul (div_ne_zero hJ he) hg
 have mt:=p.mul hJ he
 rw[← map_mul] at mt
 refine ⟨hv.1,hv.2.1,?_,hv.2.2.2.1,?_,?_,?_⟩
 ·intro hm
  have hd:=(p.Brb d (N.ulb src x) xn (Or.inl xt)
   (φ (J*e)) (p.ord (φ (J*e))) (Or.inr (le_refl _))).1
  rw[N.ApW,hasseDeriv_one] at hd
  have:=hd.resolve_left ha
  exact hv.2.2.1 (by omega)
 ·intro hm hb
  by_cases h:1≤p.ord (φ e)
  ·exact hv.2.2.2.1 h
  exact hv.2.2.2.2.1 (by omega)
 ·intro hm hb hc
  by_cases h:1≤p.ord (φ e)
  ·exact (hv.2.2.2.1 h).1.weaken (by decide)
  exact hv.2.2.2.2.2 (by omega) (by omega)
 ·intro hm h0
  have mon:φ (J*e)≠0:=by rw[map_mul];exact mul_ne_zero hJ he
  have dv:=(p.Jp0 d (N.ulb src x) xn xt mon (by omega)).2
  rw[N.ApW,hasseDeriv_one] at dv
  have j1:p.ord (φ ((J*e).derivative))=0:=by omega
  have du:=(uzI d (φ J) (φ e) (φ J/φ e) (mul_div_cancel₀ _ he)).1
  rw[N.Brc] at du
  have eq:d.d1 (φ J/φ e)=φ ((J*e).derivative)/(φ e)^2:=by rw[←du];field_simp
  refine ⟨j1,by omega,?_⟩
  rw[eq,p.div ha (pow_ne_zero 2 he),p.pow he,h0,j1]
  ring
end Native
section
variable {F:Type*} [Field F] [CharP F 2]
local notation "E" => FractionRing F[X]
local notation "φ" => algebraMap F[X] E
namespace Native
variable {d:AEP (FractionRing F[X])}
variable (N:Native (F:=F) d)
include N
end Native
end
end
end
end ProximityPrize.SubmissionBinaryLower.FifthJet
end UnitJetComplete
