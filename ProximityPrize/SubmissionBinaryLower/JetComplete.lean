import Mathlib.Tactic
set_option Elab.async false
set_option linter.all false
section UnitJetInterface
namespace ProximityPrize.SubmissionBinaryLower.FifthJet
inductive Branch where
 | e
 | d
 | z
def Local (k:Branch)(m b ν L V:ℤ):Prop:=
 match k with
 | .e=> -4≤V∧(2≤m → -2≤V)∧(m=0→b=0→0≤V) ∧
   (m=0→1≤b→b≤2 → -2≤V) ∧
   (m=1→(b%4=1→0≤V)∧(b%4=2 → -2≤V) ∧
    (b%4=3 → -2≤V)∧(b=0→2≤ν → -2≤V)∧(b=0→4≤ν→4≤V))
 | .d=> -2≤V∧(m=0→b=0→0≤V) ∧
   (m=1→(b%4=0→2≤V)∧(b%4=1→0≤V)∧(b%4=3→4≤V))
 | .z=> V=0∧(m=1→(0≤L→2≤L)∧(4≤L→6≤L))
def Price (k:Branch)(Z Y:ℤ):ℤ:=
 match k with
 | .e=> 16*Z+2*Y
 | .d=> 8*Z+Y
 | .z=> 0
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
variable (s:Coeff F)(u:F)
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
def detector:F:=g s u*g5 s u+g1 s u*g4 s u
def middle:F:=s.a*s.j+s.b*s.i+s.c*s.h+s.d*s.e
private lemma add8 (x y:F):(x+y)^8=x^8+y^8:=by simpa only[show (2:ℕ)^3=8 by decide] using add_pow_char_pow x y 2 3
lemma uAc5 :
  determinant s u=c0 s u*c3 s u+c1 s u*c2 s u:=by
 unfold determinant g g1 g2 g3
 linear_combination CharTwo.two_eq_zero (R:=F) *
  (u*c1 s u*c3 s u+u ^ 2*c2 s u*c3 s u+u ^ 3*c3 s u ^ 2)
lemma uAtP :
  determinant s u =
   (s.a*s.d+s.b*s.c+u*(s.e*s.j+s.h*s.i)) ^ 8 +
   u ^ 4*middle s ^ 8:=by
 rw[uAc5];unfold c0 c1 c2 c3 middle;simp only[add8,mul_pow];ring
lemma uAS6 :
  detector s u =
   (s.a*s.h+s.b*s.e) ^ 8+u ^ 2*middle s ^ 8 +
   u ^ 4*(s.c*s.j+s.d*s.i) ^ 8:=by
 unfold detector g g1 g4 g5 c0 c1 c2 c3 middle;simp only[add8,mul_pow]
 linear_combination CharTwo.two_eq_zero (R:=F) *
  ((u*s.b^8+u^3*s.d^8)*(s.h^8+u^2*s.j^8) +
   u^4*(s.e^8+u*s.h^8+u^2*s.i^8+u^3*s.j^8) *
    (s.h^8+u^2*s.j^8))
lemma uA82 {x m y u:F}(b:∀ z:F,z^2≠u)(h:x^8+u^2*m^8+u^4*y^8=0):m=0:=by
 have a:(x^4+u*m^4+u^2*y^4)^2=0:=by
  rw[add_pow_char _ _ 2,add_pow_char _ _ 2]
  convert h using 1;ring
 have c:x^4+u*m^4+u^2*y^4=0:=by
  by_contra hn
  exact (pow_ne_zero 2 hn) a
 by_contra hm
 apply b ((x^2+u*y^2)/m^2);rw[div_pow,add_pow_char _ _ 2];apply (div_eq_iff (pow_ne_zero 2 (pow_ne_zero 2 hm))).mpr;linear_combination c-CharTwo.two_eq_zero (R:=F)*(u*m^4)
lemma uAEi
  (g:∀ z:F,z^2≠u)(h:detector s u=0) :
  ∃ z:F,determinant s u=z ^ 8:=by
 have f:middle s=0:=uA82 g
  ((uAS6 s u).symm.trans h)
 refine ⟨s.a*s.d+s.b*s.c+u*(s.e*s.j+s.h*s.i),?_⟩;rw[uAtP,f,zero_pow (by decide:8≠0),mul_zero,add_zero]
end
section
private lemma split4 (u x y:F):x ^ 8+u ^ 4*y ^ 8=(x ^ 2+u*y ^ 2)^4:=by
 rw[show (x ^ 2+u*y ^ 2)^4=(x ^ 2)^4+(u*y ^ 2)^4 from
  add_pow_char_pow _ _ 2 2]
 ring
variable (s:Coeff F)(u:F)
lemma uCBI (k:determinant s u=0)(l:g1 s u≠0) :
  ∃ z:F,(g s u+u*g1 s u)/g1 s u=z ^ 4:=by
 rw[uAc5] at k
 have o:g s u+u*g1 s u=c0 s u+u ^ 2*c2 s u:=by
  unfold g g1;linear_combination CharTwo.two_eq_zero (R:=F)*(u*c1 s u+u ^ 3*c3 s u)
 rw[o]
 by_cases f:c1 s u=0
 .have m:c3 s u≠0:=by
   intro n;apply l;simp only[g1,f,n,mul_zero,add_zero]
  have ha:c0 s u=0:=by
   rw[f,zero_mul,add_zero] at k;exact (mul_eq_zero.mp k).resolve_right m
  refine ⟨(s.c ^ 2+u*s.i ^ 2)/(s.d ^ 2+u*s.j ^ 2),?_⟩;rw[div_pow,← split4,← split4];change _=c2 s u/c3 s u;apply (div_eq_div_iff l m).mpr;rw[ha];unfold g1;rw[f];ring
 .refine ⟨(s.a ^ 2+u*s.e ^ 2)/(s.b ^ 2+u*s.h ^ 2),?_⟩
  rw[div_pow,← split4,← split4];change _=c0 s u/c1 s u;apply (div_eq_div_iff l f).mpr;unfold g1
  linear_combination u^2*k -
   CharTwo.two_eq_zero (R:=F)*(u^2*c0 s u*c3 s u)
lemma log_fourth (d:determinant s u=0)(a:g1 s u≠0) :
  ∃ z:F,(g s u+u*g1 s u)/(u*g s u)=z ^ 4/(u*(u+z ^ 4)):=by
 obtain ⟨z,hz⟩:=uCBI s u d a;refine ⟨z,?_⟩;have b:g s u+u*g1 s u=z ^ 4*g1 s u:=(div_eq_iff a).mp hz
 have c:u*g s u=(u*(u+z ^ 4))*g1 s u:=by
  linear_combination u*b-CharTwo.two_eq_zero (R:=F)*(u ^ 2*g1 s u)
 rw[b,c];exact mul_div_mul_right _ _ a
lemma log_charge (m L:ℤ)(h:L=4*m-(1+min 1 (4*m))) :
  (0≤L → 2≤L)∧(4≤L → 6≤L):=by
 omega
end
section
lemma u4r {x u:F}(source:∀ f:F,∃ a b:F,f=a^2+x*b^2)(g:∀ z:F,z^2≠u)(f:F) :
  ∃ a b:F,f=a^2+u*b^2:=by
 obtain ⟨a,b,hf⟩:=source f;obtain ⟨c,d,he⟩:=source u
 have e:d≠0:=by
  intro h;apply g c;simpa [h] using he.symm
 let z:=b/d;have i:d*z=b:=by unfold z;exact mul_div_cancel₀ _ e
 refine ⟨a+c*z,z,?_⟩;rw[hf,he,add_pow_char _ _ 2,← i];linear_combination -CharTwo.two_eq_zero (R:=F)*(c^2*z^2)
lemma uBCY {u:F}(e:∀ f:F,∃ a b:F,f=a^2+u*b^2)(f:F) :
  ∃ a b c d:F,f=a^4+u*b^4+u^2*c^4+u^3*d^4:=by
 obtain ⟨x,y,h⟩:=e f;obtain ⟨a,c,hx⟩:=e x;obtain ⟨b,d,hy⟩:=e y;refine ⟨a,b,c,d,?_⟩;rw[h,hx,hy,add_pow_char _ _ 2,add_pow_char _ _ 2];ring
lemma u1z {u:F}(k:∀ f:F,∃ a b:F,f=a^2+u*b^2)(f:F) :
  ∃ s:Coeff F,f=g s u:=by
 obtain ⟨x,y,h⟩:=k f;obtain ⟨a,c,e,i,hx⟩:=uBCY k x;obtain ⟨b,d,t,j,hy⟩:=uBCY k y;refine ⟨⟨a,b,c,d,e,t,i,j⟩,?_⟩;rw[h,hx,hy];simp only[add_pow_char _ _ 2,g,c0,c1,c2,c3];ring
lemma uBCc {x u:F}(source:∀ f:F,∃ a b:F,f=a^2+x*b^2)(c:∀ z:F,z^2≠u)(f:F) :
  ∃ s:Coeff F,f=u*g s u:=by
 have d:u≠0:=by
  intro h;apply c 0;simp[h]
 obtain ⟨s,hs⟩:=u1z (u4r source c) (f/u);exact ⟨s,by rw[← hs,mul_div_cancel₀ _ d]⟩
def lowPart (s:Coeff F)(u:F):F :=
 s.a^8+u*s.b^8+u^2*s.c^8+u^3*s.d^8
def lowOdd (s:Coeff F)(u:F):F:=s.b^8+u^2*s.d^8
omit [CharP F 2] in
lemma g_split (s:Coeff F)(u:F) :
  g s u=lowPart s u+u^4*g4 s u:=by
 unfold g lowPart g4 c0 c1 c2 c3;ring
omit [CharP F 2] in
lemma uCHc (s:Coeff F)(u:F) :
  g1 s u=lowOdd s u+u^4*g5 s u:=by
 unfold g1 lowOdd g5 c1 c3;ring
lemma uAEh (s:Coeff F)(u:F) :
  detector s u=lowPart s u*g5 s u+lowOdd s u*g4 s u:=by
 unfold detector;rw[g_split,uCHc];linear_combination CharTwo.two_eq_zero (R:=F)*(u^4*g4 s u*g5 s u)
lemma uBlX (s:Coeff F)(u:F):∃ z:F,detector s u=z ^ 2:=by
 refine ⟨(s.a*s.h+s.b*s.e)^4+u*middle s ^ 4 +
  u^2*(s.c*s.j+s.d*s.i)^4,?_⟩
 rw[uAS6,add_pow_char _ _ 2,add_pow_char _ _ 2];ring
lemma uBla (b r d:ℤ)(a:d=8*r-2*(b-1))(h : -2≤d) :
  (b%4=0 → 2≤d)∧(b%4=1 → 0≤d)∧(b%4=2 → -2≤d) ∧
   (b%4=3 → 4≤d):=by
 omega
lemma uDMK (b a h r:ℤ)(c:a%8≤3)(e:4≤h%8)(d:b-1=min a h)(f:a+h-5-2*(b-1)≤2*r) :
  (b%4=0 → -4≤2*r)∧(b%4=1 → 0≤2*r) ∧
  (b%4=2 → -2≤2*r)∧(b%4=3 → -2≤2*r):=by
 omega
end
section
structure Place (F:Type*) [Field F] where
 ord:F → ℤ
 mul:∀ {x y:F},x≠0 → y≠0 → ord (x*y)=ord x+ord y
 pow:∀ {x:F},x≠0 → ∀ n:ℕ,ord (x^n)=n*ord x
 div:∀ {x y:F},x≠0 → y≠0 → ord (x/y)=ord x-ord y
 add:∀ {x y:F},x≠0 → y≠0 → x+y≠0 →
  min (ord x) (ord y)≤ord (x+y)
 lt:∀ {x y:F},x≠0 → y≠0 → ord x<ord y →
  x+y≠0∧ord (x+y)=ord x
variable (p:Place F)(s:Coeff F)(u:F)
omit [CharP F 2] in
lemma Place.distinct {x y:F}(a:x≠0)(b:y≠0)(h:p.ord x≠p.ord y):x+y≠0∧p.ord (x+y)=min (p.ord x) (p.ord y):=by rcases lt_or_gt_of_ne h with h|h;{rw[min_eq_left h.le];exact p.lt a b h};{rw[min_eq_right h.le,add_comm x y];exact p.lt b a h}
lemma zero_local {c:F}(a:u≠0)(i:c≠0)(h1:p.ord u=1)(h0:p.ord c=0)(b:g s u≠0)(k:determinant s u=0)(e:g s u+u*g1 s u≠0) :
  let l:=p.ord (c*((g s u+u*g1 s u)/(u*g s u)))
  (0≤l → 2≤l)∧(4≤l → 6≤l):=by
 dsimp only;rw[p.mul i (div_ne_zero e (mul_ne_zero a b)),h0,zero_add]
 by_cases f:g1 s u=0
 .rw[f,mul_zero,add_zero,p.div b (mul_ne_zero a b),p.mul a b,h1]
  omega
 obtain ⟨z,hz⟩:=log_fourth s u k f
 have zh:z≠0:=by
  intro j;apply div_ne_zero e (mul_ne_zero a b);simpa [j] using hz
 have m:p.ord (z^4)=4*p.ord z:=by simpa using p.pow zh 4
 have h:p.ord u≠p.ord (z^4):=by omega
 have d:=p.distinct a (pow_ne_zero 4 zh) h
 rw[hz,p.div (pow_ne_zero 4 zh) (mul_ne_zero a d.1),p.mul a d.1,
  d.2,m,h1]
 exact log_charge (p.ord z) _ rfl
lemma uAtQ {A:F}(k:∀ z:F,z^2≠u)(j:u≠0)(a:A≠0)(h1:p.ord u=1)(h0:p.ord A=0)(e:g s u≠0)(i:detector s u=0)(c:determinant s u≠0)(l : -3≤p.ord (A^4*determinant s u/(g s u)^2)) :
  let b:=p.ord (u*g s u);let d:=p.ord (A^4*determinant s u/(g s u)^2)
  (b%4=0 → 2≤d)∧(b%4=1 → 0≤d)∧(b%4=2 → -2≤d) ∧
   (b%4=3 → 4≤d):=by
 obtain ⟨z,hz⟩:=uAEi s u k i
 have zh:z≠0:=by
  intro h;apply c;rw[hz,h,zero_pow (by decide:8≠0)]
 have f:p.ord (A^4*determinant s u/(g s u)^2) =
   8*p.ord z-2*(p.ord (u*g s u)-1):=by
  rw[p.div (mul_ne_zero (pow_ne_zero 4 a) c) (pow_ne_zero 2 e),
   p.mul (pow_ne_zero 4 a) c,p.pow a,p.pow e,hz,p.pow zh,p.mul j e,h1,h0]
  norm_num
 exact uBla _ _ _ f (by omega)
end
section
structure Rules (F:Type*) [Field F] where
 dx:F → F
 add:∀ a b,dx (a+b)=dx a+dx b
 mul:∀ a b,dx (a*b)=dx a*b+a*dx b
 sq:∀ a,dx (a^2)=0
 div:∀ a b,b≠0 → dx (a/b)=(dx a*b+a*dx b)/b^2
variable (d:Rules F)(s:Coeff F)(u:F)
omit [CharP F 2] in
lemma Rules.four (x:F):d.dx (x^4)=0:=by rw[show (4:ℕ)=2*2 by decide,pow_mul,d.sq]
omit [CharP F 2] in
lemma Rules.eight (x:F):d.dx (x^8)=0:=by rw[show (8:ℕ)=4*2 by decide,pow_mul,d.sq]
omit [CharP F 2] in
lemma Rules.three (x:F):d.dx (x^3)=x^2*d.dx x:=by rw[pow_succ,d.mul,d.sq,zero_mul,zero_add]
omit [CharP F 2] in
lemma Rules.g_derivative :
  d.dx (g s u)=d.dx u*g1 s u:=by
 unfold g g1 c0 c1 c2 c3;simp only[d.add,d.mul,d.three,d.sq,d.four,d.eight];ring
omit [CharP F 2] in
lemma Rules.uCHh :
  d.dx (g4 s u)=d.dx u*g5 s u:=by
 unfold g4 g5;simp only[d.add,d.mul,d.three,d.sq,d.eight];ring
omit [CharP F 2] in
lemma Rules.normalized_log :
  d.dx (u*g s u)/(u*g s u) =
  d.dx u*((g s u+u*g1 s u)/(u*g s u)):=by
 rw[d.mul,d.g_derivative];ring
omit [CharP F 2] in
lemma Rules.detect (a:g s u≠0) :
  d.dx (g4 s u/g s u)=d.dx u*detector s u/(g s u)^2:=by
 rw[d.div _ _ a,d.uCHh,d.g_derivative];unfold detector;ring
omit [CharP F 2] in
lemma Rules.cleared_detector {A e:F}(f:g s u≠0)(h:e≠0)(b:d.dx u=A/e^2)(a:d.dx A=0) :
  e^2*d.dx (A^7*(g4 s u/g s u)) =
  A^8*detector s u/(g s u)^2:=by
 have c:d.dx (A^7)=0:=by
  rw[show (7:ℕ)=3*2+1 by decide,pow_succ,pow_mul,d.mul,d.sq,a]
  ring
 rw[d.mul,c,zero_mul,zero_add,d.detect _ _ f,b];field_simp
lemma uBdi {A e c d f a b:F}(j:e≠0)(h1:c=A/e^2*g1 s u)(h2:d=a*g1 s u+(A/e^2)^2*g2 s u)(h3:f=b*g1 s u+(A/e^2)^3*g3 s u) :
  A^4*determinant s u=e^6*A*(g s u*f+c*d) +
   e^8*(b*g s u*c+a*c^2):=by
 rw[h1,h2,h3];unfold determinant
 have i:∀ x:F,x+x=0:=fun x=>by
  rw[← two_mul,CharTwo.two_eq_zero,zero_mul]
 have h:e^6*A*(g s u*(b*g1 s u)+A/e^2*g1 s u*(a*g1 s u)) =
   e^8*(b*g s u*(A/e^2*g1 s u)+a*(A/e^2*g1 s u)^2):=by
  field_simp
 rw[← h];have z:=i (e^6*A*(g s u*(b*g1 s u)+A/e^2*g1 s u*(a*g1 s u)))
 have eq:e^6*A*((A/e^2)^3*(g s u*g3 s u+g1 s u*g2 s u)) =
   A^4*(g s u*g3 s u+g1 s u*g2 s u):=by
  field_simp
 linear_combination -z-eq
end
section
lemma uBdj (s:Coeff F)(u:F)
  {A B C D e a b c d:F}(h1:e^2*a=A*g1 s u)(h2:e^4*b=e*B*g1 s u+A^2*g2 s u)(h3:e^6*c=e^2*C*g1 s u+A^3*g3 s u)(h4:e^8*d=e^3*D*g1 s u+e^2*B^2*g2 s u +
          e*A^2*B*g3 s u+A^4*g4 s u) :
  A^7*g4 s u =
    A^3*e^8*d+A^2*e^7*B*c+A*e^6*B^2*b +
    e^5*(A^2*D+B^3+A*B*C)*a:=by
 linear_combination -A^3*h4-A^2*e*B*h3-A*e^2*B^2*h2 -
  e^3*(A^2*D+B^3+A*B*C)*h1-CharTwo.two_eq_zero (R:=F) *
  (A^5*e*B*g3 s u+A^3*e^2*B^2*g2 s u +
   A*e^3*(A^2*D+B^3+A*B*C)*g1 s u)
end
namespace Place
variable (p:Place F)
omit [CharP F 2]
def lb (x:F)(n:ℤ):=x=0∨n≤p.ord x
lemma lb.add {p:Place F} {x y:F} {n:ℤ}(a:p.lb x n)(b:p.lb y n):p.lb (x+y) n:=by by_cases c:x=0;{simpa only[c,zero_add] using b};by_cases d:y=0;{simpa only[d,add_zero] using a};by_cases h:x+y=0;{exact Or.inl h};exact Or.inr ((le_min (a.resolve_left c) (b.resolve_left d)).trans (p.add c d h))
lemma lb.mul {p:Place F} {x y:F} {n m:ℤ}(a:p.lb x n)(b:p.lb y m):p.lb (x*y) (n+m):=by by_cases c:x=0;{exact Or.inl (by rw[c,zero_mul])};by_cases d:y=0;{exact Or.inl (by rw[d,mul_zero])};exact Or.inr (by rw[p.mul c d];exact add_le_add (a.resolve_left c) (b.resolve_left d))
lemma lb.weaken {p:Place F} {x:F} {n m:ℤ}(a:p.lb x n)(b:m≤n):p.lb x m :=
 a.imp_right (b.trans ·)
def pair (u a b:F):F:=a^8+u^2*b^8
def block (u a b c d:F):F:=pair u a c+u*pair u b d
lemma pair_mod {u:F}(d:u≠0)(h1:p.ord u=1)(a b:F)(f:pair u a b≠0) :
  p.ord (pair u a b) % 8=0∨p.ord (pair u a b) % 8=2:=by
 unfold pair at *
 by_cases e:a=0
 .rw[e,zero_pow (by decide:8≠0),zero_add] at f ⊢
  have c:b≠0:=by intro h;simp[h] at f
  rw[p.mul (pow_ne_zero 2 d) (pow_ne_zero 8 c),p.pow d,p.pow c,h1];omega
 by_cases c:b=0
 .rw[c,zero_pow (by decide:8≠0),mul_zero,add_zero,p.pow e]
  omega
 have g:=p.pow e 8
 have i:p.ord (u^2*b^8)=2+8*p.ord b:=by
  rw[p.mul (pow_ne_zero 2 d) (pow_ne_zero 8 c),p.pow d,p.pow c,h1];norm_num
 have ex:=p.distinct (pow_ne_zero 8 e) (mul_ne_zero (pow_ne_zero 2 d) (pow_ne_zero 8 c))
  (by omega)
 rw[ex.2];omega
lemma block_info {u:F}(f:u≠0)(h1:p.ord u=1)(a b c d:F) :
  let v:=block u a b c d
  (v=0∧pair u a c=0∧pair u b d=0) ∨
  (v≠0∧p.ord v % 8≤3∧p.lb (pair u a c) (p.ord v) ∧
    p.lb (pair u b d) (p.ord v-1)):=by dsimp only[block];by_cases l:pair u a c=0;{by_cases e:pair u b d=0;{exact Or.inl ⟨by rw[l,e,mul_zero,add_zero],l,e⟩};rw[l,zero_add];have k:=p.pair_mod f h1 _ _ e;have h:=p.mul f e;exact Or.inr ⟨mul_ne_zero f e,by omega,Or.inl rfl,Or.inr (by omega)⟩};have i:=p.pair_mod f h1 _ _ l;by_cases e:pair u b d=0;{rw[e,mul_zero,add_zero];exact Or.inr ⟨l,by omega,Or.inr (le_refl _),Or.inl rfl⟩};have j:=p.pair_mod f h1 _ _ e;have h:=p.mul f e;have g:=p.distinct l (mul_ne_zero f e) (by omega);exact Or.inr ⟨g.1,by omega,Or.inr (by omega),Or.inr (by omega)⟩
end Place
variable (p:Place F)(s:Coeff F)(u:F)
omit [CharP F 2] in
lemma low_block:lowPart s u=Place.block u s.a s.b s.c s.d:=by unfold lowPart Place.block Place.pair;ring
omit [CharP F 2] in
lemma high_block:g4 s u=Place.block u s.e s.h s.i s.j:=by unfold g4 Place.block Place.pair;ring
lemma uAc4 (m:u≠0)(h1:p.ord u=1)(n:detector s u≠0) :
  let a:=p.ord (lowPart s u);let h:=p.ord (g4 s u)
  a%8≤3∧h%8≤3∧p.ord (g s u)=min a (4+h) ∧
   a+h-1≤p.ord (detector s u):=by
 have k:=p.block_info m h1 s.a s.b s.c s.d;have f:=p.block_info m h1 s.e s.h s.i s.j;dsimp only at k f;rw[← low_block s u] at k;rw[← high_block s u] at f;rw[uAEh] at n ⊢;rcases k with ⟨k,_,hlo⟩ | ⟨l,ml,_,ol⟩
 .change lowOdd s u=0 at hlo
  rw[k,hlo,zero_mul,zero_mul,zero_add] at n;contradiction
 rcases f with ⟨f,_,hho⟩ | ⟨h,mh,_,oh⟩
 .change g5 s u=0 at hho
  rw[f,hho,mul_zero,mul_zero,zero_add] at n;contradiction
 have o:=p.mul (pow_ne_zero 4 m) h;rw[p.pow m,h1] at o;have r:=p.distinct l (mul_ne_zero (pow_ne_zero 4 m) h) (by omega)
 refine ⟨ml,mh,?_,?_⟩
 .rw[g_split,r.2,o]
  norm_num
 have v:p.lb (lowPart s u) (p.ord (lowPart s u)):=Or.inr (le_refl _);have t:p.lb (g4 s u) (p.ord (g4 s u)):=Or.inr (le_refl _)
 have q:p.lb (lowPart s u*g5 s u+lowOdd s u*g4 s u)
   (p.ord (lowPart s u)+p.ord (g4 s u)-1) :=
  ((v.mul oh).weaken (by omega)).add ((ol.mul t).weaken (by omega))
 exact q.resolve_left n
lemma uAtN {A:F}(i:u≠0)(c:A≠0)(h1:p.ord u=1)(h0:p.ord A=0)(e:g s u≠0)(a:detector s u≠0) :
  let b:=p.ord (u*g s u);let d:=p.ord (A^8*detector s u/(g s u)^2)
  (b%4=0 → -4≤d)∧(b%4=1 → 0≤d) ∧
  (b%4=2 → -2≤d)∧(b%4=3 → -2≤d):=by
 obtain ⟨ma,mh,hm,hb⟩:=uAc4 p s u i h1 a;obtain ⟨z,hz⟩:=uBlX s u;have k:z≠0:=by intro h;rw[hz,h,zero_pow (by decide:2≠0)] at a;contradiction
 have f:=p.pow k 2;rw[← hz] at f
 have j:p.ord (A^8*detector s u/(g s u)^2)=2*(p.ord z-p.ord (g s u)):=by
  rw[p.div (mul_ne_zero (pow_ne_zero 8 c) a) (pow_ne_zero 2 e),
   p.mul (pow_ne_zero 8 c) a,p.pow c,p.pow e,f,h0]
  omega
 dsimp only;rw[j,p.mul i e,h1];apply uDMK _ (p.ord (lowPart s u)) (4+p.ord (g4 s u)) _ ma
 all_goals omega
section
variable (p:Place F)(s:Coeff F)(u:F)
lemma uBlW :
  detector s u=Place.pair u s.a s.c*g5 s u +
   lowOdd s u*Place.pair u s.e s.i:=by
 rw[uAEh,low_block,high_block];unfold Place.block
 change (Place.pair u s.a s.c+u*lowOdd s u)*g5 s u +
   lowOdd s u*(Place.pair u s.e s.i+u*g5 s u)=_
 linear_combination CharTwo.two_eq_zero (R:=F)*(u*lowOdd s u*g5 s u)
lemma uDLh (a:u≠0) :
  u*g s u+1=u*lowPart s u +
   u^5*Place.block u s.e s.h s.i (s.j+u⁻¹):=by
 rw[g_split,high_block];unfold Place.block Place.pair;rw[add8];field_simp;ring
lemma near_low (f:u≠0)(h1:p.ord u=1)(m:detector s u≠0) :
  p.ord (u*g s u+1)≤1+p.ord (lowPart s u):=by
 have v:=(uAc4 p s u f h1 m).1;have k:=p.block_info f h1 s.a s.b s.c s.d;dsimp only at k;rw[← low_block s u] at k
 have o:lowPart s u≠0:=by
  rcases k with ⟨k,_,hlo⟩ | ⟨l,_⟩
  .change lowOdd s u=0 at hlo
   rw[uAEh,k,hlo,zero_mul,zero_mul,zero_add] at m;contradiction
  exact l
 have q:=p.mul f o;rw[uDLh _ _ f];have n:=p.block_info f h1 s.e s.h s.i (s.j+u⁻¹);dsimp only at n;rcases n with ⟨h,_,_⟩ | ⟨h,mh,_⟩
 .rw[h,mul_zero,add_zero,q,h1]
 have t:=p.mul (pow_ne_zero 5 f) h;rw[p.pow f,h1] at t;have r:=p.distinct (mul_ne_zero f o) (mul_ne_zero (pow_ne_zero 5 f) h) (by omega)
 rw[r.2,q,h1];exact min_le_left _ _
lemma uCa7 (f:u≠0)(h1:p.ord u=1)(x:g s u≠0)(k:detector s u≠0)(w:p.ord (u*g s u)=0) :
  let ν:=p.ord (u*g s u+1)
  (2≤ν → -4≤p.ord (detector s u))∧(4≤ν → 2≤p.ord (detector s u)):=by
 have hn:=near_low p s u f h1 k;have hb:=(uAc4 p s u f h1 k).2.2.1;rw[p.mul f x,h1] at w;have m:=p.block_info f h1 s.a s.b s.c s.d;have l:=p.block_info f h1 s.e s.h s.i s.j;dsimp only at m l;rw[← low_block s u] at m;rw[← high_block s u] at l;rcases m with ⟨m,_,hlo⟩ | ⟨_,_,el,ol⟩
 .change lowOdd s u=0 at hlo
  rw[uAEh,m,hlo,zero_mul,zero_mul,zero_add] at k;contradiction
 rcases l with ⟨l,_,hho⟩ | ⟨_,_,eh,oh⟩
 .change g5 s u=0 at hho
  rw[uAEh,l,hho,mul_zero,mul_zero,zero_add] at k;contradiction
 have o:p.lb (Place.pair u s.e s.i) 0:=by
  by_cases h:Place.pair u s.e s.i=0
  .exact Or.inl h
  have:=eh.resolve_left h;have r:=p.pair_mod f h1 _ _ h;exact Or.inr (by omega)
 have q:p.lb (g5 s u) (-6):=oh.weaken (by omega)
 rw[uBlW] at k ⊢;constructor
 .intro y
  have t:p.lb (Place.pair u s.a s.c) 2:=by
   by_cases h:Place.pair u s.a s.c=0
   .exact Or.inl h
   have:=el.resolve_left h;have r:=p.pair_mod f h1 _ _ h;exact Or.inr (by omega)
  have n:p.lb (Place.pair u s.a s.c*g5 s u+lowOdd s u*Place.pair u s.e s.i) (-4) :=
   ((t.mul q).weaken (by decide)).add ((ol.mul o).weaken (by omega))
  exact n.resolve_left k
 .intro z
  have v:p.lb (Place.pair u s.a s.c) 8:=by
   by_cases h:Place.pair u s.a s.c=0
   .exact Or.inl h
   have:=el.resolve_left h;have r:=p.pair_mod f h1 _ _ h;exact Or.inr (by omega)
  have n:p.lb (Place.pair u s.a s.c*g5 s u+lowOdd s u*Place.pair u s.e s.i) 2 :=
   ((v.mul q).weaken (by decide)).add ((ol.mul o).weaken (by omega))
  exact n.resolve_left k
lemma uAVi {A:F}(f:u≠0)(b:A≠0)(h1:p.ord u=1)(h0:p.ord A=0)(a:g s u≠0)(c:detector s u≠0)(e:p.ord (u*g s u)=0) :
  let ν:=p.ord (u*g s u+1);let d:=p.ord (A^8*detector s u/(g s u)^2)
  (2≤ν → -2≤d)∧(4≤ν → 4≤d):=by
 have h:=uCa7 p s u f h1 a c e;rw[p.mul f a,h1] at e;dsimp only at h ⊢
 rw[p.div (mul_ne_zero (pow_ne_zero 8 b) c) (pow_ne_zero 2 a),
  p.mul (pow_ne_zero 8 b) c,p.pow b,p.pow a,h0]
 omega
end
end ProximityPrize.SubmissionBinaryLower.FifthJet
namespace ProximityPrize.SubmissionBinaryLower.FifthJet
set_option maxHeartbeats 1500000
open Polynomial
noncomputable section
section
structure Hasse (F:Type*) [CommRing F] where
 d1:F →+ F
 d2:F →+ F
 d3:F →+ F
 d4:F →+ F
 m1:∀ a b,d1 (a*b)=a*d1 b+d1 a*b
 m2:∀ a b,d2 (a*b)=a*d2 b+d1 a*d1 b+d2 a*b
 m3:∀ a b,d3 (a*b)=a*d3 b+d1 a*d2 b+d2 a*d1 b+d3 a*b
 m4:∀ a b,d4 (a*b)=a*d4 b+d1 a*d3 b+d2 a*d2 b+d3 a*d1 b+d4 a*b
namespace Hasse
variable {F:Type*} [CommRing F] [CharP F 2](d:Hasse F)
lemma sq1 (a:F):d.d1 (a^2)=0:=by rw[sq,d.m1,mul_comm a (d.d1 a),CharTwo.add_self_eq_zero]
lemma sq2 (a:F):d.d2 (a^2)=d.d1 a ^ 2:=by rw[sq,d.m2];linear_combination CharTwo.two_eq_zero (R:=F)*(a*d.d2 a)
lemma sq3 (a:F):d.d3 (a^2)=0:=by rw[sq,d.m3];linear_combination CharTwo.two_eq_zero (R:=F)*(a*d.d3 a+d.d1 a*d.d2 a)
lemma sq4 (a:F):d.d4 (a^2)=d.d2 a ^ 2:=by rw[sq,d.m4];linear_combination CharTwo.two_eq_zero (R:=F)*(a*d.d4 a+d.d1 a*d.d3 a)
lemma pow4 (a:F):d.d1 (a^4)=0∧d.d2 (a^4)=0 ∧
  d.d3 (a^4)=0∧d.d4 (a^4)=d.d1 a ^ 4:=by rw[show (4:ℕ)=2*2 by decide];simp only[pow_mul,d.sq1,d.sq2,d.sq3,d.sq4,zero_pow (by decide:2≠0),and_self]
lemma pow8 (a:F):d.d1 (a^8)=0∧d.d2 (a^8)=0 ∧
  d.d3 (a^8)=0∧d.d4 (a^8)=0:=by rw[show (8:ℕ)=4*2 by decide];simp only[pow_mul,d.sq1,d.sq2,d.sq3,d.sq4,(d.pow4 a).1,(d.pow4 a).2.1,zero_pow (by decide:2≠0),and_self]
lemma cu1 (a:F):d.d1 (a^3)=a^2*d.d1 a:=by rw[pow_succ,d.m1,d.sq1,zero_mul,add_zero]
lemma cu2 (a:F):d.d2 (a^3)=a^2*d.d2 a+d.d1 a^2*a:=by rw[pow_succ,d.m2,d.sq1,d.sq2,zero_mul,add_zero]
lemma cu3 (a:F):d.d3 (a^3)=a^2*d.d3 a+d.d1 a^3:=by rw[pow_succ,d.m3,d.sq1,d.sq2,d.sq3,zero_mul,add_zero,zero_mul,add_zero,pow_succ (d.d1 a) 2]
lemma cu4 (a:F):d.d4 (a^3)=a^2*d.d4 a+d.d1 a^2*d.d2 a+d.d2 a^2*a:=by rw[pow_succ,d.m4,d.sq1,d.sq2,d.sq3,d.sq4,zero_mul,add_zero,zero_mul,add_zero]
end Hasse
end
namespace Hasse
def polynomial (F:Type*) [Field F]:Hasse F[X] where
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
lemma uAEo (x:K) :
  ∃ a b:R,φ b≠0∧x=φ a/(φ b)^8:=by
 obtain ⟨a,b,hb,e⟩:=IsFractionRing.div_surjective R x
 have c:φ b≠0:=(_root_.map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr
  (nonZeroDivisors.ne_zero hb)
 refine ⟨a*b^7,b,c,?_⟩;rw[← e,map_mul,map_pow];field_simp
omit [CharP R 2] in
lemma uAUf (D:R →+ R)(g:∀ a b:R,D (a*b^8)=D a*b^8) :
  ∃ f:K →+ K,∀ a b:R,φ b≠0 → f (φ a/(φ b)^8)=φ (D a)/(φ b)^8:=by
 choose p q hn he using uAEo (R:=R) K
 let L:K → K:=fun x=>φ (D (p x))/(φ (q x))^8
 have e (a b:R) (hb:φ b≠0):L (φ a/(φ b)^8)=φ (D a)/(φ b)^8:=by
  let x:=φ a/(φ b)^8
  have l:p x*b^8=a*(q x)^8:=by
   apply IsFractionRing.injective R K;rw[map_mul,map_mul,map_pow,map_pow];exact (div_eq_div_iff (pow_ne_zero 8 (hn x)) (pow_ne_zero 8 hb)).mp (he x).symm
  have i:=congrArg D l;rw[g,g] at i;have h:=congrArg (algebraMap R K) i;rw[map_mul,map_mul,map_pow,map_pow] at h;exact (div_eq_div_iff (pow_ne_zero 8 (hn x)) (pow_ne_zero 8 hb)).mpr h
 have m:L 0=0:=by
  simpa using e 0 1 (by simp)
 have ha (x y:K):L (x+y)=L x+L y:=by
  obtain ⟨a,b,hb,rfl⟩:=uAEo (R:=R) K x;obtain ⟨c,d,hd,rfl⟩:=uAEo (R:=R) K y;have j:φ (b*d)≠0:=by rw[map_mul];exact mul_ne_zero hb hd
  have k:φ a/(φ b)^8+φ c/(φ d)^8=φ (a*d^8+c*b^8)/(φ (b*d))^8:=by
   rw[map_add,map_mul,map_mul,map_mul,map_pow,map_pow,mul_pow];field_simp
  rw[e a b hb,e c d hd,k,e _ _ j,map_add,g,g,map_add,
   map_mul,map_mul,map_mul,map_pow,map_pow,mul_pow]
  field_simp
 exact ⟨⟨⟨L,m⟩,ha⟩,e⟩
variable (d:Hasse R)
omit [IsDomain R] in
lemma uCAT (a b:R):d.d1 (a*b^8)=d.d1 a*b^8:=by obtain ⟨h1,h2,h3,h4⟩:=d.pow8 b;simp only[d.m1,h1,mul_zero,zero_add]
omit [IsDomain R] in
lemma uCAU (a b:R):d.d2 (a*b^8)=d.d2 a*b^8:=by obtain ⟨h1,h2,h3,h4⟩:=d.pow8 b;simp only[d.m2,h1,h2,mul_zero,add_zero,zero_add]
omit [IsDomain R] in
lemma uCAV (a b:R):d.d3 (a*b^8)=d.d3 a*b^8:=by obtain ⟨h1,h2,h3,h4⟩:=d.pow8 b;simp only[d.m3,h1,h2,h3,mul_zero,add_zero,zero_add]
omit [IsDomain R] in
lemma uCAW (a b:R):d.d4 (a*b^8)=d.d4 a*b^8:=by obtain ⟨h1,h2,h3,h4⟩:=d.pow8 b;simp only[d.m4,h1,h2,h3,h4,mul_zero,add_zero,zero_add]
lemma uCCB :
  ∃ h:Hasse K,∀ a b:R,φ b≠0 →
   h.d1 (φ a/(φ b)^8)=φ (d.d1 a)/(φ b)^8 ∧
   h.d2 (φ a/(φ b)^8)=φ (d.d2 a)/(φ b)^8 ∧
   h.d3 (φ a/(φ b)^8)=φ (d.d3 a)/(φ b)^8 ∧
   h.d4 (φ a/(φ b)^8)=φ (d.d4 a)/(φ b)^8:=by
 obtain ⟨f1,h1⟩:=uAUf K d.d1 d.uCAT;obtain ⟨f2,h2⟩:=uAUf K d.d2 d.uCAU;obtain ⟨f3,h3⟩:=uAUf K d.d3 d.uCAV;obtain ⟨f4,h4⟩:=uAUf K d.d4 d.uCAW;refine ⟨⟨f1,f2,f3,f4,?_,?_,?_,?_⟩,fun a b hb=>⟨h1 a b hb,h2 a b hb,h3 a b hb,h4 a b hb⟩⟩
 all_goals
  intro x y;obtain ⟨a,b,hb,rfl⟩:=uAEo (R:=R) K x;obtain ⟨c,e,he,rfl⟩:=uAEo (R:=R) K y;have f:φ (b*e)≠0:=by rw[map_mul];exact mul_ne_zero hb he
  have mul:φ a/(φ b)^8*(φ c/(φ e)^8)=φ (a*c)/(φ (b*e))^8:=by
   rw[map_mul,map_mul,mul_pow,div_mul_div_comm]
  rw[mul]
 .rw[h1 _ _ f]
  simp only[d.m1,h1 a b hb,h1 c e he,map_add,map_mul,mul_pow];field_simp
 .rw[h2 _ _ f]
  simp only[d.m2,h1 a b hb,h1 c e he,h2 a b hb,h2 c e he,map_add,map_mul,mul_pow];field_simp
 .rw[h3 _ _ f]
  simp only[d.m3,h1 a b hb,h1 c e he,h2 a b hb,h2 c e he,h3 a b hb,h3 c e he,map_add,map_mul,mul_pow];field_simp
 .rw[h4 _ _ f]
  simp only[d.m4,h1 a b hb,h1 c e he,h2 a b hb,h2 c e he,h3 a b hb,h3 c e he,h4 a b hb,h4 c e he,map_add,map_mul,mul_pow];field_simp
end Hasse
end
end ProximityPrize.SubmissionBinaryLower.FifthJet
namespace ProximityPrize.SubmissionBinaryLower.FifthJet
set_option maxHeartbeats 1500000
section
variable {F:Type*} [Field F] [CharP F 2](d:Hasse F)(s:Coeff F)(u:F)
namespace Hasse
lemma chain :
  d.d1 (g s u)=d.d1 u*g1 s u ∧
  d.d2 (g s u)=d.d2 u*g1 s u+d.d1 u^2*g2 s u ∧
  d.d3 (g s u)=d.d3 u*g1 s u+d.d1 u^3*g3 s u ∧
  d.d4 (g s u)=d.d4 u*g1 s u+d.d2 u^2*g2 s u +
          d.d1 u^2*d.d2 u*g3 s u+d.d1 u^4*g4 s u:=by
 have f (a b:F) :
   d.d1 (a^8+u^4*b^8)=0∧d.d2 (a^8+u^4*b^8)=0 ∧
   d.d3 (a^8+u^4*b^8)=0∧d.d4 (a^8+u^4*b^8)=d.d1 u^4*b^8:=by
  obtain ⟨a1,a2,a3,a4⟩:=d.pow8 a;obtain ⟨b1,b2,b3,b4⟩:=d.pow8 b;obtain ⟨u1,u2,u3,u4⟩:=d.pow4 u
  simp only[map_add,d.m1,d.m2,d.m3,d.m4,a1,a2,a3,a4,b1,b2,b3,b4,u1,u2,u3,u4,
   zero_mul,mul_zero,add_zero,zero_add,and_self]
 obtain ⟨a1,a2,a3,a4⟩:=f s.a s.e;obtain ⟨b1,b2,b3,b4⟩:=f s.b s.h;obtain ⟨c1',c2',c3',c4'⟩:=f s.c s.i;obtain ⟨d1',d2',d3',d4'⟩:=f s.d s.j;unfold g g1 g2 g3 g4 c0 c1 c2 c3
 simp only[map_add,d.m1,d.m2,d.m3,d.m4,d.cu1,d.cu2,d.cu3,d.cu4,d.sq1,d.sq2,d.sq3,d.sq4,
  a1,a2,a3,a4,b1,b2,b3,b4,c1',c2',c3',c4',d1',d2',d3',d4',zero_mul,mul_zero,add_zero,zero_add]
 exact ⟨by ring,by ring,by ring,by ring⟩
end Hasse
end
namespace Place
variable {F:Type*} [Field F](p:Place F)
def divisible (x:F)(m:ℤ):=x≠0 → p.ord x % m=0
lemma node {x y u:F} {m n:ℤ} {k:ℕ}(c:u≠0)(l:p.ord u=1∨p.ord u = -1)(a:k=1∨k=2∨k=4)(q:m=(k:ℤ))(d:p.divisible x (2*m))(i:p.divisible y (2*m)) :
  p.divisible (x+u^k*y) m ∧
  (p.lb (x+u^k*y) n → p.lb x n∧p.lb y (n-m*p.ord u)):=by
 unfold divisible lb at *;subst m;have b:=pow_ne_zero k c
 by_cases z:y=0
 .rw[z,mul_zero,add_zero]
  constructor
  .intro h
   specialize d h;rcases a with rfl|rfl|rfl<;>omega
  .exact fun h=>⟨h,Or.inl rfl⟩
 have j:=i z;have f:=p.mul b z;rw[p.pow c] at f
 by_cases t:x=0
 .rw[t,zero_add]
  refine ⟨fun _=>?_,fun h=>⟨Or.inl rfl,Or.inr ?_⟩⟩
  .rcases a with rfl|rfl|rfl<;>omega
  .have o:=h.resolve_left (mul_ne_zero b z)
   omega
 specialize d t
 have e:p.ord x≠p.ord (u^k*y):=by
  rcases a with rfl|rfl|rfl<;>omega
 have res:=p.distinct t (mul_ne_zero b z) e;constructor
 .intro _
  rw[res.2];rcases a with rfl|rfl|rfl<;>omega
 .intro h
  have g:=h.resolve_left res.1;rw[res.2] at g;exact ⟨Or.inr (by omega),Or.inr (by omega)⟩
lemma uATG (x:F):p.divisible (x^8) 8:=by
 intro a;have b:x≠0:=by intro h;simp[h] at a
 rw[p.pow b];omega
lemma u1s (u:F)(d:u≠0)(c:p.ord u=1∨p.ord u = -1)(a b:F)(n:ℤ) :
  p.divisible (a^8+u^4*b^8) 4 ∧
  (p.lb (a^8+u^4*b^8) n → p.lb (a^8) n∧p.lb (b^8) (n-4*p.ord u)):=by
 exact p.node (k:=4) (m:=4) d c (Or.inr (Or.inr rfl)) (by decide)
  (p.uATG a) (p.uATG b)
lemma uqY (s:Coeff F)(u:F)(l:u≠0)(f:p.ord u=1∨p.ord u = -1)(n:ℤ)(r:p.lb (g s u) n) :
  p.lb (s.a^8) n∧p.lb (s.b^8) (n-p.ord u) ∧
  p.lb (s.c^8) (n-2*p.ord u)∧p.lb (s.d^8) (n-3*p.ord u) ∧
  p.lb (s.e^8) (n-4*p.ord u)∧p.lb (s.h^8) (n-5*p.ord u) ∧
  p.lb (s.i^8) (n-6*p.ord u)∧p.lb (s.j^8) (n-7*p.ord u):=by
 have a:=(p.u1s u l f s.a s.e n).1;have b:=(p.u1s u l f s.b s.h n).1;have c:=(p.u1s u l f s.c s.i n).1;have d:=(p.u1s u l f s.d s.j n).1;have o:=p.node (k:=2) (m:=2) (n:=n) l f (Or.inr (Or.inl rfl)) (by decide) a c
 have q:=p.node (k:=2) (m:=2) (n:=n-p.ord u) l f (Or.inr (Or.inl rfl)) (by decide) b d
 have t:=p.node (k:=1) (m:=1) (n:=n) l f (Or.inl rfl) (by decide) o.1 q.1
 have v:g s u=(c0 s u+u^2*c2 s u)+u^1*(c1 s u+u^2*c3 s u):=by
  unfold g;ring
 rw[v] at r;obtain ⟨ea,ob⟩:=t.2 r;obtain ⟨aa,cc⟩:=o.2 ea;obtain ⟨bb,dd⟩:=q.2 (ob.weaken (by omega))
 obtain ⟨a1,e1⟩:=(p.u1s u l f s.a s.e _).2 aa;obtain ⟨b1,h1⟩:=(p.u1s u l f s.b s.h _).2 bb;obtain ⟨c1',i1⟩:=(p.u1s u l f s.c s.i _).2 cc;obtain ⟨d1,j1⟩:=(p.u1s u l f s.d s.j _).2 dd
 exact ⟨a1,b1,c1',d1.weaken (by omega),e1,h1.weaken (by omega),
  i1.weaken (by omega),j1.weaken (by omega)⟩
lemma power_lb {u:F}(a:u≠0)(k:ℕ) :
  p.lb (u^k) ((k:ℤ)*p.ord u):=Or.inr ((p.pow a k).symm.le)
lemma uBd6 (s:Coeff F)(u:F)(g:u≠0)(n:ℤ)(b:p.lb (s.b^8) (n-p.ord u))(c:p.lb (s.c^8) (n-2*p.ord u))(d:p.lb (s.d^8) (n-3*p.ord u))(e:p.lb (s.e^8) (n-4*p.ord u))(h:p.lb (s.h^8) (n-5*p.ord u))(i:p.lb (s.i^8) (n-6*p.ord u))(j:p.lb (s.j^8) (n-7*p.ord u)) :
  p.lb (g1 s u) (n-p.ord u)∧p.lb (g2 s u) (n-2*p.ord u) ∧
  p.lb (g3 s u) (n-3*p.ord u)∧p.lb (g4 s u) (n-4*p.ord u):=by
 have k:p.lb u (p.ord u):=Or.inr (le_refl _);have l:=p.power_lb g 2;have m:=p.power_lb g 3;have a:=p.power_lb g 4;have o:p.lb (c1 s u) (n-p.ord u):=b.add ((a.mul h).weaken (by omega))
 have q:p.lb (c2 s u) (n-2*p.ord u):=c.add ((a.mul i).weaken (by omega))
 have f:p.lb (c3 s u) (n-3*p.ord u):=d.add ((a.mul j).weaken (by omega))
 exact ⟨o.add ((l.mul f).weaken (by omega)),q.add ((k.mul f).weaken (by omega)),
  f,((e.add ((k.mul h).weaken (by omega))).add
   ((l.mul i).weaken (by omega))).add ((m.mul j).weaken (by omega))⟩
lemma u8U (x:F)(n:ℤ)(a : -7≤n)(h:p.lb (x^8) n) :
  p.lb (x^8) 0:=by by_cases z:x^8=0;{exact Or.inl z};have b:=p.uATG x z;have c:=h.resolve_left z;exact Or.inr (by omega)
lemma uDG5 (s:Coeff F)(u:F)(a:u≠0)(h1:p.ord u=1)(z:p.lb (g s u) 0) :
  p.lb (g1 s u) 0∧p.lb (g2 s u) 0∧p.lb (g3 s u) 0∧p.lb (g4 s u) 0:=by
 obtain ⟨_,b,c,d,e,h,i,j⟩:=p.uqY s u a (Or.inl h1) 0 z;have l:p.lb u 0:=Or.inr (by omega)
 have n:=(p.power_lb a 2).weaken (m:=0) (by omega)
 have t:=(p.power_lb a 3).weaken (m:=0) (by omega)
 have f:=(p.power_lb a 4).weaken (m:=0) (by omega)
 have w:=p.u8U _ _ (by omega) b
 have x:=p.u8U _ _ (by omega) c
 have y:=p.u8U _ _ (by omega) d
 have he:=p.u8U _ _ (by omega) e
 have o:=p.u8U _ _ (by omega) h
 have q:=p.u8U _ _ (by omega) i
 have r:=p.u8U _ _ (by omega) j
 have v:p.lb (c1 s u) 0:=w.add ((f.mul o).weaken (by decide))
 have ci:p.lb (c2 s u) 0:=x.add ((f.mul q).weaken (by decide))
 have k:p.lb (c3 s u) 0:=y.add ((f.mul r).weaken (by decide))
 exact ⟨v.add ((n.mul k).weaken (by decide)),ci.add ((l.mul k).weaken (by decide)),
  k,((he.add ((l.mul o).weaken (by decide))).add
   ((n.mul q).weaken (by decide))).add ((t.mul r).weaken (by decide))⟩
end Place
section
variable {F:Type*} [Field F] [CharP F 2]
structure Coordinate (d:Hasse F)(t:F):Prop where
 d1:d.d1 t=1
 d2:d.d2 t=0
 d3:d.d3 t=0
 d4:d.d4 t=0
 split:∀ x:F,∃ a b:F,x=a^2+t*b^2
namespace Place
variable (p:Place F)(d:Hasse F)
lemma jet_bounds {t:F}(a:Coordinate d t)(f:t≠0)(g:p.ord t=1∨p.ord t = -1)(x:F)(n:ℤ)(h:p.lb x n) :
  p.lb (d.d1 x) (n-p.ord t)∧p.lb (d.d2 x) (n-2*p.ord t) ∧
  p.lb (d.d3 x) (n-3*p.ord t)∧p.lb (d.d4 x) (n-4*p.ord t):=by obtain ⟨s,rfl⟩:=u1z a.split x;obtain ⟨_,b,c,g',e,h',i,j⟩:=p.uqY s t f g n h;obtain ⟨q1,q2,q3,q4⟩:=d.chain s t;rw[q1,q2,q3,q4,a.d1,a.d2,a.d3,a.d4];simp only[one_pow,one_mul,zero_pow (by decide:2≠0),zero_mul,mul_zero,zero_add];exact p.uBd6 s t f n b c g' e h' i j
lemma umY {t:F}(a:Coordinate d t)(c:t≠0)(b:p.ord t=1)(x:F)(h:p.lb x 0) :
  p.lb (d.d1 x) 0∧p.lb (d.d2 x) 0∧p.lb (d.d3 x) 0∧p.lb (d.d4 x) 0:=by obtain ⟨s,rfl⟩:=u1z a.split x;obtain ⟨q1,q2,q3,q4⟩:=d.chain s t;rw[q1,q2,q3,q4,a.d1,a.d2,a.d3,a.d4];simp only[one_pow,one_mul,zero_pow (by decide:2≠0),zero_mul,mul_zero,zero_add];exact p.uDG5 s t c b h
end Place
def num2 (d:Hasse F)(J e:F):F :=
  e*(e*d.d2 J+J*d.d2 e)+d.d1 e*(e*d.d1 J+J*d.d1 e)
def num3 (d:Hasse F)(J e:F):F :=
  e^2*(e*d.d3 J+J*d.d3 e)+e*d.d2 e*(e*d.d1 J+J*d.d1 e) +
   d.d1 e*num2 d J e
def num4 (d:Hasse F)(J e:F):F :=
  e^3*(e*d.d4 J+J*d.d4 e)+e^2*d.d3 e*(e*d.d1 J+J*d.d1 e) +
   e*d.d2 e*num2 d J e+d.d1 e*num3 d J e
lemma uzI (d:Hasse F)(J e u:F)(f:e*u=J) :
  e^2*d.d1 u=e*d.d1 J+J*d.d1 e ∧
  e^3*d.d2 u=num2 d J e∧e^4*d.d3 u=num3 d J e ∧
   e^5*d.d4 u=num4 d J e:=by
 subst J
 have a:e^2*d.d1 u=e*d.d1 (e*u)+e*u*d.d1 e:=by
  rw[d.m1];linear_combination -CharTwo.two_eq_zero (R:=F)*(e*u*d.d1 e)
 have b:e^3*d.d2 u=num2 d (e*u) e:=by
  unfold num2;rw[←a,d.m2];linear_combination -CharTwo.two_eq_zero (R:=F)*(e^2*u*d.d2 e+e^2*d.d1 e*d.d1 u)
 have c:e^4*d.d3 u=num3 d (e*u) e:=by
  unfold num3;rw[←a,←b,d.m3]
  linear_combination -CharTwo.two_eq_zero (R:=F) *
   (e^3*u*d.d3 e+e^3*d.d2 e*d.d1 u+e^3*d.d1 e*d.d2 u)
 refine ⟨a,b,c,?_⟩;unfold num4;rw[←a,←b,←c,d.m4]
 linear_combination -CharTwo.two_eq_zero (R:=F) *
  (e^4*u*d.d4 e+e^4*d.d3 e*d.d1 u+e^4*d.d2 e*d.d2 u+e^4*d.d1 e*d.d3 u)
lemma uCGb (d:Hasse F)(J e u:F)(h:e*u=J)(s:Coeff F) :
  let A:=e*d.d1 J+J*d.d1 e;let B:=num2 d J e;let C:=num3 d J e;let D:=num4 d J e;let f:=g s u
  A^7*g4 s u =
    A^3*e^8*d.d4 f+A^2*e^7*B*d.d3 f+A*e^6*B^2*d.d2 f +
    e^5*(A^2*D+B^3+A*B*C)*d.d1 f:=by dsimp only;obtain ⟨a,b,c,r⟩:=uzI d J e u h;obtain ⟨x1,x2,x3,x4⟩:=d.chain s u;apply uBdj;{rw[←a,x1];ring};{rw[←a,←b,x2];ring};{rw[←a,←c,x3];ring};{rw[←a,←b,←r,x4];ring}
lemma uBlZ (d:Hasse F)(J e u:F)(j:e*u=J)(i:e≠0)(s:Coeff F) :
  let A:=e*d.d1 J+J*d.d1 e;let B:=num2 d J e;let C:=num3 d J e;let f:=g s u
  A^4*determinant s u=e^6*A*(f*d.d3 f+d.d1 f*d.d2 f) +
   (e^4*C*f*d.d1 f+e^5*B*(d.d1 f)^2):=by
 dsimp only;obtain ⟨a,b,c,_⟩:=uzI d J e u j;obtain ⟨x1,x2,x3,_⟩:=d.chain s u;have h:d.d1 u=(e*d.d1 J+J*d.d1 e)/e^2:=by rw[←a];field_simp
 rw[h] at x1 x2 x3;rw[uBdi s u i x1 x2 x3,←b,←c];ring
end
namespace Place
variable {F:Type*} [Field F] [CharP F 2]
variable (p:Place F)(d:Hasse F)
omit [CharP F 2] in
lemma lb.power {p:Place F} {x:F} {m:ℤ}(h:p.lb x m)(k:ℕ)(b:k≠0) :
  p.lb (x^k) (k*m):=by by_cases a:x=0;{exact Or.inl (by rw[a,zero_pow b])};exact Or.inr (by rw[p.pow a];exact mul_le_mul_of_nonneg_left (h.resolve_left a) (by positivity))
omit [CharP F 2] in
lemma coeff_lb {J e:F} {P t:ℤ}(g:p.lb e t)(h1:p.lb (d.d1 e) t)(h2:p.lb (d.d2 e) t)(h3:p.lb (d.d3 e) t)(a:p.lb (e*d.d1 J+J*d.d1 e) P)(b:p.lb (e*d.d2 J+J*d.d2 e) P)(c:p.lb (e*d.d3 J+J*d.d3 e) P)(f:p.lb (e*d.d4 J+J*d.d4 e) P) :
  p.lb (num2 d J e) (P+t)∧p.lb (num3 d J e) (P+2*t)∧p.lb (num4 d J e) (P+3*t):=by
 have B:p.lb (num2 d J e) (P+t) :=
  ((g.mul b).weaken (by omega)).add ((h1.mul a).weaken (by omega))
 have C:p.lb (num3 d J e) (P+2*t) :=
  ((((g.power 2 (by decide)).mul c).weaken (by omega)).add
   (((g.mul h2).mul a).weaken (by omega))).add ((h1.mul B).weaken (by omega))
 exact ⟨B,C,(((((g.power 3 (by decide)).mul f).weaken (by omega)).add
   ((((g.power 2 (by decide)).mul h3).mul a).weaken (by omega))).add
   (((g.mul h2).mul B).weaken (by omega))).add ((h1.mul C).weaken (by omega))⟩
lemma fourth_lb (s:Coeff F)(J e u:F)(q:e*u=J)
  {a b c r t n₁ j n₃ l k:ℤ}(f:p.lb (e*d.d1 J+J*d.d1 e) a)(h:p.lb (num2 d J e) b)(n:p.lb (num3 d J e) c)(o:p.lb (num4 d J e) r)(i:p.lb e t)(h1:p.lb (d.d1 (g s u)) n₁)(h2:p.lb (d.d2 (g s u)) j)(h3:p.lb (d.d3 (g s u)) n₃)(h4:p.lb (d.d4 (g s u)) l)(cap:k≤3*a+8*t+l∧k≤2*a+7*t+b+n₃∧k≤a+6*t+2*b+j ∧
    k≤5*t+2*a+r+n₁∧k≤5*t+3*b+n₁∧k≤5*t+a+b+c+n₁) :
  p.lb ((e*d.d1 J+J*d.d1 e)^7*g4 s u) k:=by
 rw[uCGb d J e u q]
 have m:p.lb ((e*d.d1 J+J*d.d1 e)^2*num4 d J e+(num2 d J e)^3+
   (e*d.d1 J+J*d.d1 e)*num2 d J e*num3 d J e) (k-5*t-n₁) :=
  ((((f.power 2 (by decide)).mul o).weaken (by omega)).add
   ((h.power 3 (by decide)).weaken (by omega))).add (((f.mul h).mul n).weaken (by omega))
 refine lb.add (lb.add (lb.add ?_ ?_) ?_) ?_
 .exact ((((f.power 3 (by decide)).mul (i.power 8 (by decide))).mul h4).weaken (by omega))
 .exact (((((f.power 2 (by decide)).mul (i.power 7 (by decide))).mul h).mul h3).weaken (by omega))
 .exact ((((f.mul (i.power 6 (by decide))).mul (h.power 2 (by decide))).mul h2).weaken (by omega))
 .exact ((((i.power 5 (by decide)).mul m).mul h1).weaken (by omega))
lemma uAc7 (s:Coeff F)(J e u:F)(r:e*u=J)(q:e≠0)
  {a b c t n n₁ h n₃ k:ℤ}(l:p.lb (e*d.d1 J+J*d.d1 e) a)(m:p.lb (num2 d J e) b)(o:p.lb (num3 d J e) c)(f:p.lb e t)(i:p.lb (g s u) n)(h1:p.lb (d.d1 (g s u)) n₁)(h2:p.lb (d.d2 (g s u)) h)(h3:p.lb (d.d3 (g s u)) n₃)(cap:k≤6*t+a+n+n₃∧k≤6*t+a+n₁+h∧k≤4*t+c+n+n₁∧k≤5*t+b+2*n₁) :
  p.lb ((e*d.d1 J+J*d.d1 e)^4*determinant s u) k:=by
 rw[uBlZ d J e u r q]
 have j:p.lb (g s u*d.d3 (g s u)+d.d1 (g s u)*d.d2 (g s u)) (k-6*t-a) :=
  ((i.mul h3).weaken (by omega)).add ((h1.mul h2).weaken (by omega))
 refine lb.add ?_ (lb.add ?_ ?_)
 .exact ((((f.power 6 (by decide)).mul l).mul j).weaken (by omega))
 .exact (((((f.power 4 (by decide)).mul o).mul i).mul h1).weaken (by omega))
 .exact ((((f.power 5 (by decide)).mul m).mul (h1.power 2 (by decide))).weaken (by omega))
end Place
section
variable {F:Type*} [Field F] [CharP F 2]
namespace Hasse
variable (d:Hasse F)
def rules:Rules F where
 dx:=d.d1
 add:=map_add _
 mul:=fun a b=>by rw[d.m1,add_comm]
 sq:=d.sq1
 div:=fun a b hb=>by
  have h:=d.m1 (a/b) b;rw[div_mul_cancel₀ _ hb] at h;apply (eq_div_iff (pow_ne_zero 2 hb)).mpr;rw[h];have eq:a/b*d.d1 b*b=a*d.d1 b:=by field_simp
  linear_combination -eq-CharTwo.two_eq_zero (R:=F)*(a*d.d1 b)
lemma uAWw {t:F}(c:Coordinate d t)(x:F):d.d1 (d.d1 x)=0:=by obtain ⟨a,b,rfl⟩:=c.split x;rw[map_add,d.sq1,d.m1,d.sq1,c.d1,mul_zero,one_mul,zero_add,zero_add,d.sq1]
lemma normalized {t:F}(f:Coordinate d t)(J e u:F)(j:e*u=J)(h:e≠0)(s:Coeff F)(i:g s u≠0) :
  let A:=e*d.d1 J+J*d.d1 e
  e^2*d.d1 ((A^7*g4 s u)/g s u)=A^8*detector s u/(g s u)^2:=by
 have b:d.d1 u=(e*d.d1 J+J*d.d1 e)/e^2:=by
  rw[← (uzI d J e u j).1];field_simp
 have a:d.d1 (e*d.d1 J+J*d.d1 e)=0:=by
  have c:e*d.d1 J+J*d.d1 e=d.d1 (e*J):=by rw[d.m1,mul_comm (d.d1 e)]
  rw[c,d.uAWw f]
 dsimp only;rw[mul_div_assoc];exact d.rules.cleared_detector s u i h b a
end Hasse
namespace Place
variable (p:Place F)(d:Hasse F)
omit [CharP F 2] in
lemma lb.div {p:Place F} {x y:F} {m:ℤ}(h:p.lb x m)(b:y≠0) :
  p.lb (x/y) (m-p.ord y):=by by_cases a:x=0;{exact Or.inl (by rw[a,zero_div])};right;rw[p.div a b];have:=h.resolve_left a;omega
lemma uCMG {t:F}(h:Coordinate d t)(l:t≠0)(j:p.ord t = -1)(s:Coeff F)(J e u:F)(o:e*u=J)(v:e≠0)(i:g s u≠0) {P z:ℤ}(x:2*z≤P)(f:p.lb e (-z))(a:p.lb (e*d.d1 J+J*d.d1 e) (-P))(b:p.lb (e*d.d2 J+J*d.d2 e) (-P))(c:p.lb (e*d.d3 J+J*d.d3 e) (-P))(r:p.lb (e*d.d4 J+J*d.d4 e) (-P)) :
  let A:=e*d.d1 J+J*d.d1 e
  p.lb (A^8*detector s u/(g s u)^2) (-(8*P)) ∧
  p.lb (A^4*determinant s u/(g s u)^2) (-(4*P)):=by
 obtain ⟨e1,e2,e3,_⟩:=p.jet_bounds d h l (Or.inr j) e (-z) f
 obtain ⟨B,C,D⟩:=p.coeff_lb d f (e1.weaken (by omega)) (e2.weaken (by omega))
  (e3.weaken (by omega)) a b c r
 have q:p.lb (g s u) (p.ord (g s u)):=Or.inr (le_refl _);obtain ⟨g1',g2',g3',g4'⟩:=p.jet_bounds d h l (Or.inr j) _ _ q;dsimp only;constructor
 .rw[← d.normalized h J e u o v s i]
  have n:=p.fourth_lb d s J e u o a B C D f g1' g2' g3' g4'
   (k:=p.ord (g s u)-7*P) (by omega)
  have w:=(p.jet_bounds d h l (Or.inr j) _ _ (n.div i)).1;exact ((f.power 2 (by decide)).mul w).weaken (by omega)
 .have m:=p.uAc7 d s J e u o v a B C f q g1' g2' g3'
   (k:=2*p.ord (g s u)-4*P) (by omega)
  exact (m.div (pow_ne_zero 2 i)).weaken (by rw[p.pow i];omega)
lemma local_caps {t:F}(c:Coordinate d t)(w:t≠0)(v:p.ord t=1)(s:Coeff F)(J e u:F)(l:e*u=J)(j:e≠0)(b:g s u≠0) {a z:ℤ}(ha:0≤a)(hz:0≤z)(i:p.lb e z)(m:p.lb (e*d.d1 J+J*d.d1 e) a)(B:p.lb (num2 d J e) 0)(C:p.lb (num3 d J e) 0)(D:p.lb (num4 d J e) 0) :
  let A:=e*d.d1 J+J*d.d1 e;let x:=A^8*detector s u/(g s u)^2;let y:=A^4*determinant s u/(g s u)^2
  p.lb x (-4)∧p.lb y (-3)∧(1≤ a → p.lb x (-2)) ∧
  (1≤ z → p.lb x 0∧p.lb y 0) ∧
  (p.ord (g s u)=0 → p.lb x 0∧p.lb y 0) ∧
  (1≤ p.ord (g s u) → p.ord (g s u)≤2 → p.lb x (-2)):=by
 let A:=e*d.d1 J+J*d.d1 e;let f:=g s u;let X:=A^8*detector s u/f^2;let Y:=A^4*determinant s u/f^2;have o:p.lb f (p.ord f):=Or.inr (le_refl _);obtain ⟨h1,h2,h3,h4⟩:=p.jet_bounds d c w (Or.inl v) _ _ o
 have ab (k:ℤ) (even:k%2=0) (q:p.lb (A^7*g4 s u/f) (k-2*z)):p.lb X k:=by
  have ad:=(p.jet_bounds d c w (Or.inl v) _ _ q).1;have rx:X=e^2*d.d1 (A^7*g4 s u/f):=(d.normalized c J e u l j s b).symm;rw[rx]
  by_cases r:d.d1 (A^7*g4 s u/f)=0
  .exact Or.inl (by rw[r,mul_zero])
  have ev:p.ord (d.d1 (A^7*g4 s u/f)) % 2=0:=by
   obtain ⟨a',b',repr⟩:=c.split (A^7*g4 s u/f)
   have dd:d.d1 (A^7*g4 s u/f)=b'^2:=by
    rw[repr,map_add,d.sq1,d.m1,d.sq1,c.d1,mul_zero,one_mul,zero_add,zero_add]
   have bn:b'≠0:=fun h=>r (by rw[dd,h,zero_pow (by decide:2≠0)])
   rw[dd,p.pow bn];omega
  have:=ad.resolve_left r;exact Or.inr (by rw[p.mul (pow_ne_zero 2 j) r,p.pow j];have:=i.resolve_left j;omega)
 have aa (k:ℤ) (even:k%2=0)
   (cap:k≤3*a+10*z-4∧k≤2*a+9*z-3∧k≤ a+8*z-2∧k≤7*z-1):p.lb X k:=by
  apply ab k even;have n:=p.fourth_lb d s J e u l m B C D i h1 h2 h3 h4 (k:=k-2*z+p.ord f) (by omega)
  exact (n.div b).weaken (by unfold f;omega)
 have ac (k:ℤ) (cap:k≤6*z+a-3∧k≤4*z-1∧k≤5*z-2):p.lb Y k:=by
  have n:=p.uAc7 d s J e u l j m B C i o h1 h2 h3
   (k:=k+2*p.ord f) (by omega)
  exact (n.div (pow_ne_zero 2 b)).weaken (by rw[p.pow b];unfold f;omega)
 change p.lb X (-4)∧p.lb Y (-3)∧(1≤ a → p.lb X (-2)) ∧
  (1≤ z → p.lb X 0∧p.lb Y 0) ∧
  (p.ord f=0 → p.lb X 0∧p.lb Y 0)∧(1≤ p.ord f → p.ord f≤2 → p.lb X (-2))
 refine ⟨aa _ (by decide) (by omega),ac _ (by omega),
  fun _=>aa _ (by decide) (by omega),
  fun _=>⟨aa _ (by decide) (by omega),ac _ (by omega)⟩,?_,?_⟩
 .intro hn
  obtain ⟨r1,r2,r3,r4⟩:=p.umY d c w v f (o.weaken hn.ge);constructor
  .apply ab 0 (by decide)
   have n:=p.fourth_lb d s J e u l m B C D i r1 r2 r3 r4 (k:=0) (by omega)
   exact (n.div b).weaken (by unfold f at hn;omega)
  .have n:=p.uAc7 d s J e u l j m B C i o r1 r2 r3 (k:=0) (by omega)
   exact (n.div (pow_ne_zero 2 b)).weaken (by rw[p.pow b];unfold f at hn;omega)
 .intro lo hi
  obtain ⟨r1,r2,r3,r4⟩:=p.umY d c w v f (o.weaken (by omega))
  apply ab (-2) (by decide)
  have n:=p.fourth_lb d s J e u l m B C D i r1 r2 r3 r4 (k:=0) (by omega)
  exact (n.div b).weaken (by unfold f at hi;omega)
end Place
end
section
open Polynomial
noncomputable section
section
variable {F:Type*} [Field F] [CharP F 2]
local notation "E" => FractionRing F[X]
local notation "φ" => algebraMap F[X] E
structure Native (d:Hasse E):Prop where
 map1:∀ a:F[X],d.d1 (φ a)=φ (hasseDeriv 1 a)
 map2:∀ a:F[X],d.d2 (φ a)=φ (hasseDeriv 2 a)
 map3:∀ a:F[X],d.d3 (φ a)=φ (hasseDeriv 3 a)
 map4:∀ a:F[X],d.d4 (φ a)=φ (hasseDeriv 4 a)
lemma us7 (F:Type*) [Field F] [CharP F 2] :
  ∃ d:Hasse (FractionRing F[X]),Native d:=by
 obtain ⟨d,h⟩:=Hasse.uCCB (FractionRing F[X]) (Hasse.polynomial F);refine ⟨d,?_⟩;have b (a:F[X]):=h a 1 (by simp)
 simp only[map_one,one_pow,div_one] at b
 exact ⟨fun a=>(b a).1,fun a=>(b a).2.1,fun a=>(b a).2.2.1,
  fun a=>(b a).2.2.2⟩
namespace Native
variable {d:Hasse (FractionRing F[X])}
variable (N:Native (F:=F) d)
include N
lemma ulb
  (e:∀ v:E,∃ a b:E,v=a^2+φ X*b^2)(x:F) :
  Coordinate d (φ (X-C x)):=by refine ⟨?_,?_,?_,?_,?_⟩;{rw[N.map1,hasseDeriv_one,derivative_X_sub_C,map_one]};{rw[N.map2,map_sub,hasseDeriv_X _ (by decide),hasseDeriv_C _ _ (by decide),sub_zero,map_zero]};{rw[N.map3,map_sub,hasseDeriv_X _ (by decide),hasseDeriv_C _ _ (by decide),sub_zero,map_zero]};{rw[N.map4,map_sub,hasseDeriv_X _ (by decide),hasseDeriv_C _ _ (by decide),sub_zero,map_zero]};{apply u4r e;intro z h;have c:=congrArg d.d1 h;rw[d.sq1,N.map1,hasseDeriv_one,derivative_X_sub_C,map_one] at c;exact zero_ne_one c}
lemma u9J (c:∀ v:E,∃ a b:E,v=a^2+φ X*b^2) :
  Coordinate d (φ X):=by
 simpa only[map_zero,sub_zero] using N.ulb c 0
lemma d1_eq (c:∀ v:E,∃ a b:E,v=a^2+φ X*b^2)(D:Rules E)(dx:D.dx (φ X)=1)(f:E):d.d1 f=D.dx f:=by
 obtain ⟨a,b,rfl⟩:=c f
 rw[map_add,d.sq1,d.m1,d.sq1,N.map1,hasseDeriv_one,derivative_X,map_one,
  D.add,D.sq,D.mul,D.sq,dx]
 ring
omit [CharP F 2] in
lemma Wronskian (J e:F[X]) :
  φ e*d.d1 (φ J)+φ J*d.d1 (φ e)=φ ((J*e).derivative):=by
 rw[N.map1,N.map1,hasseDeriv_one,derivative_mul,map_add,map_mul,map_mul];ring
lemma u8P (J e:F[X])(f:φ e≠0)(g:(J*e).derivative≠0) :
  d.d1 (φ J/φ e)≠0∧∀ z:E,z^2≠φ J/φ e:=by
 have c:φ ((J*e).derivative)≠0 :=
  (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr g
 have a:=(uzI d (φ J) (φ e) (φ J/φ e) (mul_div_cancel₀ _ f)).1;rw[N.Wronskian J e] at a
 have b:d.d1 (φ J/φ e)≠0:=by
  intro h;rw[h,mul_zero] at a;exact c a.symm
 exact ⟨b,fun z eq=>b (by rw[← eq,d.sq1])⟩
lemma uAzY (p:Place E)(h:∀ v:E,∃ a b:E,v=a^2+φ X*b^2)(c:∀ a:F[X],p.ord (φ a) = -(a.natDegree:ℤ))(s:Coeff E)(J e:F[X])(f:φ e≠0)(j:g s (φ J/φ e)≠0)(P:ℤ)(k:2*(e.natDegree:ℤ)≤P)(cap:∀ i:ℕ,((e*hasseDeriv i J+J*hasseDeriv i e).natDegree:ℤ)≤P) :
  let A:=φ ((J*e).derivative);let u:=φ J/φ e
  p.lb (A^8*detector s u/(g s u)^2) (-(8*P)) ∧
  p.lb (A^4*determinant s u/(g s u)^2) (-(4*P)):=by
 have l:φ (X:F[X])≠0 :=
  (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr X_ne_zero
 have m:p.ord (φ X) = -1:=by rw[c,natDegree_X];norm_num
 have q (i:ℕ):p.lb (φ e*φ (hasseDeriv i J)+φ J*φ (hasseDeriv i e)) (-P):=by
  right
  rw[← map_mul,← map_mul,← map_add,c];exact neg_le_neg (cap i)
 dsimp only;rw[← N.Wronskian J e]
 apply p.uCMG d (N.u9J h) l m s (φ J) (φ e) (φ J/φ e)
  (mul_div_cancel₀ _ f) f j k
 .exact Or.inr (c e).ge
 .rw[N.map1,N.map1]
  exact q 1
 .rw[N.map2,N.map2]
  exact q 2
 .rw[N.map3,N.map3]
  exact q 3
 .rw[N.map4,N.map4]
  exact q 4
end Native
end
namespace Place
variable {F:Type*} [Field F] [CharP F 2](p:Place F)(d:Hasse F)
lemma uAjA {t x:F}(e:Coordinate d t)(g:t≠0)(k:p.ord t=1)(i:x≠0)(f:p.ord x % 2=1) :
  d.d1 x≠0∧p.ord (d.d1 x)=p.ord x-1:=by
 obtain ⟨a,b,rfl⟩:=e.split x
 have c:b≠0:=by
  intro h;rw[h,zero_pow (by decide:2≠0),mul_zero,add_zero] at i f
  have ha:a≠0:=by intro h;simp[h] at i
  rw[p.pow ha] at f;omega
 rw[map_add,d.sq1,d.m1,d.sq1,e.d1,mul_zero,one_mul,zero_add,zero_add];have l:=p.pow c 2;have j:=p.mul g (pow_ne_zero 2 c);refine ⟨pow_ne_zero 2 c,?_⟩
 by_cases ha:a=0
 .rw[ha,zero_pow (by decide:2≠0),zero_add,j,k]
  omega
 have n:=p.pow ha 2;have m:=p.distinct (pow_ne_zero 2 ha) (mul_ne_zero g (pow_ne_zero 2 c)) (by omega)
 omega
end Place
variable {F:Type*} [Field F] [CharP F 2]
local notation "E" => FractionRing F[X]
local notation "φ" => algebraMap F[X] E
namespace Native
variable {d:Hasse (FractionRing F[X])}
variable (N:Native (F:=F) d)
include N
lemma uye (p:Place E)(n:∀ v:E,∃ a b:E,v=a^2+φ X*b^2)(x:F)(ac:∀ a:F[X],p.ord (φ a)=(a.rootMultiplicity x:ℤ))(s:Coeff E)(J e:F[X])(w:φ J≠0)(i:φ e≠0)(ha:φ ((J*e).derivative)≠0)(hg:g s (φ J/φ e)≠0) :
  let A:=φ ((J*e).derivative);let u:=φ J/φ e;let a:=p.ord A;let z:=p.ord (φ e);let m:=p.ord (φ J);let l:=A^8*detector s u/(g s u)^2;let aa:=A^4*determinant s u/(g s u)^2
  p.lb l (-4)∧p.lb aa (-3)∧(2≤ m → p.lb l (-2)) ∧
  (1≤ z → p.lb l 0∧p.lb aa 0) ∧
  (m=0 → p.ord (u*g s u)=0 → p.lb l 0∧p.lb aa 0) ∧
  (m=0 → 1≤ p.ord (u*g s u) → p.ord (u*g s u)≤2 → p.lb l (-2)) ∧
  (m=1 → z=0 → a=0∧p.ord u=1∧p.ord (d.d1 u)=0):=by
 classical
 have o:φ (X-C x)≠0 :=
  (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr (X_sub_C_ne_zero _)
 have t:p.ord (φ (X-C x))=1:=by
  rw[ac,rootMultiplicity_X_sub_C];simp
 have k (a:F[X]):0≤p.ord (φ a):=by rw[ac];exact Int.natCast_nonneg _
 have ab:p.lb (φ e) 0:=Or.inr (k _);have jd:=p.umY d (N.ulb n x) o t (φ J) (Or.inr (k _));have j:=p.umY d (N.ulb n x) o t (φ e) ab;have base:p.lb (φ J) 0:=Or.inr (k _)
 have q {x y:E} (hx:p.lb x 0) (hy:p.lb y 0) :
   p.lb (φ e*x+φ J*y) 0:=((ab.mul hx).weaken (by decide)).add ((base.mul hy).weaken (by decide))
 obtain ⟨b,c,r⟩:=p.coeff_lb d ab j.1 j.2.1 j.2.2.1 (q jd.1 j.1)
  (q jd.2.1 j.2.1) (q jd.2.2.1 j.2.2.1) (q jd.2.2.2 j.2.2.2)
 have az:p.lb (φ e*d.d1 (φ J)+φ J*d.d1 (φ e)) (p.ord (φ ((J*e).derivative))):=by
  rw[N.Wronskian];exact Or.inr (le_refl _)
 have f:=p.local_caps d (N.ulb n x) o t s (φ J) (φ e)
  (φ J/φ e) (mul_div_cancel₀ _ i) i hg (k _) (k _) (Or.inr (le_refl _)) az
   (b.weaken (by decide)) (c.weaken (by decide)) (r.weaken (by decide))
 dsimp only at f ⊢;rw[N.Wronskian] at f;have hz:=k e;have uord:=p.div w i;have uf:=p.mul (div_ne_zero w i) hg;have mt:=p.mul w i;rw[← map_mul] at mt;refine ⟨f.1,f.2.1,?_,f.2.2.2.1,?_,?_,?_⟩
 .intro hm
  have hd:=(p.jet_bounds d (N.ulb n x) o (Or.inl t)
   (φ (J*e)) (p.ord (φ (J*e))) (Or.inr (le_refl _))).1
  rw[N.map1,hasseDeriv_one] at hd;have:=hd.resolve_left ha;exact f.2.2.1 (by omega)
 .intro hm hb
  by_cases h:1≤p.ord (φ e)
  .exact f.2.2.2.1 h
  exact f.2.2.2.2.1 (by omega)
 .intro hm hb hc
  by_cases h:1≤p.ord (φ e)
  .exact (f.2.2.2.1 h).1.weaken (by decide)
  exact f.2.2.2.2.2 (by omega) (by omega)
 .intro hm h0
  have ad:φ (J*e)≠0:=by rw[map_mul];exact mul_ne_zero w i
  have dv:=(p.uAjA d (N.ulb n x) o t ad (by omega)).2
  rw[N.map1,hasseDeriv_one] at dv;have j1:p.ord (φ ((J*e).derivative))=0:=by omega
  have du:=(uzI d (φ J) (φ e) (φ J/φ e) (mul_div_cancel₀ _ i)).1;rw[N.Wronskian] at du;have eq:d.d1 (φ J/φ e)=φ ((J*e).derivative)/(φ e)^2:=by rw[←du];field_simp
  refine ⟨j1,by omega,?_⟩
  rw[eq,p.div ha (pow_ne_zero 2 i),p.pow i,h0,j1];ring
end Native
section
variable {F:Type*} [Field F] [CharP F 2]
local notation "E" => FractionRing F[X]
local notation "φ" => algebraMap F[X] E
namespace Native
variable {d:Hasse (FractionRing F[X])}
variable (N:Native (F:=F) d)
include N
end Native
end
end
end
