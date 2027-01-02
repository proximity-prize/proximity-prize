import ProximityPrize.SubmissionBinaryLower.TZH4New66
set_option Elab.async false
set_option linter.all false
section ProofsTMiddle69
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl lY Fl ubQ
section
open jZ Hv
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] jF
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:kA} {s:pX D} {p q r:K[X]} {R T:E}
variable {A:CQ s p q R T}
variable {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q}

structure ads (i v k r e w g a:ℤ):Prop where
  shift:a+2*g-2*w≤k\/r-2*w≤2*k
  three:g=0->v=1->k=1-2*w\/2+r-2*w≤2*k
  small:g=0->r=1->w=1->False
  large:w≤r+i\/2*w+e≤r+2*g+2*i\/10*w+4*e≤8*r+8*g+10*i+4

private lemma l27 {i r w g e q t m f c j b:ℤ}
    (h1:t=2*j+e) (h2:q=t+2*f) (h3:r=t+2*c) (h4:-i≤b)
    (h5:2*w-r≤max 0 (2*m-q)+2*i)
    (h6:f-i-(g-w)-(max 0 (q-(m+1)/2-b-i)+1)/2≤j+2*c)
    (d:r≤q) (a:r+2*i<2*w):
    2*w+e≤r+2*g+2*i\/10*w+4*e≤8*r+8*g+10*i+4:=by
  have h:2*w-r≤2*m-q+2*i:=by omega
  clear h5
  by_cases k:q≤(m+1)/2+b+i
  ·left;omega
  right;omega

private lemma l28 {b:ℤ} {d:oY} {n:TerminalPointNumbers}
    (p:aaH d n)
    (t:ugh.Site d.qW b d.RO n.determinantRoot
       (2*n.terminalDenominator+n.finalSource) n.finalSource (n.secondNumerator-n.firstDirection))
    (o:2*n.terminalDenominator+n.finalSource+d.qW<n.secondNumerator-n.firstDirection →
       n.secondNumerator-n.firstDirection=2*n.secondNumerator+n.leading-(2*n.terminalDenominator+n.finalSource)):
    ads d.qW d.RO n.determinantRoot (2*n.terminalDenominator+n.finalSource)
      n.finalSource (n.secondNumerator-n.firstDirection) n.secondNumerator n.leading:=by
  let r:=2*n.terminalDenominator+n.finalSource
  let w:=n.secondNumerator-n.firstDirection
  have M:r=n.firstCoefficient+2*n.crossPolynomial:=by
    have h:=p.second_factor
    have z:=p.D_eq
    unfold r
    omega
  have y:2*n.shiftedRoot=r+n.wronskianOrder-2*w:=by
    have u:=p.w_eq
    have v:=p.amv
    have q:=p.wronskian
    unfold w;omega
  have T:n.polarOrder=n.leading+2*n.secondNumerator-2*w:=by
    have a:=p.polar_eq
    unfold w;omega
  have S:0≤n.wronskianOrder:=by
    have u:=p.effective_pole_nonneg
    have v:=p.effective_pole_cap
    omega
  have j:2*w-r≤max 0 (2*n.effectivePole-n.wronskianOrder)+2*d.qW:=by
    have h:=p.aJQ
    have l:=p.Di
    have v:=p.amv
    unfold w
    omega
  have f:=p.middle_plane
  unfold TerminalPointNumbers.HG TerminalPointNumbers.GP at f
  rw[p.umD] at f
  have s:n.firstNumerator-d.qW-(n.secondNumerator-w)-
      (max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-d.qW)+1)/2≤n.secondCoefficient+2*n.crossPolynomial:=by
    have B:n.secondNumerator-w=n.firstDirection:=by unfold w;omega
    rwa [B]
  have e:=l27 p.second_factor p.wronskian M p.middle_lower j s
  have N:=p.root_triangle
  change ads _ _ _ r _ w _ _
  constructor
  ·omega
  ·intro g v
   have x:d=.three:=by clear*-v;cases d <;> simp_all [oY.RO]
   have U:=p.polar_triangle
   have a:=p.three_leading x
   have A:=p.three_effective_pole_cap x
   have m:=p.effective_pole_nonneg
   omega
  ·intro g C P
   have O:n.finalSource=1:=by
    have v:=p.second_source_simple
    unfold r at C
    omega
   have H:d.isNode=0:=by
    by_contra G
    have I:d.isNode=1:=by clear*-G;cases d <;> simp_all [oY.isNode]
    have D:=p.originY1 I
    rw[if_neg (by omega)] at D
    omega
   have Q:d.qW=0:=by
    clear*-H;cases d <;> simp_all [oY.isNode,oY.qW]
   have J:r≤n.wronskianOrder:=by
    have u:=p.uiX
    have a:=p.first_numerator_nonneg
    have b:=p.second_factor
    have q:=p.wronskian
    omega
   have c:=e J (by omega)
   omega
  ·by_cases z:w≤r+d.qW
   ·exact Or.inl z
   right
   have u:=o (by exact lt_of_not_ge z)
   change w=2*n.secondNumerator+n.leading-r at u
   have R:=t.k
   have ii:=t.ii
   have rn:=t.rn
   change 0≤r at rn
   have h:=p.shift_triangle
   exact e (by omega) (by omega)

lemma uqy {c:Bool} (data:A.OR B r) (b:aeF A r) (x:L)
    {j l:ℕ} {z u a d:ℤ}
    (f:aBV c j l (Fb D x) (TN D x) (PA D x)
      (ord x (ext A.adO)) (2*ord x (ext (A.aeo B))+ord x (ext (A.Rq B)))
      (ord x (ext (A.Rq B))) (ord x (ext (ji (A.tA B)))-ord x (ext R))
      (ord x (ext (ji (A.tA B)))) (ord x (ext (ji (D.gj 2)))) z u a d):
    ads (Fb D x) (PA D x) (ord x (ext A.adO))
      (2*ord x (ext (A.aeo B))+ord x (ext (A.Rq B))) (ord x (ext (A.Rq B)))
      (ord x (ext (ji (A.tA B)))-ord x (ext R))
      (ord x (ext (ji (A.tA B)))) (ord x (ext (ji (D.gj 2)))):=by
  obtain⟨e,h⟩:=ujT D b.cap x
  obtain⟨m,p⟩:=data.alx b.p0 b.bn b.qn b.p2 b.q2 b.r2
    b.Tn b.norm b.width b.cap b.aij x h
  obtain⟨_,n,o⟩:=h.aiF
  rw[n,o] at f ⊢
  apply l28 p f.st
  have s:=f.st.k
  have g:=f.cases
  dsimp only at g
  change 2*ord x (ext (A.aeo B))+ord x (ext (A.Rq B))+e.qW <
    ord x (ext (ji (A.tA B)))-ord x (ext R) → _
  intro q
  change ord x (ext (ji (A.tA B)))-ord x (ext R) =
    2*ord x (ext (ji (A.tA B)))+ord x (ext (ji (D.gj 2)))-
     (2*ord x (ext (A.aeo B))+ord x (ext (A.Rq B)))
  rcases g with ⟨_,u,_⟩|⟨_,_,_,⟨_,_,_,u,_⟩|⟨u,_⟩|⟨u,_⟩⟩
  ·omega
  ·exact u.resolve_left (not_le.mpr q)
  ·omega
  ·exact u

end
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTMiddle69

section ProofsTZ5Locator67
section EarlierProof
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60.Z5
open Polynomial ubQ
open scoped BigOperators Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "∂" => rationalDerivative

/-- Retain only the low terms of the amW when bounding the degree
of a derivative. The other summand can be absorbed into a aIM. -/
structure Split (Y₀:E):Prop where
 nz:Y₀ ≠ 0
 dy: ∂ Y₀ ≠ 0
 simple: ∀ l:ℕ,l < 4 → ∃ V:E, ∂ V = 0 ∧ ∂ Y₀ = V^(2^l)
 split: ∀ l:ℕ,l < 4 → ∃ P V:E,P ≠ 0/\(∀ x,0 ≤ ord x P) ∧
   jO P < 2*(2:ℤ)^l/\Y₀/∂ Y₀ = P + (V^2)^(2^l)

lemma nz {A:E} (d: ∂ A ≠ 0):A ≠ 0:= by
 intro h
 apply d
 rw[h,umm]

lemma uzS (A:E): ∂ (A^2) = 0:= by
 rw[pow_two,TA,mul_comm A,CharTwo.add_self_eq_zero]

lemma add_zero (A:E):A + A = 0:= CharTwo.add_self_eq_zero _


lemma bcE (a b:E) (d:ℕ):
 (a+b)^(2^d) = a^(2^d)+b^(2^d):=
 add_pow_char_pow _ _ 2 d

lemma bmD {A V:E} (a:∂ V=0): ∂ (A+V)=∂ A:= by
 rw[ufR,a,_root_.add_zero]

lemma mli {l:ℕ} (d:l<4) {p n a b:ℤ} (c:p=(2:ℤ)^l)
 (e:n-n%2 ≤ p*a) (f:a-a%2 ≤ b):max (n-n%16) (n+2-(n+2)%16-4) ≤ p*b:= by
 rw[max_le_iff]
 subst p
 interval_cases l <;> norm_num at * <;> omega


lemma dsB {A:E} (a:A≠0) (b:∂ A≠0) (x:F):
 ord x (A/∂ A)≤ord x A%2:= by
 rw[Xq x a b]
 have:=ugV x a b
 omega

lemma eiV {A:E} (b:A≠0) (a:∂ A≠0):
 1 ≤ jO (A/∂ A):= by
 rw[ufz b a]
 have:=ujh A a
 omega

variable {Y₀ M U:FractionRing (Polynomial F)} {l:Nat}

lemma Xd (s:Split Y₀) (A:E) (g:l<4)
 (d:A+Y₀/∂ Y₀=U^(2^l)) (du:∂ U≠0):
 ∃ P W:E,P≠0/\(∀x,0≤ord x P)/\jO P<2*(2:ℤ)^l ∧
  W≠0 ∧ ∂ W=∂ U/\A+P=W^(2^l):= by
 obtain⟨P,V,f,a,e,c⟩:=s.split l g
 have b:∂ (U+V^2)=∂ U:=by rw[ufR,uzS,_root_.add_zero]
 refine⟨P,U+V^2,f,a,e,nz (by rw[b];exact du),b,?_⟩
 rw[bcE,←d,c,←add_assoc,add_assoc (A+P),add_zero,_root_.add_zero]

lemma ejv (s:Split Y₀) (h:M≠0) (f:∂ M≠0) (j:l<4)
 (m:M/∂ M+Y₀/∂ Y₀=U^(2^l)) (du:∂ U≠0):
 jO ((∂ U)^(2^l)/(M/∂ M)^2) ≤ 0:= by
 obtain⟨P,W,q,_,n,k,g,e⟩:=Xd s _ j m du
 have d:=div_ne_zero h f
 have p:M/∂ M+P≠0:=by rw[e];exact pow_ne_zero _ k
 have a:=ukm p
 rw[e,El k,Nat.cast_pow,Nat.cast_ofNat] at a
 have c:∂ W≠0:=by rw[g];exact du
 have b:=ujh W c
 rw[g] at b
 have o:=eiV h f
 rw[ufz (pow_ne_zero _ du) (pow_ne_zero _ d),El du,
   El d,Nat.cast_pow,Nat.cast_ofNat]
 clear*-j n a b o
 interval_cases l <;> norm_num at * <;> omega

lemma cNm (s:Split Y₀) (j:M≠0) (g:∂ M≠0) (k:l<4)
 (n:M/∂ M+Y₀/∂ Y₀=U^(2^l)) (du:∂ U≠0) (x:F):
 -2*(ord x M%2) ≤ ord x ((∂ U)^(2^l)/(M/∂ M)^2):= by
 obtain⟨P,W,p,d,_,f,h,e⟩:=Xd s _ k n du
 have a:=div_ne_zero j g
 have q:M/∂ M+P≠0:=by rw[e];exact pow_ne_zero _ f
 have m:=ulG x a p q
 rw[e,tI x f,Nat.cast_pow,Nat.cast_ofNat] at m
 have c:∂ W≠0:=by rw[h];exact du
 have b:=ugV x f c
 rw[h] at b
 have o:=dsB j g x
 have r:=d x
 rw[Xq x (pow_ne_zero _ du) (pow_ne_zero _ a),tI x du,
   tI x a,Nat.cast_pow,Nat.cast_ofNat]
 clear*-k m b o r
 interval_cases l <;> norm_num at * <;> omega

variable {f:FractionRing (Polynomial F)}

lemma derivative_one: ∂ (1:E) = 0:= by
 rw[←one_pow (2:ℕ),uzS]

lemma fOn (d:∂ f≠0) (x:F):
 ord x (f+1)-ord x (f+1)%2 ≤ ord x (∂ f):= by
 have c:∂ (f+1)=∂ f:=bmD derivative_one
 have a:∂ (f+1)≠0:=by rw[c];exact d
 have b:=ugV x (nz a) a
 rwa[c] at b

lemma iGV (s:Split Y₀) (b:∂ f≠0) (x:F)
 (e:0≤ord x Y₀) (d:ord x (∂ Y₀)=0) (c:ord x f=0)
 (j:12≤ord x (f+1)):
 ord x (∂ (Y₀*f))=0:= by
 have g:=fOn b x
 have h:=uiJ x (mul_ne_zero s.dy (nz b)) (mul_ne_zero s.nz b) (by
   rw[sC x s.dy (nz b),sC x s.nz b]
   omega)
 rw[TA,h.2,sC x s.dy (nz b),d,c,_root_.add_zero]

/-- With a unit derivative of the product,the Xd quotient measures
the logarithmic derivative exactly,including both amW factors. -/
lemma cNb (s:Split Y₀) (a:∂ f≠0) (c:∂ (Y₀*f)≠0) (x:F)
 (g:ord x (∂ Y₀)=0) (d:ord x f=0) (e:0<ord x Y₀+ord x (∂ f/f)):
 ord x (∂ (Y₀*f))=0 ∧
 ord x (Y₀*f/∂ (Y₀*f)+Y₀/∂ Y₀)=ord x (∂ f/f)+2*ord x Y₀:= by
 rw[Xq x a (nz a),d,sub_zero] at e ⊢
 have h:=uiJ x (mul_ne_zero s.dy (nz a)) (mul_ne_zero s.nz a) (by
   rw[sC x s.dy (nz a),sC x s.nz a,g,d]
   omega)
 have b:ord x (∂ (Y₀*f))=0:=by
  rw[TA,h.2,sC x s.dy (nz a),g,d,_root_.add_zero]
 refine⟨b,?_⟩
 have j:Y₀*f/∂ (Y₀*f)+Y₀/∂ Y₀=Y₀^2*∂ f/(∂ (Y₀*f)*∂ Y₀):=by
  rw[div_add_div _ _ c s.dy]
  congr 1
  rw[TA]
  linear_combination (Y₀*f*∂ Y₀)*CharTwo.two_eq_zero (R:=E)
 rw[j,Xq x (mul_ne_zero (pow_ne_zero 2 s.nz) a) (mul_ne_zero c s.dy),
   sC x (pow_ne_zero 2 s.nz) a,tI x s.nz,sC x c s.dy,b,g]
 norm_num
 omega

lemma fyn (a:∂ f≠0) (x:F) (e:ord x f=0) (b:ord x (f+1)%2=1):
 ord x (∂ f/f)=ord x (f+1)-1:=by
 have c:∂ (f+1)=∂ f:=bmD derivative_one
 have d:∂ (f+1)≠0:=by rw[c];exact a
 rw[Xq x a (nz a),e,sub_zero,←c]
 exact(uq2 x (nz d) b).2

lemma bdY (a:∂ f≠0) (x:F) (b:ord x f=0):
 ord x (f+1)-ord x (f+1)%2≤ord x (∂ f/f):=by
 rw[Xq x a (nz a),b,sub_zero]
 exact fOn a x

/-- An odd cRN of the QB is separated from any cRN of 32
by at least that QB. -/
lemma miX {g e D c b p:ℤ} (j:l<4) (h:p=(2:ℤ)^l) (f:32∣g)
 (d:p*c=D+2*e) (a:c-c%2≤b):
 D-8≤p*b-2*e/\(g-2*e≤p*b-2*e\/2*D-g+2*e≤p*b-2*e):= by
 subst p
 interval_cases l <;> norm_num at * <;> omega

def hEj (e D y:ℤ):Prop:=
 ∀g:ℤ,32∣g->D-8≤y/\(g-2*e≤y\/2*D-g+2*e≤y)

lemma epK (s:Split Y₀) (df:∂ f≠0) (dm:∂ (Y₀*f)≠0) (sm:l<4)
 (eq:Y₀*f/∂ (Y₀*f)+Y₀/∂ Y₀=U^(2^l)) (du:∂ U≠0) (x:F)
 (ey:0≤ord x Y₀) (uy:ord x (∂ Y₀)=0) (fu:ord x f=0)
 (nh:0<ord x (f+1)) :
 hEj (ord x Y₀) (ord x (∂ f/f)) (ord x ((∂ U)^(2^l)/(Y₀*f/∂ (Y₀*f))^2)) := by
 have mn:=mul_ne_zero s.nz (nz df)
 intro g gd
 by_cases pos:0<ord x Y₀+ord x (∂ f/f)
 ·obtain ⟨unit,ord⟩:=cNb s df dm x uy fu pos
  rw[eq,tI x (nz du),Nat.cast_pow,Nat.cast_ofNat] at ord
  rw[Xq x (pow_ne_zero _ du) (pow_ne_zero _ (div_ne_zero mn dm)),
     tI x du,tI x (div_ne_zero mn dm),Xq x mn dm,unit,
     sC x s.nz (nz df),fu,_root_.add_zero,sub_zero,Nat.cast_pow,Nat.cast_ofNat]
  exact miX sm rfl gd ord (ugV x (nz du) du)
 have lo:=bdY df x fu
 have bound:=cNm s mn dm sm eq du x
 rw[sC x s.nz (nz df),fu,_root_.add_zero] at bound
 omega

lemma hAU (s:Split Y₀) (b:∂ f≠0) (e:∂ (Y₀*f)≠0)
 (R:E) (c:Y₀*f/∂ (Y₀*f)+Y₀/∂ Y₀=R^(16:ℕ)) (x:F)
 (l:0≤ord x Y₀) (k:ord x (∂ Y₀)=0) (d:ord x f=0)
 (n:0<ord x (f+1)):
 (ord x (∂ f/f)+2*ord x Y₀)%16=0:= by
 by_cases a:0<ord x Y₀+ord x (∂ f/f)
 ·have h:=(cNb s b e x k d a).2
  have g:R≠0:=by
   intro j
   have z:ord x (0:E)=0:=by simp[ord]
   rw[c,j,zero_pow (by decide:(16:ℕ)≠0),z] at h
   omega
  rw[c,tI x g] at h
  norm_num at h
  omega
 have m:=bdY b x d
 omega

lemma mm6 (s:Split Y₀) (k:∂ f≠0) (g:l<4)
 (n:∂ (Y₀*f)=U^(2^l)) (du:∂ U≠0) (x:F)
 (p:0≤ord x Y₀) (r:12≤ord x (f+1)):
 max (ord x Y₀+ord x (f+1)-(ord x Y₀+ord x (f+1))%16) (ord x Y₀+ord x (f+1)+2-(ord x Y₀+ord x (f+1)+2)%16-4) ≤ (2:ℤ)^l*ord x (∂ U):= by
 obtain⟨V,m,o⟩:=s.simple l g
 have b:∂ (Y₀*(f+1))=(U+V)^(2^l):=by
  rw[bcE,←o,←n,mul_add,mul_one,ufR]
 have d:∂ (U+V)=∂ U:=bmD m
 have c:∂ (U+V)≠0:=by rw[d];exact du
 have e:∂ (f+1)≠0:=by rw[ufR,derivative_one,_root_.add_zero];exact k
 have a:=nz c
 have j:∂ (Y₀*(f+1))≠0:=by rw[b];exact pow_ne_zero _ a
 have h:=ugV x (mul_ne_zero s.nz (nz e)) j
 rw[b,tI x a,Nat.cast_pow,Nat.cast_ofNat,sC x s.nz (nz e)] at h
 have q:=ugV x a c
 rw[d] at q
 exact mli g rfl (by omega:ord x Y₀+ord x (f+1)-(ord x Y₀+ord x (f+1))%2 ≤ (2:ℤ)^l*ord x (U+V)) q

lemma hWw (s:Split Y₀) (A R:E) (e:A+Y₀/∂ Y₀=R^(16:ℕ))
 (c:A≠0) (x:F) (a:ord x A<0):16 ∣ ord x A:= by
 obtain⟨P,V,g,b,_,d⟩:=s.split 3 (by decide)
 have h:A+P=(R+V)^(2^4):=by
  rw[bcE,show 2^4=(16:ℕ) by decide,←e,d,←add_assoc,
   add_assoc (A+P),←pow_mul,show 2*2^3=(16:ℕ) by decide,add_zero,_root_.add_zero]
 have z:=uiJ x c g (a.trans_le (b x))
 have n:R+V≠0:=by
  intro f;apply z.1
  rw[h,f,zero_pow (by decide:2^4≠(0:ℕ))]
 rw[←z.2,h,tI x n]
 norm_num

def aY0 (m:ℤ):ℤ:= if 8≤m%16 then -8 else if 4≤m%16 then -4 else 0

lemma iF2 {a b t p:ℤ} (e:0<l) (j:l<4) (f:p=(2:ℤ)^l) (h:t%4≤1)
 (g:a-a%2≤b) (bd:t-p*a≤t%2) (c:t-p*a<0->16 ∣ t-p*a):
 aY0 t≤p*(b-a):= by
 have d:t-p*a=0\/t-p*a=1\/16 ∣ t-p*a:=by
  by_cases n:t-p*a<0
  ·exact .inr (.inr (c n))
  omega
 clear c
 unfold aY0
 subst p
 interval_cases l <;> norm_num at * <;> split_ifs <;> omega

lemma hAT (s:Split Y₀) (f:M≠0) (e:∂ M≠0)
 (R:E) (j:M/∂ M+Y₀/∂ Y₀=R^(16:ℕ)) (k:l<4) (c:∂ M=U^(2^l)) (du:∂ U≠0)
 (x:F) (m:ord x M%4≤1):
 aY0 (ord x M) ≤ ord x ((∂ U/U)^(2^l)):= by
 have a:=nz du
 have b:=dsB f e x
 have d:=hWw s _ R j (div_ne_zero f e) x
 rw[Xq x f e,c,tI x a,Nat.cast_pow,Nat.cast_ofNat] at b d
 rw[tI x (div_ne_zero du a),Xq x du a,Nat.cast_pow,Nat.cast_ofNat]
 have g:0<l:=by
  by_contra! h
  have n:l=0:=by omega
  rw[n,pow_zero,pow_one] at c
  apply du
  rw[←c]
  exact uzS (Hj M)
 exact iF2 g k rfl m (ugV x a du) b d

lemma fTm (s:Split Y₀) (a:∂ f≠0) (k:∂ (Y₀*f)≠0) (g:l<4)
 (c:∂ (Y₀*f)=U^(2^l)) (du:∂ U≠0) (x:F)
 (d:0≤ord x Y₀) (m:ord x Y₀≤1) (j:ord x (∂ Y₀)=0)
 (e:ord x f=0) (n:0<ord x (f+1))
 (b:aY0 (ord x (Y₀*f))≤ord x ((∂ U/U)^(2^l))):
 max (ord x Y₀+ord x (f+1)-(ord x Y₀+ord x (f+1))%16) (ord x Y₀+ord x (f+1)+2-(ord x Y₀+ord x (f+1)+2)%16-4)≤ord x ((∂ U/U)^(2^l)):= by
 by_cases h:ord x Y₀+ord x (f+1)<14
 ·rw[sC x s.nz (nz a),e,_root_.add_zero] at b
  unfold aY0 at b
  rw[max_le_iff]
  split_ifs at b <;> omega
 have q:=mm6 s a g c du x d (by omega)
 have z:=iGV s a x d j e (by omega)
 rw[c,tI x (nz du),Nat.cast_pow,Nat.cast_ofNat] at z
 rw[tI x (div_ne_zero du (nz du)),Xq x du (nz du),Nat.cast_pow,Nat.cast_ofNat,mul_sub,z,sub_zero]
 exact q


def aqf (a f:E) (x:F):Prop:=
  0≤ord x a/\ord x a≤1/\ord x (∂ a)=0/\ord x f=0/\0<ord x (f+1)

def eGW (a f T:E):Prop:=
  (∀x:F,-2*(ord x (a*f)%2)≤ord x T) ∧
  ∀x:F,aqf a f x->hEj (ord x a) (ord x (∂ f/f)) (ord x T)

def f7f (b f T:E):Prop:=
  (∀x:F,aY0 (ord x (b*f))≤ord x T) ∧
  ∀x:F,aqf b f x->(ord x (∂ f/f)+2*ord x b)%16=0 ∧
   max (ord x (f+1)+ord x b-(ord x (f+1)+ord x b)%16) (ord x (f+1)+ord x b+2-(ord x (f+1)+ord x b+2)%16-4)≤ord x T

/-- Three enU for the aY1 QB-of-two level. Removing the
simple amW contribution from the dxT logarithmic derivative
lets us distinguish the two att without a degree Di at infinity. -/
lemma three (s:Split Y₀) (d:∂ f≠0) (w:∀x:F,ord x (Y₀*f)%4≤1):
 (∃R:E,∂ (Y₀*f)=R^(2^4)) ∨
 ∃ T:E,jO T≤0/\(eGW Y₀ f T\/f7f Y₀ f T):= by
 have t:=mul_ne_zero s.nz (nz d)
 rcases u84 (∂ (Y₀*f)) 4 with ⟨R,e⟩|⟨l,u,W,a,o⟩
 ·exact Or.inl ⟨R,e⟩
 have b:∂ (Y₀*f)≠0:=by rw[o];exact pow_ne_zero _ (nz a)
 right
 rcases u84 (Y₀*f/∂ (Y₀*f)+Y₀/∂ Y₀) 4 with ⟨R,e⟩|⟨h,r,U,p,q⟩
 ·have n:=utG (nz a) a
  have y:=div_ne_zero a (nz a)
  have c:=fun x=>hAT s t b R e u o a x (w x)
  refine⟨_,?_,Or.inr ⟨c,?_⟩⟩
  ·rw[El y]
   exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)
  rintro x ⟨g,v,m,j,k⟩
  refine⟨hAU s d b R e x g m j k,?_⟩
  rw[add_comm (ord x (f+1))]
  exact fTm s d b u o a x g v m j k (c x)
 refine⟨_,ejv s t b r q p,Or.inl ⟨cNm s t b r q p,?_⟩⟩
 rintro x ⟨g,_,m,j,k⟩
 exact epK s d b r q p x g m j k
end ProximityPrize.SubmissionBinaryLower.T60.Z5
end EarlierProof

namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl lY Fl ubQ
section
open jZ ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] jF
set_option maxHeartbeats 720000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:kA} {s:pX D} {p q r:K[X]} {R T:E}
variable {A:CQ s p q R T}
variable {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q}
local notation "jK" => algebraMap K L
private lemma fuD {a:K[X]} (b:a≠0):ji a≠0:=
 (_root_.map_ne_zero_iff ji (IsFractionRing.injective K[X] E)).mpr b
lemma agf {a:K[X]} (b:a≠0):ext (ji a)≠0:=
 (_root_.map_ne_zero_iff ext (ext).injective).mpr (fuD b)

lemma aZU:rationalDerivative (ext (A.Rq B))=(ext (ji B.den))^4:=by
 have a (p:K[X]):(p^2).derivative=0:=by
  rw[pow_two,derivative_mul,mul_comm (derivative p) p]
  exact CharTwo.add_self_eq_zero _
 have b (p:K[X]):(p^4).derivative=0:=by rw[show (4:ℕ)=2*2 by decide,pow_mul,a]
 have c:(Kr (C A.eta) B.num B.den).derivative=B.den^4:=by
  simp only[Kr,derivative_add,derivative_mul,b,derivative_X,a,mul_zero,zero_mul,add_zero,zero_add,mul_one]
 change rationalDerivative (ext (algebraMap K[X] E (Kr (C A.eta) B.num B.den)))=_
 rw[uh8,ufU,c,map_pow,map_pow]

private lemma jby {F:Type*} [Field F] [CharP F 2] {u v a b c:F}
 (e:a≠0) (f:b≠0) (h:u*b^128=a^4*v+c^128):
 v / b^128=(u+(c/b)^128)/a^4:=by
 have d:=pow_ne_zero 128 f
 rw[div_pow,div_eq_div_iff d (pow_ne_zero 4 e),add_mul,div_mul_cancel₀ _ d,h,
    add_assoc,CharTwo.add_self_eq_zero,add_zero,mul_comm]

lemma cpH (J e:K[X]) (G:e≠0) (q:A.tA B=J^(2^5)) (k:B.den=e^(2^5)):
 Z5.Split (ext (A.Rq B)):= by
 let g:=ext (ji J)
 let d:=ext (ji e)
 let f:=ext (ji (C A.gamma))
 let j:=ext (A.Rq B)
 have m:=agf (C_ne_zero.mpr A.gamma_ne)
 have D:=agf G
 have w:rationalDerivative j=d^128:=by
  dsimp only[j,d]
  rw[aZU,k,map_pow,map_pow,←pow_mul]
  rfl
 refine⟨(_root_.map_ne_zero_iff ext (ext).injective).mpr (A.ulL B),?_,?_,?_⟩
 ·rw[w]
  exact pow_ne_zero _ D
 ·intro l O
  refine⟨(d^(2^(6-l)))^2,Z5.uzS _,?_⟩
  rw[w,←pow_mul,←pow_mul,show (2:ℕ)^(6-l)*(2*2^l)=128 by interval_cases l <;> decide]
 intro l O
 have s:jF*B.den^4=(C A.gamma)^4*Kr (C A.eta) B.num B.den+(A.tA B)^4:=B.amW
 rw[q,k,←pow_mul e,←pow_mul J,show (2:ℕ)^5*4=128 from rfl] at s
 have h:=congrArg (fun p:K[X]=>ext (ji p)) s
 simp only[map_mul,map_pow,map_add] at h
 have H:j/rationalDerivative j=(ext (ji jF)+(g/d)^128)/f^4:=by
  rw[w]
  apply jby (a:=f) (b:=d) (c:=g) m D
  dsimp only[j,CQ.Rq,g,f,d]
  rw[k]
  exact h
 obtain⟨u,r,y,o,_,z⟩:=usP (l+1) (by omega)
 have v:u≠0:=by intro N;rw[N,natDegree_zero] at y;omega
 obtain⟨t,M⟩:=IsAlgClosed.exists_pow_nat_eq ((jK A.gamma)^4) (n:=2^(l+1)) (by positivity)
 let c:=algebraMap L[X] EL (C t)
 have I:c^(2^(l+1))=f^4:=by
  change (algebraMap L[X] EL (C t))^_=(ext (algebraMap K[X] E (C A.gamma)))^4
  rw[extend_algebraMap,Polynomial.map_C,←map_pow,←map_pow,M,map_pow,map_pow]
 let V:=(ext (ji r)+(g/d)^(2^(6-l)))/c
 refine⟨ext (ji u)/f^4,V,div_ne_zero (agf v) (pow_ne_zero 4 m),?_,?_,?_⟩
 ·intro x
  rw[Xq x (agf v) (pow_ne_zero 4 m),tI x m,uiZ,LD]
  simp
 ·rw[ufz (agf v) (pow_ne_zero 4 m),El m,
     uec jK _ (fuD v),uec jK _ (fuD (C_ne_zero.mpr A.gamma_ne))]
  simp only[ji,spatialDegree_algebraMap,natDegree_C,Nat.cast_zero,mul_zero,sub_zero]
  rw[pow_succ'] at o
  exact_mod_cast o
 ·rw[H,z,map_add,map_add,map_pow,map_pow,←pow_mul V,←pow_succ' (2:ℕ)]
  dsimp only[V]
  rw[div_pow _ c,I,Z5.bcE,←pow_mul (g/d),show (2:ℕ)^(6-l)*2^(l+1)=128 by interval_cases l <;> decide,
      ←add_div,add_assoc]
end
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTZ5Locator67
