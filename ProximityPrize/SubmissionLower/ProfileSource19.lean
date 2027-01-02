import ProximityPrize.SubmissionLower.ProfileCore19
set_option autoImplicit false
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
section
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
namespace aaa.adI.Mix.Profile
/-- Each interior node splits the longer dimension, with weight scaled by four. -/
inductive a5l where
 | leaf:a5l
 | branch:a5l→a5l→a5l
def scan(p:qrF)(N W m r s:Nat)(t:a5l)(a b l h:Nat):Bool:=
 let lo:=max a ((l+3)/4)
 let hi:=min h (3*b+24/m)
 match t with
 | .leaf=>
  if b<lo then true else if hi<l then true else
   direct p b hi r m (N-m*lo) (min (W-m*l) (3*(N-m*lo)+24)) s
 | .branch left right=>
  if 4*(hi-l)<b-lo then
   let k:=(lo+b)/2
   scan p N W m r s left lo k l hi &&
   scan p N W m r s right (k+1) b l hi
  else
   let k:=(l+hi)/2
   scan p N W m r s left lo b l k &&
   scan p N W m r s right lo b (k+1) hi
def check(p:qrF)(N W R m r:Nat)(t:a5l):Bool:=
 let s:=R-m*r
 scan p N W m r s t r ((N-s)/m) (2*r) ((W-2*s)/m)
/-- The leading and (when appropriate) self-resultant tests must not
    eliminate the actual Z degree, even on an enlarged rectangle. -/
def qrG(p:qrF)(n w r q Q:Nat):Prop:=
 ∀a b:Nat,n≤a→w≤b →
  ∃f∈options p true a b r Q,f.q=q
/-- For a pair F^m G, whenever each factor is tested at enlarged upper
    bounds, the true Z degrees occur and the two laws are compatible. -/
def qrH(p:qrF)(m r s n w q v u j:Nat):Prop:=
 ∀a b c d:Nat,n≤a→w≤b→v≤c→u≤d →
  ∃f∈options p true a b r (24/m),f.q=q ∧
   (s=0∨ ∃g∈options p (decide (m=2∨m=3∧r=1)) c d s 24,
     g.q=j∧separate a b c d m f g=false)
structure Pair(p:qrF) (N W R m r:Nat) where
 n:Nat
 w:Nat
 q:Nat
 v:Nat
 u:Nat
 j:Nat
 qrK:r≤n
 qrU:2*r≤w
 qrS:R-m*r≤v
 qrR:2*(R-m*r)≤u
 deg:m*n+v≤N
 wt:m*w+u≤W
 order:m*q+j≤24
 qrL:q≤n
 wtF:w≤3*n+q
 wtG:u≤3*v+j
 joint:qrH p m r (R-m*r) n w q v u j
def qrE(p:qrF)(N W R m r:Nat):Prop:=Pair p N W R m r→False
/-- In the mixed triple/square case the first factor has contact one.
    The remaining factors have total contact at least twelve. -/
structure Mixed(p:qrF) where
 n:Nat
 w:Nat
 q:Nat
 qrM:q≤8
 qrU:2≤w
 qrT:w≤114
 lsd:n≤230
 ai0:w≤3*n+q
 first:qrG p n w 1 q 8
 r:Nat
 rpos:1≤r
 qrP:r≤6
 second:Pair p (703-3*n) (368-3*w) 12 2 r
/-- Numerical content of the conditional profile theorem. -/
structure oA9(p:qrF):Prop where
 aaS:6≤p.lower 703 368 15 25 0∧Law.aKV ⟨678,268,6⟩=true
 square:∀q, ¬qrG p 703 368 15 q 24
 auB:∀m r,2≤ m→m≤15→1≤r→ r≤(15+m-1)/m →
   qrE p 703 368 15 m r
 mixed:Mixed p→False
variable{p:qrF}{N W R m r s n w q v u j:Nat}
private lemma qrI{α:Type}{xs:List α}:xs.isEmpty=true↔xs=[]:=by
 cases xs<;>simp
private lemma qrJ{α:Type}{xs:List α}{x:α}(h:x∈xs):
  xs.isEmpty=false:=by
 cases xs<;>simp_all
lemma qrH.aPM(h:qrH p m r s n w q v u j)
  {a b c d:Nat}(hn:n≤a)(hw:w≤b)(hv:v≤c)(hu:u≤d):
  direct p a b r m c d s=true→False:=by
 obtain⟨f,hf,_,hs⟩:=h a b c d hn hw hv hu
 have ef:(options p true a b r (24/m)).isEmpty=false:=
  qrJ hf
 unfold direct
 simp only[ef,Bool.false_eq_true, ↓reduceIte]
 rcases hs with hs | ⟨g,hg,_,hfg⟩
 · simp[hs]
 intro h0
 split at h0
 · contradiction
 split at h0
 · rename_i he
   rw[qrI] at he
   exact List.ne_nil_of_mem hg he
 have h1:=List.all_eq_true.mp h0 f hf
 have h2:=List.all_eq_true.mp h1 g hg
 exact Bool.false_ne_true (hfg.symm.trans h2)
lemma Pair.bld{N' W':Nat}(F:Pair p N W R m r)(hn:N≤N')(hw:W≤W'):
  Nonempty (Pair p N' W' R m r):=
 ⟨{ F with deg:=Nat.le_trans F.deg hn,wt:=Nat.le_trans F.wt hw }⟩
lemma Pair.qrN(F:Pair p N W R m r)(hm:0< m)(t:a5l)
  (a b l h:Nat)(ha:a≤F.n)(hb:F.n≤b)
  (hl:l≤F.w)(hh:F.w≤h):
  scan p N W m r (R-m*r) t a b l h=true→False:=by
 have hq:F.q≤24/m:=by
  rw[Nat.le_div_iff_mul_le hm,Nat.mul_comm]
  exact Nat.le_of_add_right_le F.order
 have hj:F.j≤24:=Nat.le_of_add_left_le F.order
 induction t generalizing a b l h with
 | leaf=>
  have ihn:=F.qrL
  have ihw:=F.wtF
  have ilo:max a ((l+3)/4)≤F.n:=by omega
  have ihi:F.w≤ min h (3*b+24/m):=by omega
  have iv:F.v≤N-m*(max a ((l+3)/4)):=by
   have hh₁:=Nat.mul_le_mul_left m ilo
   have hh₂:=F.deg
   omega
  have iu:F.u≤ min (W-m*l) (3*(N-m*(max a ((l+3)/4)))+24):=by
   have hh₁:=Nat.mul_le_mul_left m hl
   have hh₂:=F.wt
   have hh₃:=F.wtG
   omega
  rw[scan]
  simp only[if_neg (Nat.not_lt.mpr (Nat.le_trans ilo hb)),if_neg (Nat.not_lt.mpr (Nat.le_trans hl ihi))]
  exact F.joint.aPM hb ihi iv iu
 | branch x y ihx ihy=>
  have ihn:=F.qrL
  have ihw:=F.wtF
  have ilo:max a ((l+3)/4)≤F.n:=by omega
  have ihi:F.w≤ min h (3*b+24/m):=by omega
  rw[scan]
  dsimp only
  split
  · intro h0
    simp only[Bool.and_eq_true] at h0
    obtain⟨hx,hy⟩:=h0
    by_cases hc:F.n≤(max a ((l+3)/4)+b)/2
    · exact ihx _ _ _ _ ilo hc hl ihi hx
    exact ihy _ _ _ _ (Nat.lt_of_not_le hc) hb hl ihi hy
  · intro h0
    simp only[Bool.and_eq_true] at h0
    obtain⟨hx,hy⟩:=h0
    by_cases hc:F.w≤(l+min h (3*b+24/m))/2
    · exact ihx _ _ _ _ ilo hb hl hc hx
    exact ihy _ _ _ _ ilo hb (Nat.lt_of_not_le hc) ihi hy
theorem certify(hm:0< m)(t:a5l)
  (h:check p N W R m r t=true):qrE p N W R m r:=by
 intro F
 have hu:F.n≤(N-(R-m*r))/m:=by
  rw[Nat.le_div_iff_mul_le hm,Nat.mul_comm]
  have h1:=F.qrS
  have h2:=F.deg
  omega
 have hv:F.w≤(W-2*(R-m*r))/m:=by
  rw[Nat.le_div_iff_mul_le hm,Nat.mul_comm]
  have h1:=F.qrR
  have h2:=F.wt
  omega
 exact F.qrN hm t _ _ _ _ F.qrK hu F.qrU hv h
theorem qrO(h:regular p=true):
  (6≤p.lower 703 368 15 25 0∧Law.aKV ⟨678,268,6⟩=true) ∧
  ∀q, ¬qrG p 703 368 15 q 24:=by
 unfold regular at h
 simp only[Bool.and_eq_true,decide_eq_true_eq,qrI] at h
 refine⟨h.1, ?_⟩
 intro q hq
 obtain⟨f,hf,_⟩:=hq 703 368 (Nat.le_refl _) (Nat.le_refl _)
 exact List.ne_nil_of_mem hf h.2
/-- Closed integer intervals used to combine the finite checks. -/
def Span(P:Nat→ Prop)(a b:Nat):Prop:=
 ∀i,a≤ i→i≤b→ P i
theorem Span.cons{P:Nat→ Prop}{a b:Nat}
  (h:P a)(adu:Span P (a+1) b):Span P a b:=by
 intro i hai hib
 rcases Nat.eq_or_lt_of_le hai with h'|h'
 · exact h' ▸ h
 exact adu i h' hib
theorem Span.single{P:Nat→ Prop}{a:Nat}(h:P a):Span P a a:=by
 intro i hai hia
 exact(Nat.le_antisymm hai hia) ▸ h
def qrC(p:qrF)(m:Nat):Prop:=
 Span (qrE p 703 368 15 m) 1 ((15+m-1)/m)
def qrD(p:qrF)(l u:Nat):Prop:=
 ∀F:Mixed p,l≤F.w→F.w≤u→False
theorem qrD.join{l k u:Nat}
  (a:qrD p l k)(b:qrD p (k+1) u):qrD p l u:=by
 intro F hl hu
 rcases Nat.lt_or_ge k F.w with h|h
 · exact b F h hu
 exact a F hl h
def qrQ(p:qrF)(b u:Nat):Bool:=
 (options p true (b-1) (min u (3*(b-1)+8)) 1 8).isEmpty
theorem aBo{b u:Nat}(h:qrQ p b u=true)
  (F:Mixed p)(hu:F.w≤u):b≤F.n:=by
 by_contra hnot
 have hn:F.n≤b-1:=by omega
 have hw:F.w≤ min u (3*(b-1)+8):=by
  have h₁:=F.ai0
  have h₂:=F.qrM
  omega
 obtain⟨f,hf,_⟩:=F.first _ _ hn hw
 exact List.ne_nil_of_mem hf (qrI.mp h)
theorem qrD.cap{l u:Nat}(h:qrQ p 231 u=true):qrD p l u:=by
 intro F _ hu
 have h₁:=aBo h F hu
 have h₂:=F.lsd
 omega
theorem qrD.split{l u:Nat}(b:Nat)(h:qrQ p b u=true)
  (h':Span (qrE p (703-3*b) (368-3*l) 12 2) 1 6):qrD p l u:=by
 intro F hl hu
 have h₁:=aBo h F hu
 have hn:703-3*F.n≤703-3*b:=by omega
 have hw:368-3*F.w≤368-3*l:=by omega
 obtain⟨G⟩:=F.second.bld hn hw
 exact h' F.r F.rpos F.qrP G
theorem assemble(hs:regular p=true)(hm:Span (qrC p) 2 15)
  (ht:qrD p 2 114):oA9 p:=by
 obtain⟨h₁,h₂⟩:=qrO hs
 refine⟨h₁,h₂,?_,?_⟩
 · exact fun m r h₁ h₂ h₃ h₄=>hm m h₁ h₂ r h₃ h₄
 exact fun F=>ht F F.qrU F.qrT
end aaa.adI.Mix.Profile
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option exponentiation.threshold 2000
namespace aaa.adI.Mix.Profile
/-- Each pair is an upper right corner. W speeds are relative to (212,91). -/
def qr5:List (Nat×Nat):=
 [(10,36),(17,35),(23,34),(30,33),(36,32),(42,31),(47,30),(53,29),(58,28),(63,27),(68,26),(73,25),(77,24),(82,23),(86,22),(91,21),(95,20),(99,19),(103,18),(108,17),(112,16),(116,15),(120,14),(123,13),(131,11),(139,9),(146,7),(150,6),(157,4),(160,3),(164,2),(167,1),(171,0)]
def bog:List (Nat×Nat):=
 [(194,102),(201,101),(206,100),(210,99),(214,98),(217,97),(221,91),(227,89),(240,84),(245,66),(254,60),(262,51),(264,43)]
def qr1(xs:List (Nat×Nat))(code bits size:Nat):Bool:=
 (List.range size).all fun n=>
  xs.any fun c=>decide (n≤c.1∧((code >>> (bits*n))%(2^bits))≤c.2+1)
private theorem aAS{xs:List (Nat×Nat)}{code bits size n w:Nat}
  (bound:code<2^(bits*size))(dQN:qr1 xs code bits size=true)
  (pay:w<((code >>> (bits*n))%(2^bits))):
  ∃c∈xs,n≤c.1∧w≤c.2:=by
 have small:n<size:=by
  by_contra h
  have h₁:bits*size≤bits*n:=Nat.mul_le_mul_left bits (Nat.le_of_not_lt h)
  have h₂:code<2^(bits*n):=
   Nat.lt_of_lt_of_le bound (Nat.pow_le_pow_right (by decide:0<2) h₁)
  rw[Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt h₂,Nat.zero_mod] at pay
  omega
 have h₁:=List.all_eq_true.mp dQN n (List.mem_range.mpr small)
 obtain⟨c,hc,hcov⟩:=List.any_eq_true.mp h₁
 simp only[decide_eq_true_eq] at hcov
 exact⟨c,hc,hcov.1,Nat.le_of_lt_succ (Nat.lt_of_lt_of_le pay hcov.2)⟩
private theorem qr3:qr1 qr5 qrY 6 172=true:=by decide+kernel
private theorem qr7:qr1 bog qr0 7 265=true:=by decide+kernel
theorem qr6{x y:Nat}(h:qrZ x y=true):
  ∃c∈qr5,x≤c.1∧y≤c.2:=
 aAS (by decide+kernel:qrY<2^(6*172)) qr3 (of_decide_eq_true h)
theorem boi{x y:Nat}(h:boh x y=true):
  ∃c∈bog,x≤c.1∧y≤c.2:=
 aAS (by decide+kernel:qr0<2^(7*265)) qr7 (of_decide_eq_true h)
/-- On horizontal strip i < x ≤ i+1 the ordinate of the descending segment
    is bounded by its value at i. -/
def qr2(a b c d:Nat):Bool:=
 (List.range (c-a)).all fun t=>
  qrZ (a+t+1) (((c-a)*b-t*(b-d)+(c-a)-1)/(c-a))
theorem qr4:qr2 1 36 73 24=true∧qr2 73 24 165 0=true:=by
 decide+kernel
theorem bof:boh 201 101=true∧boh 217 97=true:=by decide+kernel
end aaa.adI.Mix.Profile
end
section
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
namespace aaa.adI.Mix.Profile
/-- Y v asserts a nonzero law with the two degree bounds in v and the order
    lower bound v.t. Its auxiliary X degree is at most v.t * 256731840. -/
structure NoY(Y:Law→ Prop):Prop where
 aKV:∀v,Y v→0<v.t→v.n≤1000000→v.w≤1000000→v.aKV=false
 aax:∀v u,Y v→Y u→0<v.t→0<u.t →
  v.n≤1000000→v.w≤1000000→u.n≤1000000→u.w≤1000000 →
  Profile.aax v u=false
/-- A positive-contact product. A coefficient identically zero has no hit. -/
structure kCi where
 n:Nat
 w:Nat
 q:Nat
 r:Nat
 hit:Nat→Nat→ Prop
def kCi.empty:kCi:=⟨0,0,0,0,fun _ _=>False⟩
def Edge.dOW(a:Edge)(n w j t e:Nat):Prop:=
 a.c*e<a.x*(n-j-t)+a.y*(w-4*j-2*t)
/-- Consequences of a nonzero coefficient after taking a normal derivative
    of order t. The actual post-differentiation Z degree is j. -/
def Exposed(p:qrF)(f:kCi)(i t:Nat):Prop:=
 ∃j,i≤j∧f.r-t≤j∧j+t≤f.n∧4*j+2*t≤f.w ∧
  qrZ ((f.n-j-t+(f.r-t)-1)/(f.r-t)) ((f.w-4*j-2*t+(f.r-t)-1)/(f.r-t))=false ∧
  (p.a.dOW f.n f.w j t (f.r-t)∨p.b.dOW f.n f.w j t (f.r-t))
/-- The linear test uses only the case of equality for the top coefficient.
    No regularity property of an identically vanishing coefficient is required. -/
structure Valid(p:qrF) (Y:Law→ Prop) (f:kCi):Prop where
 ai0:f.w≤3*f.n+f.q
 top:∃t,f.hit f.q t
 qsb:∀t,f.hit f.q t→f.r≤f.q+t∧f.q+t≤f.n∧4*f.q+2*t≤f.w
 speed:∀i t,i≤f.q→f.hit i t→t<f.r→Exposed p f i t
 linear:∀t,f.hit f.q t→0<f.q→t+f.q=f.r →
  ¬(p.a.linear f.n f.w f.r f.q=true∧p.b.linear f.n f.w f.r f.q=true)
 aGe:∀t,0<t→(∀e,f.hit f.q e→t≤e)→Y ⟨f.n-f.q,f.w-4*f.q,t⟩
/-- The shifted i-th coefficient has order at least the left-hand side.
    Here d counts the initial descending steps and a the strict final steps. -/
structure Shape(f:kCi) (z d a:Nat):Prop where
 top:d+z=f.r
 length:d+a≤f.q
 strict:0<f.q→a<f.q
 bound:∀i j t,i≤j→j≤f.q→f.hit j t →
  z+(d-i)+(if f.q-a< i then 1 else 0)≤ max (f.r-i) t
def qsa(Y:Law→ Prop)(f:kCi):Prop:=
 ∀z d a,Shape f z d a→2≤f.q →
  let k:=2*f.q-1
  let t:=k*z+d*(d-1)+a
  k≤2*t→Y ⟨k*f.n-f.q*f.q,k*f.w-4*f.q*f.q,t⟩
def qr8(Y:Law→ Prop)(f g:kCi):Prop:=
 ∀z d a z' d' a',Shape f z d a→ Shape g z' d' a'→0<f.q→0<g.q →
  let t:=z*g.q+z'*f.q+d*d'+min a a'
  f.q+g.q≤2*t →
   Y ⟨g.q*f.n+f.q*g.n-f.q*g.q,g.q*f.w+f.q*g.w-4*f.q*g.q,t⟩
/-- Two coprime groups F^m G. Use the empty factor when the remaining
    order is zero. Only the two indicated cases require a self-law for G. -/
structure qr9(p:qrF) (Y:Law→ Prop) (N W Q R m:Nat) where
 f:kCi
 g:kCi
 positive:1≤f.r
 cap:f.r≤(R+m-1)/m
 order:g.r=R-m*f.r
 adu:g.r=0→ g=kCi.empty
 deg:m*f.n+g.n≤N
 wt:m*f.w+g.w≤W
 qsc:m*f.q+g.q≤Q
 left:Valid p Y f
 right:0<g.r→Valid p Y g
 sf:qsa Y f
 sg:0<g.r→(m=2∨m=3∧f.r=1)→ qsa Y g
 cross:0<g.r→ qr8 Y f g
/-- The mixed case takes F^3 H^2 K with F of contact one and H,K coprime. -/
inductive Decomposition(p:qrF) (Y:Law→ Prop) (f:kCi):Prop where
 | single (h:qsa Y f)
 | repeated (m:Nat) (hm:2≤ m) (hcap:m≤15)
   (data:qr9 p Y 703 368 f.q 15 m)
 | mixed (a:kCi) (ha:Valid p Y a) (hs:qsa Y a) (hr:a.r=1)
   (hn:3*a.n+12≤703)(hw:3*a.w+24≤368)(hq:3*a.q≤f.q)
   (data:qr9 p Y (703-3*a.n) (368-3*a.w) (f.q-3*a.q) 12 2)
end aaa.adI.Mix.Profile
end
