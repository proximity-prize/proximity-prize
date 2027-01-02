import ProximityPrize.SubmissionBinaryLower.TZH4New66
set_option linter.all false

set_option Elab.async false

local notation:max "Q0" h:max => (by clear * - h;omega)
set_option Elab.async false
set_option linter.all false
private abbrev _2 {a b:Prop}(x:a)(y:b):=And.intro x y
private abbrev _q {a b c:Prop}(x:a)(y:b)(z:c):=And.intro x (And.intro y z)
private abbrev _4 {a b c d:Prop}(x:a)(y:b)(z:c)(w:d):=And.intro (And.intro x y) (And.intro z w)
private abbrev _8 {a b c d e f g h:Prop}(x1:a)(x2:b)(x3:c)(x4:d)(x5:e)(x6:f)(x7:g)(x8:h):=And.intro (And.intro (And.intro x1 x2) (And.intro x3 x4)) (And.intro (And.intro x5 x6) (And.intro x7 x8))
private abbrev _6 {a b c d e f g h j k l m n o p q:Prop}(x1:a)(x2:b)(x3:c)(x4:d)(x5:e)(x6:f)(x7:g)(x8:h)(r:j)(s:k)(t:l)(u:m)(v:n)(w:o)(x:p)(y:q):=_2 (_8 x1 x2 x3 x4 x5 x6 x7 x8) (_8 r s t u v w x y)
open ProximityPrize.SubmissionBinaryLower.ar2
namespace m4K
abbrev Wa:_F:=(_p (_s (_s oA lT) (_m 2 rX)))
abbrev Wb:_F:=(_p (_g (_s (_s oA lT) (_m 2 rX))))
abbrev Wc:_F:=(_p (_s oW (_m 8 pI)))
abbrev Wd:_F:=(_p (_s (_a (_n 7) (_m 8 pI)) oW))
abbrev We:_F:=(_p (_s sZ (_m 2 pR)))
abbrev Wf:_F:=(_p (_s (_a (_n 1) (_m 2 pR)) sZ))
abbrev Wg:_F:=(_p (_s (_s (_n 1) oI) rM))
abbrev Wh:_F:=(_p (_s (_a (_s (_s (_m 2 oJ) oD) (_m 4 rM)) (_m 3 oI)) oH))
abbrev Wn:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 6 oJ) (_m 3 oA)) (_m 3 lT)) (_m (-2) oD)) (_m (-4) oW)) (_m 12 oI)) (_m (-1) oH)) (_m (-11) rM)) (_m 4 (_m 1 qE))) (_m 1 (_m 2 pR))) (_m 1 (_m 8 pI)))))
abbrev Wo:_F:=(_p (_g (_s oW (_m 4 tP))))
abbrev Wi:_F:=(_p (_s (_a (_s (_s (_m 1 Dl) tR) oJ) oA) oD))
abbrev Wj:_F:=(_p (_g (_s (_a (_s (_s (_m 1 Dl) tR) oJ) oA) oD)))
abbrev Wk:_F:=(_p (_s (_a qE Dl) (_m 2 tS)))
abbrev Wl:_F:=(_p (_a (_s (_n 1) Dl) (_m 2 tS)))
abbrev Wm:_F:=(jQ (_p (_g rM)) (_p (_s lT (_n 1))))
end m4K
open m4K
section ProofsThinSite69
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl lY Fl ubQ
section
open jZ Hv
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] jF
set_option maxHeartbeats 1700000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:kA}{s:pX D}{p q r:K[X]}{R T:E}
variable {A:CQ s p q R T}
variable {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q}
local notation "jK" => (algebraMap K L)
lemma ejE(data:A.OR B r)(x:L)(m:ℤ){a:oY}
 (e:ax8 D x a)(M:aaH a (data.Em x m)):
 let n:=data.Em x m
 0<n.secondNumerator->n.finalSource=0->0<n.firstNumerator->n.initialSource=0:=by
 intro n t w j
 have c:a.isNode=0:=by
  have b:=M.originY1
  change a.isNode=1->n.finalSource=(if 0<n.secondNumerator then 1 else 0) at b
  rw[if_pos t,w] at b
  have g:a.isNode=0\/a.isNode=1:=by cases a<;>decide
  omega
 have k:jF*A.lU.den^4=(C A.gamma)^4*A.Y+A.G^4:=A.lU.amW
 have o:IsCoprime A.G A.lU.den:=by
  obtain⟨u,v,h⟩:=A.lU.coprime
  let d:=C A.gamma⁻¹
  have f:d*C A.gamma=1:=by rw[show d=C A.gamma⁻¹from rfl,<-C_mul,inv_mul_cancel₀ A.gamma_ne,map_one]
  refine⟨u*d,v-u*d*A.nu,?_⟩
  unfold CQ.G aDT
  calc
   _=u*(d*C A.gamma)*A.lU.num+v*A.lU.den:=by ring
   _=_:=by rw[f,mul_one,h]
 have I:jF≠0:=by
  intro z
  have h:=Hv.UZ
  rw[z,natDegree_zero] at h
  omega
 have O:ord x (ext (ji jF))=0:=e.aiF.1.trans c
 change 0<ord x (ext (ji A.G)) at j
 change ord x (ext (ji A.Y))=0
 rw[LD] at j O ⊢
 have l:(A.G.map jK).eval x=0:=by
  by_contra J
  rw[rootMultiplicity_eq_zero J,Nat.cast_zero] at j
  exact lt_irrefl _ j
 have q:(A.lU.den.map jK).eval x≠0:=by
  intro s
  obtain⟨u,v,h⟩:=o.map (Polynomial.mapRingHom jK)
  have H:=congrArg (eval x) h
  change (u*A.G.map jK+v*A.lU.den.map jK).eval x=(1:L[X]).eval x at H
  simp only[eval_add,eval_mul,eval_one,l,s,mul_zero,add_zero] at H
  exact zero_ne_one H
 have y:(jF.map jK).eval x≠0:=by
  intro z
  have u:=(rootMultiplicity_pos ((Polynomial.map_ne_zero_iff (jK).injective).mpr I)).mpr z
  omega
 have N:(A.Y.map jK).eval x≠0:=by
  intro z
  have H:=congrArg (fun p:K[X]=>(p.map jK).eval x) k
  simp only[Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,eval_mul,eval_pow,eval_add,
   z,l,mul_zero,zero_pow (by decide:(4:ℕ)≠0),add_zero] at H
  exact mul_ne_zero y (pow_ne_zero 4 q) H
 rw[rootMultiplicity_eq_zero N,Nat.cast_zero]
private lemma mLH{i r w g e q t m f c j b a y:ℤ}
    (A:0<=i)(B:i<=1)(p:0<=e)(s:e<=1)
    (h1:t=2*j+e)(h2:q=t+2*f)(h3:r=t+2*c)(h4:-i<=b)
    (h5:2*w-r<=max 0 (2*m-q)+2*i)
    (h6:f-i-(g-w)-(max 0 (q-(m+1)/2-b-i)+1)/2<=j+2*c)
    (h7:(m+1)/2>q-m->q-m-i-a=2*(g-w))
    (h8:a+b=2*t+y)(h9:y=0\/y=1)
    (d:0<g->e=0->0<f->y=0)
    (n:w=2*g+a-r)(x:g=8)(z:8<=r):w<=r+4+i:=by
  by_contra! k
  have u:2*w-r<=2*m-q+2*i:=by omega
  clear h5
  have h:0<f->e=0->y=0:=fun o l=>d (by omega) l o
  clear d
  by_cases v:q<=(m+1)/2+b+i
  ·rw[max_eq_left (by omega)] at h6
   omega
  rw[max_eq_right (by omega)] at h6
  omega
structure eAg (i v k r e w g a:ℤ):Prop where
 node:0<g->i<=e
 width:g=8->8<=r->w<=r+4+i
private lemma mLI{b:ℤ}{a:oY}{n:TerminalPointNumbers}
    (p:aaH a n)
    (k:0<n.secondNumerator->n.finalSource=0->0<n.firstNumerator->n.initialSource=0)
    (e:ugh.Site a.qW b a.RO n.determinantRoot
       (2*n.terminalDenominator+n.finalSource) n.finalSource (n.secondNumerator-n.firstDirection))
    (f:2*n.terminalDenominator+n.finalSource+a.qW<n.secondNumerator-n.firstDirection ->
       n.secondNumerator-n.firstDirection=2*n.secondNumerator+n.leading-(2*n.terminalDenominator+n.finalSource)):
    eAg a.qW a.RO n.determinantRoot (2*n.terminalDenominator+n.finalSource)
      n.finalSource (n.secondNumerator-n.firstDirection) n.secondNumerator n.leading:=by
  let r:=2*n.terminalDenominator+n.finalSource
  let w:=n.secondNumerator-n.firstDirection
  have A:r=n.firstCoefficient+2*n.crossPolynomial:=by
    have h:=p.second_factor
    have z:=p.D_eq
    unfold r
    omega
  have d:2*w-r<=max 0 (2*n.effectivePole-n.wronskianOrder)+2*a.qW:=by
    have h:=p.aJQ
    have l:=p.Di
    have v:=p.amv
    unfold w
    omega
  have c:=p.middle_plane
  unfold TerminalPointNumbers.HG TerminalPointNumbers.GP at c
  rw[p.umD] at c
  have g:n.firstNumerator-a.qW-(n.secondNumerator-w)-
      (max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-a.qW)+1)/2<=n.secondCoefficient+2*n.crossPolynomial:=by
    have t:n.secondNumerator-w=n.firstDirection:=by unfold w;omega
    rwa [t]
  have ii:=e.ii
  have s:a.qW<=1:=by cases a<;>decide
  change eAg _ _ _ r _ w _ _
  constructor
  ·intro j
   by_cases o:a.isNode=1
   ·rw[p.originY1 o,if_pos j];exact s
   have y:a.qW=0:=by clear*-o;cases a<;>simp_all[oY.isNode,oY.qW]
   rw[y];exact e.en
  intro j x
  by_cases u:w<=r+a.qW
  ·omega
  have h:=f (by exact lt_of_not_ge u)
  change w=2*n.secondNumerator+n.leading-r at h
  have q:=p.polar_exact
  unfold TerminalPointNumbers.GP at q
  have m:(n.effectivePole+1)/2>n.wronskianOrder-n.effectivePole ->
      n.wronskianOrder-n.effectivePole-a.qW-n.leading=2*(n.secondNumerator-w):=by
    unfold w;rw[sub_sub_cancel];exact q
  exact mLH ii s e.en e.eu p.second_factor p.wronskian A p.middle_lower d g
    m p.first_factor p.first_source_simple k h j x
lemma bWy(data:A.OR B r)(b:aeF A r)(x:L)
    {j l:ℕ}{z u a d:ℤ}
    (c:aBV false j l (Fb D x) (TN D x) (PA D x)
      (ord x (ext A.adO)) (2*ord x (ext (A.aeo B))+ord x (ext (A.Rq B)))
      (ord x (ext (A.Rq B))) (ord x (ext (ji (A.tA B)))-ord x (ext R))
      (ord x (ext (ji (A.tA B)))) (ord x (ext (ji (D.gj 2)))) z u a d):
    eAg (Fb D x) (PA D x) (ord x (ext A.adO))
      (2*ord x (ext (A.aeo B))+ord x (ext (A.Rq B))) (ord x (ext (A.Rq B)))
      (ord x (ext (ji (A.tA B)))-ord x (ext R))
      (ord x (ext (ji (A.tA B)))) (ord x (ext (ji (D.gj 2)))):=by
  obtain⟨kind,h⟩:=ujT D b.cap x
  obtain⟨m,p⟩:=data.alx b.p0 b.bn b.qn b.p2 b.q2 b.r2
    b.Tn b.norm b.width b.cap b.aij x h
  obtain⟨_,ai,av⟩:=h.aiF
  rw[ai,av] at c ⊢
  apply mLI p (ejE data x m h p) c.st
  have g:=c.st.k
  have e:=c.cases
  dsimp only at e
  change 2*ord x (ext (A.aeo B))+ord x (ext (A.Rq B))+kind.qW <
    ord x (ext (ji (A.tA B)))-ord x (ext R)->_
  intro f
  change ord x (ext (ji (A.tA B)))-ord x (ext R)=
    2*ord x (ext (ji (A.tA B)))+ord x (ext (ji (D.gj 2)))-
     (2*ord x (ext (A.aeo B))+ord x (ext (A.Rq B)))
  rcases e with ⟨_,u,_⟩|⟨_,_,_,⟨_,_,_,u,_⟩|⟨u,_⟩|⟨u,_⟩⟩
  ·omega
  ·exact u.resolve_left (not_le.mpr f)
  ·omega
  ·exact u
end
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsThinSite69
section ProofsTLocalF2Final70
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ}{j:ℕ}
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTLocalF2Final70
section ProofsTZ5Plain67
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
variable {i b v k r e w g a z u n D c y h d:ℤ}{j:ℕ}
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTZ5Plain67
section ProofsTLocalF2Short70
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ}{j:ℕ}
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTLocalF2Short70
section ProofsTLocalF2Wide70
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ}{j:ℕ}
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTLocalF2Wide70
section ProofsTLocalF2Guard70
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ}{j:ℕ}
lemma lRt(U:Frame 2 0 i b v k r e w g a z u n D):
  0<=6*k+3*r+1*e-2*w-4*g+12*i-1*b-11*v+4*D+1*(a-a%2)+1*(g-g%8)+2*(if 0<g then e else 0):=by
 obtain⟨st,an,zn,gd,zd,ord,lo,cs⟩:=U
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st;norm_num at ord cs gd zd;rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,F⟩;rw[if_neg (by omega: ¬0<g)]
 have G:0<=i:=Q0 ii
 have H:0<=b:=Q0 bn
 have J:0<=1-i-v:=Q0 iv
 have M:0<=e:=Q0 en
 have W:0<=r:=Q0 rn
 have S:0<=k+i:=Q0 ki
 have N:0<=2*k-w-4*v+3*i-b:=Q0 so
 have s:0<=a:=Q0 an
 have y:0<=r-e-2*((r-e)/2)/\0 <=-(r-e-2*((r-e)/2)):=Q0 er
 have d:0<=g-8*(g/8)/\0<=7+8*(g/8)-g:=by omega
 have f:0<=a-2*(a/2)/\0<=1+2*(a/2)-a:=by omega
 have t:0<=D+1:=by omega
 have h:0<=g/\0 <=-(g):=by omega
 have B:0<=r+i-w:=by omega
 have x:0<=w\/0<=w+k:=by omega
 have j:0 <=-v\/0<=r-2/\0 <=-w:=by omega
 have l:0<=1*D+k-r+w\/0<=1*D-k+r-w:=by omega
 by_contra! c
 have q:0 <=-1-((6)*k+(3)*r+(1)*e+-2*w+-4*g+(12)*i+-1*b+-11*v+(4)*(1*D)+(1)*(2*(a/2))+(1)*(8*(g/8))):=Q0 c
 exact Hc 12 (_B 6 (_B 3 (_B 1 (_L b) (_B 2 (_L k) (_L r))) (_B 4 (_L e) (_B 5 (_L w) (_L g)))) (_B 9 (_B 7 (_L i) (_B 8 (_L v) (_L D))) (_B 11 (_B 10 (_L (a/2)) (_L (g/8))) (_B 12 (_L a) (_L ((r-e)/2)))))) (_B 12 (_B 6 (_B 3 (_B 1 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 6 oJ) (_m 3 oA)) (_m 1 lT)) (_m (-2) oD)) (_m (-4) oW)) (_m 12 oI)) (_m (-1) oH)) (_m (-11) rM)) (_m 4 (_m 1 qE))) (_m 1 (_m 2 pR))) (_m 1 (_m 8 pI)))))) (_B 2 (_L (_p oI)) (_L (_p sZ)))) (_B 4 (_L Wa) (_B 5 (_L Wb) (_L Wc)))) (_B 9 (_B 7 (_L Wd) (_B 8 (_L We) (_L Wf))) (_B 10 (_L (_p (_a qE (_n 1)))) (_B 11 (_L (_p oW)) (_L (_p (_g oW))))))) (_B 18 (_B 15 (_B 13 (_L (_p oH)) (_B 14 (_L (_p (_s (_a oA oI) oD))) (_L (jQ (_p oD) (_p (_a oD oJ)))))) (_B 16 (_L (jQ (_p (_g rM)) (Bp (_p (_s oA (_n 2))) (_p (_g oD))))) (_B 17 (_L (jQ (_p (_a (_s (_a (_m 1 qE) oJ) oA) oD)) (_p (_s (_a (_s (_m 1 qE) oJ) oA) oD)))) (_L Wg)))) (_B 21 (_B 19 (_L (_p lT)) (_B 20 (_L (_p oA)) (_L (_p (_a oJ oI))))) (_B 23 (_B 22 (_L Wh) (_L _0)) (_B 24 (_L _0) (_L _0)))))) (_C 9 (-1) (_V 3 0x21601080102) (_C 10 (-1) (_V 3 0x817010a0106) (_J 14 (_J 16 (_J 15 (_V 11 0x8170216011501120410070f020e070d040b02010100) (_V 11 0x817021601150112071104100518070f040b10010100)) (_C 12 0 (_V 12 0xa1828170a160d15181403111410170e080c140b05040500) (_V 13 0x1818201708160b1502141012030e070c100b10090c030d010400))) (_J 16 (_J 15 (_V 11 0x81702160115021301120410070f050d040b04010100) (_V 11 0x817021601150112071104100518070f040b10010100)) (_C 12 0 (_V 12 0x61818170616081501110c100e0e050c0c0b03040d010300) (_V 13 0x12181817061608150c120111020e050c0c0b0c0909030d010300)))))) 22 (_6 q (_2 G s) y.1 (_2 y.2 d.1) d.2 (_2 f.1 f.2) t (_2 h.1 h.2) H (_2 B x) j (_2 l J) M (_2 W S) (_2 N iX) (_2 iX iX)) (by decide+kernel);rcases F with ⟨gr,T,fd,wf,wc⟩|⟨kn,lg,vr,un,np,wa⟩|⟨wm,wv,wp,va⟩;rw[if_pos (by omega:0<g)]
 have G:0<=i:=Q0 ii
 have O:0<=i-b:=Q0 bi
 have H:0<=b:=Q0 bn
 have P:0<=v:=Q0 vn
 have J:0<=1-i-v:=Q0 iv
 have M:0<=e:=Q0 en
 have S:0<=k+i:=Q0 ki
 have N:0<=2*k-w-4*v+3*i-b:=Q0 so
 have s:0<=a:=Q0 an
 have y:0<=z:=by omega
 have m:0<=r-e-2*((r-e)/2)/\0 <=-(r-e-2*((r-e)/2)):=Q0 er
 have d:0<=g-4*(g/4)/\0 <=-(g-4*(g/4)):=by omega
 have f:0<=g-8*(g/8)/\0<=7+8*(g/8)-g:=by omega
 have o:0<=a-2*(a/2)/\0<=1+2*(a/2)-a:=by omega
 have p:0<=1*u-z-k+r-w/\0 <=-(1*u-z-k+r-w):=by omega
 have t:0<=D+u-2*(u/2):=by omega
 have h:0<=u-2*(u/2)/\0<=1-u+2*(u/2):=by omega
 have B:0<=D+1:=by omega
 have x:0<=g-4:=by omega
 have j:0<=z/\0 <=-(z):=by omega
 have C:0 <=-v\/0<=e-1:=by omega
 have l:0<=r-g:=by omega
 have A:0<=w+r-2*g\/0<=r+i-2*g:=by omega
 have I:0<=r+i-w\/0<=w-2*g-a+r/\0 <=-w+2*g+a-r:=by omega
 by_contra! c
 have q:0 <=-1-((6)*k+(3)*r+(3)*e+-2*w+-4*g+(12)*i+-1*b+-11*v+(4)*(1*D)+(1)*(2*(a/2))+(1)*(8*(g/8))):=Q0 c
 exact Hc 12 (_B 8 (_B 4 (_B 2 (_B 1 (_L b) (_L k)) (_B 3 (_L r) (_L e))) (_B 6 (_B 5 (_L w) (_L g)) (_B 7 (_L i) (_L v)))) (_B 12 (_B 10 (_B 9 (_L D) (_L (a/2))) (_B 11 (_L (g/8)) (_L a))) (_B 14 (_B 13 (_L ((r-e)/2)) (_L z)) (_B 15 (_L u) (_B 16 (_L (g/4)) (_L (u/2))))))) (_B 21 (_B 10 (_B 5 (_B 2 (_B 1 (_L Wn) (_L (_p oI))) (_B 3 (_L (_p (_s oI oH))) (_B 4 (_L (_p sZ)) (_L (_p tR))))) (_B 7 (_B 6 (_L Wa) (_L Wb)) (_B 8 (_L (_p (_s oW (_m 4 tP)))) (_B 9 (_L Wo) (_L Wc))))) (_B 15 (_B 12 (_B 11 (_L Wd) (_L We)) (_B 13 (_L Wf) (_B 14 (_L Wi) (_L Wj)))) (_B 18 (_B 16 (_L Wk) (_B 17 (_L (_p (_s Dl (_m 2 tS)))) (_L Wl))) (_B 19 (_L (_p oH)) (_B 20 (_L (_p (_a qE (_n 1)))) (_L (_p (_s oW (_n 4))))))))) (_B 32 (_B 26 (_B 23 (_B 22 (_L (_p tR)) (_L (_p (_g tR)))) (_B 24 (_L Wm) (_B 25 (_L (_p (_s oA oW))) (_L (jQ (_p (_s (_a oD oA) (_m 2 oW))) (_p (_s (_a oA oI) (_m 2 oW)))))))) (_B 29 (_B 27 (_L (jQ (_p (_s (_a oA oI) oD)) (Bp (_p (_a (_s (_s oD (_m 2 oW)) sZ) oA)) (_p (_s (_a (_a (_g oD) (_m 2 oW)) sZ) oA))))) (_B 28 (_L (_p rM)) (_L Wg))) (_B 30 (_L (_p lT)) (_B 31 (_L (_p (_a oJ oI))) (_L Wh))))) (_B 37 (_B 34 (_B 33 (_L _0) (_L _0)) (_B 35 (_L _0) (_B 36 (_L _0) (_L _0)))) (_B 40 (_B 38 (_L _0) (_B 39 (_L _0) (_L _0))) (_B 41 (_L _0) (_B 42 (_L _0) (_L _0))))))) (_C 9 (-1) (_V 3 0x220010c0103) (_C 10 (-1) (_V 3 0x8210114010a) (_J 25 (_C 1 2 (_C 12 2 (_C 16 0 (_C 4 3 (_V 13 0x525062308210220031f011b0619081404130212030603010100) (_C 6 0 (_V 16 0x32605250824062308210220051f091b0219041304120411040d030604040100) (_C 1 0 (_V 6 0x2270125011f031c071b0112) (_V 16 0x52710260224042308210220011f011d071c041804130111010d020601040100)))) (_C 6 0 (_V 15 0x62508240a2208210220061f031d0d1b0718041603140512040f040e0100) (_V 16 0xd250424022318210620081f081d011c0c1802160a130512020f020e01060300))) (_C 15 1 (_V 14 0x824042308210220031f051d011b0119041302120208020503010100) (_V 13 0xc2404220220051f031d031c0c1b031904130412010a03070100))) (_J 26 (_J 23 (_C 12 2 (_V 12 0x623062208210220041a02190b1704130306010207010100) (_C 5 5 (_V 13 0x4240623022208210220021f061d031704130112030506010100) (_C 15 1 (_V 3 0x42501240108) (_C 10 0 (_V 4 0x8260425010a0107) (_V 11 0x8260220031f031d011b011a02190413021202010100))))) (_C 15 1 (_V 13 0x823042240211020161f091a0f19181720130e12020815010800) (_V 13 0x4230220031f011b011a0219031704130212010a010702010100))) (_C 9 0 (_C 16 1 (_C 12 2 (_J 23 (_V 15 0x626042508220821022004180b1704130211020d0306020401020b010100) (_V 13 0x2260222202108200b1f03190a180b171013071201060f010400)) (_C 15 1 (_V 14 0x282712260222202108200b1f151d0319101307120a0809050f010400) (_C 10 0 (_V 4 0x8280427010a0107) (_V 11 0x8280220031f031d011b011902180413021203010100)))) (_J 23 (_C 14 4 (_V 15 0xa26182510210620081f091d0b180117021605120c0f020e010a0c010300) (_C 2 6 (_V 15 0x32706260e240821031d082314180b1706160413060e080c01020b010100) (_C 4 7 (_V 14 0x627062608280220031d03180b1706160413060e010a01020b010100) (_C 15 1 (_V 7 0x1270224082901280123010c0208) (_C 10 0 (_V 4 0x82a0429010a0107) (_V 11 0x82a0220031f031d011b011902180413021203010100)))))) (_V 15 0x425182108200b1f01190d180c1702160e130712020f020e010a0f010400))) (_V 12 0x4240821031f031d011b011a021804130212010b03010100)))) (_V 12 0x8210220021f021e031d031c031902140413011204010100)))) 32 (_6 (_2 q G) (_q O s y) (_2 m.1 m.2) (_q d.1 d.2 f.1) (_2 f.2 o.1) (_q o.2 p.1 p.2) (_q t h.1 h.2) (_q H B x) (_2 j.1 j.2) (_q C l A) (_q I P J) (_q M S N) (_2 iX iX) (_q iX iX iX) (_q iX iX iX) (_q iX iX iX)) (by decide+kernel);rw[if_pos (by omega:0<g)]
 have G:0<=i:=Q0 ii
 have O:0<=i-b:=Q0 bi
 have H:0<=b:=Q0 bn
 have P:0<=v:=Q0 vn
 have J:0<=1-i-v:=Q0 iv
 have M:0<=e:=Q0 en
 have N:0<=2*k-w-4*v+3*i-b:=Q0 so
 have s:0<=a:=Q0 an
 have m:0<=r-e-2*((r-e)/2)/\0 <=-(r-e-2*((r-e)/2)):=Q0 er
 have d:0<=g-4*(g/4)/\0 <=-(g-4*(g/4)):=by omega
 have f:0<=g-8*(g/8)/\0<=7+8*(g/8)-g:=by omega
 have o:0<=a-2*(a/2)/\0<=1+2*(a/2)-a:=by omega
 have p:0<=1*u-z-k+r-w/\0 <=-(1*u-z-k+r-w):=by omega
 have t:0<=D+u-2*(u/2):=by omega
 have h:0<=u-2*(u/2)/\0<=1-u+2*(u/2):=by omega
 have x:0<=g-4:=by omega
 have j:0<=z/\0 <=-(z):=by omega
 have C:0 <=-v\/0<=e-1:=by omega
 have l:0<=k-r+w/\0 <=-(k-r+w):=by omega
 have A:0<=u/\0 <=-(u):=by omega
 have R:0<=r+i-g+1*D:=by omega
 by_contra! c
 have q:0 <=-1-((6)*k+(3)*r+(3)*e+-2*w+-4*g+(12)*i+-1*b+-11*v+(4)*(1*D)+(1)*(2*(a/2))+(1)*(8*(g/8))):=Q0 c
 exact Hc 12 (_B 8 (_B 4 (_B 2 (_B 1 (_L b) (_L k)) (_B 3 (_L r) (_L e))) (_B 6 (_B 5 (_L w) (_L g)) (_B 7 (_L i) (_L v)))) (_B 12 (_B 10 (_B 9 (_L D) (_L (a/2))) (_B 11 (_L (g/8)) (_L a))) (_B 14 (_B 13 (_L ((r-e)/2)) (_L z)) (_B 15 (_L u) (_B 16 (_L (g/4)) (_L (u/2))))))) (_B 21 (_B 10 (_B 5 (_B 2 (_B 1 (_L Wn) (_L (_p oI))) (_B 3 (_L (_p (_s oI oH))) (_B 4 (_L (_p sZ)) (_L Wa)))) (_B 7 (_B 6 (_L Wb) (_L (_p (_s oW (_m 4 tP))))) (_B 8 (_L Wo) (_B 9 (_L Wc) (_L Wd))))) (_B 15 (_B 12 (_B 11 (_L We) (_L Wf)) (_B 13 (_L Wi) (_B 14 (_L Wj) (_L Wk)))) (_B 18 (_B 16 (_L (_p (_s Dl (_m 2 tS)))) (_B 17 (_L Wl) (_L (_p oH)))) (_B 19 (_L (_p (_s oW (_n 4)))) (_B 20 (_L (_p tR)) (_L (_p (_g tR)))))))) (_B 31 (_B 26 (_B 23 (_B 22 (_L Wm) (_L (_p (_a (_s oJ oA) oD)))) (_B 24 (_L (_p (_g (_a (_s oJ oA) oD)))) (_B 25 (_L (_p Dl)) (_L (_p (_g Dl)))))) (_B 28 (_B 27 (_L (_p (_a (_s (_a oA oI) oW) (_m 1 qE)))) (_L (_p rM))) (_B 29 (_L Wg) (_B 30 (_L (_p lT)) (_L Wh))))) (_B 36 (_B 33 (_B 32 (_L _0) (_L _0)) (_B 34 (_L _0) (_B 35 (_L _0) (_L _0)))) (_B 39 (_B 37 (_L _0) (_B 38 (_L _0) (_L _0))) (_B 40 (_L _0) (_B 41 (_L _0) (_L _0))))))) (_C 9 (-1) (_V 3 0x21f010b0103) (_C 16 (-1) (_V 3 0x22001180110) (_C 10 (-1) (_V 3 0x82101120109) (_C 12 1 (_J 21 (_V 11 0x2221821061f081e081d0c1a02160115051101050300) (_V 12 0x2221821061f081e011c0c1a021608150511010501010300)) (_C 1 0 (_V 9 0x3230222011e011d031c071b011601110104) (_C 6 0 (_C 1 1 (_V 9 0x32503240222011e011d041b011601110104) (_J 21 (_C 2 5 (_V 11 0x82508210326021f031d041a02170b15010207010100) (_C 5 5 (_V 15 0x18210c270b261820061f081e091d0a190115021405110c0e020d0c010300) (_C 15 1 (_V 3 0x42801270107) (_C 10 0 (_V 4 0x829042801090106) (_V 14 0x10290220061f081e091d0b1a0119021601150511010e010901010300))))) (_V 15 0x10210220061f081e011c0b1a0116091501140511010e010d010902010300))) (_C 2 5 (_V 11 0x2250c2405230821021f011e031d071c041a01170100) (_C 5 6 (_V 14 0xc260b250d2418211820061f081e091d011c0c19021605110c0e0300) (_C 15 1 (_V 3 0x12604270107) (_C 10 0 (_V 4 0x828042701090106) (_V 15 0x22410280220061f081e091d011c0b1a011601140511010e010d01090300))))))))))) 31 (_6 (_2 q G) (_q O s m.1) (_2 m.2 d.1) (_q d.2 f.1 f.2) (_2 o.1 o.2) (_q p.1 p.2 t) (_q h.1 h.2 H) (_q x j.1 j.2) (_2 C l.1) (_q l.2 A.1 A.2) (_2 R P) (_q J M N) (_2 iX iX) (_q iX iX iX) (_q iX iX iX) (_q iX iX iX)) (by decide+kernel);rw[if_pos (by omega:0<g)]
 have G:0<=i:=Q0 ii
 have O:0<=i-b:=Q0 bi
 have H:0<=b:=Q0 bn
 have P:0<=v:=Q0 vn
 have J:0<=1-i-v:=Q0 iv
 have M:0<=e:=Q0 en
 have V:0<=1-e:=Q0 eu
 have N:0<=2*k-w-4*v+3*i-b:=Q0 so
 have s:0<=a:=Q0 an
 have y:0<=z:=by omega
 have m:0<=r-e-2*((r-e)/2)/\0 <=-(r-e-2*((r-e)/2)):=Q0 er
 have d:0<=g-4*(g/4)/\0 <=-(g-4*(g/4)):=by omega
 have f:0<=g-8*(g/8)/\0<=7+8*(g/8)-g:=by omega
 have o:0<=a-2*(a/2)/\0<=1+2*(a/2)-a:=by omega
 have p:0<=1*u-z-k+r-w/\0 <=-(1*u-z-k+r-w):=by omega
 have t:0<=D+u-2*(u/2):=by omega
 have h:0<=u-2*(u/2)/\0<=1-u+2*(u/2):=by omega
 have B:0<=D+1:=by omega
 have x:0<=g-4:=by omega
 have j:0<=z/\0 <=-(z):=by omega
 have C:0 <=-v\/0<=e-1:=by omega
 have l:0<=w-2*g-a+r/\0 <=-(w-2*g-a+r):=by omega
 have A:0<=2*r+i-4*v-w:=by omega
 have Q:0<=4*g+4*r-2*e+5*i+2-5*w:=by omega
 have I:0 <=-v\/0<=a-1/\0<=1-a:=by omega
 by_contra! c
 have q:0 <=-1-((6)*k+(3)*r+(3)*e+-2*w+-4*g+(12)*i+-1*b+-11*v+(4)*(1*D)+(1)*(2*(a/2))+(1)*(8*(g/8))):=Q0 c
 exact Hc 12 (_B 8 (_B 4 (_B 2 (_B 1 (_L b) (_L k)) (_B 3 (_L r) (_L e))) (_B 6 (_B 5 (_L w) (_L g)) (_B 7 (_L i) (_L v)))) (_B 12 (_B 10 (_B 9 (_L D) (_L (a/2))) (_B 11 (_L (g/8)) (_L a))) (_B 14 (_B 13 (_L ((r-e)/2)) (_L z)) (_B 15 (_L u) (_B 16 (_L (g/4)) (_L (u/2))))))) (_B 28 (_B 14 (_B 7 (_B 3 (_B 1 (_L Wn) (_B 2 (_L (_p oI)) (_L (_p (_s oI oH))))) (_B 5 (_B 4 (_L (_p sZ)) (_L (_p tR))) (_B 6 (_L Wa) (_L Wb)))) (_B 10 (_B 8 (_L (_p (_s oW (_m 4 tP)))) (_B 9 (_L Wo) (_L Wc))) (_B 12 (_B 11 (_L Wd) (_L We)) (_B 13 (_L Wf) (_L Wi))))) (_B 21 (_B 17 (_B 15 (_L Wj) (_B 16 (_L Wk) (_L (_p (_s Dl (_m 2 tS)))))) (_B 19 (_B 18 (_L Wl) (_L (_p oH))) (_B 20 (_L (_p (_a qE (_n 1)))) (_L (_p (_s oW (_n 4))))))) (_B 24 (_B 22 (_L (_p tR)) (_B 23 (_L (_p (_g tR))) (_L Wm))) (_B 26 (_B 25 (_L (_p (_a (_s (_s oD (_m 2 oW)) sZ) oA))) (_L (_p (_g (_a (_s (_s oD (_m 2 oW)) sZ) oA))))) (_B 27 (_L (_p (_s (_s (_a (_m 2 oA) oI) (_m 4 rM)) oD))) (_L (_p (_s (_a (_a (_s (_a (_m 4 oW) (_m 4 oA)) (_m 2 lT)) (_m 5 oI)) (_n 2)) (_m 5 oD))))))))) (_B 42 (_B 35 (_B 31 (_B 29 (_L (jQ (_p (_g rM)) (Bp (_p (_s sZ (_n 1))) (_p (_s (_n 1) sZ))))) (_B 30 (_L (_p rM)) (_L Wg))) (_B 33 (_B 32 (_L (_p lT)) (_L (_p (_s (_n 1) lT)))) (_B 34 (_L Wh) (_L _0)))) (_B 38 (_B 36 (_L _0) (_B 37 (_L _0) (_L _0))) (_B 40 (_B 39 (_L _0) (_L _0)) (_B 41 (_L _0) (_L _0))))) (_B 49 (_B 45 (_B 43 (_L _0) (_B 44 (_L _0) (_L _0))) (_B 47 (_B 46 (_L _0) (_L _0)) (_B 48 (_L _0) (_L _0)))) (_B 53 (_B 51 (_B 50 (_L _0) (_L _0)) (_B 52 (_L _0) (_L _0))) (_B 55 (_B 54 (_L _0) (_L _0)) (_B 56 (_L _0) (_L _0))))))) (_C 9 (-1) (_V 3 0x222010c0103) (_C 10 (-1) (_V 3 0x8230114010a) (_C 2 2 (_V 7 0x324011e051d011a011802140103) (_C 12 1 (_C 16 1 (_V 16 0x4260625082302220421051d04180414041303120211020d0306020404030100) (_C 15 1 (_C 8 (-1) (_C 4 5 (_J 28 (_V 17 0xa2902280c2606250a24082302220b1c02180616060f060e0306020301020b010100) (_V 7 0x12902250120011c011802140106)) (_V 14 0x142980272a25182428230a220f21051d031b14130a12200815060500)) (_V 15 0x428082706250524082302220321011d0118021202080306010303010100)) (_V 10 0x82706250320011e051d011a0118020703060103))) (_C 1 2 (_C 3 0 (_C 2 4 (_C 16 0 (_C 6 0 (_V 12 0x32a042905280121041d0318061401120211020d02040303) (_C 1 0 (_V 9 0x22b01280121031e071d0118021401120103) (_V 16 0x72b102a06290228082302220121031f071e021804130311030d030402030100))) (_C 15 1 (_C 6 0 (_V 17 0xc2b08290e260a25082302220821081f151d021804160712040f040e050502030100) (_V 18 0x142b482a0829202518230721191f051e0319041608130412040f040e030c120810050300)) (_V 10 0x82a012802260121031e071d0118011202070103))) (_C 12 2 (_V 4 0x229012801270106) (_C 15 1 (_V 15 0x82a0429082302220321051f011d01180413021202080205010303010100) (_V 14 0xc2a042602220521031f031e0c1d031804130412010a030703030100)))) (_V 13 0x42702260225082302220421051d021804130312010502030100)) (_J 23 (_C 4 4 (_V 14 0x4270626022508230222041f02180b1704130105020301020b010100) (_C 11 0 (_C 5 4 (_V 7 0x229012801270225011f01190105) (_C 15 1 (_V 3 0x42a01290108) (_C 10 0 (_V 4 0x42a082b010a0107) (_C 4 10 (_V 14 0x82a022c082b02220321031f011d0318041302120207030303010100) (_C 2 5 (_V 13 0x52d022c082b02220321031f0d1d031a02180413021202030100) (_C 5 8 (_V 5 0x128022e012d012c0119) (_C 15 2 (_V 3 0x42f012e0108) (_C 1 8 (_C 2 7 (_V 8 0x331082f011e051d011a011802070103) (_C 1 6 (_V 14 0x432082f082b02220521031f031e0c1d031804130412020703030100) (_C 6 0 (_C 4 14 (_V 14 0x234082f082b02220321031f011d0318041302120207030303010100) (_C 1 7 (_V 6 0x235013403330121041d0112) (_C 16 7 (_C 2 8 (_V 10 0x23702360135082f01180111010d020701040103) (_C 15 3 (_V 14 0x228203805370635082b0222031f02190b170413080801020b010100) (_V 14 0xc380333043002220521031f091d031804130412010a030703030100))) (_V 16 0x10360e331230102b04220b21061f2a1d051a041808160912080f080e04030200)))) (_C 15 3 (_V 14 0x1281834093304320431082b02220121031f01190717041306080100) (_V 14 0xc34043002220521031f031e0c1d031804130412010a030703030100))))) (_C 2 8 (_V 13 0x7310630082b0222031f051d041a021804130203010207010100) (_C 15 3 (_V 14 0x228203205310630082b0222031f02190b170413080801020b010100) (_C 10 1 (_V 4 0x8330432010a0107) (_C 5 19 (_V 13 0x234183306220921091f0b1d021a05180c130612050307010300) (_C 2 13 (_V 13 0x7350434083302220321031f0d1d031a04180413021204030100) (_C 15 5 (_V 14 0x8360235083302220321031f011d0118041302120208010303010100) (_C 10 2 (_V 4 0x8370436010a0107) (_V 13 0x83706220921091f0b1d021a05180c130612020a050307010300)))))))))))))))) (_C 4 5 (_V 14 0x4290328062602250823041f02180b170413010c010501020b010100) (_C 9 0 (_C 5 4 (_V 8 0x22a01290225022b011f0119010c0105) (_C 15 1 (_V 3 0x42c012b0108) (_C 10 0 (_V 4 0x82d042c010a0107) (_C 15 2 (_V 14 0x1c28182e482d1b211f1f091d021b131824131212090c060811010900) (_C 12 4 (_C 14 16 (_V 16 0x4280230062f102e082d02220421051d041804130312020d0407030602040100) (_V 16 0x42802300a2f082d02220221011d011b011a0418021604130112020e05060100)) (_C 1 8 (_V 13 0x2280230022f082d02220421041f051d02180413031201050100) (_C 5 13 (_V 14 0x22a083106300a2f082d081f02190b170413020c050501020b010100) (_C 15 3 (_V 3 0x43201310108) (_C 10 1 (_V 4 0x8330432010a0107) (_C 15 5 (_V 14 0x13281834483312221b211f1f091d021b131824131212060811010900) (_C 12 8 (_V 15 0xa28103518340621061d011b011a081808130412020c020a060708060200) (_V 14 0x112806351221171f061d011b0b1818130c12060c060a03050d010600)))))))))))) (_C 1 3 (_V 13 0x62a0225022b08230421041f051d021804130312020b01050100) (_C 2 4 (_V 13 0x222a152c122b1823111f041b0e1821170c130e0b03020d010300) (_C 5 5 (_V 12 0x22a042d032c022b08230221031f03170413011206010100) (_C 15 1 (_V 3 0x42e012d0108) (_C 10 0 (_V 4 0x82f042e010a0107) (_V 13 0x382a182f1b211f1f091d021b131824131212130b060a11010900)))))))))) (_C 4 5 (_V 14 0x52702260825202308220b210818101710130712040508030f010400) (_C 5 5 (_V 13 0x1028032702261825202308220b211817101307120c050f010400) (_C 15 1 (_V 3 0x42901280108) (_C 10 0 (_V 4 0x82a0429010a0107) (_C 12 3 (_V 14 0x182a062b06220921031d011b081808170c1306120306080304010300) (_C 1 8 (_V 13 0x82a022c022b02220421051d0218041704130312010502030100) (_C 5 13 (_V 13 0x402a142d162c10220d21091a0618181720130512060330010800) (_C 15 3 (_V 3 0x42e012d0108) (_C 10 1 (_V 4 0x82f042e010a0107) (_V 13 0x182f12221b21091d021b13181f1724131212060a130311010900)))))))))))))))) 34 (_6 (_q q G O) (_4 s y m.1 m.2) (_q d.1 d.2 f.1) (_4 f.2 o.1 o.2 p.1) (_q p.2 t h.1) (_4 h.2 H B x) (_q j.1 j.2 C) (_4 l.1 l.2 A Q) (_q I P J) (_4 M V N iX) (_q iX iX iX) (_4 iX iX iX iX) (_q iX iX iX) (_4 iX iX iX iX) (_4 iX iX iX iX) (_4 iX iX iX iX)) (by decide+kernel)
