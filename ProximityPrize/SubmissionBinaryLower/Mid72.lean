import ProximityPrize.SubmissionBinaryLower.TZH4New66
import ProximityPrize.SubmissionBinaryLower.TerminalCompanion6407
set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower.CutSumF
private abbrev _q0:=(_p (_s (_n (-1)) (_a (_a (_s (_s (_a (_s (_s (_s (_a (_m 2125 _v0) (_m 2119 _v1)) (_m 2114 _v4)) (_m 1311 _v2)) (_m 1064 _v3)) (_m 3474 _v5)) (_m 25 _v6)) (_m 1509 _v7)) (_m 5 _v9)) (_m 1060 _v10))))
private abbrev _q1:=(_p (_s (_a (_s (_s (_m 2 _v0) _v2) (_m 4 _v7)) (_m 3 _v5)) _v6))
private abbrev _q2:=(_p (_s (_a (_s (_a (_s _v0 _v1) _v2) _v0) _v1) _v2))
private abbrev _q3:=(_p (_g (_s (_a (_s (_a (_s _v0 _v1) _v2) _v0) _v1) _v2)))
private abbrev _q4:=(_p (_s (_a _v9 (_a (_s _v0 _v1) _v2)) (_m 2 _v12)))
private abbrev _q5:=(_p (_a (_s (_n 1) (_a (_s _v0 _v1) _v2)) (_m 2 _v12)))
private abbrev _q6:=(_p (_s (_a (_a (_s _v0 _v1) _v2) _v4) (_m 4 _v14)))
private abbrev _q7:=(_p (_a (_s (_s (_n 1) (_a (_s _v0 _v1) _v2)) _v4) (_m 4 _v14)))
private abbrev _q8:=(_p (_s (_a (_a (_s _v0 _v1) _v2) _v4) (_m 2 _v13)))
private abbrev _q9:=(_p (_a (_s (_s (_n 1) (_a (_s _v0 _v1) _v2)) _v4) (_m 2 _v13)))
private abbrev _q10:=(_p (_s (_a (_a _v10 (_m 2 (_a (_s _v0 _v1) _v2))) (_m 2 _v4)) (_m 4 _v13)))
section ProofsMid72
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
section
open ube ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1700000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
local notation "jK" => (algebraMap K L)
structure Mid72 (i k r e w g a y:ℤ):Prop where
 raw:0<=y+i
 odd:0<g -> 3<=r -> e=1 -> a<=1 -> (i=0 \/ a=1) -> 2<=y
 third:0<g -> 3<=r -> e=1 -> a=0 -> i=0 -> 3<=y
 even:e=0 -> i=0 -> a=2 -> 2<=y
 zero:k=0 -> r=1 -> g=0 -> w=0 -> i=0 -> 2<=y
private theorem uCXL {kind:TerminalSiteKind} {n:TerminalPointNumbers}
 (p:TerminalPointRows kind n) :
 Mid72 kind.lowAllowance n.determinantRoot (2*n.terminalDenominator+n.finalSource)
   n.finalSource (n.secondNumerator-n.firstDirection) n.secondNumerator n.leading n.middle:=by
 have f:=p.first_factor
 have e:=p.second_factor
 have ys:=p.first_source_simple
 have nl:=p.middle_lower
 have tl:=p.uiX
 have hi:kind.lowAllowance<=1:=by cases kind <;>decide
 have cn:=p.cross_polynomial_nonneg
 have sr:2*n.terminalDenominator+n.finalSource=n.firstCoefficient+2*n.crossPolynomial:=by
  have q:=p.D_eq
  omega
 have origin (hg:0<n.secondNumerator) (he:n.finalSource=1)
     (hc:0<n.crossPolynomial):n.initialSource=1:=by
  have node:kind.isNode=1:=by
   have alt:kind.isNode=0 \/ kind.isNode=1:=by cases kind <;>decide
   exact alt.resolve_left (fun hh=>by have:=p.exteriorY1 hh hg;omega)
  have z:=p.coprime_second
  have h:=p.cross_upper_first
  have nn:=p.first_denominator_nonneg
  have hf:0<n.firstNumerator:=by omega
  rw[p.originY node,if_pos hf]
 constructor
 .omega
 .intro hg hr he ha ha'
  by_cases hn:0<n.crossPolynomial
  .have:=origin hg he hn;omega
  omega
 .intro hg hr he ha hi0
  by_cases hn:0<n.crossPolynomial
  .have:=origin hg he hn;omega
  omega
 .intro he hi0 ha;omega
 .intro hk hr hg hw hi0
  have fn:=p.first_numerator_nonneg
  have phi:=p.phi_eq
  have w:=p.w_eq
  have pt:=p.root_triangle
  have pol:=p.polar_eq
  omega
theorem uA8z (data:A.TerminalData B r) (input:NativeInputs A r) (x:L)
    : Mid72 (ucY D x) (ord x (ext A.terminalK))
      (2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B))) (ord x (ext (A.terminalY B)))
      (ord x (ext (planeMap (A.secondG B)))-ord x (ext R))
      (ord x (ext (planeMap (A.secondG B)))) (ord x (ext (planeMap (D.gj 2))))
      (ord x (ext (planeMap (D.gj 1)))-ord x (ext (planeMap Ndom))):=by
  obtain ⟨kind,h⟩:=ujT D input.cap x
  obtain ⟨m,p⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
    input.Tn input.norm input.width input.cap input.primitive x h
  obtain ⟨_,ai,av⟩:=h.site_values
  rw[ai]
  exact uCXL p
end
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsMid72
section ProofsTLocalF3std64
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTLocalF3std64
section ProofsRatioVolume70
namespace ProximityPrize.SubmissionBinaryLower.T60
set_option maxHeartbeats 9000000
set_option maxRecDepth 9000
variable {i b v k r e w g a z u n D c y : ℤ}
theorem uDFy (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%4 <= 1) (yl: -2*((e+u)%2) <= y)
 (ny:u=0 -> 0<n -> 0<g -> n-n%2 <= D /\ D-8 <= y /\ (g-2*e <= y \/ 2*D-g+2*e <= y))
 (no:0<g -> i<=e) (ca:4*c<=a) (ck:2*c<=k+i) (cw:3*c<=2*k-w+3*i-b-4*v)
 (cr:3*c<=r+i) (cv:c=0\/v=0) :
  0 <= 2125*k+2119*r-2114*e-1311*w-1064*g+3474*i-25*b-1509*v+5*D+1060*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st;norm_num at ord cs gd zd;rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 have h0 : 0 <= i := by clear * - ii;omega
 have h1 : 0 <= i-b := by clear * - bi;omega
 have h2 : 0 <= b := by clear * - bn;omega
 have h3 : 0 <= v := by clear * - vn;omega
 have h6 : 0 <= 1-e := by clear * - eu;omega
 have h7 : 0 <= r := by clear * - rn;omega
 have h8 : 0 <= k+i := by clear * - ki;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h11 : 0 <= r-e := by clear * - er rn en eu;omega
 have h12 : 0 <= r-e-2*((r-e)/2) /\ 0 <= -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h16 : 0 <= (k-r+w)-k+r-w /\ 0 <= -((k-r+w)-k+r-w) := by clear * - ii;omega
 have h17 : 0 <= D+(k-r+w)-2*((k-r+w)/2) := by clear * - lo ord zd;omega
 have h18 : 0 <= (k-r+w)-2*((k-r+w)/2) /\ 0 <= 1-(k-r+w)+2*((k-r+w)/2) := by clear * - ii;omega
 have h19 : 0 <= D+1 := by clear * - lo;omega
 have h20 : 0 <= (k-r+w)+e-4*((k-r+w+e)/4) /\ 0 <= 1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
 have h27 : 0 <= (k-r+w)+e-2*((k-r+w+e)/2) /\ 0 <= 1-(k-r+w)-e+2*((k-r+w+e)/2) := by clear * - ii;omega
 have h28 : 0 <= y+2*(k-r+w)+2*e-4*((k-r+w+e)/2) := by clear * - yl ord zd;omega
 have h29 : 0 <= y+2 := by clear * - yl;omega
 have h30 : 0 <= g /\ 0 <= -(g) := by clear * - g0;omega
 have h31 : 0 <= r+i-w := by clear * - wi;omega
 have h33 : 0 <= -v \/ 0 <= r-2 /\ 0 <= -w := by clear * - z3 vn iv ii;omega
 by_contra! bad69
 have bad : 0 <= -1-(2125*k+2119*r-2114*e-1311*w-1064*g+3474*i-25*b-1509*v+5*D+1060*y) := by clear * - bad69;omega
 exact _goL 20 6 [k,r,w,g,e,i,b,v,((r-e)/2),D,y,(0:ℤ),((k-r+w)/2),((k-r+w+e)/2),((k-r+w+e)/4)] [_q0,(_p _v5),(_p (_s _v5 _v6)),(_p (_s _v1 _v4)),(_p (_s (_s _v1 _v4) (_m 2 _v8))),(_p (_g (_s (_s _v1 _v4) (_m 2 _v8)))),_q2,_q3,_q4,(_p (_s (_a (_s _v0 _v1) _v2) (_m 2 _v12))),_q5,(_p (_a _v9 (_n 1))),(_p _v6),_q6,_q7,_q8,_q9,_q10,(_p (_a _v10 (_n 2))),(_p _v7),(_p _v3),(_p (_g _v3)),(_p (_s (_a _v1 _v5) _v2)),(_al (_p (_g _v7)) (_bo (_p (_s _v1 (_n 2))) (_p (_g _v2)))),(_p (_s (_n 1) _v4)),(_p _v1),(_p (_a _v0 _v5)),_q1] (_C 8 0 (_C 13 (-2) (_W 0x474b4f2bc85824003c153109f3d08479e7a58b6b00582a0fc49c0f32e3848) (_C 14 (-1) (_W 0xdf6d9e108fcf2bc85824003c153109f3d88479e8bed8f2b00582a0fc49c0f32e3848) (_C 13 (-1) (_W 0x10848de206f) (_C 14 0 (_E (_s (_s (_a (_s (_m 2 _v0) _v2) (_m 3 _v5)) _v6) (_m 4 _v7)) 1 (_C 12 (-1) (_W 0x4d644f4635e7bd6b2d0d5c9eb1dcb2480079c6b2e690160580d641f85b8cf2e23828) (_J 23 (_E (_a _v0 _v5) 0 (_W 0x46b0cf0048423cf7ac25c02084e592fa23ca11973520b6d82112797200) (_W 0x1d8d2c870149b3c476182c3421396908cb6a4c5a687e634587220)) (_W 0x42c011e5))) (_W 0x3acc5879b2c4f1618ee5923ec3c63596c798b3a3658160fc5b78f2e23828)) (_W 0x155a73e2f21688fb0f2480078109f3d08479f055a4f0b00582a0fc4a10f32e3848))))) (_W 0x23a727884c2d0f31647c0b109e5915693c423976068b005ba70b4963808)) 28 ⟨bad,h0,h1,h11,h12.1,h12.2,h16.1,h16.2,h17,h18.1,h18.2,h19,h2,h20.1,h20.2,h27.1,h27.2,h28,h29,h3,h30.1,h30.2,h31,h33,h6,h7,h8,h9⟩ (by decide +kernel);rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 have h0 : 0 <= i := by clear * - ii;omega
 have h2 : 0 <= b := by clear * - bn;omega
 have h3 : 0 <= v := by clear * - vn;omega
 have h6 : 0 <= 1-e := by clear * - eu;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h19 : 0 <= D+1 := by clear * - lo;omega
 have h29 : 0 <= y+2 := by clear * - yl;omega
 have h30 : 0 <= g-32 := by clear * - gd ge;omega
 have h33 : 0 <= r-g := by clear * - gr;omega
 have h37 : 0 <= 2*r+i-w := by clear * - wc;omega
 by_contra! bad69
 have bad : 0 <= -1-(2125*k+2119*r-2114*e-1311*w-1064*g+3474*i-25*b-1509*v+5*D+1060*y) := by clear * - bad69;omega
 linarith only[bad,h0,h19,h2,h29,h3,h30,h33,h37,h6,h9]
 have near:=ny un np (by omega)
 have h0 : 0 <= i := by clear * - ii;omega
 have h1 : 0 <= i-b := by clear * - bi;omega
 have h2 : 0 <= b := by clear * - bn;omega
 have h3 : 0 <= v := by clear * - vn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h5 : 0 <= e := by clear * - en;omega
 have h6 : 0 <= 1-e := by clear * - eu;omega
 have h8 : 0 <= k+i := by clear * - ki;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h11 : 0 <= r-e := by clear * - er rn en eu;omega
 have h32 : 0 <= y-D+8 := by clear * - near;omega
 have h33 : 0 <= y-g+2*e \/ 0 <= y-2*D+g-2*e := by clear * - near;omega
 have h34 : 0 <= g-32 := by clear * - gd ge;omega
 have h36 : 0 <= e-i := by clear * - no ge;omega
 have h37 : 0 <= k-r+w /\ 0 <= -(k-r+w) := by clear * - kn;omega
 have h39 : 0 <= -v \/ 0 <= r-2 := by clear * - vr vn iv ii;omega
 have h41 : 0 <= r+i-g+D := by clear * - lg;omega
 have h42 : 0 <= 2*r-3*w+3*i-4*v := by clear * - kn so bn;omega
 have h43 : 0 <= n-2*g+w+r \/ 0 <= 2*n-2*g+r+i := by clear * - nv0 an np;omega
 have h44 : 0 <= D+1-n := by clear * - near;omega
 have h45 : 0 <= r+i-2 \/ 0 <= D-g := by clear * - near nv0 an gd ge kn so bn vn ii iv np;omega
 have h46 : 0 <= r+i-6 \/ 0 <= D-g+2 := by clear * - near nv0 an gd ge kn so bn vn ii iv np;omega
 have h50 : 0 <= k+i-e := by clear * - kn so bn vn ki er eu en rn;omega
 have h51 : 0 <= 3*k-r+3*i-4*v-b := by clear * - kn so;omega
 by_contra! bad69
 have bad : 0 <= -1-(2125*k+2119*r-2114*e-1311*w-1064*g+3474*i-25*b-1509*v+5*D+1060*y) := by clear * - bad69;omega
 exact _goL 20 5 [k,r,w,g,e,i,b,v,(0:ℤ),D,y,(0:ℤ),(0:ℤ),(0:ℤ),(0:ℤ),(0:ℤ),(0:ℤ),(0:ℤ),n] [_q0,(_p _v5),(_p (_s _v5 _v6)),(_p (_s _v1 _v4)),(_p _v6),(_p _v7),(_p (_a (_s _v10 _v9) (_n 8))),(_al (_p (_a (_s _v10 _v3) (_m 2 _v4))) (_p (_s (_a (_s _v10 (_m 2 _v9)) _v3) (_m 2 _v4)))),(_p (_s _v3 (_n 32))),(_p (_s _v4 _v5)),(_p (_a (_s _v0 _v1) _v2)),(_p (_g (_a (_s _v0 _v1) _v2))),(_al (_p (_g _v7)) (_p (_s _v1 (_n 2)))),(_p (_s (_s (_n 1) _v5) _v7)),(_p (_a (_s (_a _v1 _v5) _v3) _v9)),(_p (_s (_a (_s (_m 2 _v1) (_m 3 _v2)) (_m 3 _v5)) (_m 4 _v7))),(_al (_p (_a (_a (_s _v18 (_m 2 _v3)) _v2) _v1)) (_p (_a (_a (_s (_m 2 _v18) (_m 2 _v3)) _v1) _v5))),(_p (_s (_a _v9 (_n 1)) _v18)),(_al (_p (_s (_a _v1 _v5) (_n 2))) (_p (_s _v9 _v3))),(_al (_p (_s (_a _v1 _v5) (_n 6))) (_p (_a (_s _v9 _v3) (_n 2)))),(_p _v4),(_p (_s (_a _v0 _v5) _v4)),(_p (_s (_s (_a (_s (_m 3 _v0) _v1) (_m 3 _v5)) (_m 4 _v7)) _v6)),(_p (_s (_n 1) _v4)),(_p (_a _v0 _v5)),_q1] (_J 16 (_W 0x162a2c108960858b6850584282c18b965008b8852594232c09629e07e0b60) (_E (_s _v10 _v3) (-1) (_J 7 (_J 12 (_W 0x5b06b5cfc046f24b147a5a0884c2db22962880d008) (_W 0x23c4c7924003eaf2160a889381e0b30b490211e7c631c2d048)) (_J 18 (_E (_a _v0 _v5) 0 (_W 0x14c00811c6904) (_J 19 (_W 0x110993d0a701e4c734f031cc78a3d2c965f9eda8440c6b9e5d304f020067b88) (_J 12 (_W 0xeb5961fa92170c9cb0628582cf2c28f1662008465c3e20) (_W 0x92001e58c7a41067b5802c578e44750f0728593a090211e7e48)))) (_W 0x1284845703f))) (_W 0xa11965388b46d25d1b42c368bb8729ae583e1900))) 26 ⟨bad,h0,h1,h11,h2,h3,h32,h33,h34,h36,h37.1,h37.2,h39,h4,h41,h42,h43,h44,h45,h46,h5,h50,h51,h6,h8,h9⟩ (by decide +kernel)
 have h0 : 0 <= i := by clear * - ii;omega
 have h1 : 0 <= i-b := by clear * - bi;omega
 have h2 : 0 <= b := by clear * - bn;omega
 have h3 : 0 <= v := by clear * - vn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h6 : 0 <= 1-e := by clear * - eu;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 <= a := by clear * - an;omega
 have h12 : 0 <= r-e-2*((r-e)/2) /\ 0 <= -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h13 : 0 <= g-32*(g/32) /\ 0 <= -(g-32*(g/32)) := by clear * - gd;omega
 have h16 : 0 <= (k-r+w)-k+r-w /\ 0 <= -((k-r+w)-k+r-w) := by clear * - ii;omega
 have h17 : 0 <= D+(k-r+w)-2*((k-r+w)/2) := by clear * - lo ord zd;omega
 have h18 : 0 <= (k-r+w)-2*((k-r+w)/2) /\ 0 <= 1-(k-r+w)+2*((k-r+w)/2) := by clear * - ii;omega
 have h19 : 0 <= D+1 := by clear * - lo;omega
 have h20 : 0 <= (k-r+w)+e-4*((k-r+w+e)/4) /\ 0 <= 1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
 have h27 : 0 <= (k-r+w)+e-2*((k-r+w+e)/2) /\ 0 <= 1-(k-r+w)-e+2*((k-r+w+e)/2) := by clear * - ii;omega
 have h28 : 0 <= y+2*(k-r+w)+2*e-4*((k-r+w+e)/2) := by clear * - yl ord zd;omega
 have h29 : 0 <= y+2 := by clear * - yl;omega
 have h30 : 0 <= g-32 := by clear * - gd ge;omega
 have h32 : 0 <= e-i := by clear * - no ge;omega
 have h33 : 0 <= w-2*g-a+r /\ 0 <= -(w-2*g-a+r) := by clear * - wm;omega
 have h34 : 0 <= 2*r+i-4*v-w := by clear * - wv;omega
 have h35 : 0 <= 4*g+4*r-2*e+5*i+2-5*w := by clear * - wp;omega
 by_contra! bad69
 have bad : 0 <= -1-(2125*k+2119*r-2114*e-1311*w-1064*g+3474*i-25*b-1509*v+5*D+1060*y) := by clear * - bad69;omega
 exact _goL 25 7 [k,r,w,g,e,i,b,v,((r-e)/2),D,y,a,((k-r+w)/2),((k-r+w+e)/2),((k-r+w+e)/4),(0:ℤ),(0:ℤ),(0:ℤ),(0:ℤ),(g/32)] [_q0,(_p _v5),(_p (_s _v5 _v6)),(_p _v11),(_p (_s (_s _v1 _v4) (_m 2 _v8))),(_p (_g (_s (_s _v1 _v4) (_m 2 _v8)))),(_p (_s _v3 (_m 32 _v19))),(_p (_g (_s _v3 (_m 32 _v19)))),_q2,_q3,_q4,(_p (_s (_a (_s _v0 _v1) _v2) (_m 2 _v12))),_q5,(_p (_a _v9 (_n 1))),(_p _v6),_q6,_q7,_q8,_q9,_q10,(_p (_a _v10 (_n 2))),(_p _v7),(_p (_s _v3 (_n 32))),(_p (_s _v4 _v5)),(_p (_a (_s (_s _v2 (_m 2 _v3)) _v11) _v1)),(_p (_g (_a (_s (_s _v2 (_m 2 _v3)) _v11) _v1))),(_p (_s (_s (_a (_m 2 _v1) _v5) (_m 4 _v7)) _v2)),(_p (_s (_a (_a (_s (_a (_m 4 _v3) (_m 4 _v1)) (_m 2 _v4)) (_m 5 _v5)) (_n 2)) (_m 5 _v2))),(_p (_s (_s (_n 1) _v5) _v7)),(_p (_s (_n 1) _v4)),_q1] (_E (_a _v0 _v5) 20 (_W 0x449f8f1aca588412c41016e118b38ca5837d33c211977530b0d13e118b40) (_E (_a _v0 _v5) 21 (_C 14 10 (_C 8 10 (_W 0x52124201842080ae123) (_C 19 1 (_W 0x120eff4c125c9e0eaacf24828785e42e953108f3df55165600b055441dcf424b8782a3063848) (_W 0x118cbf4d093f1e7594b1082588202dc23168df4cf08465dd4c2c3763296a118b40))) (_W 0x721240144cd08077)) (_C 14 10 (_W 0x4632cf18fe59ff1c1071607b4b64265ae84232db191679870d13c84cb40) (_C 13 21 (_W 0x10848ee207f) (_C 1 21 (_W 0x1107a3c08479e5a84224f040c59f7a2c909968e834f28465d689e426583e20) (_C 8 10 (_W 0x420a17e5) (_C 19 1 (_W 0x11c647f5c08099a67588cf63af078479d3c92001f87518f06b107c1b843c318f78c8cf501327a2f72c150) (_C 1 42 (_W 0x251b423842268ee143) (_E (_a _v0 _v5) 42 (_C 13 41 (_C 14 20 (_W 0x3d965b9fff3f2ff961238b08da5b4932d0b441e108cb6764595e62c3727f96924cb40) (_W 0x148095e207f)) (_W 0x4423cf03de078e7a2c3ff7a2c08449e07b4b64265a39f43ca11973d84b0d13c84cb40)) (_E (_s (_s (_a (_s (_m 2 _v0) _v2) (_m 3 _v5)) _v6) (_m 4 _v7)) 0 (_C 7 0 (_C 19 2 (_C 14 21 (_W 0x4846cf109fe78f6e2c1939605b8cf15cc54b8d48465b8462d36a13970d00b20) (_W 0xcb019e18f7fd30637e78e992c5716de3c746162dc4bc8465c25803cb698f79f3ac8b20)) (_C 13 63 (_E (_a _v0 _v5) 63 (_W 0x893f1e4632fd317f594b1082588202dc23168df4cf08465dd4c2c3763296a118b40) (_W 0x38fe58c652c67ff1c1071607b4b64265ae84232cb1916f9870d13c84cb40)) (_E (_a _v0 _v5) 64 (_C 8 31 (_W 0x392940af1012ceb08be942) (_W 0x8e7a9e07bc0f0211e78cfef45820e2c0f696c84cb473e8794232e7b0961a23f3d16084cb40)) (_C 19 3 (_W 0x16377f4c25809e959f0f029cc78ae20f27814b23c423178423cfc554c6ecf82a947948) (_C 4 0 (_W 0x27aa678cff2c7718e63d893f1e72acb178e598a393c0c6b9f46140f0a599c759565a88) (_E (_a _v0 _v5) 85 (_C 14 42 (_E (_a _v0 _v5) 84 (_W 0x893f1ec632fd31df594b1082588202dc23168df4cf08465dd4c2c3763296a118b40) (_W 0x38fe5818cb3c8fff1c1071607b4b64265ae84232db191679870d13c84cb40)) (_W 0x390921c0144cd08077)) (_C 8 42 (_W 0xa40702b840480fe142) (_C 19 4 (_W 0x162a7f4c4b019e4794c01e0ebcb23e05d6b113c14b39f4a218f1454c54cf496027a17b2c010) (_C 1 106 (_W 0x251b453842268ee143) (_E (_a _v0 _v5) 106 (_C 13 105 (_W 0x17652d4fff9e4baff9623f0b89265846d2c890d1e108cb27645b5e62c3727f96924cb40) (_W 0x4423cf03de078e7a2c9ff7a2c093b9f084cb03da5938063ca11973d84b0d13c84cb40)) (_C 14 53 (_W 0x2319678c7f2ca7ff1c10b960790b642658ea4232db191679870d13c84cb40) (_C 13 107 (_W 0x1084a1e207f) (_E (_a _v0 _v5) 107 (_W 0x29092dc0144cb0a077) (_C 8 53 (_W 0x52023782b840480fe142) (_C 3 162 (_W 0x4c54cf12c06798e5300783af2c8f8175ac44f052ce7d28863c5108e96027a17b2c010) (_C 19 5 (_W 0xad018703f) (_C 8 63 (_W 0x311b46f94042268ee10523) (_C 3 192 (_W 0x4c54cf12c0679be5300783af2c8f8175ac44f052ce7d28863c5108e96027a17b2c010) (_C 19 6 (_W 0xad019f03f) (_C 2 298 (_W 0x224fc783197f4cef84c2c08419f04234f42ad2788472ec0d1600b0c659e84234f24785808) (_C 12 148 (_W 0x7194b0c7e59eee7e588412c41696c84cb43e90784232eb93161a18c8b11c84cb40) (_C 6 0 (_C 14 74 (_W 0x14908fe1de405f) (_C 13 149 (_W 0x1084ade207f) (_C 1 149 (_W 0x441fcf0211e793e0048388449e07b4b3efe592132d1d041e508cb11db884cb40) (_C 8 74 (_W 0x21024e17e5) (_C 3 226 (_W 0x4c54cf12c067a4e5300783af2c8f8175ac44f052ce7d28863c5108e96027a17b2c010) (_C 19 7 (_W 0xad01e703f) (_C 1 170 (_W 0x251b4a3842268ee143) (_C 19 8 (_W 0x15f17f4c242a9e9f94c01e13864f24785a17b2d35889e0a59cfa510c78a2a5f167b17b2d010) (_W 0x39fe5a8e31cc78318b3c5e396449f8f39565a96013c0c6b9f46140f0a599c759565a88))))))))) (_W 0xa051600864f74232c4209607d4b2636592132d0c881e108cb13db884cb40))))))))))))))))))))))) (_W 0x2635279aa11e0c8b02106783db2cb1916509cb708e5d8002c0109e84e5a08)) (_C 13 42 (_C 8 21 (_W 0x880c9e05564f07c04b1cf3c97e787eb42585802dad316d08cb35585c6e7252c406165698b40) (_W 0x231fe78c312c7bf962bdfb1718ecb0b92592c503c635965860b7e68581611f1fcb0c765a28)) (_E (_a _v0 _v5) 43 (_W 0x47bc0f0211e78f7a2cf3d1623893b9f084cb03da5938063ca11973d84b0d13c84cb40) (_C 2 85 (_W 0x8b731e084ccf7a02588e420e7a5e42cc2796c423cfc5427c279618c71d945848) (_C 19 2 (_C 7 0 (_W 0x475e0f0a5dfe98de053007b14b23c471ef13ca9597852ccfc7d4a5dcf8f83968) (_W 0x264567942509858ae2106783f52cb1916509cb708e5d81a2c0109e84e5a08)) (_C 8 31 (_W 0x311b43b94042268ee10523) (_C 3 96 (_W 0x4c54cf12c067c29803c573af2c8f8175ac44f052ce7d28863c5108e96027a17b2c010) (_C 19 3 (_W 0xad013703f) (_E (_a _v0 _v5) 85 (_W 0x893f1e0632fd3daca58af082588202dc23168df4cf08465dd4c2c3763296a118b40) (_C 2 170 (_W 0x247d07821333c1a03fa64790839e9790b22aa27b108f3f1561a033d0aa89e18c71d945848) (_C 13 85 (_W 0x1c652ce3f961fff8e2b9071607b4b64265ae84232cb1916f9870d13c84cb40) (_C 3 128 (_W 0x22c3678211f3c2100225c68b4f26e4589a82e0d6c9e611cba042bd1108) (_C 19 4 (_W 0xad015f03f) (_C 1 106 (_W 0x251b45f842268ee143) (_C 3 160 (_W 0x131533c25809e3394c01e2ba7589e47c0bad6227829673e94431e2885f17b2c010) (_C 19 5 (_W 0xad017703f) (_C 1 127 (_W 0x251b46b842268ee143) (_C 19 6 (_W 0x1f6ff3c5e3963fc26162b88419e88f0b2963a1e5d3c423976068b0055edcb6963a08) (_W 0x1cff2c8718e63c57318b3c5e396449f8f39565a96013c0c6b9f46140f0a599c759565a88)))))))))))))))))))))))))))) 31 ⟨bad,h0,h1,h10,h12.1,h12.2,h13.1,h13.2,h16.1,h16.2,h17,h18.1,h18.2,h19,h2,h20.1,h20.2,h27.1,h27.2,h28,h29,h3,h30,h32,h33.1,h33.2,h34,h35,h4,h6,h9⟩ (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsRatioVolume70
section ProofsTLongNarrow68
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 4000000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
private theorem uCT4 (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (g0:g=0) (wi:w<=r+i) (zero:w<0 -> -w<=k) (z3:v=1 -> 2<=r/\w<=0/\(w<0 -> 1-w<=k)) (zl : -(k-r+w)<=d\/k-r+w<=d) (node:(i=1 \/ v=1) -> e=0) (sharp:r=1 -> w=1 -> k<=1) (db:-64<=d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) :
  0<=53*k+53*r-106*e-10*w-53*g+63*i+0*b-212*v+53*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have low: i=0 -> r=1 -> w<=0:=by
  intro i0 r0
  clear * - i0 r0 wi sharp te so bn vn
  omega
 clear * - ii bi bn vn iv en eu er rn k0 so te g0 wi zero z3 zl node low
 have ne:i=0 /\ v=0 \/ e=0:=by omega
 clear node
 subst g
 rcases zl with y|y
 .rcases ne with ⟨ii0,vv0⟩|e0
  .by_cases h:r=1 <;> omega
  .omega
 .by_cases h:w<0
  .rcases ne with ⟨ii0,vv0⟩|e0 <;> omega
  .rcases ne with ⟨ii0,vv0⟩|e0
   .have he:e<=k:=by by_cases z:k=0 <;> omega
    omega
   .by_cases n:k<0
    .have pw:1<=w:=by omega
     omega
    .omega
private theorem uCT5 (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (ge:4<=g) (ve:v=1→e=1) (gr:g<=r) (far:2*g<=w+r\/2*g-i<=r) (fd:5*g<=4*r\/2*g<=w+r) (wf:w<=r+i\/w=2*g+a-r) (wc:w<=2*r+i) (db:-64<=d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) :
  0<=53*k+53*r+36*e-10*w-53*g+63*i+0*b-212*v+53*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 <= i := by clear * - ii;omega
 have h2 : 0 <= b := by clear * - bn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h5 : 0 <= e := by clear * - en;omega
 have h8 : 0 <= k+i := by clear * - k0;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h16 : 0 <= g+8*d := by clear * - dp ge;omega
 have h18 : 0 <= g-512 := by clear * - gp ge;omega
 have h20 : 0 <= r-g := by omega
 have h21 : 0 <= w+r-2*g \/ 0 <= r+i-2*g := by omega
 by_contra! bad65
 have bad : 0 <= -1-((53)*k+(53)*r+(36)*e+(-10)*w+(-53)*g+(63)*i+(0)*b+(-212)*v+(53)*d) := by clear * - bad65;omega
 obtain h21|h21:=h21
 .linarith only[bad,h0,h16,h18,h2,h20,h21,h4,h5,h9]
 .linarith only[bad,h0,h16,h18,h2,h21,h4,h5,h8,h9]
private theorem uCT6 (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (ge:4<=g) (ve:v=1 -> e=1) (kn:k=r-w) (vr:v=1 -> 2<=r) (lg:g-d<=r+i) (db:-64<=d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) :
  0<=53*k+53*r+36*e-10*w-53*g+63*i+0*b-212*v+53*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have dd:d+r+2*i-g-e>=0:=by omega
 clear * - ii vn iv en eu er rn k0 so bn kn lg dd gp pd ve vr
 by_cases tv:v=1
 .by_cases kr:k<=3
  .have lim:r<=5:=by omega
   have dg:g<=d:=by clear * - lg ii iv vn lim gp pd;omega
   omega
  have par:1<=d+r-g:=by clear * - lg ii iv tv er ve gp pd;omega
  omega
 by_cases ti:i=1
 .by_cases kr:k<=0
  .have lim:r<=3:=by omega
   have dg:g<=d:=by clear * - lg ii iv vn lim gp pd;omega
   omega
  omega
 omega
private theorem uCT7 (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (ge:4<=g) (ve:v=1→e=1) (wm:w=2*g+a-r) (wv:w<=2*r+i-4*v) (va:v=1→a=1) (wp:5*w<=4*g+4*r-2*e+5*i+2)
  (bl:24*d < -g -> (8*d = -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*d = -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (d = -2/\g<=40/\(k-r+w)%4=2)) (db:-64<=d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) :
  0<=53*k+53*r+36*e-10*w-53*g+63*i+0*b-212*v+53*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h2 : 0 <= b := by clear * - bn;omega
 have h3 : 0 <= v := by clear * - vn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h5 : 0 <= e := by clear * - en;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 <= a := by clear * - an;omega
 have h11 : 0 <= r-e-2*((r-e)/2) /\ 0 <= -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h15 : 0 <= k-r+w-64*((k-r+w)/64) /\ 0 <= -(k-r+w-64*((k-r+w)/64)) := by clear * - pt;omega
 have h16 : 0 <= g+8*d := by clear * - dp ge;omega
 have h17 : 0 <= d+64 := by clear * - db;omega
 have h18 : 0 <= g-512 := by clear * - gp ge;omega
 have h19 : 0 <= -v \/ 0 <= e-1 := by omega
 have h20 : 0 <= w-2*g-a+r /\ 0 <= -(w-2*g-a+r) := by omega
 have h21 : 0 <= 2*r+i-4*v-w := by omega
 have h22 : 0 <= 4*g+4*r-2*e+5*i+2-5*w := by omega
 have h25 : 0 <= g+24*d \/ 0 <= 8*d+g /\ 0 <= -8*d-g /\ 0 <= g-3*(g/3)-1 \/ 0 <= 16*d+g /\ 0 <= -16*d-g /\ 0 <= g-3*(g/3)-1 := by clear * - bl pd;omega
 have h26 : 0 <= g+24*d \/ 0 <= 8*d+g-1 \/ 0 <= -8*d-g-1 \/ 0 <= 9*g-8*(k-r+w) \/ 0 <= 8*(k-r+w)-11*g := by clear * - bl pd;omega
 have h31 : 0 <= 3*r-2*g-a+2*i-3*v-1 \/ 0 <= 3*(g/3)-g := by
  by_cases cap : 0 <= 3*r-2*g-a+2*i-3*v-1
  .exact Or.inl cap
  have ie:i=0/\v=0/\w=2*r:=by clear * - cap wm wv ii vn;omega
  have small:a+e<=1:=by clear * - wp wm ie;omega
  have par:3*(r-e)=2*g+a-3*e:=by clear * - wm ie;omega
  have eq:a=e:=by clear * - er par small an en;omega
  have ze:a=0/\e=0:=by clear * - eq small an en;omega
  right
  clear * - ze wm ie
  omega
 by_cases tv:v=1
 .have a1:=va tv
  have e1:=ve tv
  clear * - tv a1 e1 gp pt ge wm wv so db ii iv bn pd bl
  by_cases g2:g<=512
  .have g1:g=512:=by omega
   have div:k-r+w<=576 \/ 704<=k-r+w \/ 0<=d:=by clear * - bl g1 db pd;omega
   clear bl
   rcases div with h|h|h <;>omega
  omega
 have nv:v=0:=by omega
 by_contra! bad65
 have bad : 0 <= -1-((53)*k+(53)*r+(36)*e+(-10)*w+(-53)*g+(63)*i+(0)*b+(-212)*v+(53)*d) := by clear * - bad65;omega
 obtain h25|h25|h25:=h25
 .linarith only[bad,nv,ii,so,bn,h10,h18,h2,h20,h22,h25,h3,h4,h5,h9]
 .obtain h31|h31:=h31
  .obtain hh2|hh2:=lt_or_ge ((k-r+w)/64) 12
   .obtain h26|h26|h26|h26|h26:=h26
    .linarith only[h18,h25,h26]
    .linarith only[h25,h26]
    .linarith only[h16,h26]
    .linarith only[bad,nv,ii,so,bn,h10,h16,h18,h2,h20,h26,h3,h4,h5,h9]
    .obtain hh5|hh5:=lt_or_ge ((r-e)/2) 171
     .linarith only[bad,nv,ii,so,bn,h10,h11,h16,h18,h2,h21,h26,h3,h31,h4,hh5]
     .obtain h19|h19:=h19
      .obtain hh7|hh7:=lt_or_ge k 362
       .linarith only[h11,h18,h22,h26,h3,h4,h5,hh5,hh7]
       .obtain hh8|hh8:=lt_or_ge i 1
        .obtain hh9|hh9:=lt_or_ge k 363
         .linarith only[h18,h20,h22,h26,h3,h31,h5,hh8,hh9]
         .linarith only[bad,nv,ii,so,bn,h17,h2,h20,h25,h26,h31,h5,hh8,hh9]
        .linarith only[bad,nv,ii,so,bn,h11,h15,h17,h19,h2,h25,h5,hh2,hh5,hh7,hh8]
      .linarith only[bad,nv,ii,so,bn,h11,h17,h19,h2,h21,h22,h25,h26,hh5]
   .linarith only[bad,nv,ii,so,bn,h15,h17,h2,h21,h22,h25,h3,h5,hh2]
  .linarith only[h25,h31]
 .linarith only[bad,nv,ii,so,bn,h10,h18,h2,h20,h22,h25,h3,h4,h5,h9]
theorem uAvy (node:g=0 -> (i=1 \/ v=1) -> e=0) (sharp:g=0 -> r=1 -> w=1 -> k<=1) (ft:Frame j l i b v k r e w g a z u n D) (hj:4<=j) (hl:1<=l) (lj:l+3<=j) (h:2<=l) (mid:l=6) :
  0<=53*k+53*r-106*e-10*w-53*g+63*i+0*b-212*v+53*((2:ℤ)^l*D)+142*(if 0<g then e else 0):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have dv16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have dv8:g%8=0:=by omega
 have dv16:=Int.dvd_iff_emod_eq_zero.mp dv16
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=upM j l g (2^l) u D z (k-r+w) (.inl lj) rfl gd zd (by linarith only[ord]) lo
 have dp:=de.2 h
 have par:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have te:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm: (2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _
  omega
 have gp:512∣g:=dvd_trans (show (2:ℤ)^9∣2^j from pow_dvd_pow _ (by omega)) gd
 have zp:512∣z:=dvd_trans (show (2:ℤ)^9∣2^j from pow_dvd_pow _ (by omega)) zd
 have pd:64∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^6∣2^l from pow_dvd_pow _ (by omega)) _
 have pt:64∣k-r+w:=by
  have hu:64∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^6∣2^l from pow_dvd_pow _ (by omega)) _
  rw[ord] at hu
  omega
 have db:-64<=(2:ℤ)^l*D:=by rw[mid]; norm_num;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .rw[if_neg (by omega : ¬0<g),mul_zero,add_zero]
  exact uCT4 st an dv16 te par dp g0 wi zero z3 zl (node g0) (sharp g0) db gp pd pt
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .have pay:=uCT5 st an dv16 te par dp ge ve gr far fd wf wc db gp pd pt
  rw[if_pos (by omega : 0<g)]
  linarith only[pay]
 .have pay:=uCT6 st an dv16 te par dp ge ve kn vr lg db gp pd pt
  rw[if_pos (by omega : 0<g)]
  linarith only[pay]
 have bl:24*((2:ℤ)^l*D) < -g -> (8*((2:ℤ)^l*D) = -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*((2:ℤ)^l*D) = -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (((2:ℤ)^l*D) = -2/\g<=40/\(k-r+w)%4=2):=by
  intro bad
  have hb:=upK j l g (2^l) u D (by omega) (.inl lj) rfl gd (by omega) lo bad
  rw[zz,zero_add] at ord
  rw[ord] at hb
  rcases hb with h|h|⟨h1,hg,h2⟩
  .exact Or.inl h
  .exact Or.inr (Or.inl h)
  .exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 have pay:=uCT7 st an dv16 te par dp ge ve wm wv va wp bl db gp pd pt
 rw[if_pos (by omega : 0<g)]
 linarith only[pay]
private theorem uCUm (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (g0:g=0) (wi:w<=r+i) (zero:w<0 -> -w<=k) (z3:v=1 -> 2<=r/\w<=0/\(w<0 -> 1-w<=k)) (zl : -(k-r+w)<=d\/k-r+w<=d) (node:(i=1 \/ v=1) -> e=0) (sharp:r=1 -> w=1 -> k<=1) (db:-64<=d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) :
  0<=26*k+26*r-52*e-5*w-26*g+31*i+0*b-104*v+26*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have low: i=0 -> r=1 -> w<=0:=by
  intro i0 r0
  clear * - i0 r0 wi sharp te so bn vn
  omega
 clear * - ii bi bn vn iv en eu er rn k0 so te g0 wi zero z3 zl node low
 have ne:i=0 /\ v=0 \/ e=0:=by omega
 clear node
 subst g
 rcases zl with y|y
 .rcases ne with ⟨ii0,vv0⟩|e0
  .by_cases h:r=1 <;> omega
  .omega
 .by_cases h:w<0
  .rcases ne with ⟨ii0,vv0⟩|e0 <;> omega
  .rcases ne with ⟨ii0,vv0⟩|e0
   .have he:e<=k:=by by_cases z:k=0 <;> omega
    omega
   .by_cases n:k<0
    .have pw:1<=w:=by omega
     omega
    .omega
private theorem uCUn (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (ge:4<=g) (ve:v=1→e=1) (gr:g<=r) (far:2*g<=w+r\/2*g-i<=r) (fd:5*g<=4*r\/2*g<=w+r) (wf:w<=r+i\/w=2*g+a-r) (wc:w<=2*r+i) (db:-64<=d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) :
  0<=26*k+26*r+108*e-5*w-26*g+31*i+0*b-104*v+26*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 <= i := by clear * - ii;omega
 have h2 : 0 <= b := by clear * - bn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h5 : 0 <= e := by clear * - en;omega
 have h8 : 0 <= k+i := by clear * - k0;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h16 : 0 <= g+8*d := by clear * - dp ge;omega
 have h18 : 0 <= g-512 := by clear * - gp ge;omega
 have h20 : 0 <= r-g := by omega
 have h21 : 0 <= w+r-2*g \/ 0 <= r+i-2*g := by omega
 by_contra! bad65
 have bad : 0 <= -1-((26)*k+(26)*r+(108)*e+(-5)*w+(-26)*g+(31)*i+(0)*b+(-104)*v+(26)*d) := by clear * - bad65;omega
 obtain h21|h21:=h21
 .linarith only[bad,h0,h16,h18,h2,h20,h21,h4,h5,h9]
 .linarith only[bad,h0,h16,h18,h2,h21,h4,h5,h8,h9]
private theorem uCUo (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (ge:4<=g) (ve:v=1 -> e=1) (kn:k=r-w) (vr:v=1 -> 2<=r) (lg:g-d<=r+i) (db:-64<=d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) :
  0<=26*k+26*r+108*e-5*w-26*g+31*i+0*b-104*v+26*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have dd:d+r+2*i-g-e>=0:=by omega
 clear * - ii vn iv en eu er rn k0 so bn kn lg dd gp pd ve vr
 by_cases tv:v=1
 .by_cases kr:k<=3
  .have lim:r<=5:=by omega
   have dg:g<=d:=by clear * - lg ii iv vn lim gp pd;omega
   omega
  have par:1<=d+r-g:=by clear * - lg ii iv tv er ve gp pd;omega
  omega
 by_cases ti:i=1
 .by_cases kr:k<=0
  .have lim:r<=3:=by omega
   have dg:g<=d:=by clear * - lg ii iv vn lim gp pd;omega
   omega
  omega
 omega
private theorem uCUp (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (ge:4<=g) (ve:v=1→e=1) (wm:w=2*g+a-r) (wv:w<=2*r+i-4*v) (va:v=1→a=1) (wp:5*w<=4*g+4*r-2*e+5*i+2)
  (bl:24*d < -g -> (8*d = -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*d = -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (d = -2/\g<=40/\(k-r+w)%4=2)) (db:-64<=d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) {cash:ℤ} (pos:0<=cash) (floor:8*k-4*w-34-31*i+a+e<=cash) :
  0<=52*k+52*r+216*e-10*w-52*g+92*i+0*b-208*v+52*d+cash:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h2 : 0 <= b := by clear * - bn;omega
 have h3 : 0 <= v := by clear * - vn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h5 : 0 <= e := by clear * - en;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 <= a := by clear * - an;omega
 have h11 : 0 <= r-e-2*((r-e)/2) /\ 0 <= -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h15 : 0 <= k-r+w-64*((k-r+w)/64) /\ 0 <= -(k-r+w-64*((k-r+w)/64)) := by clear * - pt;omega
 have h16 : 0 <= g+8*d := by clear * - dp ge;omega
 have h17 : 0 <= d+64 := by clear * - db;omega
 have h18 : 0 <= g-512 := by clear * - gp ge;omega
 have h19 : 0 <= -v \/ 0 <= e-1 := by omega
 have h20 : 0 <= w-2*g-a+r /\ 0 <= -(w-2*g-a+r) := by omega
 have h21 : 0 <= 2*r+i-4*v-w := by omega
 have h22 : 0 <= 4*g+4*r-2*e+5*i+2-5*w := by omega
 have h25 : 0 <= g+24*d \/ 0 <= 8*d+g /\ 0 <= -8*d-g /\ 0 <= g-3*(g/3)-1 \/ 0 <= 16*d+g /\ 0 <= -16*d-g /\ 0 <= g-3*(g/3)-1 := by clear * - bl pd;omega
 have h26 : 0 <= g+24*d \/ 0 <= 8*d+g-1 \/ 0 <= -8*d-g-1 \/ 0 <= 9*g-8*(k-r+w) \/ 0 <= 8*(k-r+w)-11*g := by clear * - bl pd;omega
 have h31 : 0 <= 3*r-2*g-a+2*i-3*v-1 \/ 0 <= 3*(g/3)-g := by
  by_cases cap : 0 <= 3*r-2*g-a+2*i-3*v-1
  .exact Or.inl cap
  have ie:i=0/\v=0/\w=2*r:=by clear * - cap wm wv ii vn;omega
  have small:a+e<=1:=by clear * - wp wm ie;omega
  have par:3*(r-e)=2*g+a-3*e:=by clear * - wm ie;omega
  have eq:a=e:=by clear * - er par small an en;omega
  have ze:a=0/\e=0:=by clear * - eq small an en;omega
  right
  clear * - ze wm ie
  omega
 by_cases tv:v=1
 .have a1:=va tv
  have e1:=ve tv
  clear * - pos floor tv a1 e1 gp pt ge wm wv so db ii iv bn pd bl
  by_cases g2:g<=512
  .have g1:g=512:=by omega
   have div:k-r+w<=576 \/ 704<=k-r+w \/ 0<=d:=by clear * - bl g1 db pd;omega
   clear bl
   rcases div with h|h|h <;>omega
  omega
 have nv:v=0:=by omega
 by_contra! bad65
 have bad : 0 <= -1-((52)*k+(52)*r+(216)*e+(-10)*w+(-52)*g+(92)*i+(0)*b+(-208)*v+(52)*d+cash) := by clear * - bad65;omega
 obtain h25|h25|h25:=h25
 .linarith only[bad,pos,floor,h10,h20,h22,h18,h4,nv,ii,so,bn,h10,h18,h2,h20,h22,h25,h3,h4,h5,h9]
 .obtain h31|h31:=h31
  .obtain hh2|hh2:=lt_or_ge ((k-r+w)/64) 12
   .obtain h26|h26|h26|h26|h26:=h26
    .linarith only[h18,h25,h26]
    .linarith only[h25,h26]
    .linarith only[h16,h26]
    .linarith only[bad,pos,floor,h10,h20,h22,h18,h4,nv,ii,so,bn,h10,h16,h18,h2,h20,h26,h3,h4,h5,h9]
    .obtain hh5|hh5:=lt_or_ge ((r-e)/2) 171
     .linarith only[bad,pos,floor,h10,h20,h22,h18,h4,nv,ii,so,bn,h10,h11,h16,h18,h2,h21,h26,h3,h31,h4,hh5]
     .obtain h19|h19:=h19
      .obtain hh7|hh7:=lt_or_ge k 362
       .linarith only[h11,h18,h22,h26,h3,h4,h5,hh5,hh7]
       .obtain hh8|hh8:=lt_or_ge i 1
        .obtain hh9|hh9:=lt_or_ge k 363
         .linarith only[h18,h20,h22,h26,h3,h31,h5,hh8,hh9]
         .linarith only[bad,pos,floor,h10,h20,h22,h18,h4,nv,ii,so,bn,h17,h2,h20,h25,h26,h31,h5,hh8,hh9]
        .linarith only[bad,pos,floor,h10,h20,h22,h18,h4,nv,ii,so,bn,h11,h15,h17,h19,h2,h25,h5,hh2,hh5,hh7,hh8]
      .linarith only[bad,pos,floor,h10,h20,h22,h18,h4,nv,ii,so,bn,h11,h17,h19,h2,h21,h22,h25,h26,hh5]
   .linarith only[bad,pos,floor,h10,h20,h22,h18,h4,nv,ii,so,bn,h15,h17,h2,h21,h22,h25,h3,h5,hh2]
  .linarith only[h25,h31]
 .linarith only[bad,pos,floor,h10,h20,h22,h18,h4,nv,ii,so,bn,h10,h18,h2,h20,h22,h25,h3,h4,h5,h9]
theorem uAvz (node:g=0 -> (i=1 \/ v=1) -> e=0) (sharp:g=0 -> r=1 -> w=1 -> k<=1) (ft:Frame j l i b v k r e w g a z u n D) (hj:4<=j) (hl:1<=l) (lj:l+3<=j) (h:2<=l) (mid:l=6) {cash:ℤ} (pos:0<=cash) (floor:8*k-4*w-34-31*i+a+e<=cash) :
  0<=52*k+52*r-104*e-10*w-52*g+92*i+0*b-208*v+52*((2:ℤ)^l*D)+320*(if 0<g then e else 0)+cash:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have dv16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have dv8:g%8=0:=by omega
 have dv16:=Int.dvd_iff_emod_eq_zero.mp dv16
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=upM j l g (2^l) u D z (k-r+w) (.inl lj) rfl gd zd (by linarith only[ord]) lo
 have dp:=de.2 h
 have par:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have te:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm: (2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _
  omega
 have gp:512∣g:=dvd_trans (show (2:ℤ)^9∣2^j from pow_dvd_pow _ (by omega)) gd
 have zp:512∣z:=dvd_trans (show (2:ℤ)^9∣2^j from pow_dvd_pow _ (by omega)) zd
 have pd:64∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^6∣2^l from pow_dvd_pow _ (by omega)) _
 have pt:64∣k-r+w:=by
  have hu:64∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^6∣2^l from pow_dvd_pow _ (by omega)) _
  rw[ord] at hu
  omega
 have db:-64<=(2:ℤ)^l*D:=by rw[mid]; norm_num;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .rw[if_neg (by omega : ¬0<g),mul_zero,add_zero]
  have pay:=uCUm st an dv16 te par dp g0 wi zero z3 zl (node g0) (sharp g0) db gp pd pt
  linarith only[pay,pos,st.1]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .have pay:=uCUn st an dv16 te par dp ge ve gr far fd wf wc db gp pd pt
  rw[if_pos (by omega : 0<g)]
  linarith only[pay,pos,st.1]
 .have pay:=uCUo st an dv16 te par dp ge ve kn vr lg db gp pd pt
  rw[if_pos (by omega : 0<g)]
  linarith only[pay,pos,st.1]
 have bl:24*((2:ℤ)^l*D) < -g -> (8*((2:ℤ)^l*D) = -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*((2:ℤ)^l*D) = -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (((2:ℤ)^l*D) = -2/\g<=40/\(k-r+w)%4=2):=by
  intro bad
  have hb:=upK j l g (2^l) u D (by omega) (.inl lj) rfl gd (by omega) lo bad
  rw[zz,zero_add] at ord
  rw[ord] at hb
  rcases hb with h|h|⟨h1,hg,h2⟩
  .exact Or.inl h
  .exact Or.inr (Or.inl h)
  .exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 have pay:=uCUp st an dv16 te par dp ge ve wm wv va wp bl db gp pd pt pos floor
 rw[if_pos (by omega : 0<g)]
 linarith only[pay,pos,st.1]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTLongNarrow68
