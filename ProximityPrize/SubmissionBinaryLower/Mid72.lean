import ProximityPrize.SubmissionBinaryLower.BinPack22
import ProximityPrize.SubmissionBinaryLower.TerminalCompanion6407
set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower.CutSumF
private abbrev _cqea6_0:_F:=(_p (_s (_n (-1)) (_a (_a (_s (_s (_a (_s (_s (_s (_a (_m 2125 _v0) (_m 2119 _v1)) (_m 2114 _v4)) (_m 1311 _v2)) (_m 1064 _v3)) (_m 3474 _v5)) (_m 25 _v6)) (_m 1509 _v7)) (_m 5 _v9)) (_m 1060 _v10))))
private abbrev _cqea6_1:_F:=(_p (_s (_a (_s (_s (_m 2 _v0) _v2) (_m 4 _v7)) (_m 3 _v5)) _v6))
private abbrev _cqea6_2:_F:=(_p (_s (_a (_s (_a (_s _v0 _v1) _v2) _v0) _v1) _v2))
private abbrev _cqea6_3:_F:=(_p (_g (_s (_a (_s (_a (_s _v0 _v1) _v2) _v0) _v1) _v2)))
private abbrev _cqea6_4:_F:=(_p (_s (_a _v9 (_a (_s _v0 _v1) _v2)) (_m 2 _v12)))
private abbrev _cqea6_5:_F:=(_p (_a (_s (_n 1) (_a (_s _v0 _v1) _v2)) (_m 2 _v12)))
private abbrev _cqea6_6:_F:=(_p (_s (_a (_a (_s _v0 _v1) _v2) _v4) (_m 4 _v14)))
private abbrev _cqea6_7:_F:=(_p (_a (_s (_s (_n 1) (_a (_s _v0 _v1) _v2)) _v4) (_m 4 _v14)))
private abbrev _cqea6_8:_F:=(_p (_s (_a (_a (_s _v0 _v1) _v2) _v4) (_m 2 _v13)))
private abbrev _cqea6_9:_F:=(_p (_a (_s (_s (_n 1) (_a (_s _v0 _v1) _v2)) _v4) (_m 2 _v13)))
private abbrev _cqea6_10:_F:=(_p (_s (_a (_a _v10 (_m 2 (_a (_s _v0 _v1) _v2))) (_m 2 _v4)) (_m 4 _v13)))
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
/-- The order of the middle coefficient supplies a separate payment
    at small sites with a simple final source. -/
structure Mid72 (i k r e w g a y:ℤ):Prop where
 raw:0≤y+i
 odd:0<g → 3≤r → e=1 → a≤1 → (i=0 ∨ a=1) → 2≤y
 third:0<g → 3≤r → e=1 → a=0 → i=0 → 3≤y
 even:e=0 → i=0 → a=2 → 2≤y
 zero:k=0 → r=1 → g=0 → w=0 → i=0 → 2≤y

private theorem uCXL {kind:TerminalSiteKind} {n:TerminalPointNumbers}
 (p:TerminalPointRows kind n) :
 Mid72 kind.lowAllowance n.determinantRoot (2*n.terminalDenominator+n.finalSource)
   n.finalSource (n.secondNumerator-n.firstDirection) n.secondNumerator n.leading n.middle:=by
 have f:=p.first_factor
 have e:=p.second_factor
 have ys:=p.first_source_simple
 have nl:=p.middle_lower
 have tl:=p.uiX
 have hi:kind.lowAllowance≤1:=by cases kind <;>decide
 have cn:=p.cross_polynomial_nonneg
 have sr:2*n.terminalDenominator+n.finalSource=n.firstCoefficient+2*n.crossPolynomial:=by
  have q:=p.D_eq
  omega
 have origin (hg:0<n.secondNumerator) (he:n.finalSource=1)
     (hc:0<n.crossPolynomial):n.initialSource=1:=by
  have node:kind.isNode=1:=by
   have alt:kind.isNode=0 ∨ kind.isNode=1:=by cases kind <;>decide
   exact alt.resolve_left (fun hh=>by have:=p.exteriorY1 hh hg;omega)
  have z:=p.coprime_second
  have h:=p.cross_upper_first
  have nn:=p.first_denominator_nonneg
  have hf:0<n.firstNumerator:=by omega
  rw[p.originY node,if_pos hf]
 constructor
 ·omega
 ·intro hg hr he ha ha'
  by_cases hn:0<n.crossPolynomial
  ·have:=origin hg he hn;omega
  omega
 ·intro hg hr he ha hi0
  by_cases hn:0<n.crossPolynomial
  ·have:=origin hg he hn;omega
  omega
 ·intro he hi0 ha;omega
 ·intro hk hr hg hw hi0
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
 (tw:(e+u)%4 ≤ 1) (yl: -2*((e+u)%2) ≤ y)
 (ny:u=0 → 0<n → 0<g → n-n%2 ≤ D ∧ D-8 ≤ y ∧ (g-2*e ≤ y ∨ 2*D-g+2*e ≤ y))
 (no:0<g → i≤e) (ca:4*c≤a) (ck:2*c≤k+i) (cw:3*c≤2*k-w+3*i-b-4*v)
 (cr:3*c≤r+i) (cv:c=0∨v=0) :
  0 ≤ 2125*k+2119*r-2114*e-1311*w-1064*g+3474*i-25*b-1509*v+5*D+1060*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st;norm_num at ord cs gd zd;rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h1 : 0 ≤ i-b := by clear * - bi;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h3 : 0 ≤ v := by clear * - vn;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h7 : 0 ≤ r := by clear * - rn;omega
 have h8 : 0 ≤ k+i := by clear * - ki;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h11 : 0 ≤ r-e := by clear * - er rn en eu;omega
 have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h16 : 0 ≤ (k-r+w)-k+r-w ∧ 0 ≤ -((k-r+w)-k+r-w) := by clear * - ii;omega
 have h17 : 0 ≤ D+(k-r+w)-2*((k-r+w)/2) := by clear * - lo ord zd;omega
 have h18 : 0 ≤ (k-r+w)-2*((k-r+w)/2) ∧ 0 ≤ 1-(k-r+w)+2*((k-r+w)/2) := by clear * - ii;omega
 have h19 : 0 ≤ D+1 := by clear * - lo;omega
 have h20 : 0 ≤ (k-r+w)+e-4*((k-r+w+e)/4) ∧ 0 ≤ 1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
 have h27 : 0 ≤ (k-r+w)+e-2*((k-r+w+e)/2) ∧ 0 ≤ 1-(k-r+w)-e+2*((k-r+w+e)/2) := by clear * - ii;omega
 have h28 : 0 ≤ y+2*(k-r+w)+2*e-4*((k-r+w+e)/2) := by clear * - yl ord zd;omega
 have h29 : 0 ≤ y+2 := by clear * - yl;omega
 have h30 : 0 ≤ g ∧ 0 ≤ -(g) := by clear * - g0;omega
 have h31 : 0 ≤ r+i-w := by clear * - wi;omega
 have h33 : 0 ≤ -v ∨ 0 ≤ r-2 ∧ 0 ≤ -w := by clear * - z3 vn iv ii;omega
 by_contra! bad69
 have bad : 0 ≤ -1-(2125*k+2119*r-2114*e-1311*w-1064*g+3474*i-25*b-1509*v+5*D+1060*y) := by clear * - bad69;omega
 exact _go 20 (_B 7 (_B 3 (_B 1 (_L k) (_B 2 (_L r) (_L w))) (_B 5 (_B 4 (_L g) (_L e)) (_B 6 (_L i) (_L b)))) (_B 11 (_B 9 (_B 8 (_L v) (_L ((r-e)/2))) (_B 10 (_L D) (_L y))) (_B 13 (_B 12 (_L (0:ℤ)) (_L ((k-r+w)/2))) (_B 14 (_L ((k-r+w+e)/2)) (_L ((k-r+w+e)/4)))))) (_B 18 (_B 9 (_B 4 (_B 2 (_B 1 (_L _cqea6_0) (_L (_p _v5))) (_B 3 (_L (_p (_s _v5 _v6))) (_L (_p (_s _v1 _v4))))) (_B 6 (_B 5 (_L (_p (_s (_s _v1 _v4) (_m 2 _v8)))) (_L (_p (_g (_s (_s _v1 _v4) (_m 2 _v8)))))) (_B 7 (_L _cqea6_2) (_B 8 (_L _cqea6_3) (_L _cqea6_4))))) (_B 13 (_B 11 (_B 10 (_L (_p (_s (_a (_s _v0 _v1) _v2) (_m 2 _v12)))) (_L _cqea6_5)) (_B 12 (_L (_p (_a _v9 (_n 1)))) (_L (_p _v6)))) (_B 15 (_B 14 (_L _cqea6_6) (_L _cqea6_7)) (_B 16 (_L _cqea6_8) (_B 17 (_L _cqea6_9) (_L _cqea6_10)))))) (_B 27 (_B 22 (_B 20 (_B 19 (_L (_p (_a _v10 (_n 2)))) (_L (_p _v7))) (_B 21 (_L (_p _v3)) (_L (_p (_g _v3))))) (_B 24 (_B 23 (_L (_p (_s (_a _v1 _v5) _v2))) (_L (_al (_p (_g _v7)) (_bo (_p (_s _v1 (_n 2))) (_p (_g _v2)))))) (_B 25 (_L (_p (_s (_n 1) _v4))) (_B 26 (_L (_p _v1)) (_L (_p (_a _v0 _v5))))))) (_B 31 (_B 29 (_B 28 (_L _cqea6_1) (_L _0)) (_B 30 (_L _0) (_L _0))) (_B 33 (_B 32 (_L _0) (_L _0)) (_B 34 (_L _0) (_B 35 (_L _0) (_L _0))))))) (_C 8 0 (_C 13 (-2) (_V 12 0x1d2e0a74179429b24010a685064428029510900a483a5c29005810a30502c49c428398010400) (_C 14 (-1) (_V 13 0x2fb7029e42400a74179429b24010a685064428029510900a44bedc28e05810a30502c49c428398010400) (_C 13 (-1) (_V 4 0x21f041e0110010d) (_C 14 0 (_E (_s (_s (_a (_s (_m 2 _v0) _v2) (_m 3 _v5)) _v6) (_m 4 _v7)) 1 (_C 12 (-1) (_V 13 0x35920a88c6c029f0d6c0a6c6ae82980c780a5490042930c6c0a44348428c0f0b1ac90a285b9028372010300) (_J 23 (_E (_a _v0 _v5) 0 (_V 13 0x1ac40a8c2888424029f0d620a6c285810a02952fa30a4c10902910d490a301420422828326010100) (_V 12 0x36382a30d21149c0a801864297051604280a54109029205270a38142c0c6c28326020100)) (_V 4 0x21c011801170105))) (_V 12 0xd670a841e702a00f160c780a548fb42930c6c0a48079c28e0d1c0a303c2c5b7c28372010300)) (_V 12 0x156a02a005e50a6c8fb429824010a58428029510900a4855a828d05810a30502c4a1428398010400))))) (_V 12 0x74e829c084d0a6c079c29801f10a582140295156a0a4c2120292081b0a30282c3a742844c010200)) 28 ⟨⟨⟨⟨⟨bad,h0⟩,⟨h1,h11⟩⟩,⟨⟨h12.1,h12.2⟩,⟨h16.1,⟨h16.2,h17⟩⟩⟩⟩,⟨⟨⟨h18.1,h18.2⟩,⟨h19,h2⟩⟩,⟨⟨h20.1,h20.2⟩,⟨h27.1,⟨h27.2,h28⟩⟩⟩⟩⟩,⟨⟨⟨⟨h29,h3⟩,⟨h30.1,h30.2⟩⟩,⟨⟨h31,h33⟩,⟨h6,⟨h7,h8⟩⟩⟩⟩,⟨⟨⟨h9,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel);rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h3 : 0 ≤ v := by clear * - vn;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h19 : 0 ≤ D+1 := by clear * - lo;omega
 have h29 : 0 ≤ y+2 := by clear * - yl;omega
 have h30 : 0 ≤ g-32 := by clear * - gd ge;omega
 have h33 : 0 ≤ r-g := by clear * - gr;omega
 have h37 : 0 ≤ 2*r+i-w := by clear * - wc;omega
 by_contra! bad69
 have bad : 0 ≤ -1-(2125*k+2119*r-2114*e-1311*w-1064*g+3474*i-25*b-1509*v+5*D+1060*y) := by clear * - bad69;omega
 linarith only[bad,h0,h19,h2,h29,h3,h30,h33,h37,h6,h9]
 have near:=ny un np (by omega)
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h1 : 0 ≤ i-b := by clear * - bi;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h3 : 0 ≤ v := by clear * - vn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h5 : 0 ≤ e := by clear * - en;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h8 : 0 ≤ k+i := by clear * - ki;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h11 : 0 ≤ r-e := by clear * - er rn en eu;omega
 have h32 : 0 ≤ y-D+8 := by clear * - near;omega
 have h33 : 0 ≤ y-g+2*e ∨ 0 ≤ y-2*D+g-2*e := by clear * - near;omega
 have h34 : 0 ≤ g-32 := by clear * - gd ge;omega
 have h36 : 0 ≤ e-i := by clear * - no ge;omega
 have h37 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by clear * - kn;omega
 have h39 : 0 ≤ -v ∨ 0 ≤ r-2 := by clear * - vr vn iv ii;omega
 have h41 : 0 ≤ r+i-g+D := by clear * - lg;omega
 have h42 : 0 ≤ 2*r-3*w+3*i-4*v := by clear * - kn so bn;omega
 have h43 : 0 ≤ n-2*g+w+r ∨ 0 ≤ 2*n-2*g+r+i := by clear * - nv0 an np;omega
 have h44 : 0 ≤ D+1-n := by clear * - near;omega
 have h45 : 0 ≤ r+i-2 ∨ 0 ≤ D-g := by clear * - near nv0 an gd ge kn so bn vn ii iv np;omega
 have h46 : 0 ≤ r+i-6 ∨ 0 ≤ D-g+2 := by clear * - near nv0 an gd ge kn so bn vn ii iv np;omega
 have h50 : 0 ≤ k+i-e := by clear * - kn so bn vn ki er eu en rn;omega
 have h51 : 0 ≤ 3*k-r+3*i-4*v-b := by clear * - kn so;omega
 by_contra! bad69
 have bad : 0 ≤ -1-(2125*k+2119*r-2114*e-1311*w-1064*g+3474*i-25*b-1509*v+5*D+1060*y) := by clear * - bad69;omega
 exact _go 20 (_B 9 (_B 4 (_B 2 (_B 1 (_L k) (_L r)) (_B 3 (_L w) (_L g))) (_B 6 (_B 5 (_L e) (_L i)) (_B 7 (_L b) (_B 8 (_L v) (_L (0:ℤ)))))) (_B 14 (_B 11 (_B 10 (_L D) (_L y)) (_B 12 (_L (0:ℤ)) (_B 13 (_L (0:ℤ)) (_L (0:ℤ))))) (_B 16 (_B 15 (_L (0:ℤ)) (_L (0:ℤ))) (_B 17 (_L (0:ℤ)) (_B 18 (_L (0:ℤ)) (_L n)))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L _cqea6_0) (_B 2 (_L (_p _v5)) (_L (_p (_s _v5 _v6))))) (_B 5 (_B 4 (_L (_p (_s _v1 _v4))) (_L (_p _v6))) (_B 6 (_L (_p _v7)) (_L (_p (_a (_s _v10 _v9) (_n 8))))))) (_B 10 (_B 8 (_L (_al (_p (_a (_s _v10 _v3) (_m 2 _v4))) (_p (_s (_a (_s _v10 (_m 2 _v9)) _v3) (_m 2 _v4))))) (_B 9 (_L (_p (_s _v3 (_n 32)))) (_L (_p (_s _v4 _v5))))) (_B 12 (_B 11 (_L (_p (_a (_s _v0 _v1) _v2))) (_L (_p (_g (_a (_s _v0 _v1) _v2))))) (_B 13 (_L (_al (_p (_g _v7)) (_p (_s _v1 (_n 2))))) (_L (_p (_s (_s (_n 1) _v5) _v7))))))) (_B 21 (_B 17 (_B 15 (_L (_p (_a (_s (_a _v1 _v5) _v3) _v9))) (_B 16 (_L (_p (_s (_a (_s (_m 2 _v1) (_m 3 _v2)) (_m 3 _v5)) (_m 4 _v7)))) (_L (_al (_p (_a (_a (_s _v18 (_m 2 _v3)) _v2) _v1)) (_p (_a (_a (_s (_m 2 _v18) (_m 2 _v3)) _v1) _v5)))))) (_B 19 (_B 18 (_L (_p (_s (_a _v9 (_n 1)) _v18))) (_L (_al (_p (_s (_a _v1 _v5) (_n 2))) (_p (_s _v9 _v3))))) (_B 20 (_L (_al (_p (_s (_a _v1 _v5) (_n 6))) (_p (_a (_s _v9 _v3) (_n 2))))) (_L (_p _v4))))) (_B 24 (_B 22 (_L (_p (_s (_a _v0 _v5) _v4))) (_B 23 (_L (_p (_s (_s (_a (_s (_m 3 _v0) _v1) (_m 3 _v5)) (_m 4 _v7)) _v6))) (_L (_p (_s (_n 1) _v4))))) (_B 26 (_B 25 (_L (_p (_a _v0 _v5))) (_L _cqea6_1)) (_B 27 (_L _0) (_L _0)))))) (_J 16 (_V 12 0x18ac29702120a58085c29504290a4410a429003180a3c100c28d042a0a20109028612c60a1407e42840100) (_E (_s _v10 _v3) (-1) (_J 7 (_J 12 (_V 11 0x14686b602950a0e0bca0a3028f828b0208084d0a1c1918283320210010200) (_V 11 0x1e270a5c900429505e50a3c503849c428c02cd0a2c10204240287640220010400)) (_J 18 (_E (_a _v0 _v5) 0 (_V 7 0x41b011601150112010904050104) (_J 19 (_V 12 0x426829614e10a4cc73829118e70a4028f828f2cc00a3490241820636028774c20a1440102840600) (_J 12 (_V 11 0x35b029b05250a4c0ca028e03150a340b4028c051f0a2c18240420109028719020100) (_V 11 0x24010a6d9064821029305810a3ec038475428c03950a2c6024102042402870400)))) (_V 4 0x11a021402120107))) (_V 11 0x109029a04e30a600da829501b50a3c14380423bc141360283190208010100))) 26 ⟨⟨⟨⟨bad,⟨h0,h1⟩⟩,⟨⟨h11,h2⟩,⟨h3,h32⟩⟩⟩,⟨⟨h33,⟨h34,h36⟩⟩,⟨⟨h37.1,h37.2⟩,⟨h39,h4⟩⟩⟩⟩,⟨⟨⟨h41,⟨h42,h43⟩⟩,⟨⟨h44,h45⟩,⟨h46,h5⟩⟩⟩,⟨⟨h50,⟨h51,h6⟩⟩,⟨⟨h8,h9⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h1 : 0 ≤ i-b := by clear * - bi;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h3 : 0 ≤ v := by clear * - vn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 ≤ a := by clear * - an;omega
 have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h13 : 0 ≤ g-32*(g/32) ∧ 0 ≤ -(g-32*(g/32)) := by clear * - gd;omega
 have h16 : 0 ≤ (k-r+w)-k+r-w ∧ 0 ≤ -((k-r+w)-k+r-w) := by clear * - ii;omega
 have h17 : 0 ≤ D+(k-r+w)-2*((k-r+w)/2) := by clear * - lo ord zd;omega
 have h18 : 0 ≤ (k-r+w)-2*((k-r+w)/2) ∧ 0 ≤ 1-(k-r+w)+2*((k-r+w)/2) := by clear * - ii;omega
 have h19 : 0 ≤ D+1 := by clear * - lo;omega
 have h20 : 0 ≤ (k-r+w)+e-4*((k-r+w+e)/4) ∧ 0 ≤ 1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
 have h27 : 0 ≤ (k-r+w)+e-2*((k-r+w+e)/2) ∧ 0 ≤ 1-(k-r+w)-e+2*((k-r+w+e)/2) := by clear * - ii;omega
 have h28 : 0 ≤ y+2*(k-r+w)+2*e-4*((k-r+w+e)/2) := by clear * - yl ord zd;omega
 have h29 : 0 ≤ y+2 := by clear * - yl;omega
 have h30 : 0 ≤ g-32 := by clear * - gd ge;omega
 have h32 : 0 ≤ e-i := by clear * - no ge;omega
 have h33 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by clear * - wm;omega
 have h34 : 0 ≤ 2*r+i-4*v-w := by clear * - wv;omega
 have h35 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by clear * - wp;omega
 by_contra! bad69
 have bad : 0 ≤ -1-(2125*k+2119*r-2114*e-1311*w-1064*g+3474*i-25*b-1509*v+5*D+1060*y) := by clear * - bad69;omega
 exact _go 25 (_B 10 (_B 5 (_B 2 (_B 1 (_L k) (_L r)) (_B 3 (_L w) (_B 4 (_L g) (_L e)))) (_B 7 (_B 6 (_L i) (_L b)) (_B 8 (_L v) (_B 9 (_L ((r-e)/2)) (_L D))))) (_B 15 (_B 12 (_B 11 (_L y) (_L a)) (_B 13 (_L ((k-r+w)/2)) (_B 14 (_L ((k-r+w+e)/2)) (_L ((k-r+w+e)/4))))) (_B 17 (_B 16 (_L (0:ℤ)) (_L (0:ℤ))) (_B 18 (_L (0:ℤ)) (_B 19 (_L (0:ℤ)) (_L (g/32))))))) (_B 36 (_B 18 (_B 9 (_B 4 (_B 2 (_B 1 (_L _cqea6_0) (_L (_p _v5))) (_B 3 (_L (_p (_s _v5 _v6))) (_L (_p _v11)))) (_B 6 (_B 5 (_L (_p (_s (_s _v1 _v4) (_m 2 _v8)))) (_L (_p (_g (_s (_s _v1 _v4) (_m 2 _v8)))))) (_B 7 (_L (_p (_s _v3 (_m 32 _v19)))) (_B 8 (_L (_p (_g (_s _v3 (_m 32 _v19))))) (_L _cqea6_2))))) (_B 13 (_B 11 (_B 10 (_L _cqea6_3) (_L _cqea6_4)) (_B 12 (_L (_p (_s (_a (_s _v0 _v1) _v2) (_m 2 _v12)))) (_L _cqea6_5))) (_B 15 (_B 14 (_L (_p (_a _v9 (_n 1)))) (_L (_p _v6))) (_B 16 (_L _cqea6_6) (_B 17 (_L _cqea6_7) (_L _cqea6_8)))))) (_B 27 (_B 22 (_B 20 (_B 19 (_L _cqea6_9) (_L _cqea6_10)) (_B 21 (_L (_p (_a _v10 (_n 2)))) (_L (_p _v7)))) (_B 24 (_B 23 (_L (_p (_s _v3 (_n 32)))) (_L (_p (_s _v4 _v5)))) (_B 25 (_L (_p (_a (_s (_s _v2 (_m 2 _v3)) _v11) _v1))) (_B 26 (_L (_p (_g (_a (_s (_s _v2 (_m 2 _v3)) _v11) _v1)))) (_L (_p (_s (_s (_a (_m 2 _v1) _v5) (_m 4 _v7)) _v2))))))) (_B 31 (_B 29 (_B 28 (_L (_p (_s (_a (_a (_s (_a (_m 4 _v3) (_m 4 _v1)) (_m 2 _v4)) (_m 5 _v5)) (_n 2)) (_m 5 _v2)))) (_L (_p (_s (_s (_n 1) _v5) _v7)))) (_B 30 (_L (_p (_s (_n 1) _v4))) (_L _cqea6_1))) (_B 33 (_B 32 (_L _0) (_L _0)) (_B 34 (_L _0) (_B 35 (_L _0) (_L _0))))))) (_B 54 (_B 45 (_B 40 (_B 38 (_B 37 (_L _0) (_L _0)) (_B 39 (_L _0) (_L _0))) (_B 42 (_B 41 (_L _0) (_L _0)) (_B 43 (_L _0) (_B 44 (_L _0) (_L _0))))) (_B 49 (_B 47 (_B 46 (_L _0) (_L _0)) (_B 48 (_L _0) (_L _0))) (_B 51 (_B 50 (_L _0) (_L _0)) (_B 52 (_L _0) (_B 53 (_L _0) (_L _0)))))) (_B 63 (_B 58 (_B 56 (_B 55 (_L _0) (_L _0)) (_B 57 (_L _0) (_L _0))) (_B 60 (_B 59 (_L _0) (_L _0)) (_B 61 (_L _0) (_B 62 (_L _0) (_L _0))))) (_B 67 (_B 65 (_B 64 (_L _0) (_L _0)) (_B 66 (_L _0) (_L _0))) (_B 69 (_B 68 (_L _0) (_L _0)) (_B 70 (_L _0) (_B 71 (_L _0) (_L _0)))))))) (_E (_a _v0 _v5) 20 (_V 12 0x127f0a7c359829e08420a74208429c08470a60319829637d40a5410902940d4d0a381434211c2830100) (_E (_a _v0 _v5) 21 (_C 14 10 (_C 8 10 (_V 11 0x4220421011f011d011c011802160115011002050103) (_C 19 1 (_V 15 0x20f000e8c92e82a23aac0a84905429f05e50a78506042402940eab0a40160428e140d10780a1c4974284140384010400) (_V 13 0x633003a3127f0a80359829e08420a74208429c08470a60df5029504240a50353428e050d0c660a18211c2830100))) (_V 8 0x8210420011e021d011a0815020f010e)) (_C 14 10 (_V 13 0x63302a10c800a80040029e020f0a7407b829c02140a602454109029406330a439c38143408502830100) (_C 13 21 (_V 4 0x22204210112010f) (_C 1 21 (_V 13 0x41ec2a310900a881480422829d02070a703dec29a02140a60e83829504240a4c1434085028319020100) (_C 8 10 (_V 4 0x2240123011d0105) (_C 19 1 (_V 14 0x1c64800e940404d03a4d6240a8875e429e479e0a74900429b1d470a50d6242931b850a3990378c90287809a0a100be02811400) (_C 1 42 (_V 8 0x3264025011c011a0118051502060103) (_E (_a _v0 _v5) 42 (_C 13 41 (_C 14 20 (_V 14 0xa0000a943b302a906000a78123c29d046e0a70125029816890a54109029403b30a40179c28e050d05000a1812502830100) (_V 4 0x42902280112010f)) (_V 13 0x7bc42a70e7b0a9842402a80f7b0a78422829d01ee0a70085029839f50a5410902930f620a38143408502830100)) (_E (_s (_s (_a (_s (_m 2 _v0) _v2) (_m 3 _v5)) _v6) (_m 4 _v7)) 0 (_C 7 0 (_C 19 2 (_C 14 21 (_V 13 0x16e40a9c84702ab85000aa83dbc2a903280aa00c5829c051704240a50211c290050d04280a1c0d042820100) (_V 13 0x258102ab063e000ea8c7002a90e9a0aa05b7c29d0e8d0a702dc829b04240a50960428f050d31f00a1c3acc2820100)) (_C 13 63 (_E (_a _v0 _v5) 63 (_V 13 0x49fc2ac018cc00ea8359829e08420a74208429c08470a60df5029504240a50353428e050d0c660a18211c2830100) (_V 13 0x32002ac0c660aac040029e020f0a7407b829c02140a602454109029406330a4b9c38143408502830100)) (_E (_a _v0 _v5) 64 (_C 8 31 (_V 10 0x82d042b0128061d011c031a0915021104050102) (_V 14 0x1cf60ab47bc42ac10900aac3dec29e020f0a7407b829c02140a60e7d429504240a4c3d8828e050d0e7b0a1008502830100)) (_C 19 3 (_V 12 0x637800eb52c082ac567d0aa4539c2a8107a0a7452cc29c08470a6c4240294140d31bc0a1c552c2820400) (_C 4 0 (_V 13 0x3d540ab834002ad18e70a7849fc29a0cac0a602f202978a3a0a54636029418510a387835a01832b02830600) (_E (_a _v0 _v5) 85 (_C 14 42 (_E (_a _v0 _v5) 84 (_V 13 0x49fc2b1018cc00eb4359829e08420a74208429c08470a60df5029504240a50353428e050d0c660a18211c2830100) (_V 13 0x32002b118cc0ac0040029e020f0a7407b829c02140a602454109029406330a439c38143408502830100)) (_V 8 0x830042f011e021d011a0815020f010e)) (_C 8 42 (_V 9 0x430022f0128021d011c011a011502050102) (_C 19 4 (_V 13 0x18aa003b196040ac0a60429e03b00a7407c429b6b120a54a5a029428870a38c834c5502874b020a1005f02810a00) (_C 1 106 (_V 8 0x3324031011c011a0118051502060103) (_E (_a _v0 _v5) 106 (_C 13 105 (_V 14 0x7660ad280002b106000a7823f429d04940a6011b8297121b0a54109029403b30a48179c28e050d05000a1812502830100) (_V 13 0x42402b41ef10acc39ec2b20f7b0a7849e029d02140a6007b829738070a5410902930f620a38143408502830100)) (_C 14 53 (_V 13 0x63302b40c800acc040029e02180a74079429c02140a60245c109029406330a439c38143408502830100) (_C 13 107 (_V 4 0x23504340112010f) (_E (_a _v0 _v5) 107 (_V 8 0x4360435011e021d011a08150211010e) (_C 8 53 (_V 9 0x43702360128021d011c011a011502050102) (_C 3 162 (_V 12 0x31540ae258102b729810a780ec029d01f10a6dac4829529680a50a21c28e320d4b020a1005f02810a00) (_C 19 5 (_V 3 0x203901380107) (_C 8 63 (_V 10 0x63a4039031d011c011a01180515020603050103) (_C 3 192 (_V 12 0x31540aee58102ba29810a780ec029d01f10a6dac4829529680a50a21c28e320d4b020a1005f02810a00) (_C 19 6 (_V 3 0x203c013b0107) (_C 2 298 (_V 13 0x49fc2bd0319800ef0213429e10840a744238298156a0a542120294081b0a3828346330286108e0a0c08f42810200) (_C 12 148 (_V 13 0x31982be06400af41d0029e08420a7420b829c02140a607d2429504240a501c9c28e050d06330a3008502830100) (_C 6 0 (_C 14 74 (_V 5 0x440023e012e0110010b) (_C 13 149 (_V 4 0x24104400112010f) (_C 1 149 (_V 13 0x42002c210900b0464fc28f8422829d01ee0a703e0029a02140a60e82429504240a4c142808502830100) (_C 8 74 (_V 4 0x2430142011d0105) (_C 3 226 (_V 12 0x31540b1258102c329810a780ec029d01f10a6dac4829529680a50a21c28e320d4b020a1005f02810a00) (_C 19 7 (_V 3 0x204501440107) (_C 1 170 (_V 8 0x3464045011c011a0118051502060103) (_C 19 8 (_V 13 0x17c6003c748560b18a60429e4e1a0a7408f429b017c0a61ac4829529680a50a21c28e320d2f8c0a1c05f02830a00) (_V 13 0xd000b1c639c29e318c0a742f2029c127f0a6832b029896020a54636029418510a387835a01832b02830600))))))))) (_V 13 0x102c2bf0a3e083d04240a78210829d01f60a700c7029a02140a60644429504240a50142808502830100))))))))))))))))))))))) (_V 12 0xd09cc6a82a908330a78421029d03dc0a7018cc29a04280a60212029408010a38283410a02830200)) (_C 13 42 (_C 8 21 (_V 15 0x12c80a9f93002a5101a0aa855682a9192805a20a74160429c05a70a6010902940aad0a4814341c98286080d0a14169c2830100) (_V 14 0x19000aa830c82a90f800aa02fdc29d063c0a6017282972c510a5431b029406190a483cd428e0f0d0c800a1018f02830300)) (_E (_a _v0 _v5) 43 (_V 13 0x39ec2a61ef10aa842402a90f7b0aa049e029d02140a6007b829738070a5410902930f620a38143408502830100) (_C 2 85 (_V 12 0x34082a616e70aac84d02aa21080a74179429a08500a604240294140d08500a0d90083b2c2810400) (_C 19 2 (_C 7 0 (_V 12 0x14b30a9875e42ad052f000eb104aca6042aa1ef20a7414b029b14b40a506434a5e02877d020500) (_V 12 0xc8b02ad1a2b084d0aa0421029d03f60a7018cc29a04280a602120294081b0a38283410a02830200)) (_C 8 31 (_V 10 0x62d402c031d011c011a01180515020603050103) (_C 3 96 (_V 12 0x31540aba58102ad29810aa00ec029d01f10a6dac4829529680a50a21c28e320d4b020a1005f02810a00) (_C 19 3 (_V 3 0x202f012e0107) (_E (_a _v0 _v5) 85 (_V 13 0x49fc2b0018cc00ebc35982a808420a74208429c08470a60df5029504240a50353428e050d0c660a18211c2830100) (_C 2 170 (_V 13 0x23e90ac484d02b00340800ebc842029d05e50a68554829810900a505034681028615520a0d90083b2c2810400) (_C 13 85 (_V 13 0x31982b20c800ac004002a8020f0a7407b829c02140a602454109029406330a4b9c38143408502830100) (_C 3 128 (_V 12 0x58702b321200ac868c428c068b829d03730a6c26a429a1ada0a5421202930a0d32020200) (_C 19 4 (_V 3 0x203401330107) (_C 1 106 (_V 8 0x3354034011c011a0118051502060103) (_C 3 160 (_V 11 0xc5502b64b020ad4a6042a84eb20a7407c429b6b120a54a5a029428870a38c83405f02810a00) (_C 19 5 (_V 3 0x203701360107) (_C 1 127 (_V 8 0x3384037011c011a0118051502060103) (_C 19 6 (_V 13 0x3dc002b90bc80ae021342a810840a7408f429a4c181e5e0a542120294081b0a3828341ee02874c030200) (_V 13 0xd000ae4639c2a8318c0a742f2029c127f0a6832b029896020a54636029418510a387835a01832b02830600)))))))))))))))))))))))))))) 31 ⟨⟨⟨⟨⟨⟨bad,h0⟩,⟨h1,h10⟩⟩,⟨⟨h12.1,h12.2⟩,⟨h13.1,⟨h13.2,h16.1⟩⟩⟩⟩,⟨⟨⟨h16.2,h17⟩,⟨h18.1,h18.2⟩⟩,⟨⟨h19,h2⟩,⟨h20.1,⟨h20.2,h27.1⟩⟩⟩⟩⟩,⟨⟨⟨⟨h27.2,h28⟩,⟨h29,h3⟩⟩,⟨⟨h30,h32⟩,⟨h33.1,⟨h33.2,h34⟩⟩⟩⟩,⟨⟨⟨h35,h4⟩,⟨h6,h9⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩,⟨⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsRatioVolume70

section ProofsTLongNarrow68
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 4000000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
private theorem uCT4 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (g0:g=0) (wi:w≤r+i) (zero:w<0 → -w≤k) (z3:v=1 → 2≤r∧w≤0∧(w<0 → 1-w≤k)) (zl : -(k-r+w)≤d∨k-r+w≤d) (node:(i=1 ∨ v=1) → e=0) (sharp:r=1 → w=1 → k≤1) (db:-64≤d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) :
  0≤53*k+53*r-106*e-10*w-53*g+63*i+0*b-212*v+53*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have low: i=0 → r=1 → w≤0:=by
  intro i0 r0
  clear * - i0 r0 wi sharp te so bn vn
  omega
 clear * - ii bi bn vn iv en eu er rn k0 so te g0 wi zero z3 zl node low
 have ne:i=0 ∧ v=0 ∨ e=0:=by omega
 clear node
 subst g
 rcases zl with y|y
 ·rcases ne with ⟨ii0,vv0⟩|e0
  ·by_cases h:r=1 <;> omega
  ·omega
 ·by_cases h:w<0
  ·rcases ne with ⟨ii0,vv0⟩|e0 <;> omega
  ·rcases ne with ⟨ii0,vv0⟩|e0
   ·have he:e≤k:=by by_cases z:k=0 <;> omega
    omega
   ·by_cases n:k<0
    ·have pw:1≤w:=by omega
     omega
    ·omega
private theorem uCT5 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1→e=1) (gr:g≤r) (far:2*g≤w+r∨2*g-i≤r) (fd:5*g≤4*r∨2*g≤w+r) (wf:w≤r+i∨w=2*g+a-r) (wc:w≤2*r+i) (db:-64≤d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) :
  0≤53*k+53*r+36*e-10*w-53*g+63*i+0*b-212*v+53*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h5 : 0 ≤ e := by clear * - en;omega
 have h8 : 0 ≤ k+i := by clear * - k0;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h16 : 0 ≤ g+8*d := by clear * - dp ge;omega
 have h18 : 0 ≤ g-512 := by clear * - gp ge;omega
 have h20 : 0 ≤ r-g := by omega
 have h21 : 0 ≤ w+r-2*g ∨ 0 ≤ r+i-2*g := by omega
 by_contra! bad65
 have bad : 0 ≤ -1-((53)*k+(53)*r+(36)*e+(-10)*w+(-53)*g+(63)*i+(0)*b+(-212)*v+(53)*d) := by clear * - bad65;omega
 obtain h21|h21:=h21
 ·linarith only[bad,h0,h16,h18,h2,h20,h21,h4,h5,h9]
 ·linarith only[bad,h0,h16,h18,h2,h21,h4,h5,h8,h9]
private theorem uCT6 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1 → e=1) (kn:k=r-w) (vr:v=1 → 2≤r) (lg:g-d≤r+i) (db:-64≤d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) :
  0≤53*k+53*r+36*e-10*w-53*g+63*i+0*b-212*v+53*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have dd:d+r+2*i-g-e≥0:=by omega
 clear * - ii vn iv en eu er rn k0 so bn kn lg dd gp pd ve vr
 by_cases tv:v=1
 ·by_cases kr:k≤3
  ·have lim:r≤5:=by omega
   have dg:g≤d:=by clear * - lg ii iv vn lim gp pd;omega
   omega
  have par:1≤d+r-g:=by clear * - lg ii iv tv er ve gp pd;omega
  omega
 by_cases ti:i=1
 ·by_cases kr:k≤0
  ·have lim:r≤3:=by omega
   have dg:g≤d:=by clear * - lg ii iv vn lim gp pd;omega
   omega
  omega
 omega
private theorem uCT7 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1→e=1) (wm:w=2*g+a-r) (wv:w≤2*r+i-4*v) (va:v=1→a=1) (wp:5*w≤4*g+4*r-2*e+5*i+2)
  (bl:24*d < -g → (8*d = -g∧g%3≠0∧(8*(k-r+w)≤9*g∨11*g≤8*(k-r+w))) ∨
   (16*d = -g∧g%3≠0∧(16*(k-r+w)≤21*g∨23*g≤16*(k-r+w))) ∨
   (d = -2∧g≤40∧(k-r+w)%4=2)) (db:-64≤d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) :
  0≤53*k+53*r+36*e-10*w-53*g+63*i+0*b-212*v+53*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h3 : 0 ≤ v := by clear * - vn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h5 : 0 ≤ e := by clear * - en;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 ≤ a := by clear * - an;omega
 have h11 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h15 : 0 ≤ k-r+w-64*((k-r+w)/64) ∧ 0 ≤ -(k-r+w-64*((k-r+w)/64)) := by clear * - pt;omega
 have h16 : 0 ≤ g+8*d := by clear * - dp ge;omega
 have h17 : 0 ≤ d+64 := by clear * - db;omega
 have h18 : 0 ≤ g-512 := by clear * - gp ge;omega
 have h19 : 0 ≤ -v ∨ 0 ≤ e-1 := by omega
 have h20 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by omega
 have h21 : 0 ≤ 2*r+i-4*v-w := by omega
 have h22 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
 have h25 : 0 ≤ g+24*d ∨ 0 ≤ 8*d+g ∧ 0 ≤ -8*d-g ∧ 0 ≤ g-3*(g/3)-1 ∨ 0 ≤ 16*d+g ∧ 0 ≤ -16*d-g ∧ 0 ≤ g-3*(g/3)-1 := by clear * - bl pd;omega
 have h26 : 0 ≤ g+24*d ∨ 0 ≤ 8*d+g-1 ∨ 0 ≤ -8*d-g-1 ∨ 0 ≤ 9*g-8*(k-r+w) ∨ 0 ≤ 8*(k-r+w)-11*g := by clear * - bl pd;omega
 have h31 : 0 ≤ 3*r-2*g-a+2*i-3*v-1 ∨ 0 ≤ 3*(g/3)-g := by
  by_cases cap : 0 ≤ 3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl cap
  have ie:i=0∧v=0∧w=2*r:=by clear * - cap wm wv ii vn;omega
  have small:a+e≤1:=by clear * - wp wm ie;omega
  have par:3*(r-e)=2*g+a-3*e:=by clear * - wm ie;omega
  have eq:a=e:=by clear * - er par small an en;omega
  have ze:a=0∧e=0:=by clear * - eq small an en;omega
  right
  clear * - ze wm ie
  omega
 by_cases tv:v=1
 ·have a1:=va tv
  have e1:=ve tv
  clear * - tv a1 e1 gp pt ge wm wv so db ii iv bn pd bl
  by_cases g2:g≤512
  ·have g1:g=512:=by omega
   have div:k-r+w≤576 ∨ 704≤k-r+w ∨ 0≤d:=by clear * - bl g1 db pd;omega
   clear bl
   rcases div with h|h|h <;>omega
  omega
 have nv:v=0:=by omega
 by_contra! bad65
 have bad : 0 ≤ -1-((53)*k+(53)*r+(36)*e+(-10)*w+(-53)*g+(63)*i+(0)*b+(-212)*v+(53)*d) := by clear * - bad65;omega
 obtain h25|h25|h25:=h25
 ·linarith only[bad,nv,ii,so,bn,h10,h18,h2,h20,h22,h25,h3,h4,h5,h9]
 ·obtain h31|h31:=h31
  ·obtain hh2|hh2:=lt_or_ge ((k-r+w)/64) 12
   ·obtain h26|h26|h26|h26|h26:=h26
    ·linarith only[h18,h25,h26]
    ·linarith only[h25,h26]
    ·linarith only[h16,h26]
    ·linarith only[bad,nv,ii,so,bn,h10,h16,h18,h2,h20,h26,h3,h4,h5,h9]
    ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 171
     ·linarith only[bad,nv,ii,so,bn,h10,h11,h16,h18,h2,h21,h26,h3,h31,h4,hh5]
     ·obtain h19|h19:=h19
      ·obtain hh7|hh7:=lt_or_ge k 362
       ·linarith only[h11,h18,h22,h26,h3,h4,h5,hh5,hh7]
       ·obtain hh8|hh8:=lt_or_ge i 1
        ·obtain hh9|hh9:=lt_or_ge k 363
         ·linarith only[h18,h20,h22,h26,h3,h31,h5,hh8,hh9]
         ·linarith only[bad,nv,ii,so,bn,h17,h2,h20,h25,h26,h31,h5,hh8,hh9]
        ·linarith only[bad,nv,ii,so,bn,h11,h15,h17,h19,h2,h25,h5,hh2,hh5,hh7,hh8]
      ·linarith only[bad,nv,ii,so,bn,h11,h17,h19,h2,h21,h22,h25,h26,hh5]
   ·linarith only[bad,nv,ii,so,bn,h15,h17,h2,h21,h22,h25,h3,h5,hh2]
  ·linarith only[h25,h31]
 ·linarith only[bad,nv,ii,so,bn,h10,h18,h2,h20,h22,h25,h3,h4,h5,h9]
theorem uAvy (node:g=0 → (i=1 ∨ v=1) → e=0) (sharp:g=0 → r=1 → w=1 → k≤1) (ft:Frame j l i b v k r e w g a z u n D) (hj:4≤j) (hl:1≤l) (lj:l+3≤j) (h:2≤l) (mid:l=6) :
  0≤53*k+53*r-106*e-10*w-53*g+63*i+0*b-212*v+53*((2:ℤ)^l*D)+142*(if 0<g then e else 0):=by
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
 have db:-64≤(2:ℤ)^l*D:=by rw[mid]; norm_num;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·rw[if_neg (by omega : ¬0<g),mul_zero,add_zero]
  exact uCT4 st an dv16 te par dp g0 wi zero z3 zl (node g0) (sharp g0) db gp pd pt
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have pay:=uCT5 st an dv16 te par dp ge ve gr far fd wf wc db gp pd pt
  rw[if_pos (by omega : 0<g)]
  linarith only[pay]
 ·have pay:=uCT6 st an dv16 te par dp ge ve kn vr lg db gp pd pt
  rw[if_pos (by omega : 0<g)]
  linarith only[pay]
 have bl:24*((2:ℤ)^l*D) < -g → (8*((2:ℤ)^l*D) = -g∧g%3≠0∧(8*(k-r+w)≤9*g∨11*g≤8*(k-r+w))) ∨
   (16*((2:ℤ)^l*D) = -g∧g%3≠0∧(16*(k-r+w)≤21*g∨23*g≤16*(k-r+w))) ∨
   (((2:ℤ)^l*D) = -2∧g≤40∧(k-r+w)%4=2):=by
  intro bad
  have hb:=upK j l g (2^l) u D (by omega) (.inl lj) rfl gd (by omega) lo bad
  rw[zz,zero_add] at ord
  rw[ord] at hb
  rcases hb with h|h|⟨h1,hg,h2⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 have pay:=uCT7 st an dv16 te par dp ge ve wm wv va wp bl db gp pd pt
 rw[if_pos (by omega : 0<g)]
 linarith only[pay]
private theorem uCUm (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (g0:g=0) (wi:w≤r+i) (zero:w<0 → -w≤k) (z3:v=1 → 2≤r∧w≤0∧(w<0 → 1-w≤k)) (zl : -(k-r+w)≤d∨k-r+w≤d) (node:(i=1 ∨ v=1) → e=0) (sharp:r=1 → w=1 → k≤1) (db:-64≤d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) :
  0≤26*k+26*r-52*e-5*w-26*g+31*i+0*b-104*v+26*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have low: i=0 → r=1 → w≤0:=by
  intro i0 r0
  clear * - i0 r0 wi sharp te so bn vn
  omega
 clear * - ii bi bn vn iv en eu er rn k0 so te g0 wi zero z3 zl node low
 have ne:i=0 ∧ v=0 ∨ e=0:=by omega
 clear node
 subst g
 rcases zl with y|y
 ·rcases ne with ⟨ii0,vv0⟩|e0
  ·by_cases h:r=1 <;> omega
  ·omega
 ·by_cases h:w<0
  ·rcases ne with ⟨ii0,vv0⟩|e0 <;> omega
  ·rcases ne with ⟨ii0,vv0⟩|e0
   ·have he:e≤k:=by by_cases z:k=0 <;> omega
    omega
   ·by_cases n:k<0
    ·have pw:1≤w:=by omega
     omega
    ·omega
private theorem uCUn (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1→e=1) (gr:g≤r) (far:2*g≤w+r∨2*g-i≤r) (fd:5*g≤4*r∨2*g≤w+r) (wf:w≤r+i∨w=2*g+a-r) (wc:w≤2*r+i) (db:-64≤d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) :
  0≤26*k+26*r+108*e-5*w-26*g+31*i+0*b-104*v+26*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h5 : 0 ≤ e := by clear * - en;omega
 have h8 : 0 ≤ k+i := by clear * - k0;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h16 : 0 ≤ g+8*d := by clear * - dp ge;omega
 have h18 : 0 ≤ g-512 := by clear * - gp ge;omega
 have h20 : 0 ≤ r-g := by omega
 have h21 : 0 ≤ w+r-2*g ∨ 0 ≤ r+i-2*g := by omega
 by_contra! bad65
 have bad : 0 ≤ -1-((26)*k+(26)*r+(108)*e+(-5)*w+(-26)*g+(31)*i+(0)*b+(-104)*v+(26)*d) := by clear * - bad65;omega
 obtain h21|h21:=h21
 ·linarith only[bad,h0,h16,h18,h2,h20,h21,h4,h5,h9]
 ·linarith only[bad,h0,h16,h18,h2,h21,h4,h5,h8,h9]
private theorem uCUo (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1 → e=1) (kn:k=r-w) (vr:v=1 → 2≤r) (lg:g-d≤r+i) (db:-64≤d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) :
  0≤26*k+26*r+108*e-5*w-26*g+31*i+0*b-104*v+26*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have dd:d+r+2*i-g-e≥0:=by omega
 clear * - ii vn iv en eu er rn k0 so bn kn lg dd gp pd ve vr
 by_cases tv:v=1
 ·by_cases kr:k≤3
  ·have lim:r≤5:=by omega
   have dg:g≤d:=by clear * - lg ii iv vn lim gp pd;omega
   omega
  have par:1≤d+r-g:=by clear * - lg ii iv tv er ve gp pd;omega
  omega
 by_cases ti:i=1
 ·by_cases kr:k≤0
  ·have lim:r≤3:=by omega
   have dg:g≤d:=by clear * - lg ii iv vn lim gp pd;omega
   omega
  omega
 omega
private theorem uCUp (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1→e=1) (wm:w=2*g+a-r) (wv:w≤2*r+i-4*v) (va:v=1→a=1) (wp:5*w≤4*g+4*r-2*e+5*i+2)
  (bl:24*d < -g → (8*d = -g∧g%3≠0∧(8*(k-r+w)≤9*g∨11*g≤8*(k-r+w))) ∨
   (16*d = -g∧g%3≠0∧(16*(k-r+w)≤21*g∨23*g≤16*(k-r+w))) ∨
   (d = -2∧g≤40∧(k-r+w)%4=2)) (db:-64≤d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) {cash:ℤ} (pos:0≤cash) (floor:8*k-4*w-34-31*i+a+e≤cash) :
  0≤52*k+52*r+216*e-10*w-52*g+92*i+0*b-208*v+52*d+cash:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h3 : 0 ≤ v := by clear * - vn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h5 : 0 ≤ e := by clear * - en;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 ≤ a := by clear * - an;omega
 have h11 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h15 : 0 ≤ k-r+w-64*((k-r+w)/64) ∧ 0 ≤ -(k-r+w-64*((k-r+w)/64)) := by clear * - pt;omega
 have h16 : 0 ≤ g+8*d := by clear * - dp ge;omega
 have h17 : 0 ≤ d+64 := by clear * - db;omega
 have h18 : 0 ≤ g-512 := by clear * - gp ge;omega
 have h19 : 0 ≤ -v ∨ 0 ≤ e-1 := by omega
 have h20 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by omega
 have h21 : 0 ≤ 2*r+i-4*v-w := by omega
 have h22 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
 have h25 : 0 ≤ g+24*d ∨ 0 ≤ 8*d+g ∧ 0 ≤ -8*d-g ∧ 0 ≤ g-3*(g/3)-1 ∨ 0 ≤ 16*d+g ∧ 0 ≤ -16*d-g ∧ 0 ≤ g-3*(g/3)-1 := by clear * - bl pd;omega
 have h26 : 0 ≤ g+24*d ∨ 0 ≤ 8*d+g-1 ∨ 0 ≤ -8*d-g-1 ∨ 0 ≤ 9*g-8*(k-r+w) ∨ 0 ≤ 8*(k-r+w)-11*g := by clear * - bl pd;omega
 have h31 : 0 ≤ 3*r-2*g-a+2*i-3*v-1 ∨ 0 ≤ 3*(g/3)-g := by
  by_cases cap : 0 ≤ 3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl cap
  have ie:i=0∧v=0∧w=2*r:=by clear * - cap wm wv ii vn;omega
  have small:a+e≤1:=by clear * - wp wm ie;omega
  have par:3*(r-e)=2*g+a-3*e:=by clear * - wm ie;omega
  have eq:a=e:=by clear * - er par small an en;omega
  have ze:a=0∧e=0:=by clear * - eq small an en;omega
  right
  clear * - ze wm ie
  omega
 by_cases tv:v=1
 ·have a1:=va tv
  have e1:=ve tv
  clear * - pos floor tv a1 e1 gp pt ge wm wv so db ii iv bn pd bl
  by_cases g2:g≤512
  ·have g1:g=512:=by omega
   have div:k-r+w≤576 ∨ 704≤k-r+w ∨ 0≤d:=by clear * - bl g1 db pd;omega
   clear bl
   rcases div with h|h|h <;>omega
  omega
 have nv:v=0:=by omega
 by_contra! bad65
 have bad : 0 ≤ -1-((52)*k+(52)*r+(216)*e+(-10)*w+(-52)*g+(92)*i+(0)*b+(-208)*v+(52)*d+cash) := by clear * - bad65;omega
 obtain h25|h25|h25:=h25
 ·linarith only[bad,pos,floor,h10,h20,h22,h18,h4,nv,ii,so,bn,h10,h18,h2,h20,h22,h25,h3,h4,h5,h9]
 ·obtain h31|h31:=h31
  ·obtain hh2|hh2:=lt_or_ge ((k-r+w)/64) 12
   ·obtain h26|h26|h26|h26|h26:=h26
    ·linarith only[h18,h25,h26]
    ·linarith only[h25,h26]
    ·linarith only[h16,h26]
    ·linarith only[bad,pos,floor,h10,h20,h22,h18,h4,nv,ii,so,bn,h10,h16,h18,h2,h20,h26,h3,h4,h5,h9]
    ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 171
     ·linarith only[bad,pos,floor,h10,h20,h22,h18,h4,nv,ii,so,bn,h10,h11,h16,h18,h2,h21,h26,h3,h31,h4,hh5]
     ·obtain h19|h19:=h19
      ·obtain hh7|hh7:=lt_or_ge k 362
       ·linarith only[h11,h18,h22,h26,h3,h4,h5,hh5,hh7]
       ·obtain hh8|hh8:=lt_or_ge i 1
        ·obtain hh9|hh9:=lt_or_ge k 363
         ·linarith only[h18,h20,h22,h26,h3,h31,h5,hh8,hh9]
         ·linarith only[bad,pos,floor,h10,h20,h22,h18,h4,nv,ii,so,bn,h17,h2,h20,h25,h26,h31,h5,hh8,hh9]
        ·linarith only[bad,pos,floor,h10,h20,h22,h18,h4,nv,ii,so,bn,h11,h15,h17,h19,h2,h25,h5,hh2,hh5,hh7,hh8]
      ·linarith only[bad,pos,floor,h10,h20,h22,h18,h4,nv,ii,so,bn,h11,h17,h19,h2,h21,h22,h25,h26,hh5]
   ·linarith only[bad,pos,floor,h10,h20,h22,h18,h4,nv,ii,so,bn,h15,h17,h2,h21,h22,h25,h3,h5,hh2]
  ·linarith only[h25,h31]
 ·linarith only[bad,pos,floor,h10,h20,h22,h18,h4,nv,ii,so,bn,h10,h18,h2,h20,h22,h25,h3,h4,h5,h9]
theorem uAvz (node:g=0 → (i=1 ∨ v=1) → e=0) (sharp:g=0 → r=1 → w=1 → k≤1) (ft:Frame j l i b v k r e w g a z u n D) (hj:4≤j) (hl:1≤l) (lj:l+3≤j) (h:2≤l) (mid:l=6) {cash:ℤ} (pos:0≤cash) (floor:8*k-4*w-34-31*i+a+e≤cash) :
  0≤52*k+52*r-104*e-10*w-52*g+92*i+0*b-208*v+52*((2:ℤ)^l*D)+320*(if 0<g then e else 0)+cash:=by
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
 have db:-64≤(2:ℤ)^l*D:=by rw[mid]; norm_num;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·rw[if_neg (by omega : ¬0<g),mul_zero,add_zero]
  have pay:=uCUm st an dv16 te par dp g0 wi zero z3 zl (node g0) (sharp g0) db gp pd pt
  linarith only[pay,pos,st.1]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have pay:=uCUn st an dv16 te par dp ge ve gr far fd wf wc db gp pd pt
  rw[if_pos (by omega : 0<g)]
  linarith only[pay,pos,st.1]
 ·have pay:=uCUo st an dv16 te par dp ge ve kn vr lg db gp pd pt
  rw[if_pos (by omega : 0<g)]
  linarith only[pay,pos,st.1]
 have bl:24*((2:ℤ)^l*D) < -g → (8*((2:ℤ)^l*D) = -g∧g%3≠0∧(8*(k-r+w)≤9*g∨11*g≤8*(k-r+w))) ∨
   (16*((2:ℤ)^l*D) = -g∧g%3≠0∧(16*(k-r+w)≤21*g∨23*g≤16*(k-r+w))) ∨
   (((2:ℤ)^l*D) = -2∧g≤40∧(k-r+w)%4=2):=by
  intro bad
  have hb:=upK j l g (2^l) u D (by omega) (.inl lj) rfl gd (by omega) lo bad
  rw[zz,zero_add] at ord
  rw[ord] at hb
  rcases hb with h|h|⟨h1,hg,h2⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 have pay:=uCUp st an dv16 te par dp ge ve wm wv va wp bl db gp pd pt pos floor
 rw[if_pos (by omega : 0<g)]
 linarith only[pay,pos,st.1]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTLongNarrow68
