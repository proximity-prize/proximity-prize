import ProximityPrize.SubmissionBinaryLower.TZH4New66
import ProximityPrize.SubmissionBinaryLower.TerminalCompanion6407
set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower.CutSumF
private abbrev _q0:=(_p (_s (_s _v2 _v3) (_m 2 _v12)))
private abbrev _q1:=(_p (_g (_s (_s _v2 _v3) (_m 2 _v12))))
private abbrev _q2:=(_p (_s _v5 (_m 8 _v10)))
private abbrev _q3:=(_p (_s (_a (_n 7) (_m 8 _v10)) _v5))
private abbrev _q4:=(_p (_s _v11 (_m 2 _v9)))
private abbrev _q5:=(_p (_s (_a (_n 1) (_m 2 _v9)) _v11))
private abbrev _q6:=(_p (_s (_s (_n 1) _v6) _v7))
private abbrev _q7:=(_p (_s (_a (_s (_s (_m 2 _v1) _v4) (_m 4 _v7)) (_m 3 _v6)) _v0))
private abbrev _q8:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 6 _v1) (_m 3 _v2)) (_m 3 _v3)) (_m (-2) _v4)) (_m (-4) _v5)) (_m 12 _v6)) (_m (-1) _v0)) (_m (-11) _v7)) (_m 4 (_m 1 _v8))) (_m 1 (_m 2 _v9))) (_m 1 (_m 8 _v10)))))
private abbrev _q9:=(_p (_g (_s _v5 (_m 4 _v15))))
private abbrev _q10:=(_p (_s (_a (_s (_s (_m 1 _v14) _v13) _v1) _v2) _v4))
private abbrev _q11:=(_p (_g (_s (_a (_s (_s (_m 1 _v14) _v13) _v1) _v2) _v4)))
private abbrev _q12:=(_p (_s (_a _v8 _v14) (_m 2 _v16)))
private abbrev _q13:=(_p (_a (_s (_n 1) _v14) (_m 2 _v16)))
private abbrev _q14:=(_al (_p (_g _v7)) (_p (_s _v3 (_n 1))))
section ProofsThinSite69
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
theorem uCcH (data:A.TerminalData B r) (x:L) (m:ℤ) {kind:TerminalSiteKind}
 (site:TerminalSiteAt D x kind) (pr:TerminalPointRows kind (data.pointNumbers x m)):
 let n:=data.pointNumbers x m
 0<n.secondNumerator -> n.finalSource=0 -> 0<n.firstNumerator -> n.initialSource=0:=by
 intro n hg hz ha
 have away:kind.isNode=0:=by
  have node:=pr.originY1
  change kind.isNode=1 -> n.finalSource=(if 0<n.secondNumerator then 1 else 0) at node
  rw[if_pos hg,hz] at node
  have cases0:kind.isNode=0\/kind.isNode=1:=by cases kind <;> decide
  omega
 have loc:Ndom*A.layer.den^4=(C A.gamma)^4*A.Y+A.G^4:=A.layer.locator
 have cp:IsCoprime A.G A.layer.den:=by
  obtain ⟨u,v,h⟩:=A.layer.coprime
  let iv:=C A.gamma⁻¹
  have unit:iv*C A.gamma=1:=by rw[show iv=C A.gamma⁻¹ from rfl,<-C_mul,inv_mul_cancel₀ A.gamma_ne,map_one]
  refine ⟨u*iv,v-u*iv*A.nu,?_⟩
  unfold NativeAlphaData.G alphaG
  calc
   _=u*(iv*C A.gamma)*A.layer.num+v*A.layer.den:=by ring
   _=_:=by rw[unit,mul_one,h]
 have mn:Ndom≠0:=by
  intro z
  have h:=ucP.udu
  rw[z,natDegree_zero] at h
  omega
 have O:ord x (ext (planeMap Ndom))=0:=site.site_values.1.trans away
 change 0<ord x (ext (planeMap A.G)) at ha
 change ord x (ext (planeMap A.Y))=0
 rw[ucj] at ha O ⊢
 have gm:(A.G.map jK).eval x=0:=by
  by_contra nx
  rw[rootMultiplicity_eq_zero nx,Nat.cast_zero] at ha
  exact lt_irrefl _ ha
 have dm:(A.layer.den.map jK).eval x≠0:=by
  intro en
  obtain ⟨u,v,h⟩:=cp.map (Polynomial.mapRingHom jK)
  have H:=congrArg (eval x) h
  change (u*A.G.map jK+v*A.layer.den.map jK).eval x=(1:L[X]).eval x at H
  simp only[eval_add,eval_mul,eval_one,gm,en,mul_zero,add_zero] at H
  exact zero_ne_one H
 have mm:(Ndom.map jK).eval x≠0:=by
  intro z
  have u:=(rootMultiplicity_pos ((Polynomial.map_ne_zero_iff (jK).injective).mpr mn)).mpr z
  omega
 have ym:(A.Y.map jK).eval x≠0:=by
  intro z
  have H:=congrArg (fun p:K[X]=> (p.map jK).eval x) loc
  simp only[Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,eval_mul,eval_pow,eval_add,
   z,gm,mul_zero,zero_pow (by decide:(4:ℕ)≠0),add_zero] at H
  exact mul_ne_zero mm (pow_ne_zero 4 dm) H
 rw[rootMultiplicity_eq_zero ym,Nat.cast_zero]
private theorem uDiW {i r w g e q t m f c j b a y:ℤ}
    (it:0 <= i) (iu:i<=1) (et:0<=e) (eu:e<=1)
    (h1:t=2*j+e) (h2:q=t+2*f) (h3:r=t+2*c) (h4:-i<=b)
    (h5:2*w-r<=max 0 (2*m-q)+2*i)
    (h6:f-i-(g-w)-(max 0 (q-(m+1)/2-b-i)+1)/2<=j+2*c)
    (h7:(m+1)/2>q-m -> q-m-i-a=2*(g-w))
    (h8:a+b=2*t+y) (h9:y=0\/y=1)
    (out:0<g -> e=0 -> 0<f -> y=0)
    (far:w=2*g+a-r) (hg:g=8) (hr:8<=r) : w<=r+4+i:=by
  by_contra! bad
  have hc:2*w-r<=2*m-q+2*i:=by omega
  clear h5
  have aux:0<f -> e=0 -> y=0:=fun fp e0=>out (by omega) e0 fp
  clear out
  by_cases hd:q<=(m+1)/2+b+i
  .rw [max_eq_left (by omega)] at h6
   omega
  rw [max_eq_right (by omega)] at h6
  omega
structure Thin69 (i v k r e w g a:ℤ):Prop where
  node:0<g -> i<=e
  width:g=8 -> 8<=r -> w<=r+4+i
private theorem uDiX {b:ℤ} {kind:TerminalSiteKind} {n:TerminalPointNumbers}
    (p:TerminalPointRows kind n)
    (out:0<n.secondNumerator -> n.finalSource=0 -> 0<n.firstNumerator -> n.initialSource=0)
    (st:ugh.Site kind.lowAllowance b kind.threeCredit n.determinantRoot
       (2*n.terminalDenominator+n.finalSource) n.finalSource (n.secondNumerator-n.firstDirection))
    (far:2*n.terminalDenominator+n.finalSource+kind.lowAllowance<n.secondNumerator-n.firstDirection ->
       n.secondNumerator-n.firstDirection=2*n.secondNumerator+n.leading-(2*n.terminalDenominator+n.finalSource)) :
    Thin69 kind.lowAllowance kind.threeCredit n.determinantRoot (2*n.terminalDenominator+n.finalSource)
      n.finalSource (n.secondNumerator-n.firstDirection) n.secondNumerator n.leading:=by
  let r:=2*n.terminalDenominator+n.finalSource
  let w:=n.secondNumerator-n.firstDirection
  have sr:r=n.firstCoefficient+2*n.crossPolynomial:=by
    have h:=p.second_factor
    have z:=p.D_eq
    unfold r
    omega
  have shift:2*w-r<=max 0 (2*n.effectivePole-n.wronskianOrder)+2*kind.lowAllowance:=by
    have h:=p.shift_cap
    have l:=p.loss
    have v:=p.phi_eq
    unfold w
    omega
  have cost:=p.middle_plane
  unfold TerminalPointNumbers.middlePayment TerminalPointNumbers.halfPole at cost
  rw [p.umD] at cost
  have fee : n.firstNumerator-kind.lowAllowance-(n.secondNumerator-w)-
      (max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-kind.lowAllowance)+1)/2<=n.secondCoefficient+2*n.crossPolynomial:=by
    have eq:n.secondNumerator-w=n.firstDirection:=by unfold w;omega
    rwa [eq]
  have ii:=st.ii
  have iu:kind.lowAllowance<=1:=by cases kind <;> decide
  change Thin69 _ _ _ r _ w _ _
  constructor
  .intro hg
   by_cases o:kind.isNode=1
   .rw [p.originY1 o,if_pos hg];exact iu
   have hz:kind.lowAllowance=0:=by clear * - o;cases kind <;> simp_all[TerminalSiteKind.isNode,TerminalSiteKind.lowAllowance]
   rw[hz];exact st.en
  intro hg hr
  by_cases u:w<=r+kind.lowAllowance
  .omega
  have h:=far (by exact lt_of_not_ge u)
  change w=2*n.secondNumerator+n.leading-r at h
  have ep:=p.polar_exact
  unfold TerminalPointNumbers.halfPole at ep
  have pol:(n.effectivePole+1)/2>n.wronskianOrder-n.effectivePole ->
      n.wronskianOrder-n.effectivePole-kind.lowAllowance-n.leading=2*(n.secondNumerator-w):=by
    unfold w;rw[sub_sub_cancel];exact ep
  exact uDiW ii iu st.en st.eu p.second_factor p.wronskian sr p.middle_lower shift fee
    pol p.first_factor p.first_source_simple out h hg hr
theorem uAXn (data:A.TerminalData B r) (input:NativeInputs A r) (x:L)
    {j l:ℕ} {z u a d:ℤ}
    (fr:EFrame false j l (ucY D x) (uem D x) (udQ D x)
      (ord x (ext A.terminalK)) (2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B)))
      (ord x (ext (A.terminalY B))) (ord x (ext (planeMap (A.secondG B)))-ord x (ext R))
      (ord x (ext (planeMap (A.secondG B)))) (ord x (ext (planeMap (D.gj 2)))) z u a d) :
    Thin69 (ucY D x) (udQ D x) (ord x (ext A.terminalK))
      (2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B))) (ord x (ext (A.terminalY B)))
      (ord x (ext (planeMap (A.secondG B)))-ord x (ext R))
      (ord x (ext (planeMap (A.secondG B)))) (ord x (ext (planeMap (D.gj 2)))):=by
  obtain ⟨kind,h⟩:=ujT D input.cap x
  obtain ⟨m,p⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
    input.Tn input.norm input.width input.cap input.primitive x h
  obtain ⟨_,ai,av⟩:=h.site_values
  rw[ai,av] at fr ⊢
  apply uDiX p (uCcH data x m h p) fr.st
  have kn:=fr.st.k
  have cs:=fr.cases
  dsimp only at cs
  change 2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B))+kind.lowAllowance <
    ord x (ext (planeMap (A.secondG B)))-ord x (ext R) -> _
  intro z0
  change ord x (ext (planeMap (A.secondG B)))-ord x (ext R) =
    2*ord x (ext (planeMap (A.secondG B)))+ord x (ext (planeMap (D.gj 2)))-
     (2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B)))
  rcases cs with ⟨_,u,_⟩|⟨_,_,_,⟨_,_,_,u,_⟩|⟨u,_⟩|⟨u,_⟩⟩
  .omega
  .exact u.resolve_left (not_le.mpr z0)
  .omega
  .exact u
end
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsThinSite69
section ProofsTLocalF2Final70
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTLocalF2Final70
section ProofsTZ5Plain67
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
variable {i b v k r e w g a z u n D c y h d:ℤ} {j:ℕ}
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTZ5Plain67
section ProofsTLocalF2Short70
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTLocalF2Short70
section ProofsTLocalF2Wide70
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTLocalF2Wide70
section ProofsTLocalF2Guard70
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
theorem uCGo (ft:Frame 2 0 i b v k r e w g a z u n D) :
  0 <= 6*k+3*r+1*e-2*w-4*g+12*i-1*b-11*v+4*D+1*(a-a%2)+1*(g-g%8)+2*(if 0<g then e else 0):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st;norm_num at ord cs gd zd;rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩;rw[if_neg (by omega : ¬0<g)]
 have h0 : 0 <= i := by clear * - ii;omega
 have h2 : 0 <= b := by clear * - bn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h5 : 0 <= e := by clear * - en;omega
 have h7 : 0 <= r := by clear * - rn;omega
 have h8 : 0 <= k+i := by clear * - ki;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 <= a := by clear * - an;omega
 have h11 : 0 <= r-e-2*((r-e)/2) /\ 0 <= -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h13 : 0 <= g-8*(g/8) /\ 0 <= 7+8*(g/8)-g := by omega
 have h14 : 0 <= a-2*(a/2) /\ 0 <= 1+2*(a/2)-a := by omega
 have h18 : 0 <= D+1 := by omega
 have h19 : 0 <= g /\ 0 <= -(g) := by omega
 have h20 : 0 <= r+i-w := by omega
 have h21 : 0 <= w \/ 0 <= w+k := by omega
 have h22 : 0 <= -v \/ 0 <= r-2 /\ 0 <= -w := by omega
 have h24 : 0 <= 1*D+k-r+w \/ 0 <= 1*D-k+r-w := by omega
 by_contra! bad64
 have bad : 0 <= -1-((6)*k+(3)*r+(1)*e+(-2)*w+(-4)*g+(12)*i+(-1)*b+(-11)*v+(4)*(1*D)+(1)*(2*(a/2))+(1)*(8*(g/8))) := by clear * - bad64;omega
 exact _goL 12 5 [b,k,r,e,w,g,i,v,D,(a/2),(g/8),a,((r-e)/2)] [(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 6 _v1) (_m 3 _v2)) (_m 1 _v3)) (_m (-2) _v4)) (_m (-4) _v5)) (_m 12 _v6)) (_m (-1) _v0)) (_m (-11) _v7)) (_m 4 (_m 1 _v8))) (_m 1 (_m 2 _v9))) (_m 1 (_m 8 _v10))))),(_p _v6),(_p _v11),_q0,_q1,_q2,_q3,_q4,_q5,(_p (_a _v8 (_n 1))),(_p _v5),(_p (_g _v5)),(_p _v0),(_p (_s (_a _v2 _v6) _v4)),(_al (_p _v4) (_p (_a _v4 _v1))),(_al (_p (_g _v7)) (_bo (_p (_s _v2 (_n 2))) (_p (_g _v4)))),(_al (_p (_a (_s (_a (_m 1 _v8) _v1) _v2) _v4)) (_p (_s (_a (_s (_m 1 _v8) _v1) _v2) _v4))),_q6,(_p _v3),(_p _v2),(_p (_a _v1 _v6)),_q7] (_C 9 (-1) (_W 0x211bca2) (_C 10 (-1) (_W 0x3919c66) (_J 14 (_J 16 (_J 15 (_W 0x720204148a808a9489e100) (_W 0x2d1901020542455a44f1a00)) (_C 12 0 (_W 0x1020f40080703a450544d8e41566b68) (_W 0x13a0b432018048d329a81a23542887048))) (_J 16 (_J 15 (_W 0x72020210148a969489e900) (_W 0x2d1901020542455a44f1a00)) (_C 12 0 (_W 0x1883a1119600a2245a02b1507028) (_W 0x9103a11194140412d01442af487028)))))) 22 ⟨bad,h0,h10,h11.1,h11.2,h13.1,h13.2,h14.1,h14.2,h18,h19.1,h19.2,h2,h20,h21,h22,h24,h4,h5,h7,h8,h9⟩ (by decide +kernel);rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩;rw[if_pos (by omega : 0<g)]
 have h0 : 0 <= i := by clear * - ii;omega
 have h1 : 0 <= i-b := by clear * - bi;omega
 have h2 : 0 <= b := by clear * - bn;omega
 have h3 : 0 <= v := by clear * - vn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h5 : 0 <= e := by clear * - en;omega
 have h8 : 0 <= k+i := by clear * - ki;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 <= a := by clear * - an;omega
 have h11 : 0 <= z := by omega
 have h12 : 0 <= r-e-2*((r-e)/2) /\ 0 <= -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h13 : 0 <= g-4*(g/4) /\ 0 <= -(g-4*(g/4)) := by omega
 have h14 : 0 <= g-8*(g/8) /\ 0 <= 7+8*(g/8)-g := by omega
 have h15 : 0 <= a-2*(a/2) /\ 0 <= 1+2*(a/2)-a := by omega
 have h17 : 0 <= 1*u-z-k+r-w /\ 0 <= -(1*u-z-k+r-w) := by omega
 have h18 : 0 <= D+u-2*(u/2) := by omega
 have h19 : 0 <= u-2*(u/2) /\ 0 <= 1-u+2*(u/2) := by omega
 have h20 : 0 <= D+1 := by omega
 have h21 : 0 <= g-4 := by omega
 have h22 : 0 <= z /\ 0 <= -(z) := by omega
 have h23 : 0 <= -v \/ 0 <= e-1 := by omega
 have h24 : 0 <= r-g := by omega
 have h25 : 0 <= w+r-2*g \/ 0 <= r+i-2*g := by omega
 have h27 : 0 <= r+i-w \/ 0 <= w-2*g-a+r /\ 0 <= -w+2*g+a-r := by omega
 by_contra! bad64
 have bad : 0 <= -1-((6)*k+(3)*r+(3)*e+(-2)*w+(-4)*g+(12)*i+(-1)*b+(-11)*v+(4)*(1*D)+(1)*(2*(a/2))+(1)*(8*(g/8))) := by clear * - bad64;omega
 exact _goL 12 6 [b,k,r,e,w,g,i,v,D,(a/2),(g/8),a,((r-e)/2),z,u,(g/4),(u/2)] [_q8,(_p _v6),(_p (_s _v6 _v0)),(_p _v11),(_p _v13),_q0,_q1,(_p (_s _v5 (_m 4 _v15))),_q9,_q2,_q3,_q4,_q5,_q10,_q11,_q12,(_p (_s _v14 (_m 2 _v16))),_q13,(_p _v0),(_p (_a _v8 (_n 1))),(_p (_s _v5 (_n 4))),(_p _v13),(_p (_g _v13)),_q14,(_p (_s _v2 _v5)),(_al (_p (_s (_a _v4 _v2) (_m 2 _v5))) (_p (_s (_a _v2 _v6) (_m 2 _v5)))),(_al (_p (_s (_a _v2 _v6) _v4)) (_bo (_p (_a (_s (_s _v4 (_m 2 _v5)) _v11) _v2)) (_p (_s (_a (_a (_g _v4) (_m 2 _v5)) _v11) _v2)))),(_p _v7),_q6,(_p _v3),(_p (_a _v1 _v6)),_q7] (_C 9 (-1) (_W 0x1093e08e3) (_C 10 (-1) (_W 0xe46704f057) (_J 25 (_C 1 2 (_C 12 2 (_C 16 0 (_C 4 3 (_W 0x2d31390105618cc84808be58500) (_C 6 0 (_W 0x250d191139010d7d21a9090969c52960) (_C 1 0 (_W 0x21251145447097) (_W 0x2d03442127202020ab4c491982460)))) (_C 6 0 (_W 0x623240864044494872a949296a4848de0) (_W 0x21c12024e84464e40c28850106a08087e528))) (_C 15 1 (_W 0x721272020a5a42548089e1416500) (_W 0x85149086928280a25a9090fc45c0))) (_J 26 (_J 23 (_C 12 2 (_W 0x18888c80d4809066919cac1500) (_C 5 5 (_W 0x29110119010131a56900ce57100) (_C 15 1 (_W 0x1480df047) (_C 10 0 (_W 0x1c849ae203f) (_W 0x73420a4a4000d48090e100))))) (_C 15 1 (_W 0xe4246d01a0653a0589d35a0242787170c8) (_W 0x14a082b00024ad2021f88a100))) (_C 9 0 (_C 16 1 (_C 12 2 (_J 23 (_W 0xc4256464043f4806692161c521200600) (_W 0x42c216864035280200cc68545f20b048)) (_C 15 1 (_W 0xbd022610b4320189732d1a1513c09758b048) (_C 10 0 (_W 0x1c849ce203f) (_W 0x390fc20a4a4200c48090e500)))) (_J 23 (_C 14 4 (_W 0x8103a63422327b018002da8280582385028) (_C 2 6 (_W 0x25112243272cb0a80308a4c89c89e00600) (_C 4 7 (_W 0x1c8888d0a2c2806114991607e00600) (_C 15 1 (_W 0x72002080b718447) (_C 10 0 (_W 0x1c849ee203f) (_W 0x3913c20a4a4200c48090e500)))))) (_W 0xa59d0c806a00e014028485504058238b048))) (_W 0xa564949480218901c09e500)))) (_W 0x390101010505458109010e900)))) 32 ⟨bad,h0,h1,h10,h11,h12.1,h12.2,h13.1,h13.2,h14.1,h14.2,h15.1,h15.2,h17.1,h17.2,h18,h19.1,h19.2,h2,h20,h21,h22.1,h22.2,h23,h24,h25,h27,h3,h4,h5,h8,h9⟩ (by decide +kernel);rw[if_pos (by omega : 0<g)]
 have h0 : 0 <= i := by clear * - ii;omega
 have h1 : 0 <= i-b := by clear * - bi;omega
 have h2 : 0 <= b := by clear * - bn;omega
 have h3 : 0 <= v := by clear * - vn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h5 : 0 <= e := by clear * - en;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 <= a := by clear * - an;omega
 have h12 : 0 <= r-e-2*((r-e)/2) /\ 0 <= -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h13 : 0 <= g-4*(g/4) /\ 0 <= -(g-4*(g/4)) := by omega
 have h14 : 0 <= g-8*(g/8) /\ 0 <= 7+8*(g/8)-g := by omega
 have h15 : 0 <= a-2*(a/2) /\ 0 <= 1+2*(a/2)-a := by omega
 have h17 : 0 <= 1*u-z-k+r-w /\ 0 <= -(1*u-z-k+r-w) := by omega
 have h18 : 0 <= D+u-2*(u/2) := by omega
 have h19 : 0 <= u-2*(u/2) /\ 0 <= 1-u+2*(u/2) := by omega
 have h21 : 0 <= g-4 := by omega
 have h22 : 0 <= z /\ 0 <= -(z) := by omega
 have h23 : 0 <= -v \/ 0 <= e-1 := by omega
 have h24 : 0 <= k-r+w /\ 0 <= -(k-r+w) := by omega
 have h25 : 0 <= u /\ 0 <= -(u) := by omega
 have h29 : 0 <= r+i-g+1*D := by omega
 by_contra! bad64
 have bad : 0 <= -1-((6)*k+(3)*r+(3)*e+(-2)*w+(-4)*g+(12)*i+(-1)*b+(-11)*v+(4)*(1*D)+(1)*(2*(a/2))+(1)*(8*(g/8))) := by clear * - bad64;omega
 exact _goL 12 6 [b,k,r,e,w,g,i,v,D,(a/2),(g/8),a,((r-e)/2),z,u,(g/4),(u/2)] [_q8,(_p _v6),(_p (_s _v6 _v0)),(_p _v11),_q0,_q1,(_p (_s _v5 (_m 4 _v15))),_q9,_q2,_q3,_q4,_q5,_q10,_q11,_q12,(_p (_s _v14 (_m 2 _v16))),_q13,(_p _v0),(_p (_s _v5 (_n 4))),(_p _v13),(_p (_g _v13)),_q14,(_p (_a (_s _v1 _v2) _v4)),(_p (_g (_a (_s _v1 _v2) _v4))),(_p _v14),(_p (_g _v14)),(_p (_a (_s (_a _v2 _v6) _v5) (_m 1 _v8))),(_p _v7),_q6,(_p _v3),_q7] (_C 9 (-1) (_W 0x1093e07e3) (_C 16 (-1) (_W 0x843f03f087) (_C 10 (-1) (_W 0xe47704704f) (_C 12 1 (_J 21 (_W 0x841d188c8ca0a610368be428) (_W 0x1083a3119210a61196d17c6028)) (_C 1 0 (_W 0x1280b000a2b080ce4) (_C 6 0 (_C 1 1 (_W 0x128290b0053080ce4) (_J 21 (_C 2 5 (_W 0x128cbc9092a4a090625c1500) (_C 5 5 (_W 0x21401a1d03a11191d604c014d414022f85028) (_C 15 1 (_W 0x1480ff03f) (_C 10 0 (_W 0x39093dc46) (_W 0x23423844464750301040da8807e028))))) (_W 0x8d00888c9083307409a80303f0828))) (_C 2 5 (_W 0x210141a72420051529416e0) (_C 5 6 (_W 0x2140180723a07422323a0414831a8286f28) (_C 15 1 (_W 0x1480f703f) (_C 10 0 (_W 0x39093bc46) (_W 0x8d30b0888c8e80833089a80304728))))))))))) 31 ⟨bad,h0,h1,h10,h12.1,h12.2,h13.1,h13.2,h14.1,h14.2,h15.1,h15.2,h17.1,h17.2,h18,h19.1,h19.2,h2,h21,h22.1,h22.2,h23,h24.1,h24.2,h25.1,h25.2,h29,h3,h4,h5,h9⟩ (by decide +kernel);rw[if_pos (by omega : 0<g)]
 have h0 : 0 <= i := by clear * - ii;omega
 have h1 : 0 <= i-b := by clear * - bi;omega
 have h2 : 0 <= b := by clear * - bn;omega
 have h3 : 0 <= v := by clear * - vn;omega
 have h4 : 0 <= 1-i-v := by clear * - iv;omega
 have h5 : 0 <= e := by clear * - en;omega
 have h6 : 0 <= 1-e := by clear * - eu;omega
 have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 <= a := by clear * - an;omega
 have h11 : 0 <= z := by omega
 have h12 : 0 <= r-e-2*((r-e)/2) /\ 0 <= -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h13 : 0 <= g-4*(g/4) /\ 0 <= -(g-4*(g/4)) := by omega
 have h14 : 0 <= g-8*(g/8) /\ 0 <= 7+8*(g/8)-g := by omega
 have h15 : 0 <= a-2*(a/2) /\ 0 <= 1+2*(a/2)-a := by omega
 have h17 : 0 <= 1*u-z-k+r-w /\ 0 <= -(1*u-z-k+r-w) := by omega
 have h18 : 0 <= D+u-2*(u/2) := by omega
 have h19 : 0 <= u-2*(u/2) /\ 0 <= 1-u+2*(u/2) := by omega
 have h20 : 0 <= D+1 := by omega
 have h21 : 0 <= g-4 := by omega
 have h22 : 0 <= z /\ 0 <= -(z) := by omega
 have h23 : 0 <= -v \/ 0 <= e-1 := by omega
 have h24 : 0 <= w-2*g-a+r /\ 0 <= -(w-2*g-a+r) := by omega
 have h25 : 0 <= 2*r+i-4*v-w := by omega
 have h26 : 0 <= 4*g+4*r-2*e+5*i+2-5*w := by omega
 have h27 : 0 <= -v \/ 0 <= a-1 /\ 0 <= 1-a := by omega
 by_contra! bad64
 have bad : 0 <= -1-((6)*k+(3)*r+(3)*e+(-2)*w+(-4)*g+(12)*i+(-1)*b+(-11)*v+(4)*(1*D)+(1)*(2*(a/2))+(1)*(8*(g/8))) := by clear * - bad64;omega
 exact _goL 12 6 [b,k,r,e,w,g,i,v,D,(a/2),(g/8),a,((r-e)/2),z,u,(g/4),(u/2)] [_q8,(_p _v6),(_p (_s _v6 _v0)),(_p _v11),(_p _v13),_q0,_q1,(_p (_s _v5 (_m 4 _v15))),_q9,_q2,_q3,_q4,_q5,_q10,_q11,_q12,(_p (_s _v14 (_m 2 _v16))),_q13,(_p _v0),(_p (_a _v8 (_n 1))),(_p (_s _v5 (_n 4))),(_p _v13),(_p (_g _v13)),_q14,(_p (_a (_s (_s _v4 (_m 2 _v5)) _v11) _v2)),(_p (_g (_a (_s (_s _v4 (_m 2 _v5)) _v11) _v2))),(_p (_s (_s (_a (_m 2 _v2) _v6) (_m 4 _v7)) _v4)),(_p (_s (_a (_a (_s (_a (_m 4 _v5) (_m 4 _v2)) (_m 2 _v3)) (_m 5 _v6)) (_n 2)) (_m 5 _v4))),(_al (_p (_g _v7)) (_bo (_p (_s _v11 (_n 1))) (_p (_s (_n 1) _v11)))),(_p _v7),_q6,(_p _v3),(_p (_s (_n 1) _v3)),_q7] (_C 9 (-1) (_W 0x1095e08e3) (_C 10 (-1) (_W 0xe47704f057) (_C 2 2 (_W 0x9681a823090e3) (_C 12 1 (_C 16 1 (_W 0x29113901096d896909050161c5210940) (_C 15 1 (_C 8 (-1) (_C 4 5 (_J 28 (_W 0x10201214220086406833098e88887e541000600) (_W 0x11860c6308de6)) (_W 0x2545fc73040e83d00202cda4a1f9500213d6897568)) (_W 0xa464c43464041590a113c24a82500)) (_W 0xe4c61481a8210e10543))) (_C 1 2 (_C 3 0 (_C 2 4 (_C 16 0 (_C 6 0 (_W 0x25090dc34c2b890058447082b) (_C 1 0 (_W 0x10a308a2b06120ee3) (_W 0x1a81a110199010128ad0c492b288e50140))) (_C 15 1 (_C 6 0 (_W 0x10a39424008e40464e4974094baa48488ed2140) (_W 0x2543e865ad13a3527c1b0a92b21292124ac890d428)) (_W 0x1c908608a2b0a0ae163))) (_C 12 2 (_W 0x420020e6) (_C 15 1 (_W 0xe426e40414b490890113c28242500) (_W 0x8534b086928280a8589090fc456540)))) (_W 0x2901013901096d81890519c2140)) (_J 23 (_C 4 4 (_W 0x1488809c80a4e0806691bc21000600) (_C 11 0 (_C 5 4 (_W 0x10800434a13e5) (_C 15 1 (_W 0x148107047) (_C 10 0 (_W 0x1c849fe203f) (_C 4 10 (_W 0x108c8c87e10525242c4808ae1652500) (_C 2 5 (_W 0x5a023223841494872290c4808ee140) (_C 5 8 (_W 0x420030770cf) (_C 15 2 (_W 0x14812f047) (_C 1 8 (_C 2 7 (_W 0x4a724381a8210e163) (_C 1 6 (_W 0x52b2f223843494140542c4848ae16540) (_C 6 0 (_C 4 14 (_W 0x10ccbc88e10525242c4808ae1652500) (_C 1 7 (_W 0x1080148f1a457097) (_C 16 7 (_C 2 8 (_W 0x210105c96e61942803) (_C 15 3 (_W 0x2b41a6227e50685168483348af9a00600) (_W 0x8542a48de10d253d8589090fc456540))) (_W 0x11a42488a0d08e900c6260934a4e5f56464574a08)))) (_C 15 3 (_W 0x2743a1213728a1012d0d5a457887e0) (_W 0x429a46f086928280a8589090fc456540))))) (_C 2 8 (_W 0x1a88cc88e1452d4921891fc201500) (_C 15 3 (_W 0x5683446650685168483348af9a00600) (_C 10 1 (_W 0x1c84a7e203f) (_C 5 19 (_W 0x841d10f11d3d20c825b028447769a828) (_C 2 13 (_W 0x6a123243841494872294c4808ee940) (_C 15 5 (_W 0x7202724384149490890113c302500) (_C 10 2 (_W 0x1c84abe203f) (_W 0x1c94f11d3d20c825b028443f0e69a828)))))))))))))))) (_C 4 5 (_W 0x520a620272d382019a718400600) (_C 9 0 (_C 5 4 (_W 0x108081869419cc5) (_C 15 1 (_W 0x148117047) (_C 10 0 (_W 0x1c84a1e203f) (_C 15 2 (_W 0x9d0fa895918ab1e90a268d408af5c70f0e8) (_C 12 4 (_C 14 16 (_W 0x108881a1989a1096d89890581a9052160) (_W 0x84011cc4d080b08029214903087eda0)) (_C 1 8 (_W 0x21013981a109292d81890519c80) (_C 5 13 (_W 0x7222008e50457cd090669c1cd400600) (_C 15 3 (_W 0x148147047) (_C 10 1 (_W 0x1c84a7e203f) (_C 15 5 (_W 0x13a1f42b9352208c558f4851346a04427c70f0e8) (_C 12 8 (_W 0x4681d0be05a2e2401ccc84d090a88cd08) (_W 0x3119c7b1113631220687402ac4c61587088)))))))))))) (_C 1 3 (_W 0x4223027252525b03120b83480) (_C 2 4 (_W 0x12e04418b1d31e694241798507e24239407028) (_C 5 5 (_W 0x14828080ec909287e569010f100) (_C 15 1 (_W 0x148127047) (_C 10 0 (_W 0x1c84a3e203f) (_W 0x2752e847462ac7a4289a35022c4c22238f0e8)))))))))) (_C 4 5 (_W 0x2d01192b43201847c81a6342a33a4e48b048) (_C 5 5 (_W 0x46814041d15a1900c279d31a1519c298b048) (_C 15 1 (_W 0x1480ff047) (_C 10 0 (_W 0x1c849ee203f) (_C 12 3 (_W 0x310741fc475948b232c28445f2ac94828) (_C 1 8 (_W 0x10808c87e1096d8109690519c2140) (_C 5 13 (_W 0x4a8191da0fc68076e9883a6b41a3bc4cd0c8) (_C 15 3 (_W 0x148127047) (_C 10 1 (_W 0x1c84a3e203f) (_W 0x27433910467d2144c159b50220fe38988f0e8)))))))))))))))) 34 ⟨bad,h0,h1,h10,h11,h12.1,h12.2,h13.1,h13.2,h14.1,h14.2,h15.1,h15.2,h17.1,h17.2,h18,h19.1,h19.2,h2,h20,h21,h22.1,h22.2,h23,h24.1,h24.2,h25,h26,h27,h3,h4,h5,h6,h9⟩ (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTLocalF2Guard70
