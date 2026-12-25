import ProximityPrize.SubmissionBinaryLower.GroupOfFirstOrderBonus46
import ProximityPrize.SubmissionBinaryLower.FirstShallow6430





set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.FirstDiscriminant6430
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600
private theorem penalty_bound_311 (x h:ℤ) (hx:0≤x) (hh:0≤h) :
  (max 0 (x-h)+1)/2≤x:=by
 rcases le_total 0 (x-h) with h₁ | h₁
 ·rw[max_eq_right h₁]; omega
 ·rw[max_eq_left h₁]; omega
theorem first_four6436 (i o g a h y m k P Q C loss R:ℤ)
  (site:i=0∨i=1)
  (orders : -i≤o∧0≤g∧0≤a ∧ -i≤h ∧
   a+h=2*o+y∧0≤y∧y≤1)
  (plane:let th:=o+2*g
       0 ≤ m∧m≤2*th∧2*((m+1)/2)-2*i≤k ∧
        loss ≤ max 0 (2*m-th)+2*i)
  (payers:0≤P∧o/2≤P∧o/2≤Q ∧
   o/2+(P-o/2)/2≤C∧o/2+(Q-o/2)/2≤C)
  (oddMin:o % 2≠0 → min P Q≤o/2+2*g)
  (pole:let th:=o+2*g
      let e:=(m+1)/2
      th < m → th-m-i-a=2*R ∧
       g-i-R-(max 0 (th-e-h-i)+1)/2≤P ∧
       o+g-a-R-(max 0 (th-e-a)+1)/2≤Q)
  (neg:o = -1 → a=0 → k= -2 → loss=2 → False)
  (pos:i=0 → o=1 → a≤1 → k=0 → loss=0 → False) :
  4*loss+o+a%2≤4*k+2*P+4*C+17*i+a:=by
 dsimp only at plane pole
 rcases orders with ⟨ho,hg,ha,hh,hah,hy,hy'⟩
 rcases plane with ⟨hm,hm',hk,hl⟩
 rcases payers with ⟨hp,hp',hq,hcp,hcq⟩
 by_cases deep:o+2*g < m
 ·let sig:=m-(o+2*g)
  let x:=o+2*g-(m+1)/2
  let e:=2*((m+1)/2)-m
  obtain ⟨hr,hb,hw⟩:=pole deep
  have hx:0≤x:=by dsimp[x]; clear * - hm hm'; omega
  have he:e=0∨e=1:=by dsimp[e]; clear * - m; omega
  have hB:=penalty_bound_311 x (h+i) hx (by linarith only[hh])
  rw[show x-(h+i)=x-h-i by ring] at hB
  have hA:=penalty_bound_311 x a hx ha
  change g-i-R-(max 0 (x-h-i)+1)/2≤P at hb
  change o+g-a-R-(max 0 (x-a)+1)/2≤Q at hw
  have ht:o+2*g=sig+2*x+e:=by dsimp[x,sig,e]; ring
  have hr':2*R = -sig-i-a:=by dsimp[sig]; linarith only[hr]
  have hP:2*sig+a+e-o-i≤2*P:=by linarith only[hr',ht,hB,hb]
  have hQ:2*sig+o+e+i-a≤2*Q:=by linarith only[hr',ht,hA,hw]
  have hpos:0≤2*m-(o+2*g):=by linarith only[deep,hm]
  rw[max_eq_right hpos] at hl
  have extra:0<a → 0<x → 2*sig+o+e+i-a+2≤2*Q:=by
   intro ap xp
   have hpa:(max 0 (x-a)+1)/2≤x-1:=by clear * - ap xp; omega
   linarith only[hr',ht,hpa,hw]
  have hs:0<sig:=by unfold sig; omega
  have core:4*sig+o+a%2≤2*P+4*C+i+a+4*e:=by
   clear * - site ha ho he ht hcq hcp hP hQ oddMin hs extra hr' hx hp hp' hq
   by_contra bad
   have small:a+6*e+i<2+o%2+a%2:=by clear * - hP hQ hcq bad; omega
   have e0:e=0:=by clear * - small hs he site ha; omega
   by_cases az:a=0
   ·clear * - site az hr' hcq hcp hs hP hQ e0 bad hp hp' ho hq
    rcases site with h|h<;>omega
   have ap:0< a:=by omega
   by_cases xp:0< x
   ·have q:=extra ap xp
    clear * - ap q hP site hs e0 hcq hcp bad hr'
    rcases site with h|h<;>omega
   by_cases oo:o%2=0
   ·clear * - site hr' hcq hcp hP hQ hs oo e0 ap bad
    rcases site with h|h<;>omega
   have lim:=oddMin oo
   clear * - hP hQ hcp hcq ht xp hx hs oo e0 ap lim site bad hr'
   rcases site with h|h<;>omega
  dsimp only[sig,e] at core
  linarith only[core,hl,hk]
 ·have hc:o/2≤C:=by clear * - hcp hp'; omega
  have ab:a≤2*o+1+i:=by omega
  clear * - hp hp' hc site ho ha neg pos hm hk hl deep ab
  by_contra bad
  have bound:loss≤k+4*i:=by clear * - hk hl hm deep; omega
  have exc:(i=0∧o=1∧a≤1)∨(i=1∧o= -1∧a=0):=by
   clear * - hp hc bound ho ha bad site ab
   rcases site with h|h<;>omega
  rcases exc with ⟨i0,oo,aa⟩|⟨i1,oo,aa⟩
  ·apply pos i0 oo aa
   all_goals clear * - i0 oo aa bad ha hm hk hl hp hc deep; omega
  ·apply neg oo aa
   all_goals clear * - i1 oo aa bad ha hm hk hl hp hc deep; omega
end ProximityPrize.SubmissionBinaryLower.FirstDiscriminant6430
/- Based on the local and all-place 3/11 proofs in AlphaDiscBreaker6419. -/
namespace ProximityPrize.SubmissionBinaryLower.FirstDiscriminant6430
open Polynomial B6401Params B6407Table4Common B6407NativePlace B6407NativeLabelAssembly
open B6407TerminalResultant B6407ExteriorNative B6402HardFactor
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1900000
set_option maxRecDepth 6500
section NativeGlobal311
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] Ndom
private theorem nz (p:K[X]) (pn:p≠0):planeMap p≠0 :=
 fun z => pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private theorem Mn:planeMap Ndom≠0:=nz _ (fun z => by
 have h:=locator_degree
 rw[z,natDegree_zero] at h
 omega)
/-- A simple common zero has a strict surplus in the fourth-order estimate.
The parity term records how often the leading coefficient has odd order. -/
private theorem first_bonus65 (i o g a h y m k P Q C loss R:ℤ)
  (site:i=0∨i=1)
  (orders : -i≤o∧0≤g∧0≤a ∧ -i≤h ∧
   a+h=2*o+y∧0≤y∧y≤1)
  (plane:let th:=o+2*g
       0 ≤ m∧m≤2*th∧2*((m+1)/2)-2*i≤k ∧
        loss ≤ max 0 (2*m-th)+2*i)
  (payers:0≤P∧o/2≤P∧o/2≤Q ∧
   o/2+(P-o/2)/2≤C∧o/2+(Q-o/2)/2≤C)
  (oddMin:min P Q≤o/2+2*g)
  (pole:let th:=o+2*g
      let e:=(m+1)/2
      th < m → th-m-i-a=2*R ∧
       g-i-R-(max 0 (th-e-h-i)+1)/2≤P ∧
       o+g-a-R-(max 0 (th-e-a)+1)/2≤Q)
  (neg:o = -1 → a=0 → k= -2 → loss=2 → False)
  (pos:i=0 → o=1 → a≤1 → k=0 → loss=0 → False)
  (b:ℤ) (allow:0≤ b∧b≤ i) (one:b=1 → o=1 → k= -2 → loss=2 → 2≤ a) :
  80*loss+39*o+23*(a%2)≤80*k+20*P+120*C+363*i+21*a-20*b+2*y:=by
 have base:=first_four_six6461 i o g a h y m k P Q C loss R site orders plane payers oddMin pole neg pos b allow one
 dsimp only at plane pole
 rcases orders with ⟨ho,hg,ha,hh,hah,hy,hy'⟩
 rcases plane with ⟨hm,hm',hk,hl⟩
 rcases payers with ⟨hp,hp',hq,hcp,hcq⟩
 by_cases weak:3*(a%2)≤o+3*i+a+2*y
 ·linarith only[base,weak]
 obtain ⟨rfl,rfl,rfl,rfl,rfl⟩:i=0∧a=1∧o=1∧y=0∧h=1:=by
  clear * - site ho ha hh hah hy hy' weak
  omega
 have bz:b=0:=by omega
 subst b
 by_cases deep:1+2*g<m
 ·obtain ⟨hr,hb,hw⟩:=pole deep
  by_cases z:1+2*g-(m+1)/2=0
  ·clear * - z hr hb hw oddMin hm hm' hk hl hcp hcq hp
   omega
  ·have lb:m-(1+2*g)+1≤P:=by clear * - hr hb z hm hm' deep;omega
   clear * - deep lb hk hl hcp hm hg
   omega
 ·specialize pos rfl rfl le_rfl
  have non:¬(k=0∧loss=0):=fun p=>pos p.1 p.2
  clear * - deep hk hl hp hcp non hm hg
  omega

theorem first_places6430 {D:KerD45Data} {s:KerD45Syzygy D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0) (r:K[X])
  (p2:p ^ 2=(D.gj 2*D.gj 0).derivative)
  (q2:q ^ 2=(D.gj 2*D.gj 1).derivative) (r2:r ^ 2=(D.gj 1*D.gj 0).derivative)
  (Rn:R≠0) (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (Cn:A.discriminant≠0) (cap:∀ i,D.k i≤3)
  (primitive:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (x:L) :
  -4*ord x (ext (nativeShiftedQuotient s q r))+ord x (ext A.layer.next)+
   ord x (ext (planeMap (D.gj 2)))%2 ≤
   4*ord x (ext (nativeDeterminantValue p q r))+2*ord x (ext A.P) +
    4*ord x (ext A.discriminant)+17*squarePolarAllowance D x -
    16*alphaThreeCredit D x+ord x (ext (planeMap (D.gj 2))) ∧
  -5*ord x (ext (nativeShiftedQuotient s q r))+2*ord x (ext A.layer.next)+(
   ord x (ext (planeMap (D.gj 2)))%2) ≤
   5*ord x (ext (nativeDeterminantValue p q r))+2*ord x (ext A.P) +
    6*ord x (ext A.discriminant)+22*squarePolarAllowance D x-orderOneCredit D x -
    20*alphaThreeCredit D x+ord x (ext (planeMap (D.gj 2))) ∧
  -80*ord x (ext (nativeShiftedQuotient s q r))+39*ord x (ext A.layer.next)+23*(
   ord x (ext (planeMap (D.gj 2)))%2) ≤
   80*ord x (ext (nativeDeterminantValue p q r))+20*ord x (ext A.P) +
    120*ord x (ext A.discriminant)+363*squarePolarAllowance D x-20*orderOneCredit D x -
    320*alphaThreeCredit D x+21*ord x (ext (planeMap (D.gj 2)))+2*ord x (ext (planeMap A.Y)):=by
 let a:=ext (planeMap (D.gj 2))
 let b:=ext (planeMap (D.gj 1))
 let M:=ext (planeMap Ndom)
 let v:=ext (planeValue s)
 let P₀:=ext (planeMap p)
 let Q₀:=ext (planeMap q)
 let B₀:=ext (planeMap r)
 let P:=ext A.P
 let Q:=ext A.Q
 let C₀:=ext A.discriminant
 let f₁:=ext A.layer.next
 let g:=ext (planeMap A.G)
 let γ:=ext (planeMap (C A.gamma))
 let k:=ext (nativeDeterminantValue p q r)
 let u:=ext (nativeShiftedQuotient s q r)
 let r₀:=ext R
 let Y₀:=ext (planeMap A.Y)
 let i₀:=squarePolarAllowance D x
 let c₀:=alphaThreeCredit D x
 have aN:a≠0:=(_root_.map_ne_zero ext).mpr (nz _ D.g2_ne_zero)
 have bN:b≠0:=(_root_.map_ne_zero ext).mpr (nz _ bn)
 have mN:M≠0:=(_root_.map_ne_zero ext).mpr Mn
 have qN:Q₀≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn)
 have kN:k≠0:=(_root_.map_ne_zero ext).mpr (native_determinant_nonzero s p q r p2 q2 r2)
 have uN:u≠0:=(_root_.map_ne_zero ext).mpr (native_shifted_quotient_nonzero s p0 q r q2 r2)
 have fN:f₁≠0:=(_root_.map_ne_zero ext).mpr A.layer.next_ne
 have γN:γ≠0:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr A.gamma_ne))
 have γ0:ord x γ=0:=extended_constant_order x _
 have qeq:Q₀=f₁*g ^ 2:=by
  have h:planeMap q=A.layer.next*(planeMap A.G) ^ 2:=A.layer.wronskian
  simpa only [Q₀,f₁,g,map_mul,map_pow] using congrArg ext h
 have gN:g≠0:=fun z => qN (by rw[qeq,z,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
 have θ:=congrArg (ord x) qeq
 rw[ord_mul x fN (pow_ne_zero _ gN),ord_pow x gN] at θ
 change ord x Q₀=ord x f₁+2*ord x g at θ
 have Ysep:A.Y.Separable:=alphaY_separable A.layer.coprime
 have YN:Y₀≠0:=(_root_.map_ne_zero ext).mpr (nz _ Ysep.ne_zero)
 have Yhi:ord x Y₀≤1:=by
  dsimp only[Y₀]
  rw[extended_polynomial_order]
  exact_mod_cast rootMultiplicity_le_one_of_separable (Ysep.map (f:=jK)) x
 have ab:a*b=M*(f₁ ^ 2*Y₀):=by
  have aa:planeMap (D.gj 2)*planeMap (D.gj 1)=planeMap Ndom*nativeBetaCoefficient D:=by
   unfold nativeBetaCoefficient
   rw[mul_comm (planeMap Ndom),div_mul_cancel₀ _ Mn,map_mul]
  rw[A.layer.factor] at aa
  have h:planeMap (D.gj 2)*planeMap (D.gj 1)=planeMap Ndom*(A.layer.next ^ 2*planeMap A.Y):=aa
  simpa only [a,b,M,f₁,Y₀,map_mul,map_pow] using congrArg ext h
 have abOrd:=congrArg (ord x) ab
 rw[ord_mul x aN bN,ord_mul x mN (mul_ne_zero (pow_ne_zero _ fN) YN),
  ord_mul x (pow_ne_zero _ fN) YN,ord_pow x fN] at abOrd
 change ord x a+ord x b=ord x M+(2*ord x f₁+ord x Y₀) at abOrd
 have det:M ^ 2*k=P₀ ^ 2+Q₀*B₀:=by
  have h:(planeMap Ndom) ^ 2*nativeDeterminantValue p q r=(planeMap p) ^ 2+planeMap q*planeMap r:=by
   unfold nativeDeterminantValue
   rw[mul_comm ((planeMap Ndom) ^ 2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only [M,k,P₀,Q₀,B₀,map_mul,map_pow,map_add] using congrArg ext h
 have quo:M ^ 2*u=B₀+Q₀*v ^ 2:=by
  have h:(planeMap Ndom) ^ 2*nativeShiftedQuotient s q r=planeMap r+planeMap q*(planeValue s) ^ 2:=by
   unfold nativeShiftedQuotient
   rw[mul_comm ((planeMap Ndom) ^ 2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only [M,u,B₀,Q₀,v,map_mul,map_pow,map_add] using congrArg ext h
 have poll (p:K[X]):0≤ord x (ext (planeMap p)):=by rw[extended_polynomial_order]; positivity
 have a0:0≤ord x a:=poll _
 have b0:0≤ord x b:=poll _
 have g0:0≤ord x g:=poll _
 have Ylo:0≤ord x Y₀:=poll _
 have pc:0≤ord x P:=A.cross_order_nonnegative bn x (A.P_ne_of_discriminant_ne Cn)
 have fo : -i₀≤ord x f₁:=(A.factor_orders bn x).1
 obtain ⟨pn,Qn,yp,yq,cp,cq⟩:=A.discriminant_payer_orders Cn x
 have oddMin:ord x f₁ % 2≠0 → min (ord x P) (ord x Q)≤ord x f₁/2+2*ord x g :=
  native_odd_order_min_le A qn Cn x
 let shiftedV (y:K):=ext (planeValue s+planeMap (C y))
 let shiftedP (y:K):=ext (planeMap (p+q*C y))
 let shiftedR (y:K):=ext (planeMap (r+q*(C y) ^ 2))
 change -4*ord x u+ord x f₁+ord x a%2 ≤
    4*ord x k+2*ord x P+4*ord x C₀+17*i₀-16*c₀+ord x a ∧
    -5*ord x u+2*ord x f₁+(ord x a%2)≤5*ord x k+2*ord x P+6*ord x C₀+22*i₀-orderOneCredit D x-20*c₀+ord x a ∧
    -80*ord x u+39*ord x f₁+23*(ord x a%2)≤80*ord x k+20*ord x P+120*ord x C₀+363*i₀-20*orderOneCredit D x-320*c₀+21*ord x a+2*ord x Y₀
 have row (e m:ℤ) (y:K) (me:ord x M=e) (sh:i₀≤e) (site:i₀=0∨i₀=1)
   (bH : -i₀≤ord x b-e)
   (m0:0 ≤ m) (mC:m≤2*ord x Q₀) (kC:2*((m+1)/2)-2*i₀+4*c₀≤ord x k)
   (uC : -ord x u ≤ max 0 (2*m-ord x Q₀)+2*i₀)
   (deep:ord x Q₀ < m → shiftedV y≠0∧ord x (shiftedV y)=e-i₀-m ∧
    (shiftedP y=0∨(m+1)/2+(e-i₀)≤ord x (shiftedP y)))
   (ad:rationalDerivative (a*shiftedV y)=0∨0≤ord x (rationalDerivative (a*shiftedV y)))
   (bd:rationalDerivative (b*shiftedV y)=0∨2*(e-i₀)≤ord x (rationalDerivative (b*shiftedV y))) :
   -4*ord x u+ord x f₁+ord x a%2 ≤
    4*ord x k+2*ord x P+4*ord x C₀+17*i₀-16*c₀+ord x a ∧
    -5*ord x u+2*ord x f₁+(ord x a%2)≤5*ord x k+2*ord x P+6*ord x C₀+22*i₀-orderOneCredit D x-20*c₀+ord x a ∧
    -80*ord x u+39*ord x f₁+23*(ord x a%2)≤80*ord x k+20*ord x P+120*ord x C₀+363*i₀-20*orderOneCredit D x-320*c₀+21*ord x a+2*ord x Y₀:=by
  let h:=ord x b-e
  have ha:ord x a+h=2*ord x f₁+ord x Y₀:=by
   unfold h; rw[me] at abOrd; linarith only[abOrd]
  have payoff (hh:ord x f₁+2*ord x g < m) :
    ord x f₁+2*ord x g-m-i₀-ord x a=2*ord x r₀ ∧
    ord x g-i₀-ord x r₀-(max 0 (ord x f₁+2*ord x g-(m+1)/2-h-i₀)+1)/2≤ord x P ∧
    ord x f₁+ord x g-ord x a-ord x r₀ -
     (max 0 (ord x f₁+2*ord x g-(m+1)/2-ord x a)+1)/2≤ord x Q:=by
   obtain ⟨vn,vo,py⟩:=deep (by rw[θ]; exact hh)
   obtain ⟨L₀,B₀,A₀⟩:=A.shifted_odd_plane_equations qn y
   have L₁:Q₀*shiftedV y+shiftedP y=M*a*(γ*r₀) ^ 2:=by
    simpa only [Q₀,shiftedV,shiftedP,M,a,γ,r₀,map_mul,map_add,map_pow] using congrArg ext L₀
   have B₁:rationalOdd (b*shiftedV y)=rationalOdd (b*shiftedP y/Q₀)+γ*M*r₀/g*P:=by
    have H:=congrArg ext B₀
    simp only[map_add,map_mul,map_div₀,← rationalOdd_extend] at H
    rw[mul_div_assoc b (shiftedP y) Q₀]
    simpa only [b,shiftedV,shiftedP,Q₀,γ,M,r₀,g,P,map_add,map_mul,map_div₀] using H
   have A₁:rationalOdd (a*shiftedV y)=rationalOdd (a*shiftedP y/Q₀)+γ*a*r₀/(f₁*g)*Q:=by
    have H:=congrArg ext A₀
    simp only[map_add,map_mul,map_div₀,← rationalOdd_extend] at H
    rw[mul_div_assoc a (shiftedP y) Q₀]
    simpa only [a,shiftedV,shiftedP,Q₀,γ,r₀,f₁,g,Q,map_add,map_mul,map_div₀] using H
   have pay:=alpha_deep_payer_orders (a:=a) (b:=b) (p:=shiftedP y) (q:=Q₀)
    (v:=shiftedV y) (M:=M) (g:=g) (R:=r₀) (gamma:=γ) (f:=f₁) (P:=P) (Q:=Q)
    x aN bN qN vn mN gN γN fN pn Qn
    γ0 L₁ B₁ A₁ e i₀ m me sh m0 vo (by rw[θ]; exact hh) py bd ad
   rw[θ] at pay
   exact ⟨pay.1.symm,pay.2.1,pay.2.2⟩
  have hC:2*((m+1)/2)-2*i₀≤ord x k-4*c₀:=by linarith only[kC]
  rw[θ] at mC uC
  have shal:=first_shallow A p0 bn qn r p2 q2 r2 Rn Tn norm cap x
  have H₂:=first_four6436 i₀ (ord x f₁) (ord x g) (ord x a) h (ord x Y₀) m
   (ord x k-4*c₀) (ord x P) (ord x Q) (ord x C₀) (-ord x u) (ord x r₀)
   site ⟨fo,g0,a0,bH,ha,Ylo,Yhi⟩ ⟨m0,mC,hC,uC⟩ ⟨pc,yp,yq,cp,cq⟩ oddMin payoff shal.1 shal.2
  have limit:=A.first_min41 x fN gN mN YN pn Qn
  have H₅:=first_order_bonus46 i₀ (ord x f₁) (ord x g) (ord x a) h (ord x Y₀) m
   (ord x k-4*c₀) (ord x P) (ord x Q) (ord x C₀) (-ord x u) (ord x r₀)
   site ⟨fo,g0,a0,bH,ha,Ylo,Yhi⟩ ⟨m0,mC,hC,uC⟩ ⟨pc,yp,yq,cp,cq⟩ limit payoff shal.1 shal.2
   (orderOneCredit D x) (one_allowance6430 D x) (first_order_one46 A p0 bn qn r p2 q2 r2 Rn Tn norm cap x)
  have H₆:=first_bonus65 i₀ (ord x f₁) (ord x g) (ord x a) h (ord x Y₀) m
   (ord x k-4*c₀) (ord x P) (ord x Q) (ord x C₀) (-ord x u) (ord x r₀)
   site ⟨fo,g0,a0,bH,ha,Ylo,Yhi⟩ ⟨m0,mC,hC,uC⟩ ⟨pc,yp,yq,cp,cq⟩ limit payoff shal.1 shal.2
   (orderOneCredit D x) (one_allowance6430 D x) (first_order_one46 A p0 bn qn r p2 q2 r2 Rn Tn norm cap x)
  exact ⟨by linarith only[H₂], by linarith only[H₅], by linarith only[H₆]⟩
 have off (e:ℤ) (me:ord x M=e) (low:i₀=e) (site:e=0∨e=1) (credit:c₀=0) :
   -4*ord x u+ord x f₁+ord x a%2 ≤
    4*ord x k+2*ord x P+4*ord x C₀+17*i₀-16*c₀+ord x a ∧
    -5*ord x u+2*ord x f₁+(ord x a%2)≤5*ord x k+2*ord x P+6*ord x C₀+22*i₀-orderOneCredit D x-20*c₀+ord x a ∧
    -80*ord x u+39*ord x f₁+23*(ord x a%2)≤80*ord x k+20*ord x P+120*ord x C₀+363*i₀-20*orderOneCredit D x-320*c₀+21*ord x a+2*ord x Y₀:=by
  have Pv:0≤ord x (P₀ ^ 2*v):=polynomial_product_regular s 2 0 p p2 x
  have Qv:0≤ord x (Q₀ ^ 2*v):=polynomial_product_regular s 2 1 q q2 x
  have Bv:0≤ord x (B₀ ^ 2*v):=polynomial_product_regular s 1 0 r r2 x
  obtain ⟨m,m0,mC,kC,uC,deep⟩:=alpha_plane_off_high (p:=P₀) (q:=Q₀) (r:=B₀) (V:=v)
   (M:=M) (k:=k) (U:=u) x qN mN kN uN det quo e me (poll _) (poll _) (poll _) Pv Qv Bv
  have ad:=coefficient_derivative_regular s 2 x
  have bd:=coefficient_derivative_regular s 1 x
  have kC':2*((m+1)/2)-2*i₀+4*c₀≤ord x k:=by rw[low,credit]; simpa using kC
  have uC' : -ord x u ≤ max 0 (2*m-ord x Q₀)+2*i₀:=by rw[low]; exact uC
  have deep':ord x Q₀ < m → shiftedV 0≠0∧ord x (shiftedV 0)=e-i₀-m ∧
    (shiftedP 0=0∨(m+1)/2+(e-i₀)≤ord x (shiftedP 0)):=by
   rw[low,sub_self]
   simpa only [shiftedV,shiftedP,C_0,map_zero,mul_zero,add_zero,zero_sub] using deep
  have ad':rationalDerivative (a*shiftedV 0)=0∨0≤ord x (rationalDerivative (a*shiftedV 0)):=by
   right; simpa only [shiftedV,C_0,map_zero,add_zero] using ad
  have bd':rationalDerivative (b*shiftedV 0)=0∨2*(e-i₀)≤ord x (rationalDerivative (b*shiftedV 0)):=by
   right; rw[low,sub_self,mul_zero]; simpa only [shiftedV,C_0,map_zero,add_zero] using bd
  exact row e m 0 me (by rw[low]) (by rw[low]; exact site) (by rw[low]; linarith only[b0])
   m0 mC kC' uC' deep' ad' bd'
 by_cases loc:∃ j:I,x=jK (BinaryIRSProfile.domain j)
 ·obtain ⟨j,ix⟩:=loc
  have me:ord x M=1:=square_polar_order_locator x ⟨j,ix⟩
  have cr:=alphaThreeCredit_at D j x ix
  by_cases hi:2≤D.k j
  ·have low:i₀=0:=by
    unfold i₀ squarePolarAllowance
    apply if_neg
    intro hx
    obtain ⟨i,mi,h⟩:=Finset.mem_map.mp hx
    change jK (BinaryIRSProfile.domain i)=x at h
    have ij:=BinaryIRSProfile.domain.injective ((jK).injective (h.trans ix))
    have bad:=(Finset.mem_filter.mp mi).2
    rw[ij] at bad; omega
   let y:=D.y j
   let yy:=ext (planeMap (C y))
   have vY:shiftedV y=v+yy:=by simp only[shiftedV,v,yy,map_add]
   have pY:shiftedP y=P₀+Q₀*yy:=by simp only[shiftedP,P₀,Q₀,yy,map_add,map_mul]
   have rY:shiftedR y=B₀+Q₀*yy ^ 2:=by simp only[shiftedR,B₀,Q₀,yy,map_add,map_mul,map_pow]
   obtain ⟨_,e₂,e₃⟩:=translated_sums Q₀ P₀ B₀ v yy
   have dY:M ^ 2*k=(shiftedP y) ^ 2+Q₀*shiftedR y:=by rw[pY,rY,e₂]; exact det
   have uY:M ^ 2*u=shiftedR y+Q₀*(shiftedV y) ^ 2:=by rw[vY,rY,e₃]; exact quo
   have credit:c₀=(if D.k j=3 then 1 else 0):=cr
   have c0:0 ≤ c₀:=by rw[credit]; split<;>omega
   have co:=alpha_high_contact_extension s j hi (cap j) (primitive j) bn p q r qn p2 q2 r2 x ix
   have co':(shiftedP y=0∨1+2*c₀≤ord x (shiftedP y))∧2*c₀≤ord x Q₀ ∧
     (shiftedR y=0∨2+2*c₀≤ord x (shiftedR y)) ∧
     (shiftedV y≠0 → ord x (shiftedV y)≤0 →
      (shiftedP y=0∨3+4*c₀≤2*ord x (shiftedP y)+ord x (shiftedV y)) ∧
      1+4*c₀≤2*ord x Q₀+ord x (shiftedV y) ∧
       (shiftedR y=0∨5+4*c₀≤2*ord x (shiftedR y)+ord x (shiftedV y))):=by
    rw[credit]; exact co
   obtain ⟨pC,qC,rC,mix⟩:=co'
   obtain ⟨m,m0,mC,kC,uC,deep⟩:=alpha_plane_high (p:=shiftedP y) (q:=Q₀)
    (r:=shiftedR y) (V:=shiftedV y) (M:=M) (k:=k) (U:=u)
    x qN mN kN uN dY uY me c₀ c0 pC qC rC mix
   have b1:1≤ord x b:=by
    dsimp only[b]
    rw[ix,extended_polynomial_order,← eq_rootMultiplicity_map (jK).injective]
    have d:=(rootMultiplicity_pos bn).mpr (native_middle_root_of_high_site j hi)
    omega
   obtain ⟨ad,bd⟩:=native_high_shifted_contacts s j (cap j)
   have ad':rationalDerivative (a*shiftedV y)=0∨0≤ord x (rationalDerivative (a*shiftedV y)):=by
    dsimp only[a,shiftedV]
    rw[← map_mul,rationalDerivative_extend,ix]
    exact extended_order_at_least _ _ 0 (ad.imp_right ((by positivity:(0:ℤ)≤↑(2*D.k j-4:ℕ)).trans ·))
   have bd':rationalDerivative (b*shiftedV y)=0∨2*(1-i₀)≤ord x (rationalDerivative (b*shiftedV y)):=by
    dsimp only[b,shiftedV]
    rw[low,← map_mul,rationalDerivative_extend,ix]
    have d:(2:ℤ)≤↑(2*D.k j-2:ℕ):=by omega
    exact extended_order_at_least _ _ 2 (bd.imp_right (d.trans ·))
   exact row 1 m y me (by rw[low]; omega) (Or.inl low) (by rw[low]; linarith only[b1]) m0 mC
    (by simpa only [low,mul_zero,sub_zero] using kC)
    (by simpa only [low,mul_zero,add_zero] using uC)
    (by simpa only [low,sub_zero] using deep) ad' bd'
  ·have low:i₀=1:=by
    unfold i₀ squarePolarAllowance
    apply if_pos
    exact Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,ix.symm⟩
   have credit:c₀=0:=by rw[show c₀=alphaThreeCredit D x from rfl,cr,if_neg (by omega)]
   exact off 1 me low (Or.inr rfl) credit
 ·have me:ord x M=0:=square_polar_order_locator_exterior x loc
  have low:i₀=0:=by
   unfold i₀ squarePolarAllowance
   apply if_neg
   intro h
   obtain ⟨i,_,e⟩:=Finset.mem_map.mp h
   exact loc ⟨i,e.symm⟩
  exact off 0 me low (Or.inl rfl) (alphaThreeCredit_exterior D x loc)
