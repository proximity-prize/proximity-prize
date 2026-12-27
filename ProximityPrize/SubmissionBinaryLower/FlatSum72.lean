import ProximityPrize.SubmissionBinaryLower.FlatCost72
import ProximityPrize.SubmissionBinaryLower.RatioStep70
import ProximityPrize.SubmissionBinaryLower.TJoinBase72
import ProximityPrize.SubmissionBinaryLower.LogAccount72
import ProximityPrize.SubmissionBinaryLower.FlatRatio72
import ProximityPrize.SubmissionBinaryLower.FlatSite72
set_option Elab.async false

section
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430 B6430Wall1R B6407NativePlace

theorem flat_toll72 {kind:TerminalSiteKind} {s:TerminalPointNumbers} {db dp dt b u n D d χ:ℤ}
  (pr:TerminalPointRows kind s) (mv:TMove51 db dp dt kind s)
  (ft:Frame 5 0 kind.lowAllowance b kind.threeCredit s.determinantRoot
    (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
    s.secondNumerator s.leading s.secondDenominator u n D)
  (bz:kind=.zero → b=0) (dbn:0≤db)
  (tw:(s.finalSource+u)%8≤1)
  (nd:u=0 → 0<n → 0<s.secondNumerator → n-n%2≤D ∧ (D+s.finalSource≤0 ∨ 8∣D+2*s.finalSource))
  (no:0<s.secondNumerator → kind.lowAllowance≤s.finalSource)
  (mid:Middle69 kind.lowAllowance kind.threeCredit s.determinantRoot
    (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
    s.secondNumerator s.leading)
  (strong:∀ c:ℤ, 4*c≤s.leading → 2*c≤s.middle+kind.lowAllowance →
    0<s.secondNumerator → 2*s.terminalDenominator+s.finalSource+kind.lowAllowance<2*s.secondNumerator+3*c →
    s.secondNumerator-s.firstDirection+(2*s.terminalDenominator+s.finalSource)<s.leading+2*s.secondNumerator →
    u=0 ∧ 0<n ∧ (s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
      (2*s.terminalDenominator+s.finalSource)≤n ∨
      2*s.secondNumerator+3*c-(2*s.terminalDenominator+s.finalSource)-kind.lowAllowance≤2*n))
  (pay:let j:=(s.secondNumerator-s.secondDenominator)/32
       2229*(j-j%2+2*(s.secondDenominator/32))-200*((s.finalSource+u)%8)≤d)
  (near:u=0 → 0<n → 0<s.secondNumerator → (n+s.finalSource)%8≤1 ∧
    (let j:=(s.secondNumerator-s.secondDenominator)/32
     let t:=(n+s.finalSource)/8
     2229*(j-j%2+2*(s.secondDenominator/32))+800*(t-t%2)-200*s.finalSource≤d))
  (cuts:FlatCuts72 kind.lowAllowance (2*s.terminalDenominator+s.finalSource) s.finalSource
    (s.secondNumerator-s.firstDirection) s.secondNumerator s.leading s.secondDenominator u D χ)
  (chi0:s.crossPolynomial=0 → 0≤χ) :
  let k:=s.determinantRoot
  let e:=s.finalSource
  let r:=2*s.terminalDenominator+e
  let g:=s.secondNumerator
  let w:=g-s.firstDirection
  let i:=kind.lowAllowance
  let v:=kind.threeCredit
  1676*db+985*dp-24*dt≤522*k+463*r-140*e-169*w-422*g+1219*i-1198*v+322*D+264*χ+d:=by
 dsimp only
 have ki:=ft.st.k
 have si:=ft.st.so
 have rn:=ft.st.rn
 have ii:=ft.st.ii
 have an:=ft.an
 have ha:4*(0:ℤ)≤s.leading:=by clear * - an;omega
 have hk:2*(0:ℤ)≤s.determinantRoot+kind.lowAllowance:=by clear * - ki;omega
 have hw:3*(0:ℤ)≤2*s.determinantRoot-(s.secondNumerator-s.firstDirection)+
     3*kind.lowAllowance-b-4*kind.threeCredit:=by clear * - si;omega
 rcases mv with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,raw⟩|⟨rfl,rfl,B,m,raw⟩
 ·have cb:=pr.middle_lower
  have ne:=strong 0 ha (by clear * - cb;omega)
  have p:=flatCost72 ft tw nd no (c:=0) (by clear * - ha;omega) (by decide)
     (by clear * - hk;omega) (by clear * - hw;omega) (by clear * - rn;omega) (.inl rfl) mid ne pay near cuts
  clear * - p
  omega
 ·obtain ⟨k,r,w,e⟩:=raw.paid pr
  have ou:=ft.ord
  have zd:=ft.zd
  have zn:=ft.zn
  norm_num at ou zd
  have hd:=ft.lo
  have gg:=raw.noG
  have lo:=raw.low
  have three:=raw.three
  have bi:=ft.st.bi
  have cx:=raw.cross
  have cf:=pr.cross_formula
  have de:=pr.D_eq
  have chi:=chi0 (by clear * - cx cf de e r;omega)
  have bound:0≤d:=by
   dsimp only at pay
   clear * - ou k r w e zd zn gg pay
   omega
  clear * - ou k r w e zd zn hd gg lo three chi bound
  omega
 have so:=raw.so pr b ft.st.bi bz
 have ca:=raw.a
 have ck:=raw.det
 have cb:=raw.b
 have ch:=raw.pos
 have cr:3*dt≤2*s.terminalDenominator+s.finalSource:=by
  have a:=pr.first_factor
  have b1:=pr.first_source_simple
  have c:=pr.second_factor
  have cp:=pr.cross_polynomial_nonneg
  have q:=pr.D_eq
  have iv:=ft.st.iv
  have vn:=ft.st.vn
  by_contra! bad
  have ni:kind.lowAllowance=1:=by clear * - bad ca cb a b1 c cp q ii iv vn;omega
  have kn:kind.isNode=1:=raw.low.trans ni
  have fy:=pr.originY kn
  have sy:=pr.originY1 kn
  have low:=pr.cross_low
  have zn:=pr.second_denominator_nonneg
  have fd:=pr.first_denominator_nonneg
  clear * - bad ca cb a b1 c cp q ni fy sy low zn fd
  split_ifs at fy sy <;> omega
 have ne:=strong dt (by clear * - ca;omega) (by clear * - cb;omega)
 have p:=flatCost72 ft tw nd no (c:=dt) ca (by clear * - ch;omega)
   ck (by clear * - so;omega) cr (.inr raw.three) mid ne pay near cuts
 clear * - p
 omega

end ProximityPrize.SubmissionBinaryLower.T60
end

set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1R B6430Wall1Hasse2 BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1600000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}


open scoped Matrix
set_option maxRecDepth 7500
private theorem flatDegree72 {v:K[X]} (vn:v≠0) (S:Finset L)
  (hv:terminalSupport (ext (planeMap v))⊆S) :
  (∑ x∈S,ord x (ext (planeMap v)))=(v.natDegree:ℤ):=by
 have nz:planeMap v≠0:=fun he =>
  vn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using he))
 rw[terminal_sum_degree _ S hv,spatialDegree_extend _ _ nz,spatialDegree_algebraMap]

set_option maxHeartbeats 4700000 in
theorem flat_sum72 (data:A.TerminalData B r) (input:NativeInputs A r)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^5)) (dPow:B.den=e^(2^5))
  (df₂:(J*e).derivative≠0)
  (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^(2^0))
  (cut pole root:K[X]) (tn:root≠0) (cn:cut≠0) (pn:pole≠0)
  (moved:∀ data:A.TerminalData B r,TSupport51 data cut pole root)
  (h3:Z5.Hard72 (ext (A.terminalY B)) f)
  (dlog:rationalDerivative (ext (planeMap (D.gj 1)/planeMap Ndom)*ext data.direction)=0)
  (bc:rationalDerivative (crossPart72 A B)≠0)
  : FlatRow72 (terminalCoordinates A B r) cut.natDegree pole.natDegree root.natDegree:=by
 let y₀:=ext (A.terminalY B)
 let S:=basicSites A B ∪ terminalSupport (rationalDerivative f/f)
 have hp:=at_frame data input 5 0 (by decide) (.inr (by decide)) J e Jn en gPow dPow f df hf
 have fn:=Z5.nz df
 obtain ⟨δ,de,sites⟩:=flatSites72 data input J e Jn en gPow dPow df₂ f df hf h3
 let χ:=rationalDerivative (crossPart72 A B)
 let den:=ext (planeMap B.den)
 let g₀:=ext (planeMap (A.secondG B))
 let S₀:=S ∪ terminalSupport δ ∪ terminalSupport χ ∪ terminalSupport den ∪
   terminalSupport (ext (planeMap root)) ∪ terminalSupport (ext (planeMap cut)) ∪
   terminalSupport (ext (planeMap pole))
 have le:S⊆S₀:=by dsimp only[S₀];intro x hx;simp[hx]
 have ac:=account data input 5 J e Jn en gPow dPow df₂ S₀ (Finset.subset_union_left.trans le)
 have dn:=log_sum f fn df S₀ (Finset.subset_union_right.trans le)
 have ts:=flatDegree72 tn S₀ (by dsimp only[S₀];intro x hx;simp only [Finset.mem_union,hx,true_or,or_true])
 have cs:=flatDegree72 cn S₀ (by dsimp only[S₀];intro x hx;simp only [Finset.mem_union,hx,true_or,or_true])
 have ps:=flatDegree72 pn S₀ (by dsimp only[S₀];intro x hx;simp only [Finset.mem_union,hx,true_or,or_true])
 have hc:terminalSupport y₀⊆S₀:=by
   apply Finset.Subset.trans _ le
   apply Finset.Subset.trans _ Finset.subset_union_left
   intro x hx
   dsimp only[basicSites]
   dsimp only[y₀] at hx
   simp[hx]
 have zsum:=flatDegree72 B.den_ne S₀ (by dsimp only[S₀,den];intro x hx;simp only [Finset.mem_union,hx,true_or,or_true])
 have rr:(((∑ x∈S₀,ord x den):ℤ):ℚ)=(terminalCoordinates A B r 18-terminalCoordinates A B r 19)/2:=by
   unfold den
   rw[zsum]
   push_cast
   exact denominator_coordinate
 have hi:((∑x∈S₀,ord x δ:ℤ):ℚ)≤2229*(8+yDegree (terminalCoordinates A B r)/128+
     (terminalCoordinates A B r 18-terminalCoordinates A B r 19)/32):=by
   have cl:terminalSupport δ⊆S₀:=by dsimp only[S₀];intro x hx;simp[hx]
   rw[terminal_sum_degree δ S₀ cl]
   have ye:=ac.ie
   rw[terminal_sum_degree y₀ S₀ hc] at ye
   rw[terminal_sum_degree den S₀ (by dsimp only[S₀];intro x hx;simp[hx])] at rr
   have hh:=Int.cast_le (R:=ℚ).mpr de
   push_cast at hh rr
   dsimp only[den] at rr
   dsimp only[y₀] at ye
   linarith only[hh,ye,rr]
 have hχ:((∑x∈S₀,ord x χ:ℤ):ℚ)≤terminalCoordinates A B r 16-
    (terminalCoordinates A B r 17-terminalCoordinates A B r 19)/2-1:=by
   rw[terminal_sum_degree χ S₀ (by dsimp only[S₀];intro x hx;simp[hx])]
   have bound:=rational_derivative_spatial_degree_le _ bc
   have nd:=plane_ne A.layer.den_ne
   have nc:A.terminalCross B≠0:=right_ne_zero_of_mul data.den_ne
   have deg:2*spatialDegree (ext (A.terminalD B))=spatialDegree A.P+spatialDegree B.next:=
    (wall1_global_degrees data input.bn input.qn input.q2 input.width).2.2.2.2
   rw[spatialDegree_extend _ _ data.den_ne,NativeAlphaData.terminalD,spatialDegree_mul B.next_ne nc] at deg
   conv_rhs at bound =>
    rw[crossPart72,spatialDegree_extend _ _ (div_ne_zero nd nc),spatialDegree_div nd nc,spatialDegree_algebraMap]
   have d₁:=congrArg (fun i:ℤ => (i:ℚ)) deg
   have d₂:=(Int.cast_le (R:=ℚ)).mpr bound
   push_cast at d₁ d₂
   change (spatialDegree (rationalDerivative (crossPart72 A B)):ℚ)≤ (A.layer.den.natDegree:ℤ)-
    ((spatialDegree A.P:ℚ)-(spatialDegree B.next:ℚ))/2-1
   push_cast
   linarith only[d₁,d₂]
 have hw:=flex_frame false data input 5 0 (by decide) (by decide) (by simp) J e Jn en gPow dPow f df hf
 have pt (x:L) :
    let k:=ord x (ext A.terminalK)
    let e:=ord x (ext (A.terminalY B))
    let r:=2*ord x (ext (A.terminalD B))+e
    let g:=ord x (ext (planeMap (A.secondG B)))
    let w:=g-ord x (ext R)
    let i:=squarePolarAllowance D x
    let b:=orderOneCredit D x
    let v:=alphaThreeCredit D x
    let d:=ord x (rationalDerivative f/f)
    1676*ord x (ext (planeMap cut))+985*ord x (ext (planeMap pole))-24*ord x (ext (planeMap root))≤522*k+463*r-140*e-169*w-422*g+1219*i-1198*v+322*d+264*ord x χ+ord x δ:=by
   obtain ⟨kind,site⟩:=exists_terminalSiteAt D input.cap x
   obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
     input.Tn input.norm input.width input.cap input.primitive x site
   obtain ⟨_,ai,av⟩:=site.site_values
   have ft:=hp x
   have node:=(thin_at69 data input x (hw x)).node
   have mid:=middle_at69 data input x ft
   rw[ai,av] at ft mid
   rw[ai] at node
   dsimp only
   rw[ai,av]
   have bz:kind=.zero → orderOneCredit D x=0:=by
    intro eq
    have st:TerminalSiteAt D x .zero:=eq ▸ site
    exact zero_site47 st
   have nn:0≤ord x (ext (planeMap cut)):=by
    rw[extended_polynomial_order];exact Int.natCast_nonneg _
   have st:=sites x
   have parts:=flatRatio72 data x J e gPow dPow df hf pr dlog
   have chi0: (data.pointNumbers x m).crossPolynomial=0 → 0≤ord x χ:=by
    intro z
    have nd:=plane_ne A.layer.den_ne
    have nc:A.terminalCross B≠0:=right_ne_zero_of_mul data.den_ne
    have o:0≤ord x (crossPart72 A B):=by
      rw[crossPart72,map_div₀,ord_div x (extend_ne nd) (extend_ne nc)]
      change 0≤ord x (ext (planeMap A.layer.den))-(data.pointNumbers x m).crossPolynomial
      rw[z,sub_zero,extended_polynomial_order];positivity
    have h:=rational_derivative_lower_order x (Z5.nz bc) bc
    unfold χ
    clear * - h o
    omega
   have mv:=moved data x m kind site pr
   have strong:=ratio_near70 data x df hf pr
   have cu:=parts.2 bc
   have zz:=flat_toll72 (kind:=kind) (s:=data.pointNumbers x m)
     (db:=ord x (ext (planeMap cut))) (dp:=ord x (ext (planeMap pole)))
     (dt:=ord x (ext (planeMap root))) (b:=orderOneCredit D x)
     (u:=ord x f) (n:=ord x (f+1)) (D:=ord x (rationalDerivative f/f))
     (d:=ord x δ) (χ:=ord x χ)
     pr mv ft bz nn st.1
     st.2.1 node mid strong st.2.2.1 st.2.2.2 cu chi0
   exact zz
 have pay:=Finset.sum_le_sum (s:=S₀) (fun x _ => pt x)
 simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,ts,cs,ps] at pay
 exact flat_account72 ac dn pay hi hχ
end ProximityPrize.SubmissionBinaryLower.T60
