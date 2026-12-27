import ProximityPrize.SubmissionBinaryLower.TJoinBase72
import ProximityPrize.SubmissionBinaryLower.LogAccount72
import ProximityPrize.SubmissionBinaryLower.FlatRatio72
import ProximityPrize.SubmissionBinaryLower.FlatSite72
import ProximityPrize.SubmissionBinaryLower.RoundToll71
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
      change _≤_-(data.pointNumbers x m).crossPolynomial
      rw[z,sub_zero,extended_polynomial_order];positivity
    have h:=rational_derivative_lower_order x (Z5.nz bc) bc
    unfold χ
    clear * - h o
    omega
   have pm:=moved data x m kind site pr
   have eq:=parts.2 bc
   have strong:=ratio_near70 data x df hf pr
   have cost:=flat_toll72 (χ:=ord x χ) (d:=ord x δ) (u:=ord x f) (n:=ord x (f+1))
     (D:=ord x (rationalDerivative f/f)) pr pm ft bz nn st.1
     st.2.1 node mid strong st.2.2.1 st.2.2.2 eq chi0
   exact cost
 have pay:=Finset.sum_le_sum (s:=S₀) (fun x _ => pt x)
 simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,ts,cs,ps] at pay
 exact flat_account72 ac dn pay hi hχ
end ProximityPrize.SubmissionBinaryLower.T60
