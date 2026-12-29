import ProximityPrize.SubmissionBinaryLower.FlatPoint74
import ProximityPrize.SubmissionBinaryLower.TJoinBase72
import ProximityPrize.SubmissionBinaryLower.LogAccount72
import ProximityPrize.SubmissionBinaryLower.FlatRatio72
import ProximityPrize.SubmissionBinaryLower.FlatSite72
import ProximityPrize.SubmissionBinaryLower.FlatToll72
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
open ube ufC BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1600000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}


open scoped Matrix
set_option maxRecDepth 7500
private theorem uATW {v:K[X]} (vn:v≠0) (S:Finset L)
  (hv:terminalSupport (ext (planeMap v))⊆S) :
  (∑ x∈S,ord x (ext (planeMap v)))=(v.natDegree:ℤ):=by
 have nz:planeMap v≠0:=fun he =>
  vn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using he))
 rw[ucW _ S hv,uec _ _ nz,spatialDegree_algebraMap]

private theorem uDbW {j l:ℕ} {i b v k r e w g a z u n d:ℤ}
    (ft:Frame j l i b v k r e w g a z u n d)
    (src:g=0 → (i=1 ∨ v=1) → e=0) :
    g=0 → e=1 → i+v=0:=by
 obtain ⟨ii,_,_,vn,iv,_⟩:=ft.st
 intro g0 he
 have o:=src g0
 clear * - o ii vn iv he
 omega
set_option maxHeartbeats 8200000 in
theorem uCEP (data:A.TerminalData B r) (input:NativeInputs A r)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^5)) (dPow:B.den=e^(2^5))
  (df₂:(J*e).derivative≠0)
  (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^(2^0))
  (cut pole root:K[X]) (tn:root≠0) (cn:cut≠0) (pn:pole≠0)
  (moved:∀ data:A.TerminalData B r,um0 data cut pole root)
  (h3:Z5.Hard72 (ext (A.terminalY B)) f)
  (dlog:rationalDerivative (ext (planeMap (D.gj 1)/planeMap Ndom)*ext data.direction)=0)
  (bc:rationalDerivative (uuL A B)≠0)
  : uAQq (terminalCoordinates A B r) cut.natDegree pole.natDegree root.natDegree ∧ uAYo (terminalCoordinates A B r):=by
 let y₀:=ext (A.terminalY B)
 let S:=basicSites A B ∪ terminalSupport (rationalDerivative f/f)
 have hp:=at_frame data input 5 0 (by decide) (.inr (by decide)) J e Jn en gPow dPow f df hf
 have fn:=Z5.nz df
 obtain ⟨δ,de,sites⟩:=uAvA data input J e Jn en gPow dPow df₂ f df hf h3
 obtain ⟨δ₁,δ₂,de1,de2,sites75⟩:=uAvA75 data input J e Jn en gPow dPow df₂ f df hf h3
 let χ:=rationalDerivative (uuL A B)
 let den:=ext (planeMap B.den)
 let g₀:=ext (planeMap (A.secondG B))
 let middle:=ext (planeMap (D.gj 1))
 let nd:=ext (planeMap Ndom)
 let S₀:=S ∪ terminalSupport δ ∪ terminalSupport χ ∪ terminalSupport den ∪
   terminalSupport (ext (planeMap root)) ∪ terminalSupport (ext (planeMap cut)) ∪
   terminalSupport (ext (planeMap pole)) ∪ terminalSupport δ₁ ∪ terminalSupport δ₂ ∪ terminalSupport middle ∪ terminalSupport nd
 have le:S⊆S₀:=by dsimp only[S₀];intro x hx;simp[hx]
 have fee:((∑ x∈S₀,ord x middle:ℤ)-(∑ x∈S₀,ord x nd:ℤ):ℤ)=(D.gj 1).natDegree-(2097152:ℤ):=by
   have nddeg:=ucP.udu
   have nn:Ndom≠0:=by intro z;rw[z,natDegree_zero] at nddeg;omega
   unfold middle nd
   rw[uATW input.bn S₀ (by dsimp only[S₀,middle];intro x hx;simp only [Finset.mem_union,hx,true_or,or_true]),
     uATW nn S₀ (by dsimp only[S₀,nd];intro x hx;simp only [Finset.mem_union,hx,true_or,or_true]),nddeg]
   rfl
 have feeq:(((∑ x∈S₀,ord x middle:ℤ)-(∑ x∈S₀,ord x nd:ℤ):ℤ):ℚ)=terminalCoordinates A B r 9:=by rw[fee];rfl
 have ac:=account data input 5 J e Jn en gPow dPow df₂ S₀ (Finset.subset_union_left.trans le)
 have dn:=log_sum f fn df S₀ (Finset.subset_union_right.trans le)
 have ts:=uATW tn S₀ (by dsimp only[S₀];intro x hx;simp only [Finset.mem_union,hx,true_or,or_true])
 have cs:=uATW cn S₀ (by dsimp only[S₀];intro x hx;simp only [Finset.mem_union,hx,true_or,or_true])
 have ps:=uATW pn S₀ (by dsimp only[S₀];intro x hx;simp only [Finset.mem_union,hx,true_or,or_true])
 have hc:terminalSupport y₀⊆S₀:=by
   apply Finset.Subset.trans _ le
   apply Finset.Subset.trans _ Finset.subset_union_left
   intro x hx
   dsimp only[basicSites]
   dsimp only[y₀] at hx
   simp[hx]
 have zsum:=uATW B.den_ne S₀ (by dsimp only[S₀,den];intro x hx;simp only [Finset.mem_union,hx,true_or,or_true])
 have rr:(((∑ x∈S₀,ord x den):ℤ):ℚ)=(terminalCoordinates A B r 18-terminalCoordinates A B r 19)/2:=by
   unfold den
   rw[zsum]
   push_cast
   exact uqq
 have hi:((∑x∈S₀,ord x δ:ℤ):ℚ)≤2229*(8+yDegree (terminalCoordinates A B r)/128+
     (terminalCoordinates A B r 18-terminalCoordinates A B r 19)/32):=by
   have cl:terminalSupport δ⊆S₀:=by dsimp only[S₀];intro x hx;simp[hx]
   rw[ucW δ S₀ cl]
   have ye:=ac.ie
   rw[ucW y₀ S₀ hc] at ye
   rw[ucW den S₀ (by dsimp only[S₀];intro x hx;simp[hx])] at rr
   have hh:=Int.cast_le (R:=ℚ).mpr de
   push_cast at hh rr
   dsimp only[den] at rr
   dsimp only[y₀] at ye
   linarith only[hh,ye,rr]
 have hi1:((∑x∈S₀,ord x δ₁:ℤ):ℚ)≤(8+yDegree (terminalCoordinates A B r)/128+
     (terminalCoordinates A B r 18-terminalCoordinates A B r 19)/32):=by
   have cl:terminalSupport δ₁⊆S₀:=by dsimp only[S₀];intro x hx;simp[hx]
   rw[ucW δ₁ S₀ cl]
   have ye:=ac.ie
   rw[ucW y₀ S₀ hc] at ye
   rw[ucW den S₀ (by dsimp only[S₀];intro x hx;simp[hx])] at rr
   have hh:=Int.cast_le (R:=ℚ).mpr de1
   push_cast at hh rr
   dsimp only[den] at rr
   dsimp only[y₀] at ye
   linarith only[hh,ye,rr]
 have hi2:(∑x∈S₀,ord x δ₂:ℤ)≤0:=by
   rw[ucW δ₂ S₀ (by dsimp only[S₀];intro x hx;simp[hx])]
   exact de2
 have hχ:((∑x∈S₀,ord x χ:ℤ):ℚ)≤terminalCoordinates A B r 16-
    (terminalCoordinates A B r 17-terminalCoordinates A B r 19)/2-1:=by
   rw[ucW χ S₀ (by dsimp only[S₀];intro x hx;simp[hx])]
   have bound:=ujh _ bc
   have nd:=plane_ne A.layer.den_ne
   have nc:A.terminalCross B≠0:=right_ne_zero_of_mul data.den_ne
   have deg:2*spatialDegree (ext (A.terminalD B))=spatialDegree A.P+spatialDegree B.next:=
    (utx data input.bn input.qn input.q2 input.width).2.2.2.2
   rw[uec _ _ data.den_ne,NativeAlphaData.terminalD,uc8 B.next_ne nc] at deg
   conv_rhs at bound =>
    rw[uuL,uec _ _ (div_ne_zero nd nc),ufz nd nc,spatialDegree_algebraMap]
   have d₁:=congrArg (fun i:ℤ => (i:ℚ)) deg
   have d₂:=(Int.cast_le (R:=ℚ)).mpr bound
   push_cast at d₁ d₂
   change (spatialDegree (rationalDerivative (uuL A B)):ℚ)≤ (A.layer.den.natDegree:ℤ)-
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
    let i:=ucY D x
    let b:=uem D x
    let v:=udQ D x
    let d:=ord x (rationalDerivative f/f)
    1676*ord x (ext (planeMap cut))+985*ord x (ext (planeMap pole))-24*ord x (ext (planeMap root))≤522*k+463*r-140*e-169*w-422*g+1219*i-1198*v+322*d+264*ord x χ+ord x δ ∧
    0≤201*k+86*r-85*e-68*w-101*g+d+389*i-13*b-573*v+78*ord x χ+ord x δ+88*upo A B x ∧
    0≤341*k+661*r-520*e-325*w-241*g+141*d+948*i-1211*v+141*ord x χ+ord x δ-129*ord x den ∧
    0≤54*k+19*r-19*e-16*w-27*g+108*i-38*b-108*v+19*ord x χ+174*ord x δ₁+19*upo A B x-12*ord x den+27*ord x δ₂ ∧
    0≤7*k+14*r-7*e-16*w-6*g+32*i+22*b-32*v+7*d+5*(ord x χ)+196*(ord x δ₁)+13*(ord x den)+6*(ord x (ext (planeMap cut)))-4*(ord x (ext (planeMap pole)))-10*(ord x (ext (planeMap root)))+13*(2*r-(ord x middle-ord x nd)):=by
   obtain ⟨kind,site⟩:=ujT D input.cap x
   obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
     input.Tn input.norm input.width input.cap input.primitive x site
   obtain ⟨_,ai,av⟩:=site.site_values
   have ft:=hp x
   have node:=(uAXn data input x (hw x)).node
   have mid:=uqy data input x ft
   rw[ai,av] at ft mid
   rw[ai] at node
   dsimp only
   rw[ai,av]
   have bz:kind=.zero → uem D x=0:=by
    intro eq
    have st:TerminalSiteAt D x .zero:=eq ▸ site
    exact up1 st
   have nn:0≤ord x (ext (planeMap cut)):=by
    rw[ucj];exact Int.natCast_nonneg _
   have st:=sites x
   have parts:=uAu9 data x J e gPow dPow df hf pr dlog
   have chi0: (data.pointNumbers x m).crossPolynomial=0 → 0≤ord x χ:=by
    intro z
    have nd:=plane_ne A.layer.den_ne
    have nc:A.terminalCross B≠0:=right_ne_zero_of_mul data.den_ne
    have o:0≤ord x (uuL A B):=by
      rw[uuL,map_div₀,ord_div x (extend_ne nd) (extend_ne nc)]
      change _≤_-(data.pointNumbers x m).crossPolynomial
      rw[z,sub_zero,ucj];positivity
    have h:=ugV x (Z5.nz bc) bc
    unfold χ
    clear * - h o
    omega
   have pm:=moved data x m kind site pr
   have eq:=parts.2 bc
   have strong:=uAk2 data x df hf pr
   have cost:=uCEQ (χ:=ord x χ) (d:=ord x δ) (u:=ord x f) (n:=ord x (f+1))
     (D:=ord x (rationalDerivative f/f)) pr pm ft bz nn st.1
     st.2.1 node mid strong st.2.2.1 st.2.2.2 eq chi0
   have src:=uDbW (hp x) (u26 data input x)
   rw [ai,av] at src
   have mb:=pr.middle_lower
   have an:0≤(data.pointNumbers x m).leading:=ft.an
   have stg:=strong 0 (by clear * - an;omega) (by clear * - mb;omega)
   simp only [mul_zero,add_zero] at stg
   have extra:=uCD4 (χ:=ord x χ) (d:=ord x δ) (u:=ord x f) (n:=ord x (f+1))
     (D:=ord x (rationalDerivative f/f)) ft st.1 st.2.1 node (uAkI pr) src mid stg st.2.2.1 st.2.2.2 eq
   have extra75:=uCD4_75 (χ:=ord x χ) (d₁:=ord x δ₁) (d₂:=ord x δ₂) (u:=ord x f) (n:=ord x (f+1))
     (D:=ord x (rationalDerivative f/f)) ft st.1 st.2.1 node (uAkI pr) src mid stg (sites75 x).2.2.1 (sites75 x).2.2.2.1 (sites75 x).2.2.2.2 eq
   have eq75:=(uAu9_75 data x J e gPow dPow df hf pr dlog).2 bc
   have co75:=uCEQ75 (χ:=ord x χ) (d₁:=ord x δ₁) (d₂:=ord x δ₂) (u:=ord x f) (n:=ord x (f+1))
     (D:=ord x (rationalDerivative f/f)) pr pm ft bz nn st.1 st.2.1 node (uAkI pr) src mid strong
     (sites75 x).2.2.1 (sites75 x).2.2.2.1 (sites75 x).2.2.2.2 eq75 chi0 ft.lo
   refine ⟨cost,?_⟩
   unfold upo
   rw [ai,av]
   refine ⟨extra.1,extra.2,extra75,?_⟩
   simpa only [NativeAlphaData.TerminalData.pointNumbers, NativeAlphaData.terminalY, den, middle, nd, sub_eq_add_neg, neg_mul] using co75
 have pay:=Finset.sum_le_sum (s:=S₀) (fun x _ => (pt x).1)
 have pa:=Finset.sum_le_sum (s:=S₀) (fun x _ => (pt x).2.1)
 have pb:=Finset.sum_le_sum (s:=S₀) (fun x _ => (pt x).2.2.1)
 have pc:=Finset.sum_le_sum (s:=S₀) (fun x _ => (pt x).2.2.2.1)
 have pd:=Finset.sum_le_sum (s:=S₀) (fun x _ => (pt x).2.2.2.2)
 have sg:terminalSupport (ext (planeMap (A.secondG B)))⊆S₀:=by
   intro x hx
   apply le
   simp only [S,basicSites,Finset.mem_union,hx,true_or]
 simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,ts,cs,ps] at pay pa pb pc pd
 rw[uACI A B S₀ sg] at pa pc
 exact ⟨uCEA ac dn pay hi hχ pd hi1 hi2 rr feeq,uCD3 ac dn pa pb pc hi1 hi2 hi hχ rfl rr⟩
end ProximityPrize.SubmissionBinaryLower.T60
