import ProximityPrize.SubmissionBinaryLower.FlatLocal75x1
import ProximityPrize.SubmissionBinaryLower.FlatSite75x1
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
private theorem a7 {v:K[X]} (vn:v≠0) (S:Finset L)
  (hv:YKJ (ext (planeMap v))⊆S) :
  (∑ x∈S,ord x (ext (planeMap v)))=(v.natDegree:ℤ):=by
 have nz:planeMap v≠0:=fun he =>
  vn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using he))
 rw[ucW _ S hv,uec _ _ nz,spatialDegree_algebraMap]
private theorem a8 {j l:ℕ} {i b v k r e w g a z u n d:ℤ}
  (ft:Frame j l i b v k r e w g a z u n d)
  (src:g=0->(i=1\/v=1)->e=0) :
  g=0->e=1->i+v=0:=by
 obtain ⟨ii,_,_,vn,iv,_⟩:=ft.st
 intro g0 he
 have o:=src g0
 clear * - o ii vn iv he
 omega
set_option maxHeartbeats 15500000 in
theorem KdR (data:A.TerminalData B r) (input:NativeInputs A r)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^5)) (dPow:B.den=e^(2^5))
  (df₂:(J*e).derivative≠0)
  (f:EL) (df:xmE f≠0) (hf:rho data=f^(2^0))
  (cut pole root:K[X]) (tn:root≠0) (cn:cut≠0) (pn:pole≠0)
  (moved:∀ data:A.TerminalData B r,um0 data cut pole root)
  (h3:Z5.kXk (ext (A.terminalY B)) f)
  (dlog:xmE (ext (planeMap (D.gj 1)/planeMap Ndom)*ext data.direction)=0)
  (bc:xmE (uuL A B)≠0)
  : kVq (yR2 A B r) cut.natDegree pole.natDegree root.natDegree/\kVs (yR2 A B r):=by
 let y₀:=ext (A.terminalY B)
 let S:=kFT A B ∪ YKJ (xmE f/f)
 have hp:=at_frame data input 5 0 (by decide) (.inr (by decide)) J e Jn en gPow dPow f df hf
 have fn:=Z5.nz df
 obtain ⟨δ,de,sites⟩:=Kcy data input J e Jn en gPow dPow df₂ f df hf h3
 let χ:=xmE (uuL A B)
 let den:=ext (planeMap B.den)
 let g₀:=ext (planeMap (A.secondG B))
 let l:=ext (planeMap (D.gj 1)/planeMap Ndom)
 let v₀:=l*ext data.direction
 let J₃:=J^4
 let e₃:=e^4
 have gp:A.secondG B=J₃^(2^3):=by rw[gPow];unfold J₃;rw[←pow_mul];rfl
 have dp:B.den=e₃^(2^3):=by rw[dPow];unfold e₃;rw[←pow_mul];rfl
 obtain ⟨δ1,ak,a9⟩:=K5l data input J e Jn en gPow dPow df₂ f df hf h3
 let S₀:=S ∪ YKJ l ∪ YKJ δ1 ∪ YKJ δ ∪ YKJ χ ∪ YKJ den ∪
   YKJ (ext (planeMap root)) ∪ YKJ (ext (planeMap cut)) ∪
   YKJ (ext (planeMap pole))
 have le:S⊆S₀:=by dsimp only[S₀];intro x hx;simp[hx]
 have ac:=account data input 5 J e Jn en gPow dPow df₂ S₀ (Finset.subset_union_left.trans le)
 have dn:=log_sum f fn df S₀ (Finset.subset_union_right.trans le)
 have ts:=a7 tn S₀ (by dsimp only[S₀];intro x hx;simp only [Finset.mem_union,hx,true_or,or_true])
 have cs:=a7 cn S₀ (by dsimp only[S₀];intro x hx;simp only [Finset.mem_union,hx,true_or,or_true])
 have ps:=a7 pn S₀ (by dsimp only[S₀];intro x hx;simp only [Finset.mem_union,hx,true_or,or_true])
 have hc:YKJ y₀⊆S₀:=by
   apply Finset.Subset.trans _ le
   apply Finset.Subset.trans _ Finset.subset_union_left
   intro x hx
   dsimp only[kFT]
   dsimp only[y₀] at hx
   simp[hx]
 have zsum:=a7 B.den_ne S₀ (by dsimp only[S₀,den];intro x hx;simp only [Finset.mem_union,hx,true_or,or_true])
 have rr:(((∑ x∈S₀,ord x den):ℤ):ℚ)=(yR2 A B r 18-yR2 A B r 19)/2:=by
   unfold den
   rw[zsum]
   push_cast
   exact uqq
 have hi:((∑x∈S₀,ord x δ:ℤ):ℚ)<=2229*(8+xKB (yR2 A B r)/128+
     (yR2 A B r 18-yR2 A B r 19)/32):=by
   have cl:YKJ δ⊆S₀:=by dsimp only[S₀];intro x hx;simp[hx]
   rw[ucW δ S₀ cl]
   have ye:=ac.ie
   rw[ucW y₀ S₀ hc] at ye
   rw[ucW den S₀ (by dsimp only[S₀];intro x hx;simp[hx])] at rr
   have hh:=Int.cast_le (R:=ℚ).mpr de
   push_cast at hh rr
   dsimp only[den] at rr
   dsimp only[y₀] at ye
   linarith only[hh,ye,rr]
 have lc:YKJ l⊆S₀:=by dsimp only[S₀];intro x hx;simp[hx]
 have nddeg:=ucP.udu
 have nn:Ndom≠0:=by intro z;rw[z,natDegree_zero] at nddeg;omega
 have nz:=plane_ne input.bn
 have nn':=plane_ne nn
 have ql:((∑x∈S₀,ord x l:ℤ):ℚ)=yR2 A B r 9:=by
  rw[ucW l S₀ lc]
  unfold l
  rw[uec _ _ (div_ne_zero nz nn'),ufz nz nn',
     spatialDegree_algebraMap,spatialDegree_algebraMap,nddeg]
  rfl
 have aj:((∑x∈S₀,ord x δ1:ℤ):ℚ)<=2000000006*(8+xKB (yR2 A B r)/128+
     (yR2 A B r 18-yR2 A B r 19)/32):=by
   have cl:YKJ δ1⊆S₀:=by dsimp only[S₀];intro x hx;simp[hx]
   rw[ucW δ1 S₀ cl]
   have ye:=ac.ie
   rw[ucW y₀ S₀ hc] at ye
   rw[ucW den S₀ (by dsimp only[S₀];intro x hx;simp[hx])] at rr
   have hh:=Int.cast_le (R:=ℚ).mpr ak
   push_cast at hh rr
   dsimp only[den] at rr
   dsimp only[y₀] at ye
   linarith only[hh,ye,rr]
 have hχ:((∑x∈S₀,ord x χ:ℤ):ℚ)<=yR2 A B r 16-
    (yR2 A B r 17-yR2 A B r 19)/2-1:=by
   rw[ucW χ S₀ (by dsimp only[S₀];intro x hx;simp[hx])]
   have bound:=ujh _ bc
   have nd:=plane_ne A.layer.den_ne
   have nc:A.terminalCross B≠0:=right_ne_zero_of_mul data.den_ne
   have deg:2*xdc (ext (A.terminalD B))=xdc A.P+xdc B.next:=
    (utx data input.bn input.qn input.q2 input.width).2.2.2.2
   rw[uec _ _ data.den_ne,NativeAlphaData.terminalD,uc8 B.next_ne nc] at deg
   conv_rhs at bound =>
    rw[uuL,uec _ _ (div_ne_zero nd nc),ufz nd nc,spatialDegree_algebraMap]
   have d₁:=congrArg (fun i:ℤ => (i:ℚ)) deg
   have d₂:=(Int.cast_le (R:=ℚ)).mpr bound
   push_cast at d₁ d₂
   change (xdc (xmE (uuL A B)):ℚ)<=(A.layer.den.natDegree:ℤ)-
    ((xdc A.P:ℚ)-(xdc B.next:ℚ))/2-1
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
    let d:=ord x (xmE f/f)
    1676*ord x (ext (planeMap cut))+985*ord x (ext (planeMap pole))-24*ord x (ext (planeMap root))<=522*k+463*r-140*e-169*w-422*g+1219*i-1198*v+322*d+264*ord x χ+ord x δ /\
    0<=809454602*k+998546518*r-391092186*e-495224246*w-442812146*g+76169708*d+2000000006*i-36604998*b-1869678182*v+ord x δ1-265642296*ord x l:=by
   obtain ⟨kind,site⟩:=ujT D input.cap x
   obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
     input.Tn input.norm input.width input.cap input.primitive x site
   obtain ⟨_,ai,av⟩:=site.site_values
   have ft:=hp x
   have node:=(K6a data input x (hw x)).node
   have mid:=uqy data input x ft
   rw[ai,av] at ft mid
   rw[ai] at node
   dsimp only
   rw[ai,av]
   have bz:kind=.zero->uem D x=0:=by
    intro eq
    have st:TerminalSiteAt D x .zero:=eq ▸ site
    exact up1 st
   have nn:0<=ord x (ext (planeMap cut)):=by
    rw[ucj];exact Int.natCast_nonneg _
   have st:=sites x
   have parts:=K5y data x J e gPow dPow df hf pr dlog
   have ab: (data.pointNumbers x m).crossPolynomial=0->0<=ord x χ:=by
    intro z
    have nd:=plane_ne A.layer.den_ne
    have nc:A.terminalCross B≠0:=right_ne_zero_of_mul data.den_ne
    have o:0<=ord x (uuL A B):=by
      rw[uuL,map_div₀,ord_div x (extend_ne nd) (extend_ne nc)]
      change _<=_-(data.pointNumbers x m).crossPolynomial
      rw[z,sub_zero,ucj];positivity
    have h:=ugV x (Z5.nz bc) bc
    unfold χ
    clear * - h o
    omega
   have pm:=moved data x m kind site pr
   have eq:=parts.2 bc
   have strong:=kWd data x df hf pr
   have cost:=KdS (χ:=ord x χ) (d:=ord x δ) (u:=ord x f) (n:=ord x (f+1))
     (D:=ord x (xmE f/f)) pr pm ft bz nn st.1
     st.2.1 node mid strong st.2.2.1 st.2.2.2 eq ab
   have src:=a8 (hp x) (u26 data input x)
   rw [ai,av] at src
   have mb:=pr.middle_lower
   have an:0<=(data.pointNumbers x m).leading:=ft.an
   have stg:=strong 0 (by clear * - an;omega) (by clear * - mb;omega)
   simp only [mul_zero,add_zero] at stg
   let N:=data.pointNumbers x m
   have me:ord x l=N.middle:=u38 data input x m
   have par:(N.middle-(N.secondNumerator-N.firstDirection))%2=0:=by
    have vv:v₀≠0:=mul_ne_zero (extend_ne (div_ne_zero nz nn')) (extend_ne data.direction_ne)
    obtain ⟨y,hy⟩:=(uh9 v₀).mp dlog
    have ny₀:y≠0:=by intro e;apply vv;rw[hy,e];simp
    have mo:ord x v₀=N.middle+(N.firstDirection-N.secondNumerator):=by
     unfold v₀
     rw[ord_mul x (extend_ne (div_ne_zero nz nn')) (extend_ne data.direction_ne),me,kRN data x m]
    rw[hy,ord_pow x ny₀,Nat.cast_ofNat] at mo
    omega
   have fee:=(kRO data x J₃ e₃ gp dp df hf pr dlog).2 bc
   have shape:N.middle=2*(2*N.terminalDenominator+N.finalSource)-4*N.crossPolynomial+N.initialSource-N.leading/\
     -kind.lowAllowance<=N.middle/\(N.middle-(N.secondNumerator-N.firstDirection))%2=0:=by
    refine ⟨?_,pr.middle_lower,par⟩
    change TerminalPointRows kind N at pr
    linear_combination pr.first_factor+2*pr.second_factor - 4*pr.D_eq
   have three:kind.threeCredit=1->N.leading=1/\2<=N.middle:=by
    intro h
    have k:kind=.three:=by cases kind<;>simp_all only[TerminalSiteKind.threeCredit]<;>omega
    exact ⟨pr.three_leading k,pr.three_middle k⟩
   refine ⟨cost,?_⟩
   ·have loc:=K5k (χ:=ord x χ) (d:=ord x δ1) (u:=ord x f) (n:=ord x (f+1))
      (D:=ord x (xmE f/f)) ft st.1 st.2.1 node (kZT pr) src mid stg
      (a9 x).2.2.1 (a9 x).2.2.2 fee shape three
    rw[me]
    exact loc
 have pay:=Finset.sum_le_sum (s:=S₀) (fun x _ => (pt x).1)
 have qb:=Finset.sum_le_sum (s:=S₀) (fun x _ => (pt x).2)
 simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,ts,cs,ps] at pay qb
 exact ⟨kVu ac dn pay hi hχ,kVh ac dn qb aj ql⟩
end ProximityPrize.SubmissionBinaryLower.T60
