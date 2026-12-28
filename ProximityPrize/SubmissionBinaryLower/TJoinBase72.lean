import ProximityPrize.SubmissionBinaryLower.P8Pay74x0
import ProximityPrize.SubmissionBinaryLower.P8Small74
import ProximityPrize.SubmissionBinaryLower.TSpill73
import ProximityPrize.SubmissionBinaryLower.TDich60
import ProximityPrize.SubmissionBinaryLower.ExtraLong74
import ProximityPrize.SubmissionBinaryLower.TOneMove73
import ProximityPrize.SubmissionBinaryLower.F3PayNo73
import ProximityPrize.SubmissionBinaryLower.F3PayYes73
import ProximityPrize.SubmissionBinaryLower.TLocalF2Nosingle73
import ProximityPrize.SubmissionBinaryLower.PureAt72
import ProximityPrize.SubmissionBinaryLower.MarkAt71
import ProximityPrize.SubmissionBinaryLower.TAsymJet70
import ProximityPrize.SubmissionBinaryLower.TU3lo70
import ProximityPrize.SubmissionBinaryLower.RatioStep70
import ProximityPrize.SubmissionBinaryLower.RatioPoint69
import ProximityPrize.SubmissionBinaryLower.Bypass69
import ProximityPrize.SubmissionBinaryLower.TMoveAt69
import ProximityPrize.SubmissionBinaryLower.AuxCaps70
import ProximityPrize.SubmissionBinaryLower.TLongCaps68
import ProximityPrize.SubmissionBinaryLower.TLongWide69
import ProximityPrize.SubmissionBinaryLower.TLongDeep69
import ProximityPrize.SubmissionBinaryLower.Mid72
import ProximityPrize.SubmissionBinaryLower.TZHLast70
import ProximityPrize.SubmissionBinaryLower.TMiddle69
import ProximityPrize.SubmissionBinaryLower.ThinSite69
import ProximityPrize.SubmissionBinaryLower.TZH4New66
import ProximityPrize.SubmissionBinaryLower.TZ5Log67
import ProximityPrize.SubmissionBinaryLower.JointPair69
import ProximityPrize.SubmissionBinaryLower.TU3hi70
import ProximityPrize.SubmissionBinaryLower.TLocalThin369
import ProximityPrize.SubmissionBinaryLower.EvenCuts47
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
variable {i b v k r e w g a d u z n y c:ℤ}
section
lemma kFZ (st:Site i b v k r e w) (an:0<=a) (cn:0<=c) (td8:(k-r+w)%8=0) (wi:w<=r+i) :
  0<=3*k+10*r-5*e-8*w+4*c+13*i+3*b-15*v+1*(a-a%2):=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 first|omega|grind -ring
lemma kGa (st:Site i b v k r e w) (an:0<=a) (g8:8<=g) (dv8:g%8=0) (cd8:c=g-g%16)
  (td8:(k-r+w)%8=0) (wm:w=2*g+a-r) (wv:w<=2*r+i-4*v) (wp:5*w<=4*g+4*r-2*e+5*i+2) :
  0<=3*k+10*r-5*e-8*w+4*c+13*i+3*b-15*v+1*(a-a%2):=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have ere:e<=r:=by omega
 have ia:i<=1:=by omega
 have ex0:0<=a-a%2:=by omega
 have ex1:8<=g:=by omega
 have ex2:g%16<=8:=by omega
 by_contra! bad
 by_cases bc0:(k-r+w)/8<=1
 ·by_cases aW:(r-e)/2<=2<;>omega
 have aW:(g)/16<=0:=by omega
 have bc2:3<=(r-e)/2:=by omega
 by_cases bc3:v<=0
 ·by_cases bc4:k<=10<;>omega
 by_cases bc4:r<=8<;>omega
end
section
end
section
lemma jJV (st:Site i b v k r e w) (an:0<=a) (gn:0<=g)
  (cg:c=g-g%2\/(c=g-g%4/\g%2=0)) (wi:w<=r+i) :
  0<=21*k+39*r-15*e-40*w+20*c+100*i-11*b-42*v+8*(a-a%2):=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 grind -ring
lemma jJW (st:Site i b v k r e w) (an:0<=a) (gn:0<=g)
  (cg:c=g-g%2\/(c=g-g%4/\g%2=0)) (wm:w=2*g+a-r) (wc:w<=2*r+i)
  (wp:5*w<=4*g+4*r-2*e+5*i+2) :
  0<=21*k+39*r-15*e-40*w+20*c+100*i-11*b-42*v+8*(a-a%2):=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have re:e<=r:=by omega
 have ia:i<=1:=by omega
 have az:0<=a-a%2:=by omega
 have cut:g=0\/g=1\/g=2\/g=3\/g=4\/g=5\/g=6\/7<=g:=by omega
 rcases cut with rfl|rfl|rfl|rfl|rfl|rfl|rfl|large<;>first|omega|grind -ring
end
section
lemma jJe (st:Site i b v k r e w) (an:0<=a) (gn:0<=g) (c4:c=g-g%8) (wi:w<=r+i) :
  0<=43*k+42*r-18*e-56*w+27*c+100*i-86*v+8*(a-a%2):=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have re:e<=r:=by omega
 have ia:i<=1:=by omega
 have az:0<=a-a%2:=by omega
 have cn:0<=c:=by omega
 grind -ring
lemma jJT (st:Site i b v k r e w) (an:0<=a) (gn:0<=g) (c4:c=g-g%8) (dv4:g%4=0)
  (ev:(k-r+w)%2=0) (wm:w=2*g+a-r) (wc:w<=2*r+i) (wp:5*w<=4*g+4*r-2*e+5*i+2) :
  0<=43*k+42*r-18*e-56*w+27*c+100*i-86*v+8*(a-a%2):=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have ere:e<=r:=by omega
 have ia:i<=1:=by omega
 have ex0:0<=a-a%2:=by omega
 have ex1:0<=c:=by omega
 have ex2:g%8<=4:=by omega
 by_contra! bad
 by_cases bc0:(r-e)/2<=0
 ·have bf:(g)/4<=0:=by omega
  by_cases bc2:e<=0<;>omega
 by_cases bf:r<=2
 ·by_cases bc2:(g)/4<=0<;>omega
 by_cases bc2:(g)/8<=0
 ·by_cases be:(k-r+w)/2<=2
  ·have b7:1<=(g)/4:=by omega
   by_cases aZ:i<=0
   ·have aW:2<=(r-e)/2:=by omega
    have aX:3<=k:=by omega
    by_cases aY:v<=0<;>omega
   have aW:k<=1:=by omega
   by_cases aX:(k-r+w)/2<=1<;>omega
  by_cases b7:w<=5
  ·have aZ:1<=v:=by omega
   have aW:5<=k:=by omega
   have aX:(k-r+w)/2<=3:=by omega
   by_cases aY:(r-e)/2<=1<;>omega
  by_cases aZ:i<=0
  ·have aW:2<=(r-e)/2:=by omega
   have aX:2<=3*r-2*g-a:=by omega
   by_cases aY:r<=4
   ·have b9:1<=(a)/2:=by omega
    have a_:(k-r+w)/2<=3:=by omega
    by_cases ba:v<=0<;>omega
   have b9:2<=(a)/2:=by omega
   have a_:3<=3*r-2*g-a:=by omega
   have ba:(r-e)/2<=2:=by omega
   have bc12:k<=5:=by omega
   by_cases bc13:v<=0<;>omega
  have aW:1<=(a)/2:=by omega
  by_cases aX:(r-e)/2<=1
  ·by_cases aY:w<=6<;>omega
  have aY:3<=k:=by omega
  by_cases b9:(k-r+w)/2<=3<;>omega
 have be:4<=(r-e)/2:=by omega
 have b7:9<=r:=by omega
 by_cases aZ:(g)/8<=1<;>omega
end
end ProximityPrize.SubmissionBinaryLower.T60
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
section
section
open ube
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
private def a7:TerminalSiteKind-> ℤ
 | .one => 1
 | _ => 0
private def a8:TerminalSiteKind-> ℤ
 | .exception => 1
 | _ => 0
private theorem ab {kind:TerminalSiteKind} {x:L} (atSite:TerminalSiteAt D x kind) :
 uem D x=a7 kind/\u5m (kGO D) x=a8 kind:=by
 have rep:uem D x=u5m (fun i=>D.k i=1) x:=by
  have e:x∈ui8 D ↔ x∈uwH (fun i=>D.k i=1):=by
   unfold ui8 uwH
   simp only[Finset.mem_map,Finset.mem_filter]
   constructor
   ·rintro ⟨i,hi,ix⟩;exact ⟨i,hi,ix⟩
   ·rintro ⟨i,hi,ix⟩;exact ⟨i,hi,ix⟩
  simp only[uem,u5m,e]
 rw [rep]
 cases atSite with
 | exterior away => rw[kGS _ _ away,kGS _ _ away];exact ⟨rfl,rfl⟩
 | high i h two reg => rw[kGP _ _ _ h,kGP _ _ _ h];simp [two,reg,a7,a8]
 | exception i h exc => rw[kGP _ _ _ h,kGP _ _ _ h];simp [exc.1,exc,a7,a8]
 | one i h val => rw[kGP _ _ _ h,kGP _ _ _ h];simp [val,kGO,a7,a8]
 | zero i h val => rw[kGP _ _ _ h,kGP _ _ _ h];simp [val,kGO,a7,a8]
 | three i h val => rw[kGP _ _ _ h,kGP _ _ _ h];simp [val,kGO,a7,a8]
theorem small_at (data:A.TerminalData B r) (input:NativeInputs A r)
  (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (x:L) :
  let i:=ucY D x
  let b:=uem D x
  let v:=udQ D x
  let k:=ord x (ext A.terminalK)
  let r₀:=2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B))
  let e₀:=ord x (ext (A.terminalY B))
  let g:=ord x (ext (planeMap (A.secondG B)))
  let w:=g-ord x (ext R)
  let a:=ord x (ext (planeMap (D.gj 2)))
  let c:=uf0 j J x
  let mid:=ord x (ext (planeMap (D.gj 1)))-ord x (ext (planeMap Ndom))
  (j=0->0<=613*r₀-512*e₀-700*w+44*(a-a%2)+788*c+1000*i+184*b-1000*v+300*mid)/\
  (j=1->0<=154*k+491*r₀-237*e₀-418*w+54*(a-a%2)+191*c+1000*i-154*b-783*v+21*a)/\
  (j=2->(∃ f:EL,rho data=f^2)->0<=43*k+42*r₀-18*e₀-56*w+27*c+100*i-86*v+8*(a-a%2)):=by
 obtain ⟨kind,atSite⟩:=ujT D input.cap x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.cap input.primitive x atSite
 obtain ⟨_,ai,av⟩:=atSite.site_values
 let n:=data.pointNumbers x m
 change TerminalPointRows kind n at pr
 have st:=u6G data input atSite pr
 have aW:=uk9 j J Jn x
 dsimp only at aW
 rw[←gPow] at aW
 let c:=uf0 j J x
 let g:=n.secondNumerator
 let H:=((2^j:ℕ):ℤ)
 have dg:g%H=0:=aW.2.1
 have cg:c=H*(g/H-g/H%2):=aW.2.2.1
 dsimp only
 rw[ai,av]
 let i:=kind.lowAllowance
 let r:=2*n.terminalDenominator+n.finalSource
 let w:=n.secondNumerator-n.firstDirection
 have hr:=(uod pr).1
 have loss:n.shiftedLoss=2*w-r:=by
  have:=pr.loss
  have ph:=pr.phi_eq
  dsimp only[r,w];clear * - hr this ph;omega
 have cases:w<=r+i\/(w=2*n.secondNumerator+n.leading-r/\w<=2*r+i/\
   5*w<=4*n.secondNumerator+4*r-2*n.finalSource+5*i+2):=by
  by_cases hw:w<=r+i
  ·exact Or.inl hw
  right
  have gp:0< n.secondNumerator:=by
   by_contra! h
   have hh:=pr.second_numerator_nonneg
   have:=(ul6 pr (by clear * - h hh;omega)).2.2.2.1
   dsimp only[r,w,i] at hw;clear * - this hw;omega
  have cl:n.crossPolynomial< n.secondNumerator:=by
   by_contra! h
   have aux:=(unb pr gp h).2.2
   have:=st.ii
   dsimp only[r,w,i] at hw;clear * - hw this aux;omega
  obtain ⟨gc,qc,rg,_,_⟩:=ukb pr gp cl
  have sh:n.shiftedRoot=r-w:=by
   have:=pr.w_eq;have hh:=pr.phi_eq
   dsimp only[r,w];clear * - this hh gc hr;omega
  have equ:w=2*n.secondNumerator+n.leading-r:=by
   have hp:=pr.polar_eq
   have hh:=pr.polar_triangle
   have hq:=pr.shift_triangle
   have hk : -i<=n.determinantRoot:=st.k
   dsimp only[i,w,r] at hw sh ⊢;clear * - hp hh hq hk hw sh;omega
  have qi:0<=i/\i<=1:=by have:=st.ii;have hv:=st.vn;have hi:=st.iv;unfold i;omega
  have bound:w-i<=n.effectivePole:=by
   have hp:=pr.shift_cap
   dsimp only[r,w,i] at hw loss qi ⊢;clear * - hp qc hw qi loss rg;omega
  have lim:w<=2*r+i:=by
   have:=pr.effective_pole_cap
   unfold r at *;clear * - this bound qc;omega
  refine ⟨equ,lim,?_⟩
  have pay:=pr.middle_plane
  have b7:=pr.umD
  have hD:=pr.D_eq
  have a_:=pr.second_factor
  have aZ:=pr.middle_lower
  have hcap:=pr.effective_pole_cap
  have aX:4*n.middlePayment i<=2*r-n.effectivePole+2:=by
   unfold TerminalPointNumbers.middlePayment TerminalPointNumbers.halfPole
   dsimp only[i,r] at aZ ⊢
   clear * - hcap aZ qc;omega
  dsimp only[w,r,i] at pay aX bound ⊢
  clear * - pay b7 hD a_ aX bound gc;omega
 have an:=pr.leading_nonneg
 have gn:=pr.second_numerator_nonneg
 have smAux:
   (j=0->0<=613*r-512*n.finalSource-700*w+44*(n.leading-n.leading%2)+788*c+1000*i+184*uem D x-1000*kind.threeCredit+300*n.middle)/\
   (j=1->0<=154*n.determinantRoot+491*r-237*n.finalSource-418*w+54*(n.leading-n.leading%2)+191*c+1000*i-154*uem D x-783*kind.threeCredit+21*n.leading):=by
  have sr:=st.so
  have rn:=st.rn
  have kn:=st.k
  obtain ⟨ob,ex⟩:=ab atSite
  rw [ob] at sr
  rw [ob]
  dsimp only [r,w,i,g] at cases dg cg
  constructor
  ·intro hj
   subst j
   have keep:n.secondNumerator%1=0:=dg
   norm_num [H] at dg cg
   have eq:c=n.secondNumerator-n.secondNumerator%2:=by clear * - cg dg;omega
   rw [eq]
   cases kind
   ·exact Sm740exterior.row n pr keep sr rn kn cases
   ·exact Sm740high.row n pr keep sr rn kn cases
   ·exact Sm740exception.row n pr keep sr rn kn cases
   ·exact Sm740three.row n pr keep sr rn kn cases
   ·exact Sm740one.row n pr keep sr rn kn cases
   ·exact Sm740zero.row n pr keep sr rn kn cases
  ·intro hj
   subst j
   have keep:n.secondNumerator%2=0:=dg
   norm_num [H] at dg cg
   have eq:c=n.secondNumerator-n.secondNumerator%4:=by clear * - cg dg;omega
   rw [eq]
   cases kind
   ·have aux:=Sm741exterior.row n pr keep sr rn kn cases;have aa:=pr.leading_nonneg;clear * - aux aa;dsimp only [a7,TerminalSiteKind.lowAllowance,TerminalSiteKind.threeCredit,r,w,i];omega
   ·have aux:=Sm741high.row n pr keep sr rn kn cases;have aa:=pr.leading_nonneg;clear * - aux aa;dsimp only [a7,TerminalSiteKind.lowAllowance,TerminalSiteKind.threeCredit,r,w,i];omega
   ·have aux:=Sm741exception.row n pr keep sr rn kn cases;have aa:=pr.exception_leading rfl;clear * - aux aa;dsimp only [a7,TerminalSiteKind.lowAllowance,TerminalSiteKind.threeCredit,r,w,i];omega
   ·have aux:=Sm741three.row n pr keep sr rn kn cases;have aa:=pr.leading_nonneg;clear * - aux aa;dsimp only [a7,TerminalSiteKind.lowAllowance,TerminalSiteKind.threeCredit,r,w,i];omega
   ·have aux:=Sm741one.row n pr keep sr rn kn cases;have aa:=pr.leading_nonneg;clear * - aux aa;dsimp only [a7,TerminalSiteKind.lowAllowance,TerminalSiteKind.threeCredit,r,w,i];omega
   ·have aux:=Sm741zero.row n pr keep sr rn kn cases;have aa:=pr.leading_nonneg;clear * - aux aa;dsimp only [a7,TerminalSiteKind.lowAllowance,TerminalSiteKind.threeCredit,r,w,i];omega
 refine ⟨smAux.1,smAux.2,?_⟩
 ·intro hj sq
  obtain ⟨f,hf⟩:=sq
  subst j
  have lg:c=g-g%8:=by
   clear * - dg cg
   unfold H at cg dg
   norm_num at cg dg
   omega
  rcases cases with h|⟨wm,wc,wp⟩
  ·exact jJe st an gn lg h
  have ord:=rho_order data x m pr
  have fn:f≠0:=by intro z;apply rho_ne data;rw[hf,z,zero_pow (by decide)]
  rw[hf,ord_pow x fn] at ord
  have aY:=uk9 2 e en x
  dsimp only at aY
  rw[←dPow] at aY
  have dz:n.secondDenominator%4=0:=aY.2.1
  change (↑(2:ℕ):ℤ)*ubQ.ord x f=n.secondDenominator+n.determinantRoot-r+w at ord
  have ev:(n.determinantRoot-r+w)%2=0:=by clear * - dz ord;omega
  exact jJT st an gn lg dg ev wm wc wp
end
section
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
section
noncomputable def kFT (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q):Finset L:=
 let g:=ext (planeMap (A.secondG B))
 let rv:=ext R
 let k:=ext A.terminalK
 let d:=ext (A.terminalD B)
 let y:=ext (A.terminalY B)
 let lead:=ext (planeMap (D.gj 2))
 (((YKJ g ∪ YKJ rv) ∪ (YKJ k ∪ YKJ d)) ∪
  (YKJ y ∪ (uil D ∪ ui8 D))) ∪
  (YKJ lead ∪ ((D.gj 2).map (algebraMap K L)).roots.toFinset)
theorem account (data:A.TerminalData B r) (input:NativeInputs A r)
  (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (df₂:(J*e).derivative≠0) (sites:Finset L) (hs:kFT A B ⊆ sites) :
 let g:=ext (planeMap (A.secondG B))
 let rv:=ext R
 let k:=ext A.terminalK
 let d:=ext (A.terminalD B)
 let y:=ext (A.terminalY B)
 let lead:=ext (planeMap (D.gj 2))
 Account (yR2 A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ)
  (∑ x∈sites,ucY D x) (∑ x∈sites,uem D x)
  (∑ x∈sites,udQ D x) (∑ x∈sites,ord x k) (∑ x∈sites,ord x d)
  (∑ x∈sites,ord x y) (∑ x∈sites,ord x rv) (∑ x∈sites,ord x g)
  (∑ x∈sites,ord x lead) (∑ x∈sites,ord x lead%2) (∑ x∈sites,uf0 j J x):=by
 intro g rv k d y lead
 have us:(((YKJ g ∪ YKJ rv) ∪ (YKJ k ∪ YKJ d)) ∪
  (YKJ y ∪ (uil D ∪ ui8 D))) ∪
  (YKJ lead ∪ ((D.gj 2).map (algebraMap K L)).roots.toFinset) ⊆ sites:=hs
 have sg:YKJ g ⊆ sites:=by intro x hx;apply us;simp[hx]
 have sr:YKJ rv ⊆ sites:=by intro x hx;apply us;simp[hx]
 have sk:YKJ k ⊆ sites:=by intro x hx;apply us;simp[hx]
 have sd:YKJ d ⊆ sites:=by intro x hx;apply us;simp[hx]
 have sy:YKJ y ⊆ sites:=by intro x hx;apply us;simp[hx]
 have sv:uil D ⊆ sites:=by intro x hx;apply us;simp[hx]
 have sb:ui8 D ⊆ sites:=by intro x hx;apply us;simp[hx]
 have av:=umP D sites
 obtain ⟨hg,hk,hy,hr,hd⟩:=utx data input.bn input.qn input.q2 input.width
 change xdc g=_ at hg
 change 2*xdc k=_ at hk
 change xdc y=_ at hy
 change xdc rv=_ at hr
 change 2*xdc d=_ at hd
 have osum:(∑ x∈sites,ord x lead%2)=((uby.denominator (D.gj 2)).natDegree:ℤ):=by
  have cover:((D.gj 2).map (algebraMap K L)).roots.toFinset ⊆ sites:=by
   intro x hx;apply us;simp[hx]
  have he:=unq (algebraMap K L) (D.gj 2) D.ucc sites cover
  rw[he,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only[lead]
  rw[ucj]
  omega
 have asum:(∑ x∈sites,ord x lead)=((D.gj 2).natDegree:ℤ):=by
  have cover:YKJ lead⊆sites:=by intro x hx;apply us;simp[hx]
  have nz:planeMap (D.gj 2)≠0:=fun he =>
   D.ucc ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using he))
  rw[ucW lead sites cover]
  dsimp only[lead]
  rw[uec _ _ nz,spatialDegree_algebraMap]
 have ch:=u09 A B j J e Jn en df₂ gPow dPow sites
 have den:=uqq (A:=A) (B:=B) (r:=r)
 have yo:=umx (A:=A) (B:=B) (r:=r)
 have uo:=u5t (A:=A) (B:=B) (r:=r)
 rw[uo9 D input.cap sites sv,urE D sites sb,asum,osum,
  ucW k sites sk,ucW d sites sd,ucW y sites sy,
  ucW rv sites sr,ucW g sites sg,hg,hy,hr]
 constructor
 ·have av':=Int.cast_le (R:=ℚ).mpr av
  push_cast at av'
  simpa only [yR2,Nat.cast_add,Int.cast_natCast,Int.cast_sum] using av'
 ·simp[yR2]
 ·simp[yR2]
 ·have hk':=congrArg (fun a:ℤ => (a:ℚ)) hk
  push_cast at hk'
  exact hk'
 ·have hd':=congrArg (fun a:ℤ => (a:ℚ)) hd
  push_cast at hd' ⊢
  linarith only[yo,uo,hd']
 ·push_cast;exact yo
 ·rfl
 ·unfold x_B
  push_cast
  rw[den]
 ·rfl
 ·simp
 ·have hi:=Int.cast_le (R:=ℚ).mpr ch
  push_cast at hi ⊢
  linarith only[hi,den,yo]
end
section
theorem small_all (data:A.TerminalData B r) (input:NativeInputs A r)
  (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (df₂:(J*e).derivative≠0)
  (sm:j<=1\/(j=2/\∃ f:EL,rho data=f^2)):Bill (yR2 A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ):=by
 let middle:=ext (planeMap (D.gj 1))
 let nd:=ext (planeMap Ndom)
 let S:=(kFT A B ∪ uwH (kGO D)) ∪
    (YKJ middle ∪ YKJ nd)
 have ac:=account data input j J e Jn en gPow dPow df₂ S
   (Finset.subset_union_left.trans Finset.subset_union_left)
 have hp:=small_at data input j J e Jn en gPow dPow
 rcases sm with lo|⟨hj,sq⟩
 ·have aW:j=0\/j=1:=by omega
  rcases aW with hj|hj
  ·have fee:((∑ x∈S,(ord x middle-ord x nd):ℤ):ℚ)<=yR2 A B r 9:=by
    rw[Finset.sum_sub_distrib,ucW middle S (Finset.subset_union_left.trans Finset.subset_union_right),
      ucW nd S (Finset.subset_union_right.trans Finset.subset_union_right)]
    have nddeg:=ucP.udu
    have nn:Ndom≠0:=by intro z;rw[z,natDegree_zero] at nddeg;omega
    have nz:planeMap (D.gj 1)≠0:=fun he =>
     input.bn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using he))
    have nn':planeMap Ndom≠0:=fun he =>
     nn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using he))
    unfold middle nd
    rw[uec _ _ nz,uec _ _ nn',spatialDegree_algebraMap,spatialDegree_algebraMap,nddeg]
    exact le_rfl
   apply ac.sm0 fee
   have pay:=Finset.sum_le_sum (s:=S) (fun x _ => (hp x).1 hj)
   simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
   simp only [Finset.sum_sub_distrib]
   exact pay
  ·apply ac.sm1
   have pay:=Finset.sum_le_sum (s:=S) (fun x _ => (hp x).2.1 hj)
   simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
   exact pay
 ·apply ac.sp
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ => (hp x).2.2 hj sq)
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  exact pay
theorem log_sum (f:EL) (fn:f≠0) (df:xmE f≠0)
  (S:Finset L) (cover:YKJ (xmE f/f) ⊆ S) :
  (∑x∈S,ord x (xmE f/f))<=0:=by
 rw[ucW _ S cover]
 exact (utG fn df).trans (by decide)
theorem charge_at (j:ℕ) (jj:j=2\/j=3) (J:K[X]) (Jn:J≠0)
   (gPow:A.secondG B=J^(2^j)) (x:L) :
  let g:=ord x (ext (planeMap (A.secondG B)))
  uf0 j J x=g-g%(2*((2:ℤ)^j)):=by
 intro g
 have hp:=uk9 j J Jn x
 dsimp only at hp
 rw[←gPow] at hp
 have dg:g%((2^j:ℕ):ℤ)=0:=hp.2.1
 have hc:uf0 j J x=((2^j:ℕ):ℤ)*(g/((2^j:ℕ):ℤ)-g/((2^j:ℕ):ℤ)%2):=hp.2.2.1
 clear * - dg hc jj
 rcases jj with rfl|rfl<;>norm_num at dg hc ⊢<;>omega
local notation "jK" => algebraMap K L
theorem kFW (data:A.TerminalData B r) (input:NativeInputs A r) (x:L) :
 udQ D x=1->ord x (ext (planeMap (D.gj 2)))=1:=by
 obtain ⟨kind,atSite⟩:=ujT D input.cap x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.cap input.primitive x atSite
 rw [atSite.site_values.2.2]
 intro hv
 have hk:kind=.three:=by
  clear * - hv
  cases kind <;>simp [TerminalSiteKind.threeCredit] at *
 exact pr.three_leading hk
theorem kFV (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (f:EL) (df:xmE f≠0) (S:Finset L)
  (sub:(mpol ((k3t (C A.eta) B.num B.den).map jK) f⁻¹).roots.toFinset⊆S) :
 (∀x:L,(ord x (ext (A.terminalY B))-ord x f)%4<=1)\/
 ∃ tw:L->ℤ,(∑x∈S,tw x)<=0/\ ∀x:L,-2<=tw x/\ -((ord x (ext (A.terminalY B))-ord x f)%4)<=tw x/\
  (ord x f=0->0<ord x (f+1)->4*((ord x (ext (A.terminalY B))+ord x (f+1))/4)-ord x (ext (A.terminalY B))<=tw x):=by
 let y:=(k3t (C A.eta) B.num B.den).map jK
 let a:=(jK A.eta)^2
 let P:=mpol y f⁻¹
 have fn:=Z5.nz df
 have fi:=inv_ne_zero fn
 have yn:y≠0:=
  (Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr (uic (c:=C A.eta) B.coprime).ne_zero
 have ty:twist a y=0:=by
  have hh:y=k3t (C (jK A.eta)) (B.num.map jK) (B.den.map jK):=by
   simp only[y,k3t,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_X,Polynomial.map_C]
  rw[hh];exact K2x _ _ _
 have ey (x:L):ord x (ext (A.terminalY B))=(y.rootMultiplicity x:ℤ):=
  ucj _ _
 have oi (x:L):ord x f⁻¹= -ord x f:=by
  have m:=ord_mul x fi fn
  rw[inv_mul_cancel₀ fn,ord_one] at m
  omega
 have op:f⁻¹+1=(f+1)/f:=by rw[add_div,div_self fn,one_div,add_comm]
 have pn:f⁻¹+1≠0:=by rw[op];exact div_ne_zero (add_one df) fn
 by_cases zp:twist a P=0
 ·left
  intro x
  have q:=(tw_local yn fi x a).1 zp
  rw[oi x] at q
  rw[ey,sub_eq_add_neg];exact q
 right
 refine ⟨twcost a P,tw_sum a P S sub,?_⟩
 intro x
 obtain ⟨lb,rb⟩:=(tw_local yn fi x a).2 zp
 rw[oi x] at rb
 refine ⟨lb,?_,?_⟩
 ·rw[ey,sub_eq_add_neg];exact rb
 intro hu _
 have v:=tw_near yn fi pn x a (by rw[oi,hu,neg_zero]) ty zp
 rw[op,ord_div x (add_one df) fn,hu,sub_zero] at v
 rw[ey]
 unfold P
 clear * - v;omega
theorem kFU (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (r:K[X]) (S:Finset L) (hs:YKJ (ext (planeMap B.den)) ⊆ S) :
  ((∑x∈S,ord x (ext (planeMap B.den)):ℤ):ℚ)<=(yR2 A B r 18-yR2 A B r 19)/2:=by
 rw[←uqq,ucW _ S hs,uec _ _ (plane_ne B.den_ne),spatialDegree_algebraMap,Int.cast_natCast]
set_option maxHeartbeats 4800000 in
theorem kFX (data:A.TerminalData B r) (input:NativeInputs A r)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^2)) (dPow:B.den=e^(2^2))
  (df₂:(J*e).derivative≠0)
  (f:EL) (df:xmE f≠0) (hf:rho data=f^(2^0)):Bill (yR2 A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ):=by
 let m:=YRr (J.map jK) (e.map jK) (ratModel f).num (ratModel f).denom
 let middle:=ext (planeMap (D.gj 1))
 let nd:=ext (planeMap Ndom)
 let S:=(((((kFT A B ∪ YKJ m) ∪ YKJ f) ∪ (mpol ((k3t (C A.eta) B.num B.den).map jK) f⁻¹).roots.toFinset) ∪ YKJ (ext (planeMap B.den))) ∪ YKJ (xmE f/f)) ∪
    (YKJ middle ∪ YKJ nd)
 have ac:=account data input 2 J e Jn en gPow dPow df₂ S
   (by intro x hx;dsimp only[S];simp[hx])
 have fn:f≠0:=by intro z;exact rho_ne data (by rw[hf,z,zero_pow (by positivity)])
 have dn:=log_sum f fn df S (Finset.subset_union_right.trans Finset.subset_union_left)
 have hp:=at_frame data input 2 0 (by decide) (.inr (by decide)) J e Jn en gPow dPow f df hf
 have eq (x:L):let g:=ord x (ext (planeMap (A.secondG B)));uf0 2 J x=g-g%8:=charge_at 2 (by decide) J Jn gPow x
 have num:2^2*J.natDegree=524288+B.den.natDegree:=by
  have d:=(A.uln B input.bn input.width).2
  rw[gPow,natDegree_pow] at d
  exact d
 have cuts:=ucG.K6s A B J e Jn en gPow dPow num S
 simp only[ucG.K6q] at cuts
 obtain ⟨ht,paths⟩:=cuts
 have fee:((∑ x∈S,(ord x middle-ord x nd):ℤ):ℚ)<=yR2 A B r 9:=by
  rw[Finset.sum_sub_distrib,ucW middle S (Finset.subset_union_left.trans Finset.subset_union_right),
    ucW nd S (Finset.subset_union_right.trans Finset.subset_union_right)]
  have nddeg:=ucP.udu
  have nn:Ndom≠0:=by intro z;rw[z,natDegree_zero] at nddeg;omega
  have nz:planeMap (D.gj 1)≠0:=fun he =>
   input.bn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using he))
  have nn':planeMap Ndom≠0:=fun he =>
   nn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using he))
  unfold middle nd
  rw[uec _ _ nz,uec _ _ nn',spatialDegree_algebraMap,spatialDegree_algebraMap,nddeg]
  exact le_rfl
 have aX: ((0<=12*((yR2 A B r) 10/2)+3*x_C (yR2 A B r)-xKB (yR2 A B r)-6*(x_B (yR2 A B r)-(yR2 A B r) 14)-3*x_B (yR2 A B r)+25*((yR2 A B r) 4+(yR2 A B r) 5)-7*(yR2 A B r) 5-18*(yR2 A B r) 6+(yR2 A B r) 8-((uby.denominator (D.gj 2)).natDegree:ℚ)+2*0+2*((((yR2 A B r) 18-(yR2 A B r) 19)/2)+xKB (yR2 A B r)/4))\/(0<=8*((yR2 A B r) 10/2)+5*x_C (yR2 A B r)-3*xKB (yR2 A B r)-4*(x_B (yR2 A B r)-(yR2 A B r) 14)-4*x_B (yR2 A B r)+24*((yR2 A B r) 4+(yR2 A B r) 5)-7*(yR2 A B r) 5-16*(yR2 A B r) 6+(yR2 A B r) 8-((uby.denominator (D.gj 2)).natDegree:ℚ)+2*((((yR2 A B r) 18-(yR2 A B r) 19)/2)+xKB (yR2 A B r)/4)+6*((8*(((yR2 A B r) 18-(yR2 A B r) 19)/2)+xKB (yR2 A B r))/16))\/(0<=6*((yR2 A B r) 10/2)+5*x_C (yR2 A B r)-3*xKB (yR2 A B r)-5*(x_B (yR2 A B r)-(yR2 A B r) 14)-2*x_B (yR2 A B r)+21*((yR2 A B r) 4+(yR2 A B r) 5)-6*(yR2 A B r) 5-16*(yR2 A B r) 6+(yR2 A B r) 8-((uby.denominator (D.gj 2)).natDegree:ℚ)+2*((((yR2 A B r) 18-(yR2 A B r) 19)/2)+xKB (yR2 A B r)/4)+2*0+(yR2 A B r) 9))/\((0<=12*((yR2 A B r) 10/2)+3*x_C (yR2 A B r)-xKB (yR2 A B r)-6*(x_B (yR2 A B r)-(yR2 A B r) 14)-3*x_B (yR2 A B r)+25*((yR2 A B r) 4+(yR2 A B r) 5)-7*(yR2 A B r) 5-18*(yR2 A B r) 6+(yR2 A B r) 8-((uby.denominator (D.gj 2)).natDegree:ℚ)+2*0+2*((((yR2 A B r) 18-(yR2 A B r) 19)/2)+xKB (yR2 A B r)/4))\/(0<=8*((yR2 A B r) 10/2)+5*x_C (yR2 A B r)-3*xKB (yR2 A B r)-4*(x_B (yR2 A B r)-(yR2 A B r) 14)-4*x_B (yR2 A B r)+24*((yR2 A B r) 4+(yR2 A B r) 5)-7*(yR2 A B r) 5-16*(yR2 A B r) 6+(yR2 A B r) 8-((uby.denominator (D.gj 2)).natDegree:ℚ)+2*((((yR2 A B r) 18-(yR2 A B r) 19)/2)+xKB (yR2 A B r)/4)+6*((8*(((yR2 A B r) 18-(yR2 A B r) 19)/2)+xKB (yR2 A B r))/16))\/((0<=6*((yR2 A B r) 10/2)+5*x_C (yR2 A B r)-3*xKB (yR2 A B r)-5*(x_B (yR2 A B r)-(yR2 A B r) 14)-2*x_B (yR2 A B r)+21*((yR2 A B r) 4+(yR2 A B r) 5)-6*(yR2 A B r) 5-16*(yR2 A B r) 6+(yR2 A B r) 8-((uby.denominator (D.gj 2)).natDegree:ℚ)+2*((((yR2 A B r) 18-(yR2 A B r) 19)/2)+xKB (yR2 A B r)/4)+2*0+(yR2 A B r) 9)/\(0<=7*((yR2 A B r) 10/2)+4*x_C (yR2 A B r)+xKB (yR2 A B r)-3*(x_B (yR2 A B r)-(yR2 A B r) 14)-4*x_B (yR2 A B r)+16*((yR2 A B r) 4+(yR2 A B r) 5)-2*(yR2 A B r) 5-13*(yR2 A B r) 6+(yR2 A B r) 8-((uby.denominator (D.gj 2)).natDegree:ℚ)+3*0+((((yR2 A B r) 18-(yR2 A B r) 19)/2)+xKB (yR2 A B r)/4)+0)))/\
  ((240:ℚ)*ucG.kz0 (A.secondG B) (k3t (C A.eta) B.num B.den) S<=2097152+130*xKB (yR2 A B r)+12*(((yR2 A B r) 18-(yR2 A B r) 19)/2)->((0<=8*((yR2 A B r) 10/2)+6*x_C (yR2 A B r)-2*xKB (yR2 A B r)-4*(x_B (yR2 A B r)-(yR2 A B r) 14)-6*x_B (yR2 A B r)+19*((yR2 A B r) 4+(yR2 A B r) 5)-6*(yR2 A B r) 5-20*(yR2 A B r) 6+2*(yR2 A B r) 8-2*((uby.denominator (D.gj 2)).natDegree:ℚ)+4*0+3*((((yR2 A B r) 18-(yR2 A B r) 19)/2)+xKB (yR2 A B r)/4)+8*((2097152+130*xKB (yR2 A B r)+12*(((yR2 A B r) 18-(yR2 A B r) 19)/2))/240))\/(0<=41*((yR2 A B r) 10/2)+41*x_C (yR2 A B r)-82*xKB (yR2 A B r)-11*(x_B (yR2 A B r)-(yR2 A B r) 14)-41*x_B (yR2 A B r)+100*((yR2 A B r) 4+(yR2 A B r) 5)+3*(yR2 A B r) 5-100*(yR2 A B r) 6+41*0+2*((((yR2 A B r) 18-(yR2 A B r) 19)/2)+xKB (yR2 A B r)/4)+85*(((yR2 A B r) 18-(yR2 A B r) 19)/2)+97*((2097152+130*xKB (yR2 A B r)+12*(((yR2 A B r) 18-(yR2 A B r) 19)/2))/240))\/(0<=19*((yR2 A B r) 10/2)+21*x_C (yR2 A B r)-7*xKB (yR2 A B r)-17*(x_B (yR2 A B r)-(yR2 A B r) 14)-9*x_B (yR2 A B r)+66*((yR2 A B r) 4+(yR2 A B r) 5)-14*(yR2 A B r) 5-52*(yR2 A B r) 6+4*(yR2 A B r) 8-4*((uby.denominator (D.gj 2)).natDegree:ℚ)+0+8*((((yR2 A B r) 18-(yR2 A B r) 19)/2)+xKB (yR2 A B r)/4)+3*((8*(((yR2 A B r) 18-(yR2 A B r) 19)/2)+xKB (yR2 A B r))/16)+6*((2097152+130*xKB (yR2 A B r)+12*(((yR2 A B r) 18-(yR2 A B r) 19)/2))/240)+6*0+(yR2 A B r) 9))):=by
  have gm (x:L):ord x (ext (planeMap (A.secondG B)))=4*((J.map jK).rootMultiplicity x:ℤ):=by
   rw[gPow,map_pow,map_pow,ord_pow x (extend_ne (plane_ne Jn)),ucj];rfl
  have em (x:L):ord x (ext (planeMap B.den))=4*((e.map jK).rootMultiplicity x:ℤ):=by
   rw[dPow,map_pow,map_pow,ord_pow x (extend_ne (plane_ne en)),ucj];rfl
  have aux (x:L):=hpass x (J.map jK) (e.map jK)
    ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr Jn)
    ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr en) f fn df (2*ord x (ext (planeMap (A.secondG B)))) (2*ord x (ext (planeMap B.den))) (by have:=gm x;clear * - this;omega) (by have:=em x;clear * - this;omega)
  have dz:=kFU A B r S ((Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left)
  by_cases mz:m=0
  ·have rise (x:L) (gh:ord x (ext (planeMap (A.secondG B)))=4) (eh:ord x (ext (planeMap B.den))=0)
       (div:ord x f%4=0):2<=ord x (xmE f/f):=by
    obtain ⟨pn,qn,cop,ofr,lr,_⟩:=utr f fn
    obtain ⟨wn,wo⟩:=lr df
    have gj:(J.map jK).rootMultiplicity x=1:=by have:=gm x;clear * - this gh;omega
    have ge:(e.map jK).rootMultiplicity x=0:=by have:=em x;clear * - this eh;omega
    rw[wo,ofr]
    rw[ofr] at div
    exact ufC.kXI x
     ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr Jn)
     ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr en)
     pn qn cop wn mz gj ge (Int.dvd_iff_emod_eq_zero.mpr div)
   have flat (x:L) (gh:ord x (ext (planeMap (A.secondG B)))=4) (eh:ord x (ext (planeMap B.den))=0)
     (zero:ord x f=0):2<=ord x (xmE f/f)/\(4<=ord x (f+1)->6<=ord x (xmE f/f)):=by
    refine ⟨rise x gh eh (by rw[zero];decide),?_⟩
    intro nn
    have a0:=((aux x).2 mz zero (by omega) (by rw[eh];norm_num) (by rw[gh];norm_num)).2 nn
    clear * - a0;omega
   have b9:=by
    apply ac.pf2wa dn
    have pt (x:L):=kUO (hp x) (uqy data input x (hp x)) (flat x)
    have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
    simp only[←eq] at pay
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
    exact pay
   refine ⟨.inl b9,.inl b9,?_⟩
   ·intro jfee
    left
    apply ac.pf2fa dn jfee
    have pt (x:L):=kUQ (hp x) (uqy data input x (hp x)) (flat x)
    have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
    simp only[←eq] at pay
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
    exact pay
  have cp:=YRy A B 2 J e Jn gPow dPow f fn mz S
   (((((Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left).trans Finset.subset_union_left).trans Finset.subset_union_left).trans Finset.subset_union_left)
   ((((Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left).trans Finset.subset_union_left).trans Finset.subset_union_left)
  have ym:(16:ℚ)*((∑x∈S,ord x m-∑x∈S,|ord x f|:ℤ):ℚ)<=
     4*(yR2 A B r 18-yR2 A B r 19)+xKB (yR2 A B r):=by
   have h:=Int.cast_le (R:=ℚ).mpr cp
   rw[Finset.sum_sub_distrib] at h
   push_cast at h ⊢
   rw[uqq (A:=A) (B:=B) (r:=r),umx (A:=A) (B:=B) (r:=r)] at h
   unfold m
   linarith only[h]
  have extra (x:L) (gz:ord x (ext (planeMap (A.secondG B)))=0) (hu:ord x f%4=3) :
      -1<=ord x m-|ord x f|:=by
   obtain ⟨pn,qn,cop,ofr,_⟩:=utr f fn
   have gj:(J.map jK).rootMultiplicity x=0:=by have:=gm x;clear * - this gz;omega
   rw[ofr] at hu ⊢
   exact ufC.kXH x
    ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr Jn) pn qn cop mz gj hu
  rcases kFV A B f df S (((Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left).trans Finset.subset_union_left) with tw4|⟨tt,tcap,hua⟩
  ·
   have b7:=by
    apply ac.pf2wb ym
    have pt (x:L):=kUP (hp x) (uqy data input x (hp x)) (K7C data input x) ((aux x).1 mz) (extra x) (tw4 x)
    have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
    simp only[←eq] at pay
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
    exact pay
   refine ⟨.inr (.inl b7),.inr (.inl b7),?_⟩
   ·intro jfee
    right;left
    apply ac.pf2fb dn dz jfee
    have pt (x:L):=kUR (hp x) (uqy data input x (hp x)) (K7C data input x) (tw4 x)
    have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
    simp only[←eq] at pay
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
    exact pay
  ·
   have a_:=by
    apply ac.pf2wc0 tcap fee
    have pt (x:L):=kUM (hp x) (uqy data input x (hp x)) (hua x).1 (hua x).2.1 (hua x).2.2 (kFW data input x) (K3s data input x)
    have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
    simp only[←eq] at pay
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
    simp only [Finset.sum_sub_distrib]
    exact pay
   have aZ:=by
    apply ac.pf2cae475 dn tcap
    have pt (x:L):=kUL (hp x) (uqy data input x (hp x)) (hua x).1 (hua x).2.1 (hua x).2.2
    have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
    simp only[←eq] at pay
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
    exact pay
   refine ⟨.inr (.inr a_),.inr (.inr ⟨a_,aZ⟩),?_⟩
   ·intro jfee
    right;right
    apply ac.pf2fc0 dn ym jfee tcap fee
    have pt (x:L):=kUN (hp x) (uqy data input x (hp x)) ((aux x).1 mz) (extra x) (hua x).1 (hua x).2.1 (hua x).2.2 (kFW data input x) (K3s data input x)
    have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
    simp only[←eq] at pay
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
    simp only [Finset.sum_sub_distrib]
    exact pay
 by_cases e0:120000<=((k3t (C A.eta) B.num B.den).natDegree:ℤ)
 ·have pt (x:L):=K9Y (K3s data input x) (hp x)
  have qht:=Int.cast_le (R:=ℚ).mpr ht
  have aW:=Int.cast_le (R:=ℚ).mpr e0
  push_cast at qht aW
  simp only[umx (A:=A) (B:=B) (r:=r),uqq (A:=A) (B:=B) (r:=r)] at qht aW
  apply ac.uAE6 aX.1 dn qht aW fee
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
  simp only[←eq] at pay
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  simp only[Finset.sum_sub_distrib]
  exact pay
 have e0:((k3t (C A.eta) B.num B.den).natDegree:ℤ)<=120000:=by omega
 have aY:
     (59*((k3t (C A.eta) B.num B.den).natDegree:ℤ)<=4194400+52*(B.den.natDegree:ℤ)/\48*ucG.kz0 (A.secondG B) (k3t (C A.eta) B.num B.den) S<=2097152+8*B.den.natDegree+17*((k3t (C A.eta) B.num B.den).natDegree:ℤ))\/
     (∀x:L,ord x (ext (planeMap (A.secondG B)))=4->ord x (ext (A.terminalY B))=1)\/
     240*ucG.kz0 (A.secondG B) (k3t (C A.eta) B.num B.den) S<=2097152+130*((k3t (C A.eta) B.num B.den).natDegree:ℤ)+12*B.den.natDegree:=by
  by_cases lo:110000<=((k3t (C A.eta) B.num B.den).natDegree:ℤ)
  ·exact .inr (ucG.kXP A B J e Jn en gPow dPow num S lo e0)
  rcases paths with h|⟨h,w⟩|h|h
  ·omega
  ·omega
  ·exact .inl h
  exact .inr (.inr h.2)
 rcases aY with ⟨e0,jj⟩|ng|jj
 ·have pt (x:L):=K6c (hp x)
  have qht:=Int.cast_le (R:=ℚ).mpr ht
  have aW:=Int.cast_le (R:=ℚ).mpr e0
  have qjj:=Int.cast_le (R:=ℚ).mpr jj
  push_cast at qht aW qjj
  simp only[umx (A:=A) (B:=B) (r:=r),uqq (A:=A) (B:=B) (r:=r)] at qht aW qjj
  apply ac.uAE4 aX.2.1 dn qht aW qjj
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
  simp only[←eq] at pay
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  exact pay
 ·have pt (x:L):=K9W (ng x) (hp x)
  have qht:=Int.cast_le (R:=ℚ).mpr ht
  have aW:=Int.cast_le (R:=ℚ).mpr e0
  push_cast at qht aW
  simp only[umx (A:=A) (B:=B) (r:=r),uqq (A:=A) (B:=B) (r:=r)] at qht aW
  apply ac.uAE5 aX.1 dn qht aW
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
  simp only[←eq] at pay
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  exact pay
 ·have pt (x:L):=K9X (K3s data input x) (hp x)
  have qht:=Int.cast_le (R:=ℚ).mpr ht
  have aW:=Int.cast_le (R:=ℚ).mpr e0
  have qjj:=Int.cast_le (R:=ℚ).mpr jj
  push_cast at qht aW qjj
  simp only[umx (A:=A) (B:=B) (r:=r),uqq (A:=A) (B:=B) (r:=r)] at qht aW qjj
  apply ac.uAE3 (aX.2.2 qjj) dn qht aW qjj fee
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
  simp only[←eq] at pay
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  simp only[Finset.sum_sub_distrib]
  exact pay
set_option maxHeartbeats 12000000 in
theorem kFY (data:A.TerminalData B r) (input:NativeInputs A r)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^3)) (dPow:B.den=e^(2^3))
  (df₂:(J*e).derivative≠0)
  (f:EL) (df:xmE f≠0) (hf:rho data=f^(2^0)):Bill (yR2 A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ):=by
 let l:=ext (planeMap (D.gj 1)/planeMap Ndom)
 let v₀:=l*ext data.direction
 let Λ:=xmE v₀/v₀
 let χ:=xmE (ux6 A B)
 let S₀:=kFT A B ∪ YKJ (xmE f/f) ∪ YKJ Λ ∪ YKJ l ∪ YKJ χ
 have ac:=account data input 3 J e Jn en gPow dPow df₂ S₀ (by intro x hx;dsimp only[S₀];simp[hx])
 have fn:=Z5.nz df
 have dn:=log_sum f fn df S₀ (by intro x hx;dsimp only[S₀];simp[hx])
 have hp:=at_frame data input 3 0 (by decide) (.inr (by decide)) J e Jn en gPow dPow f df hf
 have eq (x:L):let g:=ord x (ext (planeMap (A.secondG B)));uf0 3 J x=g-g%16:=charge_at 3 (by decide) J Jn gPow x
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
 by_cases dlog:xmE v₀=0
 case neg =>
  apply Bill.f3log73
  have hΛ:=log_sum v₀ (Z5.nz dlog) dlog S₀ (by dsimp only[S₀];intro x hx;simp[Λ,hx])
  change (∑ x∈S₀,ord x Λ)<=0 at hΛ
  have pt (x:L) :
    let k:=ord x (ext A.terminalK)
    let y:=ord x (ext (A.terminalY B))
    let t:=2*ord x (ext (A.terminalD B))+y
    let g:=ord x (ext (planeMap (A.secondG B)))
    let w:=g-ord x (ext R)
    let i:=ucY D x
    let v:=udQ D x
    let d:=ord x (xmE f/f)
    0<=159500*(i)-154033*(v)+45750*(k)+77950*(t)-32200*(y)-31350*(w)-45750*(g)+45750*(d)+4250*(g-g%16)+3600*(ord x Λ+ord x l):=by
   obtain ⟨kind,atx⟩:=ujT D input.cap x
   obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
     input.Tn input.norm input.width input.cap input.primitive x atx
   obtain ⟨_,ai,av⟩:=atx.site_values
   let N:=data.pointNumbers x m
   have ft:=hp x
   rw[ai,av] at ft
   have t:N.firstCoefficient+2*N.crossPolynomial=2*N.terminalDenominator+N.finalSource:=by
    have h:N.firstCoefficient=2*N.secondCoefficient+N.finalSource:=pr.second_factor
    have d:N.terminalDenominator=N.secondCoefficient+N.crossPolynomial:=pr.D_eq
    omega
   have yu:N.initialSource=0\/N.initialSource=1:=pr.first_source_simple
   have me:ord x l=N.middle:=u38 data input x m
   have sp:=K81 data input x atx pr
   dsimp only
   rw[ai,av]
   have fee:=kRS data input x e dPow hf pr dlog N.middle le_rfl
   have res:=KaZ ft pr.middle_lower pr.uiX t pr.cross_polynomial_nonneg
     (show 0<=N.initialSource by omega) (show N.initialSource<=1 by omega) pr.first_factor sp fee.1 fee.2
   exact res
  have pay:=Finset.sum_le_sum (s:=S₀) (fun x _ => pt x)
  simp only[←eq] at pay
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
  have pp:=Int.cast_le (R:=ℚ).mpr pay
  have dd:=Int.cast_le (R:=ℚ).mpr dn
  simp only[Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_zero] at pp dd
  have hh:=Int.cast_le (R:=ℚ).mpr hΛ
  simp only[Int.cast_zero] at hh
  linarith only[ii,iv,ik,ir,ie,iw,ig,ic,pp,dd,ql,hh]
 by_cases bc:χ=0
 case neg =>
  apply Bill.f3flat73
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
     rw[ux6,uec _ _ (div_ne_zero nd nc),ufz nd nc,spatialDegree_algebraMap]
    have d₁:=congrArg (fun i:ℤ => (i:ℚ)) deg
    have d₂:=(Int.cast_le (R:=ℚ)).mpr bound
    push_cast at d₁ d₂
    change (xdc (xmE (ux6 A B)):ℚ)<=(A.layer.den.natDegree:ℤ)-
     ((xdc A.P:ℚ)-(xdc B.next:ℚ))/2-1
    push_cast
    linarith only[d₁,d₂]
  have pt (x:L) :
    let k:=ord x (ext A.terminalK)
    let y:=ord x (ext (A.terminalY B))
    let t:=2*ord x (ext (A.terminalD B))+y
    let g:=ord x (ext (planeMap (A.secondG B)))
    let w:=g-ord x (ext R)
    let i:=ucY D x
    let v:=udQ D x
    let d:=ord x (xmE f/f)
    0<=1485036*(i)-1406020*(v)+374585*(k)+846610*(t)-353635*(y)-334454*(w)-374585*(g)+374585*(d)+55774*(g-g%16)-59195*(ord x l)+4766*(ord x χ):=by
   obtain ⟨kind,atx⟩:=ujT D input.cap x
   obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
     input.Tn input.norm input.width input.cap input.primitive x atx
   obtain ⟨_,ai,av⟩:=atx.site_values
   let N:=data.pointNumbers x m
   have ft:=hp x
   rw[ai,av] at ft
   have t:N.firstCoefficient+2*N.crossPolynomial=2*N.terminalDenominator+N.finalSource:=by
    have h:N.firstCoefficient=2*N.secondCoefficient+N.finalSource:=pr.second_factor
    have d:N.terminalDenominator=N.secondCoefficient+N.crossPolynomial:=pr.D_eq
    omega
   have yu:N.initialSource=0\/N.initialSource=1:=pr.first_source_simple
   have me:ord x l=N.middle:=u38 data input x m
   have sp:=K81 data input x atx pr
   dsimp only
   rw[ai,av]
   have par:(N.middle-(N.secondNumerator-N.firstDirection))%2=0:=by
    have vv:v₀≠0:=mul_ne_zero (extend_ne (div_ne_zero nz nn')) (extend_ne data.direction_ne)
    obtain ⟨y,hy⟩:=(uh9 v₀).mp dlog
    have ny:y≠0:=by intro e;apply vv;rw[hy,e];simp
    have mo:ord x v₀=N.middle+(N.firstDirection-N.secondNumerator):=by
     unfold v₀
     rw[ord_mul x (extend_ne (div_ne_zero nz nn')) (extend_ne data.direction_ne),me,kRN data x m]
    rw[hy,ord_pow x ny,Nat.cast_ofNat] at mo
    omega
   have fee:=(kRO data x J e gPow dPow df hf pr dlog).2 bc
   have res:=KdJ ft pr.middle_lower pr.uiX t pr.cross_polynomial_nonneg
     (show 0<=N.initialSource by omega) (show N.initialSource<=1 by omega) pr.first_factor sp par fee
   rw[me]
   exact res
  have pay:=Finset.sum_le_sum (s:=S₀) (fun x _ => pt x)
  simp only[←eq] at pay
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
  have pp:=Int.cast_le (R:=ℚ).mpr pay
  have dd:=Int.cast_le (R:=ℚ).mpr dn
  simp only[Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_zero] at pp dd
  linarith only[ii,iv,ik,ir,ie,iw,ig,ic,pp,dd,ql,hχ]
 apply Bill.f3zero73
 have pt (x:L) :
   let k:=ord x (ext A.terminalK)
   let y:=ord x (ext (A.terminalY B))
   let t:=2*ord x (ext (A.terminalD B))+y
   let g:=ord x (ext (planeMap (A.secondG B)))
   let w:=g-ord x (ext R)
   let i:=ucY D x
   let v:=udQ D x
   let d:=ord x (xmE f/f)
   0<=92000*(i)-108053*(v)+30000*(k)+59300*(t)-29300*(y)-3400*(w)-55225*(g)+30000*(d)+2000*(g-g%16):=by
  obtain ⟨kind,atx⟩:=ujT D input.cap x
  obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
    input.Tn input.norm input.width input.cap input.primitive x atx
  obtain ⟨_,ai,av⟩:=atx.site_values
  let N:=data.pointNumbers x m
  have ft:=hp x
  rw[ai,av] at ft
  have t:N.firstCoefficient+2*N.crossPolynomial=2*N.terminalDenominator+N.finalSource:=by
   have h:N.firstCoefficient=2*N.secondCoefficient+N.finalSource:=pr.second_factor
   have d:N.terminalDenominator=N.secondCoefficient+N.crossPolynomial:=pr.D_eq
   omega
  have yu:N.initialSource=0\/N.initialSource=1:=pr.first_source_simple
  have me:ord x l=N.middle:=u38 data input x m
  have sp:=K81 data input x atx pr
  dsimp only
  rw[ai,av]
  have par:(N.middle-(N.secondNumerator-N.firstDirection))%2=0:=by
   have vv:v₀≠0:=mul_ne_zero (extend_ne (div_ne_zero nz nn')) (extend_ne data.direction_ne)
   obtain ⟨y,hy⟩:=(uh9 v₀).mp dlog
   have ny:y≠0:=by intro e;apply vv;rw[hy,e];simp
   have mo:ord x v₀=N.middle+(N.firstDirection-N.secondNumerator):=by
    unfold v₀
    rw[ord_mul x (extend_ne (div_ne_zero nz nn')) (extend_ne data.direction_ne),me,kRN data x m]
   rw[hy,ord_pow x ny,Nat.cast_ofNat] at mo
   omega
  have fee:=(kRO data x J e gPow dPow df hf pr dlog).1 bc
  have res:=KaY ft pr.middle_lower pr.uiX t pr.cross_polynomial_nonneg
    (show 0<=N.initialSource by omega) (show N.initialSource<=1 by omega) pr.first_factor sp par fee
  exact res
 have pay:=Finset.sum_le_sum (s:=S₀) (fun x _ => pt x)
 simp only[←eq] at pay
 simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have pp:=Int.cast_le (R:=ℚ).mpr pay
 have dd:=Int.cast_le (R:=ℚ).mpr dn
 simp only[Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_zero] at pp dd
 linarith only[ii,iv,ik,ir,ie,iw,ig,ic,pp,dd]
private def u4n:ueU:=⟨13,20,-33,0,-20,50,-36,20,0⟩
private theorem aj {j l:ℕ} (lj:l+3<=j) (mid:4<=l) :
  u4n.Good72 2 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 have pr:=K1L node sharp ft (by omega) (by omega) lj (by omega) mid pos floor
 simp only[ueU.value,u4n,zero_mul,add_zero]
 linarith only[pr]
private theorem al {x:ℕ->ℚ} {z:ℚ} {i b v k t y w g a z0 c d jm:ℤ}
  {db dp dt:ℕ} (ac:Account x z i b v k t y w g a z0 c)
  (dn:64*d<= -64) (high:xKB x=1024) (fee:(jm:ℚ)<=1)
  (pay:169*(db:ℤ)+106*dp<=53*k+53*(2*t+y)-106*y-10*(g-w)-53*g+63*i-212*v+53*(64*d)+142*jm)
  {cash:ℕ} {spent:ℤ} (le:spent<=(cash:ℤ))
  (better:166*(db:ℤ)+104*dp<=52*k+52*(2*t+y)-104*y-10*(g-w)-52*g+92*i-208*v+52*(64*d)+320*jm+spent)
  (b9:46*(db:ℤ)+33*dp<=13*k+20*(2*t+y)+(-33)*y+(-20)*g+50*i+(-36)*v+20*(64*d)+2*spent)
  (ba:14*(db:ℤ)+13*dp<=(3)*k+(10)*(2*t+y)+(2)*(g-w)+(-10)*g+(14)*i+(10)*(64*d)+(1)*spent)
  (aX:528525*(db:ℤ)+528525*dp<=(94395)*k+(434130)*(2*t+y)+(-434130)*y+(94395)*(g-w)+(-434130)*g+(434130)*i+(434130)*v+(434130)*(64*d)+(339735)*jm+(48986)*spent):
  uwU x z db dp dt cash:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 left
 refine ⟨?_,?_⟩
 ·have aY:=Int.cast_le (R:=ℚ).mpr aX
  have aZ:=Int.cast_le (R:=ℚ).mpr dn
  have aW:=Int.cast_le (R:=ℚ).mpr le
  push_cast at aY aZ aW
  linear_combination aY+(94395/2)*ik+(434130)*ir - (434130)*ie - (339735)*ig - (94395)*iw+(434130)*ii+(434130)*iv+(434130)*aZ+(339735)*fee+(48986)*aW
 refine ⟨?_,?_⟩
 ·have a_:=Int.cast_le (R:=ℚ).mpr ba
  have b7:=Int.cast_le (R:=ℚ).mpr dn
  have aW:=Int.cast_le (R:=ℚ).mpr le
  push_cast at a_ b7 aW
  linear_combination a_+(3/2)*ik+(10)*ir - (8)*ig - (2)*iw+(14)*ii+(10)*b7+aW
 refine ⟨⟨high,?_,?_⟩,?_⟩ <;> (have dnQ:=Int.cast_le (R:=ℚ).mpr dn;push_cast at dnQ)
 ·have h:=Int.cast_le (R:=ℚ).mpr pay
  push_cast at h
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dnQ,fee]
 ·have h:=Int.cast_le (R:=ℚ).mpr better
  have l:=Int.cast_le (R:=ℚ).mpr le
  push_cast at h l
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dnQ,fee,l]
 ·have h:=Int.cast_le (R:=ℚ).mpr b9
  have l:=Int.cast_le (R:=ℚ).mpr le
  push_cast at h l
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dnQ,l]
private theorem a9 {v:K[X]} (vn:v≠0) (S:Finset L)
  (hv:YKJ (ext (planeMap v))⊆S) :
   (∑ x∈S,ord x (ext (planeMap v)))=(v.natDegree:ℤ):=by
 have nz:planeMap v≠0:=fun he =>
  vn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using he))
 rw[ucW _ S hv,uec _ _ nz,spatialDegree_algebraMap]
theorem jJU (data:A.TerminalData B r) (input:NativeInputs A r)
  (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (df₂:(J*e).derivative≠0) (hj:9<=j)
  (f:EL) (df:xmE f≠0) (hf:rho data=f^((2:ℕ)^6))
  (gap:xKB (yR2 A B r)=1024):uoJ A B r:=by
 intro cut pole T₀ tn cn pn moved
 left
 let S:=((kFT A B ∪ YKJ (ext (planeMap cut))) ∪
          YKJ (ext (planeMap pole))) ∪ YKJ (xmE f/f)
 have ac:=account data input j J e Jn en gPow dPow df₂ S (by
  exact Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left))
 have mass:((ucG.kz0 (A.secondG B) (k3t (C A.eta) B.num B.den) S:ℤ):ℚ)<=1:=by
  rcases kXG (B:=B) input j hj J e Jn en gPow dPow S with ⟨_,hm⟩|⟨low,_⟩|up
  ·exact hm
  ·linarith only[gap,low]
  ·linarith only[gap,up]
 have fn:f≠0:=by intro z;exact rho_ne data (by rw[hf,z,zero_pow (by decide)])
 have dn:(∑ x∈S,ord x (xmE f/f))<= -1:=by
  rw[ucW _ S Finset.subset_union_right]
  exact utG fn df
 have bound:64*(∑ x∈S,ord x (xmE f/f))<= -64:=by clear * - dn;omega
 have cs:=a9 cn S (Finset.subset_union_right.trans
   (Finset.subset_union_left.trans Finset.subset_union_left))
 have ps:=a9 pn S (Finset.subset_union_right.trans Finset.subset_union_left)
 have pay:=Finset.sum_le_sum (s:=S)
   (fun x _ => kWf data input cut pole T₀ (moved data) j hj J e Jn en gPow dPow f df hf x)
 simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at pay
 have better:=Finset.sum_le_sum (s:=S)
   (fun x _ => kWe data input cut pole T₀ (moved data) j hj J e Jn en gPow dPow f df hf x)
 simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at better
 have le:(∑x∈S,(uhB D cut pole x:ℤ))<=(ujD D cut pole:ℤ):=by
  exact_mod_cast usT D cut pole S
 have a_:=aj (j:=j) (l:=6) hj (by decide)
 have pay73:=Finset.sum_le_sum (s:=S) (fun x _ =>
   urc data input cut pole T₀ (moved data) j 6 u4n 2 a_ (by decide) hj J e Jn en gPow dPow f df hf x)
 simp only[ueU.due,ueU.value,u4n,zero_mul,add_zero,
   Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at pay73
 have aZ:=kzP (l:=6) hj rfl
 have aW:=Finset.sum_le_sum (s:=S) (fun x _ =>
   urc data input cut pole T₀ (moved data) j 6 uAUr 1 aZ (by decide) hj J e Jn en gPow dPow f df hf x)
 simp only[ueU.due,ueU.value,uAUr,zero_mul,add_zero,
   Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at aW
 have aY:=kzf (l:=6) hj rfl
 have aX:=Finset.sum_le_sum (s:=S) (fun x _ =>
   urc data input cut pole T₀ (moved data) j 6 long75_0_0 48986 aY (by decide) hj J e Jn en gPow dPow f df hf x)
 simp only[ueU.due,ueU.value,long75_0_0,zero_mul,add_zero,
   Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at aX
 exact al ac bound gap mass pay le better pay73 aW aX
private def uAU9:ueU:=⟨24,23,-12,-5,-23,50,-64,23,0⟩
private theorem am {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:l<=3) :
  uAU9.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=K1H node ft (by omega) (by omega) lj h mid
 simp only[ueU.value,uAU9,zero_mul,add_zero]
 have le:(if 0<g then e else 0)<=e:=by split <;> first|exact le_rfl|exact ft.st.en
 linarith only[p,le]
private def uAVA:ueU:=⟨31,31,-14,-6,-31,63,-75,31,0⟩
private theorem ao {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:l<=3) :
  uAVA.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=K1M node ft (by omega) (by omega) lj h mid
 simp only[ueU.value,uAVA,zero_mul,add_zero]
 linarith only[p]
private def uAVC:ueU:=⟨30,30,-13,-6,-30,62,-73,30,0⟩
private theorem ap {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:l=2) :
  uAVC.Good72 0 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 have p:=K1N node sharp ft (by omega) (by omega) lj h mid pos floor
 simp only[ueU.value,uAVC,zero_mul,add_zero]
 linarith only[p]
private def uAVD:ueU:=⟨135,150,-75,-21,-150,276,-350,150,0⟩
private theorem aq {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:l=3) :
  uAVD.Good72 4 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 have p:=K1O node sharp ft (by omega) (by omega) lj h mid pos floor
 simp only[ueU.value,uAVD,zero_mul,add_zero]
 linarith only[p]
private def uAVB:ueU:=⟨384,368,-224,-80,-367,800,-1024,368,0⟩
private theorem aw {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:l<=3) :
    uAVB.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=K1H node ft (by omega) (by omega) lj h mid
 have gd:(32:ℤ)∣g:=(show (2:ℤ)^5∣2^j from pow_dvd_pow _ (by omega)).trans ft.gd
 have gn:0<=g:=by
  rcases ft.cases with t|t
  ·have:=t.1;omega
  ·have:=t.1;omega
 have bound:32*(if 0<g then e else 0)<=g:=by
  have eu:=ft.st.eu
  clear * - gn gd eu
  split <;> omega
 simp only[ueU.value,uAVB,zero_mul,add_zero]
 linarith only[p,bound]
private theorem ak {cash:ℚ} {x:ℕ->ℚ} {z:ℚ} {i b v k t y w g a z0 c d:ℤ}
  {db dp dt:ℕ} (ac:Account x z i b v k t y w g a z0 c)
  (dn:d<= -4) (lo:64<=xKB x)
  (pay:76*(db:ℤ)+47*dp<=(24)*k+(23)*(2*t+y)+(-12)*y+(-5)*(g-w)+(-23)*g+(50)*i+(-64)*v+(23)*d)
  (extra:99*(db:ℤ)+62*dp<=31*k+31*(2*t+y)+(-14)*y+(-6)*(g-w)+(-31)*g+63*i+(-75)*v+31*d)
  (limit:1216*(db:ℤ)+752*dp<=384*k+368*(2*t+y)+(-224)*y+(-80)*(g-w)+(-367)*g+800*i+(-1024)*v+368*d)
  {fund:ℤ} (refund:(fund:ℚ)<=cash)
  (added:(16*(db:ℤ)+10*dp<=(5)*k+(5)*(2*t+y)+(2)*y+(-1)*(g-w)+(-5)*g+(12)*i+(-20)*v+(5)*d/\43600542555024*(db:ℤ)+27250339096890*dp<=(0xc645b64149d)*k+(0xc645b64149d)*(2*t+y)+(-0xd29c4610f58)*y+(-2725033909689)*(g-w)+(-0xbd365b61be9)*g+(35137115693750)*i+(-54500678193780)*v+(0xc645b64149d)*d/\375869*(db:ℤ)+303947*dp<=(93966)*k+(209981)*(2*t+y)+(-107117)*y+(22044)*(g-w)+(-209970)*g+(1000003)*i+(-428833)*v+(209970)*d+(44541)*fund+(464046)*dp/\(16*(db:ℤ)+10*dp<=(5)*k+(5)*(2*t+y)+(-6)*y+(-1)*(g-w)+(-5)*g+(14)*i+(-2)*v+(5)*d+(1)*fund/\96*(db:ℤ)+60*dp<=30*k+30*(2*t+y)+(-13)*y+(-6)*(g-w)+(-30)*g+62*i+(-73)*v+30*d))\/(d<= -8/\67*(db:ℤ)+42*dp<=(21)*k+(21)*(2*t+y)+(17)*y+(-4)*(g-w)+(-21)*g+(42)*i+(-84)*v+(21)*d/\43600542555024*(db:ℤ)+27250339096890*dp<=(0xc645b64149d)*k+(0xc645b64149d)*(2*t+y)+(-0xd29c4610f58)*y+(-2725033909689)*(g-w)+(-0xbd365b61be9)*g+(35137115693750)*i+(-54500678193780)*v+(0xc645b64149d)*d/\196058*(db:ℤ)+196051*dp<=(35516)*k+(160535)*(2*t+y)+(2701)*y+(35509)*(g-w)+(-160509)*g+(1000003)*i+(-176027)*v+(160509)*d+(33337)*fund/\441*(db:ℤ)+285*dp<=135*k+150*(2*t+y)+(-75)*y+(-21)*(g-w)+(-150)*g+276*i+(-350)*v+150*d+4*fund))
  (a_:41*(db:ℤ)+26*dp<=(13)*k+(13)*(2*t+y)+(15)*y+(-2)*(g-w)+(-13)*g+(28)*i+(-50)*v+(13)*d)
  (b7:45*(db:ℤ)+28*dp<=(14)*k+(14)*(2*t+y)+(-15)*y+(-3)*(g-w)+(-13)*g+(17)*i+(-56)*v+(14)*d):
  uwU x z db dp dt cash:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 right;left;refine ⟨?_,?_,?_⟩
 ·have aY:=Int.cast_le (R:=ℚ).mpr a_
  have aZ:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at aY aZ
  linear_combination aY+(13/2)*ik+(13)*ir+(15)*ie - (15)*ig+(2)*iw+(28)*ii - (50)*iv+(13)*aZ
 ·have aY:=Int.cast_le (R:=ℚ).mpr b7
  have aZ:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at aY aZ
  linear_combination aY+(7)*ik+(14)*ir - (15)*ie - (16)*ig+(3)*iw+(17)*ii - (56)*iv+(14)*aZ
 refine ⟨⟨lo,?_,?_,?_⟩,?_⟩
 ·have h:=Int.cast_le (R:=ℚ).mpr pay
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn]
 ·have h:=Int.cast_le (R:=ℚ).mpr extra
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn]
 ·have h:=Int.cast_le (R:=ℚ).mpr limit
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn]
 ·rcases added with ⟨ext750,ext751,ext752,sa,added⟩|⟨dn8,ext750,ext751,ext752,added⟩
  ·left
   refine ⟨?_,?_,?_,?_⟩
   ·have aW:=Int.cast_le (R:=ℚ).mpr ext750
    have aX:=Int.cast_le (R:=ℚ).mpr dn
    push_cast at aW aX
    linear_combination aW+(5/2)*ik+(5)*ir+(2)*ie - (6)*ig+iw+(12)*ii - (20)*iv+(5)*aX
   ·have aW:=Int.cast_le (R:=ℚ).mpr ext751
    have aX:=Int.cast_le (R:=ℚ).mpr dn
    push_cast at aW aX
    linear_combination aW+(0xc645b64149d/2)*ik+(0xc645b64149d)*ir - (0xd29c4610f58)*ie - (0xe4dde63b9a2)*ig+(2725033909689)*iw+(35137115693750)*ii - (54500678193780)*iv+(0xc645b64149d)*aX
   ·have aW:=Int.cast_le (R:=ℚ).mpr ext752
    have aX:=Int.cast_le (R:=ℚ).mpr dn
    push_cast at aW aX
    linear_combination aW+(46983)*ik+(209981)*ir - (107117)*ie - (187926)*ig - (22044)*iw+(1000003)*ii - (428833)*iv+(209970)*aX+(44541)*refund
   refine ⟨?_,?_⟩
   ·have aY:=Int.cast_le (R:=ℚ).mpr sa
    have aZ:=Int.cast_le (R:=ℚ).mpr dn
    push_cast at aY aZ
    linear_combination aY+(5/2)*ik+(5)*ir - (6)*ie - (6)*ig+iw+(14)*ii - (2)*iv+(5)*aZ+refund
   have h:=Int.cast_le (R:=ℚ).mpr added
   have dn:=Int.cast_le (R:=ℚ).mpr dn
   push_cast at h dn
   linarith only[refund,ii,iv,ik,ir,ie,iw,ig,h,dn]
  ·right
   refine ⟨?_,?_,?_,?_⟩
   ·have aW:=Int.cast_le (R:=ℚ).mpr ext750
    have aX:=Int.cast_le (R:=ℚ).mpr dn8
    push_cast at aW aX
    linear_combination aW+(21/2)*ik+(21)*ir+(17)*ie - (25)*ig+(4)*iw+(42)*ii - (84)*iv+(21)*aX
   ·have aW:=Int.cast_le (R:=ℚ).mpr ext751
    have aX:=Int.cast_le (R:=ℚ).mpr dn8
    push_cast at aW aX
    linear_combination aW+(0xc645b64149d/2)*ik+(0xc645b64149d)*ir - (0xd29c4610f58)*ie - (0xe4dde63b9a2)*ig+(2725033909689)*iw+(35137115693750)*ii - (54500678193780)*iv+(0xc645b64149d)*aX
   ·have aW:=Int.cast_le (R:=ℚ).mpr ext752
    have aX:=Int.cast_le (R:=ℚ).mpr dn8
    push_cast at aW aX
    linear_combination aW+(17758)*ik+(160535)*ir+(2701)*ie - (125000)*ig - (35509)*iw+(1000003)*ii - (176027)*iv+(160509)*aX+(33337)*refund
   have h:=Int.cast_le (R:=ℚ).mpr added
   have dn:=Int.cast_le (R:=ℚ).mpr dn
   push_cast at h dn
   linarith only[refund,ii,iv,ik,ir,ie,iw,ig,h,dn]
private def uAUx:ueU:=⟨26,26,-52,-5,-26,47,-79,26,57⟩
private theorem aA {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:l=4) :
  uAUx.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=kZw node sharp ft (by omega) (by omega) lj h mid
 simp only[ueU.value,uAUx,zero_mul,add_zero]
 linarith only[p]
private def uAUy:ueU:=⟨57,57,-114,-11,-57,129,-138,57,99⟩
private theorem aB {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:l=4) :
  uAUy.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=kZx node sharp ft (by omega) (by omega) lj h mid
 simp only[ueU.value,uAUy,zero_mul,add_zero]
 linarith only[p]
private def uAUz:ueU:=⟨19,21,-40,-3,-21,38,-49,21,46⟩
private theorem aC {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:l=4) :
  uAUz.Good72 1 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 have p:=kZy node sharp ft (by omega) (by omega) lj h mid pos floor
 simp only[ueU.value,uAUz,zero_mul,add_zero]
 linarith only[p]
private theorem aD {cash:ℚ} {x:ℕ->ℚ} {z:ℚ} {i b v k t y w g a z0 c d:ℤ} {jm:ℤ}
  {db dp dt:ℕ} (ac:Account x z i b v k t y w g a z0 c)
  (dn:d<= -16) (lo:256<=xKB x) (fee:2*(jm:ℚ)<=xKB x+44)
  (pay:83*(db:ℤ)+52*dp<=(26)*k+(26)*(2*t+y)+(-52)*y+(-5)*(g-w)+(-26)*g+(47)*i+(-79)*v+(26)*d+(57)*jm)
  (extra:182*(db:ℤ)+114*dp<=57*k+57*(2*t+y)+(-114)*y+(-11)*(g-w)+(-57)*g+129*i+(-138)*v+57*d+99*jm)
  {fund:ℤ} (refund:(fund:ℚ)<=cash)
  (added:62*(db:ℤ)+40*dp<=19*k+21*(2*t+y)+(-40)*y+(-3)*(g-w)+(-21)*g+38*i+(-49)*v+21*d+46*jm+1*fund)
  (b7:16*(db:ℤ)+16*dp<=(3)*k+(13)*(2*t+y)+(3)*(g-w)+(-13)*g+(58)*i+(13)*d+(2)*fund)
  (aW:2584*(db:ℤ)+2584*dp<=(459)*k+(2125)*(2*t+y)+(-408)*y+(459)*(g-w)+(-2125)*g+(2992)*i+(-2992)*v+(2125)*d+(2992)*jm+(464)*fund):
  uwU x z db dp dt cash:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 right;right;left;refine ⟨?_,?_⟩
 ·have aX:=Int.cast_le (R:=ℚ).mpr aW
  have aY:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at aX aY
  linear_combination aX+(459/2)*ik+(2125)*ir - (408)*ie - (1666)*ig - (459)*iw+(2992)*ii - (2992)*iv+(2125)*aY+(1496)*fee+(464)*refund
 refine ⟨?_,?_⟩
 ·have aZ:=Int.cast_le (R:=ℚ).mpr b7
  have a_:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at aZ a_
  linear_combination aZ+(3/2)*ik+(13)*ir - (10)*ig - (3)*iw+(58)*ii+(13)*a_+(2)*refund
 refine ⟨⟨lo,?_,?_⟩,?_⟩
 ·have h:=Int.cast_le (R:=ℚ).mpr pay
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,fee]
 ·have h:=Int.cast_le (R:=ℚ).mpr extra
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,fee]
 ·have h:=Int.cast_le (R:=ℚ).mpr added
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[refund,ii,iv,ik,ir,ie,iw,ig,h,dn,fee]
private def uAU6:ueU:=⟨21,21,-42,-4,-21,28,-58,21,48⟩
private theorem aF {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:l=5) :
  uAU6.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=kZt node sharp ft (by omega) (by omega) lj h mid
 simp only[ueU.value,uAU6,zero_mul,add_zero]
 linarith only[p]
private def uAU7:ueU:=⟨83,83,-166,-16,-83,99,-202,83,233⟩
private theorem aG {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:l=5) :
  uAU7.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=kZu node sharp ft (by omega) (by omega) lj h mid
 simp only[ueU.value,uAU7,zero_mul,add_zero]
 linarith only[p]
private def uAU8:ueU:=⟨7,32,-29,7,-32,52,-52,32,52⟩
private theorem aH {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:l=5) :
  uAU8.Good72 5 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 have p:=kZv node sharp ft (by omega) (by omega) lj h mid pos floor
 simp only[ueU.value,uAU8,zero_mul,add_zero]
 linarith only[p]
private theorem aI {cash:ℚ} {x:ℕ->ℚ} {z:ℚ} {i b v k t y w g a z0 c d:ℤ} {jm:ℤ}
  {db dp dt:ℕ} (ac:Account x z i b v k t y w g a z0 c)
  (dn:d<= -32) (lo:512<=xKB x) (fee:3*(jm:ℚ)<=xKB x)
  (pay:67*(db:ℤ)+42*dp<=(21)*k+(21)*(2*t+y)+(-42)*y+(-4)*(g-w)+(-21)*g+(28)*i+(-58)*v+(21)*d+(48)*jm)
  (extra:265*(db:ℤ)+166*dp<=83*k+83*(2*t+y)+(-166)*y+(-16)*(g-w)+(-83)*g+99*i+(-202)*v+83*d+233*jm)
  {fund:ℤ} (refund:(fund:ℚ)<=cash)
  (added:39*(db:ℤ)+39*dp<=7*k+32*(2*t+y)+(-29)*y+7*(g-w)+(-32)*g+52*i+(-52)*v+32*d+52*jm+5*fund)
  (aY:13748710*(db:ℤ)+8654670*dp<=(4327335)*k+(4327335)*(2*t+y)+(-8654670)*y+(-766705)*(g-w)+(-4327335)*g+(11231424)*i+(-17309340)*v+(4327335)*d+(12215300)*jm)
  (aZ:27600046*(db:ℤ)+17373942*dp<=(8686971)*k+(8686971)*(2*t+y)+(-17373942)*y+(-1539133)*(g-w)+(-8686971)*g+(22002864)*i+(-34747884)*v+(8686971)*d+(24521780)*jm):
  uwU x z db dp dt cash:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 right;right;right;left;refine ⟨?_,?_,?_⟩
 ·have aW:=Int.cast_le (R:=ℚ).mpr aY
  have aX:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at aW aX
  linear_combination aW+(4327335/2)*ik+(4327335)*ir - (8654670)*ie - (5094040)*ig+(766705)*iw+(11231424)*ii - (17309340)*iv+(4327335)*aX+(12215300/3)*fee
 ·have aW:=Int.cast_le (R:=ℚ).mpr aZ
  have aX:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at aW aX
  linear_combination aW+(8686971/2)*ik+(8686971)*ir - (17373942)*ie - (10226104)*ig+(1539133)*iw+(22002864)*ii - (34747884)*iv+(8686971)*aX+(24521780/3)*fee
 refine ⟨⟨lo,?_,?_⟩,?_⟩
 ·have h:=Int.cast_le (R:=ℚ).mpr pay
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,fee]
 ·have h:=Int.cast_le (R:=ℚ).mpr extra
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,fee]
 ·have h:=Int.cast_le (R:=ℚ).mpr added
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[refund,ii,iv,ik,ir,ie,iw,ig,h,dn,fee]
private def uAU3:ueU:=⟨16,16,-32,-3,-16,32,-45,16,38⟩
private theorem aJ {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:l=6) :
  uAU3.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=kZn node sharp ft (by omega) (by omega) lj h mid
 simp only[ueU.value,uAU3,zero_mul,add_zero]
 linarith only[p]
private def uAU4:ueU:=⟨461,461,-922,-87,-461,1185,-1207,461,659⟩
private theorem aK {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:l=6) :
  uAU4.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=kZo node sharp ft (by omega) (by omega) lj h mid
 simp only[ueU.value,uAU4,zero_mul,add_zero]
 linarith only[p]
private def uAU5:ueU:=⟨23,30,-53,-2,-30,64,-43,30,77⟩
private theorem aL {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:l=6) :
  uAU5.Good72 1 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 have p:=kZp node sharp ft (by omega) (by omega) lj h mid pos floor
 simp only[ueU.value,uAU5,zero_mul,add_zero]
 linarith only[p]
private theorem aM {cash:ℚ} {x:ℕ->ℚ} {z:ℚ} {i b v k t y w g a z0 c d:ℤ} {jm:ℤ}
  {db dp dt:ℕ} (ac:Account x z i b v k t y w g a z0 c)
  (dn:d<= -64) (lo:2048<=xKB x) (fee:4*(jm:ℚ)<=xKB x)
  (pay:51*(db:ℤ)+32*dp<=(16)*k+(16)*(2*t+y)+(-32)*y+(-3)*(g-w)+(-16)*g+(32)*i+(-45)*v+(16)*d+(38)*jm)
  (extra:1470*(db:ℤ)+922*dp<=461*k+461*(2*t+y)+(-922)*y+(-87)*(g-w)+(-461)*g+1185*i+(-1207)*v+461*d+659*jm)
  {fund:ℤ} (refund:(fund:ℚ)<=cash)
  (added:78*(db:ℤ)+53*dp<=23*k+30*(2*t+y)+(-53)*y+(-2)*(g-w)+(-30)*g+64*i+(-43)*v+30*d+77*jm+1*fund)
  (b7:16*(db:ℤ)+16*dp<=(3)*k+(13)*(2*t+y)+(3)*(g-w)+(-13)*g+(13)*i+(-14)*v+(13)*d+(5)*jm+(4)*fund)
  (aW:528525*(db:ℤ)+528525*dp<=(94395)*k+(434130)*(2*t+y)+(-434130)*y+(94395)*(g-w)+(-434130)*g+(434130)*i+(-434130)*v+(434130)*d+(339735)*jm+(48986)*fund):
  uwU x z db dp dt cash:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 right;right;right;right;left;refine ⟨?_,?_⟩
 ·have aX:=Int.cast_le (R:=ℚ).mpr aW
  have aY:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at aX aY
  linear_combination aX+(94395/2)*ik+(434130)*ir - (434130)*ie - (339735)*ig - (94395)*iw+(434130)*ii - (434130)*iv+(434130)*aY+(339735/4)*fee+(48986)*refund
 refine ⟨?_,?_⟩
 ·have aZ:=Int.cast_le (R:=ℚ).mpr b7
  have a_:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at aZ a_
  linear_combination aZ+(3/2)*ik+(13)*ir - (10)*ig - (3)*iw+(13)*ii - (14)*iv+(13)*a_+(5/4)*fee+(4)*refund
 refine ⟨⟨lo,?_,?_⟩,?_⟩
 ·have h:=Int.cast_le (R:=ℚ).mpr pay
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,fee]
 ·have h:=Int.cast_le (R:=ℚ).mpr extra
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,fee]
 ·have h:=Int.cast_le (R:=ℚ).mpr added
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[refund,ii,iv,ik,ir,ie,iw,ig,h,dn,fee]
private def uAVE:ueU:=⟨16,16,-32,-3,-16,40,-64,16,15⟩
private theorem aN {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:l=7) :
  uAVE.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=K1I node sharp ft (by omega) (by omega) lj h mid
 simp only[ueU.value,uAVE,zero_mul,add_zero]
 linarith only[p]
private def uAVF:ueU:=⟨13,13,-26,-2,-13,15,-31,13,37⟩
private theorem aO {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:l=7) :
  uAVF.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=K1J node sharp ft (by omega) (by omega) lj h mid
 simp only[ueU.value,uAVF,zero_mul,add_zero]
 linarith only[p]
private def uAVG:ueU:=⟨7000,7000,-14000,-1322,-7000,12008,-17061,7000,19678⟩
private theorem aP {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:l=7) :
  uAVG.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=K1K node sharp ft (by omega) (by omega) lj h mid
 simp only[ueU.value,uAVG,zero_mul,add_zero]
 linarith only[p]
private theorem aQ {cash:ℚ} {x:ℕ->ℚ} {z:ℚ} {i b v k t y w g a z0 c d:ℤ} {jm:ℤ}
  {db dp dt:ℕ} (ac:Account x z i b v k t y w g a z0 c)
  (dn:d<= -128) (lo:2048<=xKB x) (fee:(jm:ℚ)<=1)
  (pay:51*(db:ℤ)+32*dp<=(16)*k+(16)*(2*t+y)+(-32)*y+(-3)*(g-w)+(-16)*g+(40)*i+(-64)*v+(16)*d+(15)*jm)
  (extra:41*(db:ℤ)+26*dp<=13*k+13*(2*t+y)+(-26)*y+(-2)*(g-w)+(-13)*g+15*i+(-31)*v+13*d+37*jm)
  (added:22322*(db:ℤ)+14000*dp<=7000*k+7000*(2*t+y)+(-14000)*y+(-1322)*(g-w)+(-7000)*g+12008*i+(-17061)*v+7000*d+19678*jm)
  {spent:ℤ} (le:(spent:ℚ)<=cash) (aW:46*(db:ℤ)+33*dp<=13*k+20*(2*t+y)+(-33)*y+(-20)*g+50*i+(-36)*v+20*d+2*spent):
  uwU x z db dp dt cash:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 right;right;right;right;right;left;refine ⟨⟨lo,?_,?_,?_⟩,?_⟩
 ·have h:=Int.cast_le (R:=ℚ).mpr pay
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,fee]
 ·have h:=Int.cast_le (R:=ℚ).mpr extra
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,fee]
 ·have h:=Int.cast_le (R:=ℚ).mpr added
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,fee]
 ·have h:=Int.cast_le (R:=ℚ).mpr aW
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,le]
private def uAU0:ueU:=⟨11,11,-19,-2,-11,25,-30,11,0⟩
private theorem aR {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:4<=l) :
  uAU0.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=kZq node sharp ft (by omega) (by omega) lj h mid
 simp only[ueU.value,uAU0,zero_mul,add_zero]
 linarith only[p]
private def uAU1:ueU:=⟨11,11,-22,-2,-11,23,-28,11,0⟩
private theorem aS {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:4<=l) :
  uAU1.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=kZr node sharp ft (by omega) (by omega) lj h mid
 simp only[ueU.value,uAU1,zero_mul,add_zero]
 linarith only[p]
private def uAU2:ueU:=⟨152,152,-304,-28,-152,390,-368,152,0⟩
private theorem aT {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:4<=l) :
  uAU2.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=kZs node sharp ft (by omega) (by omega) lj h mid
 simp only[ueU.value,uAU2,zero_mul,add_zero]
 linarith only[p]
private theorem aU {cash:ℚ} {x:ℕ->ℚ} {z:ℚ} {i b v k t y w g a z0 c d:ℤ}
  {db dp dt:ℕ} (ac:Account x z i b v k t y w g a z0 c)
  (dn:d<= -16) (lo:4096<=xKB x)
  (pay:35*(db:ℤ)+22*dp<=(11)*k+(11)*(2*t+y)+(-19)*y+(-2)*(g-w)+(-11)*g+(25)*i+(-30)*v+(11)*d)
  (extra:35*(db:ℤ)+22*dp<=11*k+11*(2*t+y)+(-22)*y+(-2)*(g-w)+(-11)*g+23*i+(-28)*v+11*d)
  (added:484*(db:ℤ)+304*dp<=152*k+152*(2*t+y)+(-304)*y+(-28)*(g-w)+(-152)*g+390*i+(-368)*v+152*d)
  {spent:ℤ} (le:(spent:ℚ)<=cash) (b9:46*(db:ℤ)+33*dp<=13*k+20*(2*t+y)+(-33)*y+(-20)*g+50*i+(-36)*v+20*d+2*spent)
  (ba:22*(db:ℤ)+14*dp<=(7)*k+(7)*(2*t+y)+(-7)*y+(-1)*(g-w)+(-7)*g+(8)*i+(-28)*v+(7)*d)
  (be:22*(db:ℤ)+14*dp<=(7)*k+(7)*(2*t+y)+(-6)*y+(-1)*(g-w)+(-7)*g+(8)*i+(-28)*v+(7)*d)
  (b7:101*(db:ℤ)+64*dp<=(32)*k+(32)*(2*t+y)+(-64)*y+(-5)*(g-w)+(-32)*g+(37)*i+(-128)*v+(32)*d)
  (a_:342693*(db:ℤ)+217152*dp<=(108576)*k+(108576)*(2*t+y)+(-217152)*y+(-16965)*(g-w)+(-108576)*g+(280000)*i+(-434304)*v+(108576)*d):
  uwU x z db dp dt cash:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 right;right;right;right;right;right;left;refine ⟨?_,?_,?_⟩
 ·have aW:=Int.cast_le (R:=ℚ).mpr b7
  have aX:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at aW aX
  linear_combination aW+(16)*ik+(32)*ir - (64)*ie - (37)*ig+(5)*iw+(37)*ii - (128)*iv+(32)*aX
 ·have aW:=Int.cast_le (R:=ℚ).mpr a_
  have aX:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at aW aX
  linear_combination aW+(54288)*ik+(108576)*ir - (217152)*ie - (125541)*ig+(16965)*iw+(280000)*ii - (434304)*iv+(108576)*aX
 refine ⟨?_,?_,?_⟩
 ·have aY:=Int.cast_le (R:=ℚ).mpr ba
  have aZ:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at aY aZ
  linear_combination aY+(7/2)*ik+(7)*ir - (7)*ie - (8)*ig+iw+(8)*ii - (28)*iv+(7)*aZ
 ·have aY:=Int.cast_le (R:=ℚ).mpr be
  have aZ:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at aY aZ
  linear_combination aY+(7/2)*ik+(7)*ir - (6)*ie - (8)*ig+iw+(8)*ii - (28)*iv+(7)*aZ
 refine ⟨⟨lo,?_,?_,?_⟩,?_⟩
 ·have h:=Int.cast_le (R:=ℚ).mpr pay
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn]
 ·have h:=Int.cast_le (R:=ℚ).mpr extra
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn]
 ·have h:=Int.cast_le (R:=ℚ).mpr added
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn]
 ·have h:=Int.cast_le (R:=ℚ).mpr b9
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,le]
private theorem aV {cash:ℚ} {x:ℕ->ℚ} {z:ℚ} {i b v k t y w g a z0 c d:ℤ}
  {db dp dt:ℕ} (ac:Account x z i b v k t y w g a z0 c)
  (dn:d<= -2) (lo:32<=xKB x)
  (plain:0<=7*k+8*(2*t+y)-4*y-2*(g-w)-7*g+20*i-1*b-19*v+7*d)
  (pay:64*(db:ℤ)+40*dp<=20*k+20*(2*t+y)+(-9)*y+(-4)*(g-w)+(-20)*g+41*i+(-63)*v+20*d)
  {fund:ℤ} (refund:(fund:ℚ)<=cash)
  (aW:1504344*(db:ℤ)+1067109*dp<=(424246)*k+(642863)*(2*t+y)+(-318178)*y+(-12989)*(g-w)+(-642854)*g+(1000003)*i+(-999997)*v+(642854)*d+(72875)*fund+(437233)*dp):
  uwU x z db dp dt cash:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 right;right;right;right;right;right;right
 refine ⟨?_,?_⟩
 ·have aX:=Int.cast_le (R:=ℚ).mpr aW
  have aY:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at aX aY
  linear_combination aX+(212123)*ik+(642863)*ir - (318178)*ie - (655843)*ig+(12989)*iw+(1000003)*ii - (999997)*iv+(642854)*aY+(72875)*refund
 refine ⟨lo,?_,?_⟩
 ·have h:=Int.cast_le (R:=ℚ).mpr plain
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,ib,iv,ik,ir,ie,iw,ig,h,dn]
 have h:=Int.cast_le (R:=ℚ).mpr pay
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at h dn
 linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn]
theorem sum_ll (data:A.TerminalData B r) (input:NativeInputs A r)
  (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (df₂:(J*e).derivative≠0) (l:ℕ) (hl:1<=l) (lj:l+3<=j)
  (f:EL) (df:xmE f≠0) (hf:rho data=f^(2^l)):Bill (yR2 A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ)\/uoJ A B r:=by
 have fn:f≠0:=by intro z;exact rho_ne data (by rw[hf,z,zero_pow (by positivity)])
 have hp:=at_frame data input j l (by omega) (.inl lj) J e Jn en gPow dPow f df hf
 by_cases h:l=1
 ·right
  intro cut pole T₀ tn cn pn moved
  left
  let S:=((kFT A B ∪ YKJ (ext (planeMap cut))) ∪
           YKJ (ext (planeMap pole))) ∪ YKJ (xmE f/f)
  have ac:=account data input j J e Jn en gPow dPow df₂ S (by
   exact Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left))
  have cs:=a9 cn S (Finset.subset_union_right.trans
    (Finset.subset_union_left.trans Finset.subset_union_left))
  have ps:=a9 pn S (Finset.subset_union_right.trans Finset.subset_union_left)
  have small:32<=xKB (yR2 A B r):=by
   have le:=kXE (B:=B) input j J e gPow dPow (r:=r)
   have pw:(2:ℚ)^4<=2^j:=pow_le_pow_right₀ (by decide) (by omega)
   linarith only[le,pw]
  have bound:(2:ℤ)^l*(∑ x∈S,ord x (xmE f/f))<= -2:=by
   have logdeg:(∑ x∈S,ord x (xmE f/f))<= -1:=by
    rw[ucW _ S Finset.subset_union_right]
    exact utG fn df
   rw[h,pow_one]
   omega
  have plain:=Finset.sum_le_sum (s:=S) (fun x _=>kPp (hp x) (by omega) hl lj h)
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at plain
  have paid:=Finset.sum_le_sum (s:=S) (fun x _ =>
    utD data input cut pole T₀ (moved data) j l uAVw (kXJ lj h) hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,uAVw,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at paid
  have bA:((∑x∈S,(uhB D cut pole x:ℤ):ℤ):ℚ)<=(ujD D cut pole:ℚ):=by
    exact_mod_cast usT D cut pole S
  have b7:=kzM lj h
  have aX:=Finset.sum_le_sum (s:=S) (fun x _ =>
    kVP data input cut pole T₀ (moved data) j l long75_8_0 72875 437233 b7 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,long75_8_0,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at aX
  exact aV ac bound small plain paid bA aX
 right
 by_cases special:l=6/\xKB (yR2 A B r)=1024
 ·obtain ⟨rfl,gap⟩:=special
  exact jJU data input j J e Jn en gPow dPow df₂ lj f df hf gap
 intro cut pole T₀ tn cn pn moved
 left
 let S:=((kFT A B ∪ YKJ (ext (planeMap cut))) ∪
          YKJ (ext (planeMap pole))) ∪ YKJ (xmE f/f)
 have ac:=account data input j J e Jn en gPow dPow df₂ S (by
  exact Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left))
 have cs:=a9 cn S (Finset.subset_union_right.trans
   (Finset.subset_union_left.trans Finset.subset_union_left))
 have ps:=a9 pn S (Finset.subset_union_right.trans Finset.subset_union_left)
 have bound (w:ℤ) (hw:w<=(2:ℤ)^l) :
   (2:ℤ)^l*(∑ x∈S,ord x (xmE f/f))<= -w:=by
  have logdeg:(∑ x∈S,ord x (xmE f/f))<= -1:=by
   rw[ucW _ S Finset.subset_union_right]
   exact utG fn df
  have u:=mul_le_mul_of_nonneg_left logdeg (show 0<=(2:ℤ)^l by positivity)
  rw[mul_neg_one] at u
  exact u.trans (neg_le_neg hw)
 have two:2<=l:=by omega
 have h2:(2:ℤ)^2<=2^l:=pow_le_pow_right₀ (by decide) two
 have small:64<=xKB (yR2 A B r):=by
  have le:=kXE (B:=B) input j J e gPow dPow (r:=r)
  have pw:(2:ℚ)^5<=2^j:=pow_le_pow_right₀ (by decide) (by omega)
  linarith only[le,pw]
 by_cases hs:l<=3
 ·have gd:=am lj two hs
  have paid:=Finset.sum_le_sum (s:=S) (fun x _ =>
    utD data input cut pole T₀ (moved data) j l uAU9 gd hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,uAU9,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at paid
  have bf:=ao lj two hs
  have uju:=Finset.sum_le_sum (s:=S) (fun x _ =>
    utD data input cut pole T₀ (moved data) j l uAVA bf hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,uAVA,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at uju
  have bt:=aw lj two hs
  have bo:=Finset.sum_le_sum (s:=S) (fun x _ =>
    utD data input cut pole T₀ (moved data) j l uAVB bt hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,uAVB,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at bo
  have aZ:((∑x∈S,(uhB D cut pole x:ℤ):ℤ):ℚ)<=(ujD D cut pole:ℚ):=by
   exact_mod_cast usT D cut pole S
  rcases (show l=2\/l=3 by omega) with atS|atS
  ·have ba:=ap lj two atS
   have aW:=Finset.sum_le_sum (s:=S) (fun x _ =>
     urc data input cut pole T₀ (moved data) j l uAVC 0 ba hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,uAVC,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at aW
   have be:=kzN (l:=l) lj (by omega)
   have aY:=Finset.sum_le_sum (s:=S) (fun x _ =>
     urc data input cut pole T₀ (moved data) j l uAA9 0 be hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,uAA9,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at aY
   have bq:=kzO (l:=l) lj (by omega)
   have b9:=Finset.sum_le_sum (s:=S) (fun x _ =>
     urc data input cut pole T₀ (moved data) j l uABA 0 bq hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,uABA,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at b9
   have bB:=kzQ (l:=l) lj atS
   have bx:=Finset.sum_le_sum (s:=S) (fun x _ =>
     urc data input cut pole T₀ (moved data) j l uAUs 1 bB hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,uAUs,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at bx
   have b7:=kzi (l:=l) lj (by omega)
   have aX:=Finset.sum_le_sum (s:=S) (fun x _ =>
     urc data input cut pole T₀ (moved data) j l long75_1_0 0 b7 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,long75_1_0,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at aX
   have bj:=kzk (l:=l) lj (by omega)
   have a_:=Finset.sum_le_sum (s:=S) (fun x _ =>
     urc data input cut pole T₀ (moved data) j l long75_1_1 0 bj hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,long75_1_1,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at a_
   have bu:=kzm (l:=l) lj (by omega)
   have bl:=Finset.sum_le_sum (s:=S) (fun x _ =>
     kVP data input cut pole T₀ (moved data) j l long75_1_2 44541 464046 bu hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,long75_1_2,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at bl
   exact ak ac (bound 4 h2) small paid uju bo aZ (Or.inl ⟨aX,a_,bl,bx,aW⟩) aY b9
  have ba:=aq lj two atS
  have aW:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc data input cut pole T₀ (moved data) j l uAVD 4 ba hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,uAVD,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at aW
  have be:=kzN (l:=l) lj (by omega)
  have aY:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc data input cut pole T₀ (moved data) j l uAA9 0 be hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,uAA9,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at aY
  have bq:=kzO (l:=l) lj (by omega)
  have b9:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc data input cut pole T₀ (moved data) j l uABA 0 bq hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,uABA,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at b9
  have b7:=kzn (l:=l) lj (by omega)
  have aX:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc data input cut pole T₀ (moved data) j l long75_2_0 0 b7 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,long75_2_0,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at aX
  have bj:=kzp (l:=l) lj (by omega)
  have a_:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc data input cut pole T₀ (moved data) j l long75_2_1 0 bj hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,long75_2_1,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at a_
  have bu:=kzF (l:=l) lj (by omega)
  have bl:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc data input cut pole T₀ (moved data) j l long75_2_2 33337 bu hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,long75_2_2,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at bl
  exact ak ac (bound 4 h2) small paid uju bo aZ (Or.inr ⟨bound 8 (show (2:ℤ)^3<=2^l from pow_le_pow_right₀ (by decide) (by omega)),aX,a_,bl,aW⟩) aY b9
 have late:4<=l:=by omega
 have h4:(2:ℤ)^4<=2^l:=pow_le_pow_right₀ (by decide) late
 have wide (h:4096<=xKB (yR2 A B r)):uwU (yR2 A B r)
    ((uby.denominator (D.gj 2)).natDegree:ℚ)
    cut.natDegree pole.natDegree T₀.natDegree (ujD D cut pole):=by
  have gd:=aR lj two late
  have paid:=Finset.sum_le_sum (s:=S) (fun x _ =>
    utD data input cut pole T₀ (moved data) j l uAU0 gd hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,uAU0,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at paid
  have bf:=aS lj two late
  have uju:=Finset.sum_le_sum (s:=S) (fun x _ =>
    utD data input cut pole T₀ (moved data) j l uAU1 bf hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,uAU1,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at uju
  have ba:=aT lj two late
  have aW:=Finset.sum_le_sum (s:=S) (fun x _ =>
    utD data input cut pole T₀ (moved data) j l uAU2 ba hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,uAU2,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at aW
  have bm:((∑x∈S,(uhB D cut pole x:ℤ):ℤ):ℚ)<=(ujD D cut pole:ℚ):=by
   exact_mod_cast usT D cut pole S
  have bt:=aj (j:=j) (l:=l) lj late
  have pay73:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc data input cut pole T₀ (moved data) j l u4n 2 bt hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,u4n,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at pay73
  have be:=kzT (l:=l) lj late
  have aY:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc data input cut pole T₀ (moved data) j l uAUv 0 be hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,uAUv,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at aY
  have bq:=kzU (l:=l) lj late
  have b9:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc data input cut pole T₀ (moved data) j l uAUw 0 bq hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,uAUw,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at b9
  have b7:=kzK (l:=l) lj late
  have aX:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc data input cut pole T₀ (moved data) j l long75_7_0 0 b7 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,long75_7_0,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at aX
  have bj:=kzL (l:=l) lj late
  have a_:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc data input cut pole T₀ (moved data) j l long75_7_1 0 bj hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,long75_7_1,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at a_
  exact aU ac (bound 16 h4) h paid uju aW bm pay73 aY b9 aX a_
 by_cases at4:l=4
 ·rcases kXM (B:=B) input j (by omega) J e Jn en gPow dPow S with ⟨lo,hi,mass⟩|up
  ·have gd:=aA lj two at4
   have paid:=Finset.sum_le_sum (s:=S) (fun x _ =>
     utD data input cut pole T₀ (moved data) j l uAUx gd hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,uAUx,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at paid
   have bf:=aB lj two at4
   have uju:=Finset.sum_le_sum (s:=S) (fun x _ =>
     utD data input cut pole T₀ (moved data) j l uAUy bf hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,uAUy,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at uju
   have aZ:((∑x∈S,(uhB D cut pole x:ℤ):ℤ):ℚ)<=(ujD D cut pole:ℚ):=by
    exact_mod_cast usT D cut pole S
   have ba:=aC lj two at4
   have aW:=Finset.sum_le_sum (s:=S) (fun x _ =>
     urc data input cut pole T₀ (moved data) j l uAUz 1 ba hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,uAUz,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at aW
   have be:=kzR lj at4
   have aY:=Finset.sum_le_sum (s:=S) (fun x _ =>
     urc data input cut pole T₀ (moved data) j l uAUt 2 be hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,uAUt,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at aY
   have b7:=kzG lj at4
   have aX:=Finset.sum_le_sum (s:=S) (fun x _ =>
     urc data input cut pole T₀ (moved data) j l long75_3_0 464 b7 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,long75_3_0,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at aX
   exact aD ac (bound 16 h4) lo mass paid uju aZ aW aY aX
  exact wide up
 have h5:(2:ℤ)^5<=2^l:=pow_le_pow_right₀ (by decide) (by omega)
 by_cases at5:l=5
 ·rcases kXN (B:=B) input j (by omega) J e Jn en gPow dPow S with ⟨lo,hi,mass⟩|up
  ·have gd:=aF lj two at5
   have paid:=Finset.sum_le_sum (s:=S) (fun x _ =>
     utD data input cut pole T₀ (moved data) j l uAU6 gd hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,uAU6,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at paid
   have bf:=aG lj two at5
   have uju:=Finset.sum_le_sum (s:=S) (fun x _ =>
     utD data input cut pole T₀ (moved data) j l uAU7 bf hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,uAU7,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at uju
   have aZ:((∑x∈S,(uhB D cut pole x:ℤ):ℤ):ℚ)<=(ujD D cut pole:ℚ):=by
    exact_mod_cast usT D cut pole S
   have ba:=aH lj two at5
   have aW:=Finset.sum_le_sum (s:=S) (fun x _ =>
     urc data input cut pole T₀ (moved data) j l uAU8 5 ba hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,uAU8,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at aW
   have b7:=kzH lj at5
   have aX:=Finset.sum_le_sum (s:=S) (fun x _ =>
     urc data input cut pole T₀ (moved data) j l long75_4_0 0 b7 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,long75_4_0,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at aX
   have bj:=kzI lj at5
   have a_:=Finset.sum_le_sum (s:=S) (fun x _ =>
     urc data input cut pole T₀ (moved data) j l long75_4_1 0 bj hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,long75_4_1,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at a_
   exact aI ac (bound 32 h5) lo mass paid uju aZ aW aX a_
  exact wide up
 have h6:(2:ℤ)^6<=2^l:=pow_le_pow_right₀ (by decide) (by omega)
 by_cases at6:l=6
 ·rcases kXG (B:=B) input j (by omega) J e Jn en gPow dPow S with ⟨gap,hm⟩|⟨lo,hi,mass⟩|up
  ·exact (special ⟨at6,gap⟩).elim
  ·have gd:=aJ lj two at6
   have paid:=Finset.sum_le_sum (s:=S) (fun x _ =>
     utD data input cut pole T₀ (moved data) j l uAU3 gd hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,uAU3,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at paid
   have bf:=aK lj two at6
   have uju:=Finset.sum_le_sum (s:=S) (fun x _ =>
     utD data input cut pole T₀ (moved data) j l uAU4 bf hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,uAU4,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at uju
   have aZ:((∑x∈S,(uhB D cut pole x:ℤ):ℤ):ℚ)<=(ujD D cut pole:ℚ):=by
    exact_mod_cast usT D cut pole S
   have ba:=aL lj two at6
   have aW:=Finset.sum_le_sum (s:=S) (fun x _ =>
     urc data input cut pole T₀ (moved data) j l uAU5 1 ba hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,uAU5,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at aW
   have be:=kzS lj at6
   have aY:=Finset.sum_le_sum (s:=S) (fun x _ =>
     urc data input cut pole T₀ (moved data) j l uAUu 4 be hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,uAUu,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at aY
   have b7:=kzJ lj at6
   have aX:=Finset.sum_le_sum (s:=S) (fun x _ =>
     urc data input cut pole T₀ (moved data) j l long75_5_0 48986 b7 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,long75_5_0,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at aX
   exact aM ac (bound 64 h6) lo mass paid uju aZ aW aY aX
  exact wide up
 have h7:(2:ℤ)^7<=2^l:=pow_le_pow_right₀ (by decide) (by omega)
 rcases kXO (B:=B) input j (by omega) J e Jn en gPow dPow S with ⟨lo,mass⟩|up
 ·have bC:l=7:=by
   have le:=kXE (B:=B) input j J e gPow dPow (r:=r)
   by_contra h
   have pw:(2:ℚ)^11<=2^j:=pow_le_pow_right₀ (by decide) (by omega)
   linarith only[le,pw,lo]
  have gd:=aN lj two bC
  have paid:=Finset.sum_le_sum (s:=S) (fun x _ =>
    utD data input cut pole T₀ (moved data) j l uAVE gd hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,uAVE,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at paid
  have bf:=aO lj two bC
  have uju:=Finset.sum_le_sum (s:=S) (fun x _ =>
    utD data input cut pole T₀ (moved data) j l uAVF bf hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,uAVF,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at uju
  have ba:=aP lj two bC
  have aW:=Finset.sum_le_sum (s:=S) (fun x _ =>
    utD data input cut pole T₀ (moved data) j l uAVG ba hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,uAVG,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at aW
  have bm:((∑x∈S,(uhB D cut pole x:ℤ):ℤ):ℚ)<=(ujD D cut pole:ℚ):=by
   exact_mod_cast usT D cut pole S
  have bt:=aj (j:=j) (l:=l) lj (by omega)
  have pay73:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc data input cut pole T₀ (moved data) j l u4n 2 bt hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,u4n,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at pay73
  exact aQ ac (bound 128 h7) lo.ge mass paid uju aW bm pay73
 exact wide up
end
end
end
end ProximityPrize.SubmissionBinaryLower.T60
