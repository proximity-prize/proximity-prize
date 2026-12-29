import ProximityPrize.SubmissionBinaryLower.F3Contact73
import ProximityPrize.SubmissionBinaryLower.ThinSite69
import ProximityPrize.SubmissionBinaryLower.TShiftPoint70
import ProximityPrize.SubmissionBinaryLower.TJoinBase72
import ProximityPrize.SubmissionBinaryLower.LogAccount72
import ProximityPrize.SubmissionBinaryLower.FlatPoint74
import ProximityPrize.SubmissionBinaryLower.EvenRows74
import ProximityPrize.SubmissionBinaryLower.FlatCost72
set_option Elab.async false
set_option linter.all false
noncomputable section
section
set_option maxHeartbeats 1200000
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh ube ubQ
theorem uCEJ {kind:TerminalSiteKind} {s:TerminalPointNumbers} {db dp dt b u n D:ℤ}
 (pr:TerminalPointRows kind s) (mv:ukf db dp dt kind s)
 (ft:Frame 5 0 kind.lowAllowance b kind.threeCredit s.determinantRoot
  (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
  s.secondNumerator s.leading s.secondDenominator u n D)
 (_dbn:0<=db) (tw:(s.finalSource+u)%8<=1)
 (nd:u=0->0<n->0<s.secondNumerator->n-n%2<=D/\(D+s.finalSource<=0\/8∣D+2*s.finalSource))
 (ds:s.secondDenominator+s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
  (2*s.terminalDenominator+s.finalSource)-s.finalSource-1<=D+u):
 let k:=s.determinantRoot
 let e:=s.finalSource
 let r:=2*s.terminalDenominator+e
 let g:=s.secondNumerator
 let w:=g-s.firstDirection
 let i:=kind.lowAllowance
 404*db+316*dp-632*dt<=157*k+159*r-2*e+69*w-298*g+88*i+157*D:=by
 dsimp only
 have ok:=uCD9 ft tw nd ds
 rcases mv with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,raw⟩|⟨rfl,rfl,_,_,_⟩
 ·simpa using ok
 ·obtain ⟨k,r,w,e⟩:=raw.paid pr
  have ou:=ft.ord
  have zd:=ft.zd
  norm_num at ou zd
  have hd:=ft.lo
  have gg:=raw.noG
  have lo:=raw.low
  clear*-k r w e ou zd hd gg lo
  omega
 clear*-ok;omega
end ProximityPrize.SubmissionBinaryLower.T60
end
section
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
open ube ufC BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1600000
local notation "K" =>BinaryIRSProfile.Field
local notation "L" =>AlgebraicClosure K
local notation "E" =>FractionRing K[X]
local notation "EL" =>FractionRing L[X]
local notation "ext" =>extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
open scoped Matrix
set_option maxRecDepth 7500
private theorem uAeg {v:K[X]} (vn:v≠0) (S:Finset L)
 (hv:terminalSupport (ext (planeMap v))⊆S):
 (∑ x∈S,ord x (ext (planeMap v)))=(v.natDegree:ℤ):=by
 have nz:planeMap v≠0:=fun he =>
  vn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using he))
 rw[ucW _ S hv,uec _ _ nz,spatialDegree_algebraMap]
set_option maxHeartbeats 4700000 in
theorem uCEI (data:A.TerminalData B r) (input:NativeInputs A r)
 (J e:K[X]) (Jn:J≠0) (en:e≠0)
 (gPow:A.secondG B=J^(2^5)) (dPow:B.den=e^(2^5))
 (df₂:(J*e).derivative≠0)
 (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^(2^0))
 (cut pole root:K[X]) (tn:root≠0) (cn:cut≠0) (pn:pole≠0)
 (moved:∀ data:A.TerminalData B r,um0 data cut pole root)
 (h3:Z5.Hard72 (ext (A.terminalY B)) f)
 (dlog:rationalDerivative (ext (planeMap (D.gj 1)/planeMap Ndom)*ext data.direction)=0)
 (bc:rationalDerivative (uuL A B)=0)
 :XmL (terminalCoordinates A B r) cut.natDegree pole.natDegree root.natDegree:=by
 let y₀:=ext (A.terminalY B)
 let S:=why A B ∪ terminalSupport (rationalDerivative f/f)
 have hp:=at_frame data input 5 0 (by decide) (.inr (by decide)) J e Jn en gPow dPow f df hf
 have fn:=Z5.nz df
 obtain ⟨δ,de,sites⟩:=uAvA data input J e Jn en gPow dPow df₂ f df hf h3
 let χ:=rationalDerivative (uuL A B)
 let den:=ext (planeMap B.den)
 let g₀:=ext (planeMap (A.secondG B))
 let S₀:=S ∪ terminalSupport δ ∪ terminalSupport χ ∪ terminalSupport den ∪
  terminalSupport (ext (planeMap root)) ∪ terminalSupport (ext (planeMap cut)) ∪
  terminalSupport (ext (planeMap pole))
 have le:S⊆S₀:=by dsimp only[S₀];intro x hx;simp[hx]
 have ac:=account data input 5 J e Jn en gPow dPow df₂ S₀ (Finset.subset_union_left.trans le)
 have dn:=wnJ f fn df S₀ (Finset.subset_union_right.trans le)
 have ts:=uAeg tn S₀ (by dsimp only[S₀];intro x hx;simp only [Finset.mem_union,hx,true_or,or_true])
 have cs:=uAeg cn S₀ (by dsimp only[S₀];intro x hx;simp only [Finset.mem_union,hx,true_or,or_true])
 have ps:=uAeg pn S₀ (by dsimp only[S₀];intro x hx;simp only [Finset.mem_union,hx,true_or,or_true])
 have pt (x:L):
  let k:=ord x (ext A.terminalK)
  let e:=ord x (ext (A.terminalY B))
  let r:=2*ord x (ext (A.terminalD B))+e
  let g:=ord x (ext (planeMap (A.secondG B)))
  let w:=g-ord x (ext R)
  let i:=ucY D x
  let b:=uem D x
  let v:=udQ D x
  let d:=ord x (rationalDerivative f/f)
  404*ord x (ext (planeMap cut))+316*ord x (ext (planeMap pole))-632*ord x (ext (planeMap root))<=157*k+159*r-2*e+69*w-298*g+88*i+157*d:=by
  obtain ⟨kind,site⟩:=ujT D input.cap x
  obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
   input.Tn input.norm input.width input.cap input.primitive x site
  obtain ⟨_,ai,av⟩:=site.site_values
  have ft:=hp x
  rw[ai,av] at ft
  dsimp only
  rw[ai]
  have nn:0<=ord x (ext (planeMap cut)):=by
   rw[ucj];exact Int.natCast_nonneg _
  have st:=sites x
  have parts:=uAu9 data x J e gPow dPow df hf pr dlog
  have pm:=moved data x m kind site pr
  have eq:=parts.1 bc
  have cost:=uCEJ (u:=ord x f) (n:=ord x (f+1))
   (D:=ord x (rationalDerivative f/f)) pr pm ft nn st.1 st.2.1 eq
  exact cost
 have pay:=Finset.sum_le_sum (s:=S₀) (fun x _ =>pt x)
 simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,ts,cs,ps] at pay
 exact uCEH ac dn pay
end ProximityPrize.SubmissionBinaryLower.T60
end
section
set_option maxHeartbeats 2800000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh ube ubQ
structure xHC (i k r e w g a u h:ℤ):Prop where
 low: -i-((-i-w)%2)<=h
 one:g=0->r=1->k=0->w=0->i=0->2<=h
 high:0<u->r+i<2*g->min (u-1-i) (min (g-(r+i)/2-1-i) (2*r-e-a))<=h
theorem uCTy {i b v k r e w g a z u n D h:ℤ}
 (ft:Frame 5 0 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (nd:u=0->0<n->n-n%2<=D)
 (fee:xHC i k r e w g a u h):
 0<=9*k+7*r-2*e-2*w-9*g+17*i-22*v+9*D+2*h:=by
 have ii:=ft.st.ii
 have iv:=ft.st.iv
 have vn:=ft.st.vn
 have en:=ft.st.en
 have eu:=ft.st.eu
 have er:=ft.st.er
 have ki:=ft.st.k
 have rn:=ft.st.rn
 have so:4*v-3*i<=2*k-w:=by
  have p:=ft.st.so
  have q:=ft.st.bn
  omega
 have an:=ft.an
 have lo:=ft.lo
 have ff:=fee.low
 have sh:=mid.shift
 have od:=ft.ord
 have gd:=ft.gd
 have ca:=ft.cases
 norm_num at ca od gd
 rcases ca with ⟨gz,wr,_,vr,dd⟩|⟨gp,zz,ve,ca⟩
 ·have sp:=fee.one gz
  clear*-ii vn iv en eu er rn so an lo sh ff sp gz wr vr dd
  by_cases q:v=1
  ·obtain ⟨r2,wn,ww⟩:=vr q
   by_cases ww1:w<0
   ·specialize ww ww1;omega
   omega
  by_cases hh:r=1/\k=0/\w=0/\i=0
  ·have p:=sp hh.1 hh.2.1 hh.2.2.1 hh.2.2.2
   omega
  have vv:v=0:=by omega
  rcases (show i=0\/i=1 by omega) with j|j
  ·by_cases k0:k=0
   ·by_cases w0:w=0<;>omega
   have kn:0<k:=by omega
   by_cases w0:w<=0<;>omega
  by_cases k0:k=-1
  ·by_cases w0:w<=0<;>omega
  omega
 have gg:32<=g:=by omega
 rcases ca with ⟨gr,_,alt,_,_⟩|⟨kr,dg₀,_,uz,nn,alt⟩|⟨w0,w1,w2,_⟩
 ·clear*-ii vn iv en eu so an gg lo sh ff gr alt
  omega
 ·have ge:g%2=0:=by omega
  have dn:=nd uz nn
  have dn0:0<=D:=by omega
  have dg:g-D<=r+i:=by omega
  clear*-ii vn iv en eu er ki so an gg dn dn0 dg sh ff ge ve kr alt
  have wc:w=r-k:=by omega
  by_cases small:r<=5
  ·have rr:r=0\/r=1\/r=2\/r=3\/r=4\/r=5:=by omega
   rcases rr with r0|r0|r0|r0|r0|r0<;>(by_cases v1:v=1<;>first | omega | (specialize ve v1;omega))
  omega
 ·have up:=fee.high
  have gl:g=32\/64<=g:=by omega
  clear*-ii vn iv en eu so an gg lo ff up od zz w0 w1 w2 gl
  by_cases pp:0<u/\r+i<2*g
  ·specialize up pp.1 pp.2
   rw[min_le_iff,min_le_iff] at up
   rcases up with f|f|f
   ·omega
   ·have h2:2*g-r-3*i-2<=2*h:=by omega
    have d0: -1<=D:=by omega
    have main:r+7*a-4*e-i-22<=2*(9*k+7*r-2*e-2*w-9*g+17*i-22*v+9*D+2*h):=by omega
    by_cases good:0<=r+7*a-4*e-i-22
    ·omega
    have az:a=0:=by omega
    have gx:g=32:=by omega
    have rx:r=21\/r=22\/r=23\/r=24\/r=25\/r=26:=by omega
    have ux:42<=u->42<=D+u:=by omega
    rcases rx with r0|r0|r0|r0|r0|r0<;>rcases (show i=0\/i=1 by omega) with ic|ic<;>omega
   omega
  omega
set_option maxHeartbeats 3200000 in
theorem zCa {i b v k r e w g a z u n D middle fd cross y₀ h χ:ℤ}
 (ft:Frame 5 0 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (middleLower:-i<=middle)
 (low:-i-((-i-w)%2)<=h) (mlow:middle-(middle-w)%2<=h)
 (one:g=0->r=1->k=0->w=0->i=0->2<=h)
 (high:0<u->r+i<2*g->min (min (middle+u-1) (middle+g-(r+i)/2-1)) (2*r-e-a)<=h)
 (tw:(e+u)%8<=1)
 (near:u=0->0<n->0<g->n-n%2<=D/\(D+e<=0\/8∣D+2*e))
 (near8:u=0->0<n->0<g->(n+e)%8<=1)
 (strong:0<g->r+i<2*g->w+r<a+2*g->u=0/\0<n/\
  (a+2*g-w-r<=n\/2*g-r-i<=2*n))
 (source:g=0->e=1->i+v=0)
 (polar:g=0->(w<=0\/1<=i\/2<=a))
 (node:0<g->i<=e)
 (three:v=1->a=1/\2<=middle)
 (first:0<=fd) (cn:0<=cross) (cl:2*cross<=r+i)
 (mass:middle+a-y₀+4*cross=2*r) (yn:0<=y₀) (yl:y₀<=1)
 (charge:LogContactZero72 r e w g a z middle fd cross u n D h\/
  LogContact72 r e w g a z middle fd cross u n D χ h):
 0<=7*k+7*r-6*e-3*w-7*g+48*i-8*b-20*v+7*D+3*h+35*z:=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,dl,cf⟩:=ft
 norm_num at cf ord gd zd
 let P:=7*k+7*r-6*e-3*w-7*g+48*i-8*b-20*v+7*D+3*h+35*z
 change 0<=P
 have ih:-i-1<=h:=by clear*-low;omega
 have mh:middle-1<=h:=by clear*-mlow;omega
 have dbase:-1<=D:=by clear*-dl;omega
 have vb:v=0\/v=1:=by clear*-ii vn iv;omega
 have hthree:-i-1+2*v<=h:=by
  rcases vb with vz|vo
  ·clear*-ih vz;omega
  have m2:=(three vo).2
  clear*-ii mh m2 vo
  omega
 rcases cf with ⟨gz,wi,zero,v3,zl⟩|⟨gp,zz,ve,caseG⟩
 ·have mth:=mid.three gz
  have sm:=mid.small gz
  have ss:=source gz
  have sh:=mid.shift
  have hw (rr:r=1):w<=0:=by
   have e1:e=1:=by clear*-rr er en eu;omega
   have i0:i=0:=by have p:=ss e1;clear*-p ii vn;omega
   have sw:w≠1:=sm rr
   clear*-wi rr sw i0
   omega
  have vv (im:0 < i+v):e=0:=by
   by_contra! h
   have e1:e=1:=by clear*-en eu h;omega
   have p:=ss e1
   clear*-p im
   omega
  have hk0 (ee:e=1) (kk:k=0) (ww:w=0):2<=h:=by
   have aa:a=0:=by clear*-en eu er rn ee kk ww gz sh an;omega
   have i0:i=0:=by have j:=ss ee;clear*-j ii vn;omega
   have mm:2<=middle:=by clear*-er ee cl mass aa yn i0;omega
   clear*-mlow mm ww
   omega
  have h0 (ii0:i=0) (ww:w=0):0<=h:=by clear*-low ii0 ww;omega
  have left(d:-k+r-w<=D):14*r-6*e-10*w+48*i-8*b-20*v+3*h<=P:=by
   dsimp only[P]
   clear*-d gz zn
   omega
  have right(d:k-r+w<=D):14*k+4*w-6*e+48*i-8*b-20*v+3*h<=P:=by
   dsimp only[P]
   clear*-d gz zn
   omega
  rcases vb with v0|v1
  ·have is:i=0\/i=1:=by clear*-ii iv v0;omega
   rcases is with i0|i1
   ·have b0:b=0:=by clear*-bn bi i0;omega
    rcases zl with d|d
    ·have est:=left (by clear*-d;omega)
     by_cases ww:w=0
     ·have hh:=h0 i0 ww
      clear*-est en eu er rn b0 v0 i0 ww hh
      omega
     by_cases rr:r=1
     ·have wz:=hw rr
      clear*-est ih en eu rr wz b0 v0 i0
      omega
     clear*-est ih en eu er rn wi rr ww b0 v0 i0
     omega
    have est:=right d
    by_cases ww:w<0
    ·have wz:=zero ww
     clear*-est ih en eu ww wz b0 v0 i0
     omega
    by_cases kk:k=0
    ·have w0:w=0:=by clear*-ww kk so v0 i0 b0;omega
     by_cases ee:e=1
     ·have hh:=hk0 ee kk w0
      clear*-est ee kk w0 hh b0 v0 i0
      omega
     have hh:=h0 i0 w0
     clear*-est en eu ee kk w0 hh b0 v0 i0
     omega
    clear*-est ih en eu ww kk ki b0 v0 i0
    omega
   have e0:=vv (by omega)
   rcases zl with d|d
   ·have est:=left (by clear*-d;omega)
    clear*-est ih rn wi bi e0 v0 i1
    omega
   have est:=right d
   by_cases ww:w<0
   ·have wz:=zero ww
    clear*-est ih ww wz bi e0 v0 i1
    omega
   clear*-est ih ww ki bi e0 v0 i1
   omega
  have i0:i=0:=by clear*-ii iv v1;omega
  have b0:b=0:=by clear*-bn bi i0;omega
  have e0:=vv (by omega)
  have ⟨r2,wz,wextra⟩:=v3 v1
  have m2:=(three v1).2
  rcases zl with d|d
  ·have est:=left (by clear*-d;omega)
   clear*-est v1 i0 b0 e0 r2 wz mh m2
   omega
  have est:=right d
  by_cases ww:w<0
  ·have extra:=wextra ww
   clear*-est mth v1 i0 b0 e0 ww extra r2 mh m2
   omega
  have hh:2<=h:=by
   have eq:w=0:=by clear*-ww wz;omega
   clear*-eq m2 mlow
   omega
  clear*-est mth v1 i0 b0 e0 ww wz r2 hh
  omega
 have g32:32<=g:=by clear*-gp gd;omega
 rcases caseG with ⟨gr,fb,gc,wl,wr⟩|⟨ke,dg,vr,u0,np,nl⟩|⟨we,wb,wf,va⟩
 ·have bound:14*(r-g)+w-32<=2*P:=by
   dsimp only[P]
   clear*-ii so bi eu hthree dbase zz
   omega
  rcases fb with tight|wide
  ·clear*-bound tight gr g32
   omega
  by_cases wh:0<=w
  ·clear*-bound wide wh g32 ii iv vn
   omega
  have sh:=mid.shift
  dsimp only[P]
  clear*-sh wh wide gr g32 ii iv vn bi so hthree dbase en eu zz an
  omega
 ·have nd:=near u0 np (by omega:0<g)
  have de:n-1<=D:=by clear*-nd;omega
  have dn:0<=D:=by clear*-nd np;omega
  have ws:3*w<=2*r+3*i-b-4*v:=by clear*-ke so;omega
  have large:r>=29->0<=P:=by
   intro rr
   dsimp only[P]
   clear*-rr ke dg ws en eu ii bi vn iv hthree zz
   omega
  by_cases rr:r>=29
  ·exact large rr
  rcases nl with lhs|rhs
  ·have dd:a+2*g-w-r-1<=D:=by clear*-lhs de;omega
   dsimp only[P]
   clear*-rr ke dd ws g32 en eu ii bi vn iv hthree zz an
   omega
  have dd:2*g-r-i-2<=2*D:=by clear*-rhs de;omega
  by_cases r5:5<=r
  ·dsimp only[P]
   clear*-r5 ke dd ws en eu ii bi vn iv hthree zz
   omega
  have ve1:v=1->e=1:=ve
  have rn4:r<=4:=by omega
  have de8:8∣D+2*e:=nd.2.resolve_left (by clear*-g32 dg rn4 ii iv vn en;omega)
  have gg8:8∣g:=by clear*-gd;omega
  have strongD:g-2*e<=D:=by
   obtain ⟨p,hp⟩:=de8
   obtain ⟨q,hq⟩:=gg8
   clear*-hp hq dg rn4 ii vn iv en
   omega
  have ip:=node (by omega:0<g)
  have iRange:i=0\/i=1:=by clear*-ii vn iv;omega
  rcases iRange with i0|i1
  ·have b0:b=0:=by clear*-bn bi i0;omega
   rcases vb with v0|v1
   ·by_cases e0:e=0
    ·by_cases k0:k=0
     ·have w0:w=0:=by clear*-ke k0 ws i0 b0 v0 rn;omega
      have h0:0<=h:=by clear*-low w0 i0;omega
      dsimp only[P]
      clear*-h0 k0 w0 i0 b0 v0 e0 rn zz strongD
      omega
     dsimp only[P]
     clear*-k0 ke ws rn e0 i0 b0 v0 ih zz strongD
     omega
    have e1:e=1:=by clear*-en eu e0;omega
    have rs:r=1\/r=3:=by clear*-e1 er rn rn4;omega
    rcases rs with r1|r3
    ·have d1:g<=D:=by
      obtain ⟨p,hp⟩:=de8
      obtain ⟨q,hq⟩:=gg8
      clear*-hp hq dd i0 r1 e1
      omega
     dsimp only[P]
     clear*-r1 e1 i0 b0 v0 ws ke ih zz d1
     omega
    by_cases w2:w=2
    ·have h0:0<=h:=by clear*-w2 i0 low;omega
     dsimp only[P]
     clear*-r3 e1 i0 b0 v0 w2 ke h0 zz strongD
     omega
    dsimp only[P]
    clear*-r3 e1 i0 b0 v0 w2 ws ke ih zz strongD
    omega
   have e1:=ve1 v1
   have rs:r=3:=by have r2:=vr v1;clear*-e1 r2 er rn4;omega
   dsimp only[P]
   clear*-rs e1 i0 b0 v1 ws ke hthree zz strongD
   omega
  have e1:e=1:=by clear*-ip eu i1;omega
  have v0:v=0:=by clear*-vn iv i1;omega
  dsimp only[P]
  clear*-rn e1 i1 v0 ws ke bi ih zz strongD
  omega
 have cut:2*r-e-a<=h\/D+u<=h-middle\/g+fd-cross-1<=h-middle:=by
  by_cases hh:2*r-e-a<=h
  ·exact .inl hh
  have ordered (j:ℤ) (o:ContactOrder72 h (2*r-e-a) j):j=h:=by
   unfold ContactOrder72 at o
   clear*-hh o
   omega
  have main:z+a+2*g-w-r=0:=by clear*-zz we;omega
  rcases charge with c|c
  ·have eq:=ordered _ c.derivative.1
   exact .inr (.inl (by clear*-eq main;omega))
  have clow:=c.chi_lower.1
  rcases c.derivative with ⟨he,_⟩|⟨j,jo,_,_,fj⟩
  ·exact False.elim (hh (le_of_eq he.symm))
  rw[ordered _ jo,main,zero_add] at fj
  unfold ContactOrder72 at fj
  clear*-fj clow
  omega
 have common:w+14*r-12*e-14*g+66*i-12*v-14+6*h<=2*P:=by
  dsimp only[P]
  clear*-so bi dbase zz
  omega
 have gr:3*r>=2*g+a-i+4*v:=by clear*-we wb;omega
 have shape:6*g+5*a+2*e<=9*r+5*i+2:=by clear*-we wf;omega
 rcases cut with hi|ju|hcross
 ·have est:25*r-12*g-18*e-5*a+66*i-12*v-14<=2*P:=by
   clear*-common we hi
   omega
  clear*-est shape gr g32 eu ii iv vn an
  omega
 ·have est₀:13*r-12*g+a-12*e+66*i-12*v-20+6*middle<=2*P:=by
   clear*-common we mh
   omega
  have est₁:6*g-2*r+10*a-12*e+60*i-20+6*middle<=2*P:=by
   dsimp only[P]
   clear*-zz so bi ju ord dbase we
   omega
  clear*-est₀ est₁ g32 eu ii iv vn an middleLower
  omega
 have est:25*r-6*g-5*a-12*e+66*i-12*v-20-30*cross+6*y₀+6*fd<=2*P:=by
  clear*-common hcross mass we
  omega
 by_cases iz:i=0
 ·by_cases ez:e=0
  ·have v0:v=0:=by clear*-ez ve vb;omega
   clear*-est shape gr g32 an cl first yn iz ez v0
   omega
  have e1:e=1:=by clear*-en eu ez;omega
  have tight:2*cross<=r-1:=by clear*-cl er iz e1;omega
  have est':10*r-6*g-5*a-12*v-17<=2*P:=by
   clear*-est tight iz e1 first yn
   omega
  rcases vb with v0|v1
  ·clear*-est' shape gr iz e1 v0 g32 an
   omega
  have a1:=va v1
  by_cases rr:29<=r
  ·clear*-est' shape rr iz e1 v1
   omega
  have g0:g=32:=by clear*-gd g32 gr rr iz a1 v1;omega
  clear*-est' gr iz g0 a1 v1
  omega
 have i1:i=1:=by clear*-ii iv vn iz;omega
 have v0:v=0:=by clear*-i1 iv vn;omega
 clear*-est cl shape gr g32 an yn eu first i1 v0
 omega
end ProximityPrize.SubmissionBinaryLower.T60
end
section
set_option maxHeartbeats 1400000
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh ube ubQ
private theorem uCTv {kind:TerminalSiteKind} {s:TerminalPointNumbers}
 (pr:TerminalPointRows kind s)
 (gz:s.secondNumerator=0) (r:2*s.terminalDenominator+s.finalSource=1)
 (k:s.determinantRoot=0) (w:s.secondNumerator-s.firstDirection=0)
 (i:kind.lowAllowance=0):2<=s.middle:=by
 have h0:=pr.uiX
 have h1:=pr.first_factor
 have h2:=pr.second_factor
 have h3:=pr.first_source_simple
 have h4:=pr.D_eq
 have h5:=pr.cross_polynomial_nonneg
 have h6:=pr.w_eq
 have h7:=pr.phi_eq
 have h8:=pr.polar_eq
 have h9:=pr.polar_triangle
 have h10:=pr.root_triangle
 have h11:=pr.shift_triangle
 have h12:=pr.first_numerator_nonneg
 clear*-h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 gz r k w i
 omega
theorem uCT3 {kind:TerminalSiteKind} {s:TerminalPointNumbers} {db dp dt b u n D h:ℤ}
 (pr:TerminalPointRows kind s) (mv:ukf db dp dt kind s)
 (ft:Frame 5 0 kind.lowAllowance b kind.threeCredit s.determinantRoot
  (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
  s.secondNumerator s.leading s.secondDenominator u n D)
 (mid:Middle69 kind.lowAllowance kind.threeCredit s.determinantRoot
  (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
  s.secondNumerator s.leading)
 (nd:u=0->0<n->n-n%2<=D)
 (dbn:0<=db)
 (fee:∀ l:ℤ,l<=s.middle->
  l-(l-(s.secondNumerator-s.firstDirection))%2<=h/\
  (0<u->2*s.terminalDenominator+s.finalSource+kind.lowAllowance<2*s.secondNumerator->
   min (min (l+u-1) (l+s.secondNumerator-(2*s.terminalDenominator+s.finalSource+kind.lowAllowance)/2-1))
    (2*(2*s.terminalDenominator+s.finalSource)-s.finalSource-s.leading)<=h)):
 let k:=s.determinantRoot
 let e:=s.finalSource
 let r:=2*s.terminalDenominator+e
 let g:=s.secondNumerator
 let w:=g-s.firstDirection
 let i:=kind.lowAllowance
 let v:=kind.threeCredit
 27*db+16*dp-32*dt<=9*k+7*r-2*e-2*w-9*g+17*i-22*v+9*D+2*h:=by
 dsimp only
 have ok:=uCTy ft mid nd (h:=h) (by
  have lm:=fee _ pr.middle_lower
  refine ⟨lm.1,?_,?_⟩
  ·intro gz r k w i
   have pp:=(fee 2 (uCTv pr gz r k w i)).1
   rw[w] at pp
   exact pp
  ·intro up rg
   have pp:=lm.2 up rg
   clear*-pp
   omega)
 rcases mv with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,raw⟩|⟨rfl,rfl,_,_,_⟩
 ·simpa using ok
 ·obtain ⟨k,r,w,e⟩:=raw.paid pr
  have ou:=ft.ord
  have zd:=ft.zd
  norm_num at ou zd
  have hd:=ft.lo
  have gg:=raw.noG
  have lo:=raw.low
  have three:=raw.three
  have an:=ft.an
  have lm:=raw.middle
  have hh:=(fee _ (le_of_eq lm.symm)).1
  clear*-k r w e ou zd hd gg lo three an lm hh dbn
  omega
 clear*-ok;omega
theorem zdU {kind:TerminalSiteKind} {s:TerminalPointNumbers}
 {b u n D χ h:ℤ} (pr:TerminalPointRows kind s)
 (ft:Frame 5 0 kind.lowAllowance b kind.threeCredit s.determinantRoot
  (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
  s.secondNumerator s.leading s.secondDenominator u n D)
 (mid:Middle69 kind.lowAllowance kind.threeCredit s.determinantRoot
  (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
  s.secondNumerator s.leading)
 (tw:(s.finalSource+u)%8<=1)
 (nd:u=0->0<n->0<s.secondNumerator->n-n%2<=D/\(D+s.finalSource<=0\/8∣D+2*s.finalSource))
 (near:u=0->0<n->0<s.secondNumerator->(n+s.finalSource)%8<=1)
 (strong:0<s.secondNumerator->
  2*s.terminalDenominator+s.finalSource+kind.lowAllowance<2*s.secondNumerator->
  (s.secondNumerator-s.firstDirection)+(2*s.terminalDenominator+s.finalSource)<s.leading+2*s.secondNumerator->
  u=0/\0<n/\(s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
   (2*s.terminalDenominator+s.finalSource)<=n\/
   2*s.secondNumerator-(2*s.terminalDenominator+s.finalSource)-kind.lowAllowance<=2*n))
 (source:s.secondNumerator=0->s.finalSource=1->kind.lowAllowance+kind.threeCredit=0)
 (pole:s.secondNumerator=0->s.secondNumerator-s.firstDirection<=0\/1<=kind.lowAllowance\/2<=s.leading)
 (node:0<s.secondNumerator->kind.lowAllowance<=s.finalSource)
 (fee:∀ l:ℤ,l<=s.middle->
  l-(l-(s.secondNumerator-s.firstDirection))%2<=h/\
  (0<u->2*s.terminalDenominator+s.finalSource+kind.lowAllowance<2*s.secondNumerator->
   min (min (l+u-1) (l+s.secondNumerator-(2*s.terminalDenominator+s.finalSource+kind.lowAllowance)/2-1))
    (2*(2*s.terminalDenominator+s.finalSource)-s.finalSource-s.leading)<=h))
 (contact:LogContactZero72 (2*s.terminalDenominator+s.finalSource) s.finalSource
  (s.secondNumerator-s.firstDirection) s.secondNumerator s.leading s.secondDenominator
  s.middle s.firstDenominator s.crossPolynomial u n D h\/
  LogContact72 (2*s.terminalDenominator+s.finalSource) s.finalSource
   (s.secondNumerator-s.firstDirection) s.secondNumerator s.leading s.secondDenominator
   s.middle s.firstDenominator s.crossPolynomial u n D χ h):
 0<=7*s.determinantRoot+7*(2*s.terminalDenominator+s.finalSource)-6*s.finalSource-
  3*(s.secondNumerator-s.firstDirection)-7*s.secondNumerator+48*kind.lowAllowance-
  8*b-20*kind.threeCredit+7*D+3*h+35*s.secondDenominator:=by
 have fp:=pr.first_factor
 have sp:=pr.second_factor
 have bb:=pr.D_eq
 have lo:=pr.uiX
 have initial:=pr.first_source_simple
 have cut:2*s.crossPolynomial<=2*s.terminalDenominator+s.finalSource+kind.lowAllowance:=by
  clear*-sp bb lo
  omega
 have mass:s.middle+s.leading-s.initialSource+4*s.crossPolynomial=2*(2*s.terminalDenominator+s.finalSource):=by
  clear*-fp sp bb
  omega
 have one (gz:s.secondNumerator=0) (r:2*s.terminalDenominator+s.finalSource=1)
  (k:s.determinantRoot=0) (w:s.secondNumerator-s.firstDirection=0) (i:kind.lowAllowance=0):2<=h:=by
  have b:=(fee 2 (uCTv pr gz r k w i)).1
  rw[w] at b
  exact b
 have three (v:kind.threeCredit=1):s.leading=1/\2<=s.middle:=by
  have e:kind=.three:=by cases kind<;>simp_all [TerminalSiteKind.threeCredit]
  exact ⟨pr.three_leading e,pr.three_middle e⟩
 exact zCa ft mid pr.middle_lower (fee _ pr.middle_lower).1 (fee _ le_rfl).1
  one (fee _ le_rfl).2 tw nd near strong source pole node three pr.first_denominator_nonneg
  pr.cross_polynomial_nonneg cut mass (by clear*-initial;omega) (by clear*-initial;omega) contact
end ProximityPrize.SubmissionBinaryLower.T60
end
section
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
open ube ufC BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1600000
local notation "K" =>BinaryIRSProfile.Field
local notation "L" =>AlgebraicClosure K
local notation "E" =>FractionRing K[X]
local notation "EL" =>FractionRing L[X]
local notation "ext" =>extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
open scoped Matrix
set_option maxRecDepth 7500
private theorem VTD {v:K[X]} (vn:v≠0) (S:Finset L)
 (hv:terminalSupport (ext (planeMap v))⊆S):
 (∑ x∈S,ord x (ext (planeMap v)))=(v.natDegree:ℤ):=by
 have nz:planeMap v≠0:=fun he =>
  vn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using he))
 rw[ucW _ S hv,uec _ _ nz,spatialDegree_algebraMap]
set_option maxHeartbeats 4700000 in
theorem uCT2 (data:A.TerminalData B r) (input:NativeInputs A r)
 (J e:K[X]) (Jn:J≠0) (en:e≠0)
 (gPow:A.secondG B=J^(2^5)) (dPow:B.den=e^(2^5))
 (df₂:(J*e).derivative≠0)
 (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^(2^0))
 (h3:Z5.Hard72 (ext (A.terminalY B)) f)
 (cut pole root:K[X]) (tn:root≠0) (cn:cut≠0) (pn:pole≠0)
 (moved:∀ data:A.TerminalData B r,um0 data cut pole root)
 (dlog:rationalDerivative (ext (planeMap (D.gj 1)/planeMap Ndom)*ext data.direction)≠0)
 :uAQx (terminalCoordinates A B r) cut.natDegree pole.natDegree root.natDegree:=by
 let y₀:=ext (A.terminalY B)
 let S:=why A B ∪ terminalSupport (rationalDerivative f/f)
 have hp:=at_frame data input 5 0 (by decide) (.inr (by decide)) J e Jn en gPow dPow f df hf
 obtain ⟨δ₁,δ₂,_,_,sites⟩:=uAvA75 data input J e Jn en gPow dPow df₂ f df hf h3
 have fn:=Z5.nz df
 let l:=ext (planeMap (D.gj 1)/planeMap Ndom)
 let v₀:=l*ext data.direction
 let Λ:=rationalDerivative v₀/v₀
 let S₀:=S ∪ terminalSupport Λ ∪ terminalSupport l ∪
  terminalSupport (ext (planeMap root)) ∪ terminalSupport (ext (planeMap cut)) ∪
  terminalSupport (ext (planeMap pole)) ∪ terminalSupport (ext (planeMap B.den))
 have le:S⊆S₀:=by dsimp only[S₀];intro x hx;simp[hx]
 have ac:=account data input 5 J e Jn en gPow dPow df₂ S₀ (Finset.subset_union_left.trans le)
 have dn:=wnJ f fn df S₀ (Finset.subset_union_right.trans le)
 have ts:=VTD tn S₀ (by dsimp only[S₀];intro x hx;simp only [Finset.mem_union,hx,true_or,or_true])
 have cs:=VTD cn S₀ (by dsimp only[S₀];intro x hx;simp only [Finset.mem_union,hx,true_or,or_true])
 have ps:=VTD pn S₀ (by dsimp only[S₀];intro x hx;simp only [Finset.mem_union,hx,true_or,or_true])
 have bs:=VTD B.den_ne S₀ (by dsimp only[S₀];intro x hx;simp only[Finset.mem_union,hx,true_or,or_true])
 have bq:((∑ x∈S₀,ord x (ext (planeMap B.den)):ℤ):ℚ)=
  (terminalCoordinates A B r 18-terminalCoordinates A B r 19)/2:=by
  rw[bs]
  exact uqq
 have hw:=flex_frame false data input 5 0 (by decide) (by decide) (by simp) J e Jn en gPow dPow f df hf
 have hi:(((∑ x∈S₀,ord x Λ)+(∑x∈S₀,ord x l):ℤ):ℚ)<=terminalCoordinates A B r 9:=by
  have hΛ:=wnJ v₀ (Z5.nz dlog) dlog S₀ (by dsimp only[S₀];intro x hx;simp[Λ,hx])
  change (∑ x∈S₀,ord x Λ)<=0 at hΛ
  have lc:terminalSupport l⊆S₀:=by dsimp only[S₀];intro x hx;simp[hx]
  have nddeg:=ucP.udu
  have nn:Ndom≠0:=by intro z;rw[z,natDegree_zero] at nddeg;omega
  have nz:=plane_ne input.bn
  have nn':=plane_ne nn
  have ql:((∑x∈S₀,ord x l:ℤ):ℚ)=terminalCoordinates A B r 9:=by
   rw[ucW l S₀ lc]
   unfold l
   rw[uec _ _ (div_ne_zero nz nn'),ufz nz nn',
    spatialDegree_algebraMap,spatialDegree_algebraMap,nddeg]
   rfl
  rw[<-ql]
  exact Int.cast_le.mpr (add_le_of_nonpos_left hΛ)
 have pt (x:L):
  let k:=ord x (ext A.terminalK)
  let e:=ord x (ext (A.terminalY B))
  let r:=2*ord x (ext (A.terminalD B))+e
  let g:=ord x (ext (planeMap (A.secondG B)))
  let w:=g-ord x (ext R)
  let i:=ucY D x
  let b:=uem D x
  let v:=udQ D x
  let d:=ord x (rationalDerivative f/f)
  27*ord x (ext (planeMap cut))+16*ord x (ext (planeMap pole))-32*ord x (ext (planeMap root))<=9*k+7*r-2*e-2*w-9*g+17*i-22*v+9*d+2*(ord x Λ+ord x l)/\
  0<=7*k+7*r-6*e-3*w-7*g+48*i-8*b-20*v+7*d+3*(ord x Λ+ord x l)+
   35*ord x (ext (planeMap B.den)):=by
  obtain ⟨kind,site⟩:=ujT D input.cap x
  obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
   input.Tn input.norm input.width input.cap input.primitive x site
  obtain ⟨_,ai,av⟩:=site.site_values
  have ft:=hp x
  have mid:=uqy data input x ft
  rw[ai,av] at ft mid
  dsimp only
  rw[ai,av]
  have nn:0<=ord x (ext (planeMap cut)):=by
   rw[ucj];exact Int.natCast_nonneg _
  have fee:=uBhW data input x e dPow hf pr dlog
  have pm:=moved data x m kind site pr
  have cost:=uCT3 (h:=ord x Λ+ord x l) (u:=ord x f) (n:=ord x (f+1))
   (D:=ord x (rationalDerivative f/f)) pr pm ft mid (fun hu _ =>Z5.near_D df x hu) nn fee
  have contact:=contact_derivative data input x J e gPow dPow df hf pr dlog
  have ct:LogContactZero72 (2*(data.pointNumbers x m).terminalDenominator+(data.pointNumbers x m).finalSource)
   (data.pointNumbers x m).finalSource ((data.pointNumbers x m).secondNumerator-(data.pointNumbers x m).firstDirection)
   (data.pointNumbers x m).secondNumerator (data.pointNumbers x m).leading (data.pointNumbers x m).secondDenominator
   (data.pointNumbers x m).middle (data.pointNumbers x m).firstDenominator (data.pointNumbers x m).crossPolynomial
   (ord x f) (ord x (f+1)) (ord x (rationalDerivative f/f)) (ord x Λ+ord x l)\/
   LogContact72 (2*(data.pointNumbers x m).terminalDenominator+(data.pointNumbers x m).finalSource)
    (data.pointNumbers x m).finalSource ((data.pointNumbers x m).secondNumerator-(data.pointNumbers x m).firstDirection)
    (data.pointNumbers x m).secondNumerator (data.pointNumbers x m).leading (data.pointNumbers x m).secondDenominator
    (data.pointNumbers x m).middle (data.pointNumbers x m).firstDenominator (data.pointNumbers x m).crossPolynomial
    (ord x f) (ord x (f+1)) (ord x (rationalDerivative f/f)) (ord x (rationalDerivative (uuL A B))) (ord x Λ+ord x l):=by
   by_cases dz:rationalDerivative (uuL A B)=0
   ·exact .inl (contact.1 dz)
   exact .inr (contact.2 dz)
  have sr:=u26 data input x
  have src:(data.pointNumbers x m).secondNumerator=0->(data.pointNumbers x m).finalSource=1->
   kind.lowAllowance+kind.threeCredit=0:=by
   rw[ai,av] at sr
   have ii:=ft.st.ii
   have iv:=ft.st.iv
   have vn:=ft.st.vn
   intro gz e0
   have p:=sr gz
   change (kind.lowAllowance=1\/kind.threeCredit=1)->(data.pointNumbers x m).finalSource=0 at p
   clear*-p ii iv vn e0
   omega
  have an:=pr.leading_nonneg
  have mb:=pr.middle_lower
  have strong:=VZz data x df hf pr 0 (by clear*-an;omega) (by clear*-mb;omega)
  simp only[mul_zero,add_zero] at strong
  have node:=(uAXn data input x (hw x)).node
  rw[ai] at node
  have st:=sites x
  refine ⟨cost,?_⟩
  have extra:=zdU pr ft mid st.1 st.2.1
   (fun u0 np gp=>(st.2.2.2.2 u0 np gp).1) strong src (uAkI pr) node fee ct
  simpa only [NativeAlphaData.TerminalData.pointNumbers,NativeAlphaData.terminalY] using extra
 have pay:=Finset.sum_le_sum (s:=S₀) (fun x _ =>(pt x).1)
 have extra:=Finset.sum_le_sum (s:=S₀) (fun x _ =>(pt x).2)
 simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,ts,cs,ps] at pay
 simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum] at extra
 exact uCTu ac dn pay hi extra bq
end ProximityPrize.SubmissionBinaryLower.T60
end
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh ube ubQ
theorem uCEQ {kind:TerminalSiteKind} {s:TerminalPointNumbers} {db dp dt b u n D d χ:ℤ}
 (pr:TerminalPointRows kind s) (mv:ukf db dp dt kind s)
 (ft:Frame 5 0 kind.lowAllowance b kind.threeCredit s.determinantRoot
  (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
  s.secondNumerator s.leading s.secondDenominator u n D)
 (bz:kind=.zero->b=0) (dbn:0<=db)
 (tw:(s.finalSource+u)%8<=1)
 (nd:u=0->0<n->0<s.secondNumerator->n-n%2<=D/\(D+s.finalSource<=0\/8∣D+2*s.finalSource))
 (no:0<s.secondNumerator->kind.lowAllowance<=s.finalSource)
 (mid:Middle69 kind.lowAllowance kind.threeCredit s.determinantRoot
  (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
  s.secondNumerator s.leading)
 (strong:∀ c:ℤ,4*c<=s.leading->2*c<=s.middle+kind.lowAllowance->
  0<s.secondNumerator->2*s.terminalDenominator+s.finalSource+kind.lowAllowance<2*s.secondNumerator+3*c->
  s.secondNumerator-s.firstDirection+(2*s.terminalDenominator+s.finalSource)<s.leading+2*s.secondNumerator->
  u=0/\0<n/\(s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
   (2*s.terminalDenominator+s.finalSource)<=n\/
   2*s.secondNumerator+3*c-(2*s.terminalDenominator+s.finalSource)-kind.lowAllowance<=2*n))
 (pay:let j:=(s.secondNumerator-s.secondDenominator)/32
  2229*(j-j%2+2*(s.secondDenominator/32))-200*((s.finalSource+u)%8)<=d)
 (near:u=0->0<n->0<s.secondNumerator->(n+s.finalSource)%8<=1/\
  (let j:=(s.secondNumerator-s.secondDenominator)/32
   let t:=(n+s.finalSource)/8
   2229*(j-j%2+2*(s.secondDenominator/32))+800*(t-t%2)-200*s.finalSource<=d))
 (cuts:ush kind.lowAllowance (2*s.terminalDenominator+s.finalSource) s.finalSource
  (s.secondNumerator-s.firstDirection) s.secondNumerator s.leading s.secondDenominator u D χ)
 (chi0:s.crossPolynomial=0->0<=χ):
 let k:=s.determinantRoot
 let e:=s.finalSource
 let r:=2*s.terminalDenominator+e
 let g:=s.secondNumerator
 let w:=g-s.firstDirection
 let i:=kind.lowAllowance
 let v:=kind.threeCredit
 1676*db+985*dp-24*dt<=522*k+463*r-140*e-169*w-422*g+1219*i-1198*v+322*D+264*χ+d:=by
 dsimp only
 have ki:=ft.st.k
 have si:=ft.st.so
 have rn:=ft.st.rn
 have ii:=ft.st.ii
 have an:=ft.an
 have ha:4*(0:ℤ)<=s.leading:=by clear*-an;omega
 have hk:2*(0:ℤ)<=s.determinantRoot+kind.lowAllowance:=by clear*-ki;omega
 have hw:3*(0:ℤ)<=2*s.determinantRoot-(s.secondNumerator-s.firstDirection)+
  3*kind.lowAllowance-b-4*kind.threeCredit:=by clear*-si;omega
 rcases mv with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,raw⟩|⟨rfl,rfl,B,m,raw⟩
 ·have cb:=pr.middle_lower
  have ne:=strong 0 ha (by clear*-cb;omega)
  have p:=uAu7 ft tw nd no (c:=0) (by clear*-ha;omega) (by decide)
   (by clear*-hk;omega) (by clear*-hw;omega) (by clear*-rn;omega) (.inl rfl) mid ne pay near cuts
  clear*-p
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
  have cf:=pr.umD
  have de:=pr.D_eq
  have chi:=chi0 (by clear*-cx cf de e r;omega)
  have bound:0<=d:=by
   dsimp only at pay
   clear*-ou k r w e zd zn gg pay
   omega
  clear*-ou k r w e zd zn hd gg lo three chi bound
  omega
 have so:=raw.so pr b ft.st.bi bz
 have ca:=raw.a
 have ck:=raw.det
 have cb:=raw.b
 have ch:=raw.pos
 have cr:3*dt<=2*s.terminalDenominator+s.finalSource:=by
  have a:=pr.first_factor
  have b1:=pr.first_source_simple
  have c:=pr.second_factor
  have cp:=pr.cross_polynomial_nonneg
  have q:=pr.D_eq
  have iv:=ft.st.iv
  have vn:=ft.st.vn
  by_contra! bad
  have ni:kind.lowAllowance=1:=by clear*-bad ca cb a b1 c cp q ii iv vn;omega
  have kn:kind.isNode=1:=raw.low.trans ni
  have fy:=pr.originY kn
  have sy:=pr.originY1 kn
  have low:=pr.cross_low
  have zn:=pr.second_denominator_nonneg
  have fd:=pr.first_denominator_nonneg
  clear*-bad ca cb a b1 c cp q ni fy sy low zn fd
  split_ifs at fy sy<;>omega
 have ne:=strong dt (by clear*-ca;omega) (by clear*-cb;omega)
 have p:=uAu7 ft tw nd no (c:=dt) ca (by clear*-ch;omega)
  ck (by clear*-so;omega) cr (.inr raw.three) mid ne pay near cuts
 clear*-p
 omega
open ucl
set_option maxHeartbeats 3500000
theorem VhA {kind:TerminalSiteKind} {s:TerminalPointNumbers} {db dp dt b u n D d₁ d₂ χ:ℤ}
 (pr:TerminalPointRows kind s) (mv:ukf db dp dt kind s)
 (ft:Frame 5 0 kind.lowAllowance b kind.threeCredit s.determinantRoot
  (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
  s.secondNumerator s.leading s.secondDenominator u n D)
 (bz:kind=.zero->b=0) (dbn:0<=db)
 (tw:(s.finalSource+u)%8<=1)
 (nd:u=0->0<n->0<s.secondNumerator->n-n%2<=D/\(D+s.finalSource<=0\/8∣D+2*s.finalSource))
 (no:0<s.secondNumerator->kind.lowAllowance<=s.finalSource)
 (pol:s.secondNumerator=0->s.secondNumerator-s.firstDirection<=0\/1<=kind.lowAllowance\/2<=s.leading)
 (src:s.secondNumerator=0->s.finalSource=1->kind.lowAllowance+kind.threeCredit=0)
 (mid:Middle69 kind.lowAllowance kind.threeCredit s.determinantRoot
  (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
  s.secondNumerator s.leading)
 (strong:∀ c:ℤ,4*c<=s.leading->2*c<=s.middle+kind.lowAllowance->
  0<s.secondNumerator->2*s.terminalDenominator+s.finalSource+kind.lowAllowance<2*s.secondNumerator+3*c->
  s.secondNumerator-s.firstDirection+(2*s.terminalDenominator+s.finalSource)<s.leading+2*s.secondNumerator->
  u=0/\0<n/\(s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
   (2*s.terminalDenominator+s.finalSource)<=n\/
   2*s.secondNumerator+3*c-(2*s.terminalDenominator+s.finalSource)-kind.lowAllowance<=2*n))
 (pay1:let j:=(s.secondNumerator-s.secondDenominator)/32
  j-j%2+2*(s.secondDenominator/32)<=d₁)
 (pay2:-2*((s.finalSource+u)%8)<=d₂)
 (near:u=0->0<n->0<s.secondNumerator->(n+s.finalSource)%8<=1/\
  8*((n+s.finalSource)/8-((n+s.finalSource)/8)%2)-2*s.finalSource<=d₂)
 (cuts:ush75 kind.lowAllowance (2*s.terminalDenominator+s.finalSource) s.finalSource
  (s.secondNumerator-s.firstDirection) s.secondNumerator s.leading s.secondDenominator u D χ s.middle)
 (chi0:s.crossPolynomial=0->0<=χ) (dpar:-(u%2)<=D):
 let k:=s.determinantRoot
 let e:=s.finalSource
 let r:=2*s.terminalDenominator+e
 let g:=s.secondNumerator
 let w:=g-s.firstDirection
 let i:=kind.lowAllowance
 let v:=kind.threeCredit
 0<=(7)*k+(14)*r+(-7)*e+(-16)*w+(-6)*g+(32)*i+(22)*b+(-32)*v+(7)*D+(5)*χ+(196)*d₁+(13)*s.secondDenominator+(6)*db+(-4)*dp+(-10)*dt+(13)*(2*r-s.middle):=by
 dsimp only
 have ki:=ft.st.k
 have si:=ft.st.so
 have rn:=ft.st.rn
 have ii:=ft.st.ii
 have an:=ft.an
 have ha:4*(0:ℤ)<=s.leading:=by clear*-an;omega
 have hk:2*(0:ℤ)<=s.determinantRoot+kind.lowAllowance:=by clear*-ki;omega
 have hw:3*(0:ℤ)<=2*s.determinantRoot-(s.secondNumerator-s.firstDirection)+
  3*kind.lowAllowance-b-4*kind.threeCredit:=by clear*-si;omega
 rcases mv with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,raw⟩|⟨rfl,rfl,B,m,raw⟩
 ·have cb:=pr.middle_lower
  have ne:=strong 0 ha (by clear*-cb;omega)
  have p:=xNo ft tw nd no pol src (c:=0) (by clear*-ha;omega) (by decide)
   (by clear*-hk;omega) (by clear*-hw;omega) (by clear*-rn;omega) (.inl rfl) mid ne pay1 pay2 near cuts
  clear*-p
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
  have cf:=pr.umD
  have de:=pr.D_eq
  have chi:=chi0 (by clear*-cx cf de e r;omega)
  have bb:=ft.st.bn
  have aux:0<=d₁/\0<=d₂/\0<=D:=by
   dsimp only at pay1
   clear*-ou k r w e zd zn gg pay1 pay2 dpar
   omega
  have mm:=raw.middle
  clear*-ou k r w e zd zn hd gg lo three chi aux dbn an bi bb mm
  omega
 have so:=raw.so pr b ft.st.bi bz
 have ca:=raw.a
 have ck:=raw.det
 have cb:=raw.b
 have ch:=raw.pos
 have cr:3*dt<=2*s.terminalDenominator+s.finalSource:=by
  have a:=pr.first_factor
  have b1:=pr.first_source_simple
  have c:=pr.second_factor
  have cp:=pr.cross_polynomial_nonneg
  have q:=pr.D_eq
  have iv:=ft.st.iv
  have vn:=ft.st.vn
  by_contra! bad
  have ni:kind.lowAllowance=1:=by clear*-bad ca cb a b1 c cp q ii iv vn;omega
  have kn:kind.isNode=1:=raw.low.trans ni
  have fy:=pr.originY kn
  have sy:=pr.originY1 kn
  have low:=pr.cross_low
  have zn:=pr.second_denominator_nonneg
  have fd:=pr.first_denominator_nonneg
  clear*-bad ca cb a b1 c cp q ni fy sy low zn fd
  split_ifs at fy sy<;>omega
 have ne:=strong dt (by clear*-ca;omega) (by clear*-cb;omega)
 have p:=xNo ft tw nd no pol src (c:=dt) ca (by clear*-ch;omega)
  ck (by clear*-so;omega) cr (.inr raw.three) mid ne pay1 pay2 near cuts
 clear*-p
 omega
end ProximityPrize.SubmissionBinaryLower.T60
end
section
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
open ube ufC BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1600000
local notation "K" =>BinaryIRSProfile.Field
local notation "L" =>AlgebraicClosure K
local notation "E" =>FractionRing K[X]
local notation "EL" =>FractionRing L[X]
local notation "ext" =>extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
open scoped Matrix
set_option maxRecDepth 7500
private theorem jN7 {v:K[X]} (vn:v≠0) (S:Finset L)
 (hv:terminalSupport (ext (planeMap v))⊆S):
 (∑ x∈S,ord x (ext (planeMap v)))=(v.natDegree:ℤ):=by
 have nz:planeMap v≠0:=fun he =>
  vn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using he))
 rw[ucW _ S hv,uec _ _ nz,spatialDegree_algebraMap]
private theorem uDbW {j l:ℕ} {i b v k r e w g a z u n d:ℤ}
 (ft:Frame j l i b v k r e w g a z u n d)
 (src:g=0->(i=1\/v=1)->e=0):
 g=0->e=1->i+v=0:=by
 obtain ⟨ii,_,_,vn,iv,_⟩:=ft.st
 intro g0 he
 have o:=src g0
 clear*-o ii vn iv he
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
 :Site77.ratioBook (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ)/\
  uAQq (terminalCoordinates A B r) cut.natDegree pole.natDegree root.natDegree/\uAYo (terminalCoordinates A B r):=by
 let y₀:=ext (A.terminalY B)
 let S:=why A B ∪ terminalSupport (rationalDerivative f/f)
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
  rw[jN7 input.bn S₀ (by dsimp only[S₀,middle];intro x hx;simp only [Finset.mem_union,hx,true_or,or_true]),
   jN7 nn S₀ (by dsimp only[S₀,nd];intro x hx;simp only [Finset.mem_union,hx,true_or,or_true]),nddeg]
  rfl
 have feeq:(((∑ x∈S₀,ord x middle:ℤ)-(∑ x∈S₀,ord x nd:ℤ):ℤ):ℚ)=terminalCoordinates A B r 9:=by rw[fee];rfl
 have ac:=account data input 5 J e Jn en gPow dPow df₂ S₀ (Finset.subset_union_left.trans le)
 have dn:=wnJ f fn df S₀ (Finset.subset_union_right.trans le)
 have ts:=jN7 tn S₀ (by dsimp only[S₀];intro x hx;simp only [Finset.mem_union,hx,true_or,or_true])
 have cs:=jN7 cn S₀ (by dsimp only[S₀];intro x hx;simp only [Finset.mem_union,hx,true_or,or_true])
 have ps:=jN7 pn S₀ (by dsimp only[S₀];intro x hx;simp only [Finset.mem_union,hx,true_or,or_true])
 have hc:terminalSupport y₀⊆S₀:=by
  apply Finset.Subset.trans _ le
  apply Finset.Subset.trans _ Finset.subset_union_left
  intro x hx
  dsimp only[why]
  dsimp only[y₀] at hx
  simp[hx]
 have zsum:=jN7 B.den_ne S₀ (by dsimp only[S₀,den];intro x hx;simp only [Finset.mem_union,hx,true_or,or_true])
 have rr:(((∑ x∈S₀,ord x den):ℤ):ℚ)=(terminalCoordinates A B r 18-terminalCoordinates A B r 19)/2:=by
  unfold den
  rw[zsum]
  push_cast
  exact uqq
 have hi:((∑x∈S₀,ord x δ:ℤ):ℚ)<=2229*(8+yDegree (terminalCoordinates A B r)/128+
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
 have hi1:((∑x∈S₀,ord x δ₁:ℤ):ℚ)<=(8+yDegree (terminalCoordinates A B r)/128+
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
 have hi2:(∑x∈S₀,ord x δ₂:ℤ)<=0:=by
  rw[ucW δ₂ S₀ (by dsimp only[S₀];intro x hx;simp[hx])]
  exact de2
 have hχ:((∑x∈S₀,ord x χ:ℤ):ℚ)<=terminalCoordinates A B r 16-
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
  have d₁:=congrArg (fun i:ℤ =>(i:ℚ)) deg
  have d₂:=(Int.cast_le (R:=ℚ)).mpr bound
  push_cast at d₁ d₂
  change (spatialDegree (rationalDerivative (uuL A B)):ℚ)<=(A.layer.den.natDegree:ℤ)-
   ((spatialDegree A.P:ℚ)-(spatialDegree B.next:ℚ))/2-1
  push_cast
  linarith only[d₁,d₂]
 have hw:=flex_frame false data input 5 0 (by decide) (by decide) (by simp) J e Jn en gPow dPow f df hf
 have pt (x:L):
  let k:=ord x (ext A.terminalK)
  let e:=ord x (ext (A.terminalY B))
  let r:=2*ord x (ext (A.terminalD B))+e
  let g:=ord x (ext (planeMap (A.secondG B)))
  let w:=g-ord x (ext R)
  let i:=ucY D x
  let b:=uem D x
  let v:=udQ D x
  let d:=ord x (rationalDerivative f/f)
  1676*ord x (ext (planeMap cut))+985*ord x (ext (planeMap pole))-24*ord x (ext (planeMap root))<=522*k+463*r-140*e-169*w-422*g+1219*i-1198*v+322*d+264*ord x χ+ord x δ/\
  0<=201*k+86*r-85*e-68*w-101*g+d+389*i-13*b-573*v+78*ord x χ+ord x δ+88*upo A B x/\
  0<=341*k+661*r-520*e-325*w-241*g+141*d+948*i-1211*v+141*ord x χ+ord x δ-129*ord x den/\
  0<=54*k+19*r-19*e-16*w-27*g+108*i-38*b-108*v+19*ord x χ+174*ord x δ₁+19*upo A B x-12*ord x den+27*ord x δ₂/\
  0<=7*k+14*r-7*e-16*w-6*g+32*i+22*b-32*v+7*d+5*(ord x χ)+196*(ord x δ₁)+13*(ord x den)+6*(ord x (ext (planeMap cut)))-4*(ord x (ext (planeMap pole)))-10*(ord x (ext (planeMap root)))+13*(2*r-(ord x middle-ord x nd)):=by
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
  have bz:kind=.zero->uem D x=0:=by
   intro eq
   have st:TerminalSiteAt D x .zero:=eq ▸ site
   exact up1 st
  have nn:0<=ord x (ext (planeMap cut)):=by
   rw[ucj];exact Int.natCast_nonneg _
  have st:=sites x
  have parts:=uAu9 data x J e gPow dPow df hf pr dlog
  have chi0:(data.pointNumbers x m).crossPolynomial=0->0<=ord x χ:=by
   intro z
   have nd:=plane_ne A.layer.den_ne
   have nc:A.terminalCross B≠0:=right_ne_zero_of_mul data.den_ne
   have o:0<=ord x (uuL A B):=by
    rw[uuL,map_div₀,ord_div x (extend_ne nd) (extend_ne nc)]
    change _<=_-(data.pointNumbers x m).crossPolynomial
    rw[z,sub_zero,ucj];positivity
   have h:=ugV x (Z5.nz bc) bc
   unfold χ
   clear*-h o
   omega
  have pm:=moved data x m kind site pr
  have eq:=parts.2 bc
  have strong:=VZz data x df hf pr
  have cost:=uCEQ (χ:=ord x χ) (d:=ord x δ) (u:=ord x f) (n:=ord x (f+1))
   (D:=ord x (rationalDerivative f/f)) pr pm ft bz nn st.1
   st.2.1 node mid strong st.2.2.1 st.2.2.2 eq chi0
  have src:=uDbW (hp x) (u26 data input x)
  rw [ai,av] at src
  have mb:=pr.middle_lower
  have an:0<=(data.pointNumbers x m).leading:=ft.an
  have stg:=strong 0 (by clear*-an;omega) (by clear*-mb;omega)
  simp only [mul_zero,add_zero] at stg
  have extra:=uCD4 (χ:=ord x χ) (d:=ord x δ) (u:=ord x f) (n:=ord x (f+1))
   (D:=ord x (rationalDerivative f/f)) ft st.1 st.2.1 node (uAkI pr) src mid stg st.2.2.1 st.2.2.2 eq
  have extra75:=uCD4_75 (χ:=ord x χ) (d₁:=ord x δ₁) (d₂:=ord x δ₂) (u:=ord x f) (n:=ord x (f+1))
   (D:=ord x (rationalDerivative f/f)) ft st.1 st.2.1 node (uAkI pr) src mid stg (sites75 x).2.2.1 (sites75 x).2.2.2.1 (sites75 x).2.2.2.2 eq
  have eq75:=(uAu9_75 data x J e gPow dPow df hf pr dlog).2 bc
  have co75:=VhA (χ:=ord x χ) (d₁:=ord x δ₁) (d₂:=ord x δ₂) (u:=ord x f) (n:=ord x (f+1))
   (D:=ord x (rationalDerivative f/f)) pr pm ft bz nn st.1 st.2.1 node (uAkI pr) src mid strong
   (sites75 x).2.2.1 (sites75 x).2.2.2.1 (sites75 x).2.2.2.2 eq75 chi0 ft.lo
  refine ⟨cost,?_⟩
  unfold upo
  rw [ai,av]
  refine ⟨extra.1,extra.2,extra75,?_⟩
  simpa only [NativeAlphaData.TerminalData.pointNumbers,NativeAlphaData.terminalY,den,middle,nd,sub_eq_add_neg,neg_mul] using co75
 have pay:=Finset.sum_le_sum (s:=S₀) (fun x _ =>(pt x).1)
 have pa:=Finset.sum_le_sum (s:=S₀) (fun x _ =>(pt x).2.1)
 have pb:=Finset.sum_le_sum (s:=S₀) (fun x _ =>(pt x).2.2.1)
 have pc:=Finset.sum_le_sum (s:=S₀) (fun x _ =>(pt x).2.2.2.1)
 have pd:=Finset.sum_le_sum (s:=S₀) (fun x _ =>(pt x).2.2.2.2)
 have sg:terminalSupport (ext (planeMap (A.secondG B)))⊆S₀:=by
  intro x hx
  apply le
  simp only [S,why,Finset.mem_union,hx,true_or]
 simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,ts,cs,ps] at pay pa pb pc pd
 rw[uACI A B S₀ sg] at pa pc
 refine ⟨?_,uCEA ac dn pay hi hχ pd hi1 hi2 rr feeq,uCD3 ac dn pa pb pc hi1 hi2 hi hχ rfl rr⟩
 let p77:=sitePoint77 A B 5 J f χ δ₂
 have log77:(∑ x ∈ S₀,ord x (rationalDerivative f/f))<=-1:=by
  rw [ucW _ S₀ (Finset.subset_union_right.trans le)]
  exact utG fn df
 let v77:=ext (planeMap (D.gj 1)/planeMap Ndom)*ext data.direction
 have mn:Ndom ≠ 0:=by
  intro hz
  have a:=ucP.udu
  rw [hz,natDegree_zero] at a
  omega
 have nz:=extend_ne (div_ne_zero (plane_ne input.bn) (plane_ne mn))
 have vv:v77 ≠ 0:=mul_ne_zero nz (extend_ne data.direction_ne)
 obtain ⟨y77,hy⟩:=(uh9 v77).mp dlog
 have ny:y77 ≠ 0:=by intro e;apply vv;rw [hy,e];simp
 have ac77:Site77.booked (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ) S₀ p77:=by
  dsimp only [Site77.booked,p77,sitePoint77];exact ac
 have hp77 : ∀ x,(p77 x).frame true 5 0:=fun x => by
  dsimp only [Site77.Point.frame,Site77.Point.r,Site77.Point.w,p77,sitePoint77];exact hp x
 have ch77 : ∀ x,(p77 x).c=(p77 x).g-(p77 x).g % 64:=fun x => by
  dsimp only [p77,sitePoint77];exact charge32 (A:=A) (B:=B) J Jn gPow x
 have mid77 : ∀ x,(p77 x).mid:=fun x => by
  dsimp only [Site77.Point.mid,Site77.Point.r,Site77.Point.w,p77,sitePoint77];exact uqy data input x (hp x)
 have fee77 : ∀ x,(p77 x).feeRows (ord x δ₁):=fun x => by
  dsimp only [Site77.Point.feeRows,p77,sitePoint77];exact sites75 x
 refine Site77.makeRatio (p:=p77) (S:=S₀) (d1:=fun x => ord x δ₁)
  (middle:=fun x => ord x middle) (nd:=fun x => ord x nd) (y:=fun x => ord x y77)
  ac77 hp77 (sitePlace77 data input 5 J f χ δ₂) ch77
  mid77 fee77 ?_ ?_ (fun _ => rfl) ?_ (by simpa only [p77,sitePoint77] using log77) ?_
  (by simpa only [p77,sitePoint77] using hi2) (by simpa only [p77,sitePoint77] using hχ)
  (by simpa only [p77,sitePoint77] using feeq)
 ·intro x
  obtain ⟨kind,site⟩:=ujT D input.cap x
  obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
   input.Tn input.norm input.width input.cap input.primitive x site
  obtain ⟨_,ai,_⟩:=site.site_values
  dsimp only [p77,sitePoint77,Site77.Point.pivot,Site77.Point.w,Site77.Point.r]
  rw [ai]
  exact (uAu9_75 data x J e gPow dPow df hf pr dlog).2 bc
 ·intro x
  obtain ⟨kind,site⟩:=ujT D input.cap x
  obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
   input.Tn input.norm input.width input.cap input.primitive x site
  obtain ⟨_,ai,_⟩:=site.site_values
  dsimp only [p77,sitePoint77]
  rw [ai]
  exact pr.middle_lower
 ·intro x
  have mo:ord x v77=(data.pointNumbers x 0).middle +
   ((data.pointNumbers x 0).firstDirection-(data.pointNumbers x 0).secondNumerator):=by
   unfold v77
   rw [ord_mul x nz (extend_ne data.direction_ne),u38 data input x 0,uAAO data x 0]
  rw [hy,ord_pow x ny,Nat.cast_ofNat] at mo
  exact mo
 ·have hsp:(∑ x ∈ S₀,(p77 x).sp)=∑ x ∈ S₀,upo A B x:=by
   apply Finset.sum_congr rfl;intro x _
   dsimp only [Site77.Point.sp,Site77.Point.r,Site77.Point.w,p77,sitePoint77,upo]
  rw [hsp,uACI A B S₀ sg]
  rfl
end ProximityPrize.SubmissionBinaryLower.T60
end
