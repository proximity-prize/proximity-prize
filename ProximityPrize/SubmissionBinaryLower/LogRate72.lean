import ProximityPrize.SubmissionBinaryLower.TMiddle69
import ProximityPrize.SubmissionBinaryLower.RatioStep70
set_option Elab.async false

set_option linter.all false
set_option maxHeartbeats 2800000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430 B6430Wall1R B6407NativePlace

/-- Orders of the logarithmic derivative with the middle coefficient restored. -/
structure LogFee72 (i k r e w g a u h : ℤ) : Prop where
 low : -i-((-i-w)%2) ≤ h
 one : g=0 → r=1 → k=0 → w=0 → i=0 → 2≤h
 high : 0<u → r+i<2*g → min (u-1-i) (min (g-(r+i)/2-1-i) (2*r-e-a))≤h

theorem log_rate72 {i b v k r e w g a z u n D h:ℤ}
 (ft:Frame 5 0 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (nd:u=0 → 0<n → n-n%2≤D)
 (fee:LogFee72 i k r e w g a u h) :
 0 ≤ 9*k+7*r-2*e-2*w-9*g+17*i-22*v+9*D+2*h:=by
 have ii:=ft.st.ii
 have iv:=ft.st.iv
 have vn:=ft.st.vn
 have en:=ft.st.en
 have eu:=ft.st.eu
 have er:=ft.st.er
 have ki:=ft.st.k
 have rn:=ft.st.rn
 have so:4*v-3*i≤2*k-w:=by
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
  clear * - ii vn iv en eu er rn so an lo sh ff sp gz wr vr dd
  by_cases q:v=1
  ·obtain ⟨r2,wn,ww⟩:=vr q
   by_cases ww1:w<0
   ·specialize ww ww1;omega
   omega
  by_cases hh:r=1 ∧ k=0 ∧ w=0 ∧ i=0
  ·have p:=sp hh.1 hh.2.1 hh.2.2.1 hh.2.2.2
   omega
  have vv:v=0:=by omega
  rcases (show i=0 ∨ i=1 by omega) with j|j
  ·by_cases k0:k=0
   ·by_cases w0:w=0 <;> omega
   have kn:0<k:=by omega
   by_cases w0:w≤0 <;> omega
  by_cases k0:k= -1
  ·by_cases w0:w≤0 <;> omega
  omega
 have gg:32≤g:=by omega
 rcases ca with ⟨gr,_,alt,_,_⟩|⟨kr,dg₀,_,uz,nn,alt⟩|⟨w0,w1,w2,_⟩
 ·clear * - ii vn iv en eu so an gg lo sh ff gr alt
  omega
 ·have ge:g%2=0:=by omega
  have dn:=nd uz nn
  have dn0:0≤D:=by omega
  have dg:g-D≤r+i:=by omega
  clear * - ii vn iv en eu er ki so an gg dn dn0 dg sh ff ge ve kr alt
  have wc:w=r-k:=by omega
  by_cases small:r≤5
  ·have rr:r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5:=by omega
   rcases rr with r0|r0|r0|r0|r0|r0 <;> (by_cases v1:v=1 <;> first | omega | (specialize ve v1;omega))
  omega
 ·have up:=fee.high
  have gl:g=32 ∨ 64≤g:=by omega
  clear * - ii vn iv en eu so an gg lo ff up od zz w0 w1 w2 gl
  by_cases pp:0<u ∧ r+i<2*g
  ·specialize up pp.1 pp.2
   rw[min_le_iff,min_le_iff] at up
   rcases up with f|f|f
   ·omega
   ·have h2:2*g-r-3*i-2≤2*h:=by omega
    have d0: -1≤D:=by omega
    have main:r+7*a-4*e-i-22≤2*(9*k+7*r-2*e-2*w-9*g+17*i-22*v+9*D+2*h):=by omega
    by_cases good:0≤r+7*a-4*e-i-22
    ·omega
    have az:a=0:=by omega
    have gx:g=32:=by omega
    have rx:r=21 ∨ r=22 ∨ r=23 ∨ r=24 ∨ r=25 ∨ r=26:=by omega
    have ux:42≤u → 42≤D+u:=by omega
    rcases rx with r0|r0|r0|r0|r0|r0 <;> rcases (show i=0 ∨ i=1 by omega) with ic|ic <;> omega
   omega
  omega
end ProximityPrize.SubmissionBinaryLower.T60
