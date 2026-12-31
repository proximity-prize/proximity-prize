import ProximityPrize.SubmissionBinaryLower.TEdgePart0x70
import ProximityPrize.SubmissionBinaryLower.ContactFee72
import ProximityPrize.SubmissionBinaryLower.RatioStep70
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2800000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh ube ubQ

/-- Orders of the logarithmic derivative with the middle coefficient restored. -/
structure LogFee72 (i k r e w g a u h : ℤ) : Prop where
 low : -i-((-i-w)%2) ≤ h
 one : g=0 → r=1 → k=0 → w=0 → i=0 → 2≤h
 high : 0<u → r+i<2*g → min (u-1-i) (min (g-(r+i)/2-1-i) (2*r-e-a))≤h

theorem uCTy {i b v k r e w g a z u n D h:ℤ}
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
 have ff0:-i-1≤h:=by clear * - ff;omega
 rcases ca with ⟨gz,wr,_,vr,dd⟩|⟨gp,zz,ve,ca⟩
 ·have sp:=fee.one gz
  clear * - ii vn iv en eu er rn ki so an lo sh ff ff0 sp gz wr vr dd
  by_cases q:v=1
  ·obtain ⟨r2,wn,ww⟩:=vr q
   by_cases ww1:w<0
   ·have hw:=ww ww1;clear * - ii vn iv en eu er rn so an lo sh ff gz q r2 wn hw dd;omega
   ·clear * - ii vn iv en eu er rn so an lo sh ff0 gz q r2 wn ww1 dd;omega
  have vv:v=0:=by clear * - vn iv ii q;omega
  by_cases hh:r=1 ∧ k=0 ∧ w=0 ∧ i=0
  ·have p:=sp hh.1 hh.2.1 hh.2.2.1 hh.2.2.2;clear * - hh p vv en eu lo gz dd;omega
  rcases (show i=0 ∨ i=1 by clear * - ii iv vn;omega) with j|j
  ·by_cases k0:k=0
   ·by_cases w0:w=0
    ·have h0:0≤h:=by clear * - ff j w0;omega
     clear * - j k0 w0 h0 vv en eu er rn lo sh an gz dd hh wr;omega
    ·clear * - j k0 w0 ff0 vv en eu er rn so lo sh an gz dd wr;omega
   have kn:0<k:=by clear * - k0 ki so vv j wr rn;omega
   by_cases w0:w≤0
   ·clear * - j kn w0 ff vv en eu er rn so lo sh an gz dd wr;omega
   ·clear * - j kn w0 ff0 vv en eu er rn so lo sh an gz dd wr;omega
  by_cases k0:k= -1
  ·by_cases w0:w≤0
   ·clear * - j k0 w0 ff0 vv en eu er rn so lo sh an gz dd wr;omega
   ·clear * - j k0 w0 ff vv en eu er rn so lo sh an gz dd wr;omega
  ·clear * - j k0 ki ff0 vv en eu er rn so lo sh an gz dd wr;omega
 have gg:32≤g:=by clear * - gp gd;omega
 rcases ca with ⟨gr,_,alt,_,_⟩|⟨kr,dg₀,_,uz,nn,alt⟩|⟨w0,w1,w2,_⟩
 ·clear * - ii vn iv en eu so an gg lo sh ff gr alt
  omega
 ·have ge:g%2=0:=by clear * - gd;omega
  have dn:=nd uz nn
  have dn0:0≤D:=by clear * - dn nn;omega
  have dg:g-D≤r+i:=by clear * - dg₀;omega
  have wc:w=r-k:=by clear * - kr;omega
  by_cases small:r≤5
  ·by_cases v1:v=1
   ·have e1:=ve v1
    clear * - ii vn iv en eu er ki so an gg ge dn dn0 dg sh ff e1 kr alt wc v1 small
    rcases (show r=0∨r=1∨r=2∨r=3∨r=4∨r=5 by omega) with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
   ·have v0:v=0:=by clear * - vn iv ii v1;omega
    clear * - ii vn iv en eu er ki so an gg ge dn dn0 dg sh ff kr alt wc v0 small
    rcases (show r=0∨r=1∨r=2∨r=3∨r=4∨r=5 by omega) with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  ·clear * - ii vn iv en eu er ki so an gg ge dn dn0 dg sh ff0 kr alt wc small;omega
 ·have up:=fee.high
  have gl:g=32 ∨ 64≤g:=by clear * - gp gd;omega
  have d0: -1≤D:=by clear * - lo;omega
  clear * - ii vn iv en eu so an gg lo d0 ff0 up od zz w0 w1 w2 gl
  by_cases pp:0<u ∧ r+i<2*g
  ·specialize up pp.1 pp.2
   rw[min_le_iff,min_le_iff] at up
   rcases up with f|f|f
   ·clear * - ii vn iv en eu so an gg d0 od zz w0 w1 w2 gl f pp;omega
   ·have h2:2*g-r-3*i-2≤2*h:=by clear * - f;omega
    have main:r+7*a-4*e-i-22≤2*(9*k+7*r-2*e-2*w-9*g+17*i-22*v+9*D+2*h):=by
     clear * - ii vn iv en eu so d0 zz w0 w1 w2 h2;omega
    by_cases good:0≤r+7*a-4*e-i-22
    ·clear * - main good;omega
    have az:a=0:=by clear * - an good zz w0 w1 w2 ii vn iv en eu gg;omega
    have gx:g=32:=by clear * - gl good zz w0 w1 w2 ii vn iv en eu an;omega
    have ux:42≤u → 42≤D+u:=by clear * - lo;omega
    have rx:r=21∨r=22∨r=23∨r=24∨r=25∨r=26:=by clear * - good gx az zz w0 w1 w2 ii vn iv en eu;omega
    clear * - main good az gx rx ux lo h2 od zz w0 w1 w2 so ii vn iv en eu pp
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> rcases rx with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
   ·clear * - ii vn iv en eu so an gg d0 od zz w0 w1 w2 gl f pp;omega
  ·clear * - ii vn iv en eu so an gg d0 ff0 od zz w0 w1 w2 gl pp;omega

set_option maxHeartbeats 3200000 in
theorem logarithmic_price {i b v k r e w g a z u n D middle fd cross y₀ h χ:ℤ}
 (ft:Frame 5 0 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (middleLower:-i≤middle)
 (low:-i-((-i-w)%2)≤h) (mlow:middle-(middle-w)%2≤h)
 (one:g=0 → r=1 → k=0 → w=0 → i=0 → 2≤h)
 (high:0<u → r+i<2*g → min (min (middle+u-1) (middle+g-(r+i)/2-1)) (2*r-e-a)≤h)
 (tw:(e+u)%8≤1)
 (near:u=0 → 0<n → 0<g → n-n%2≤D ∧ (D+e≤0 ∨ 8∣D+2*e))
 (near8:u=0 → 0<n → 0<g → (n+e)%8≤1)
 (strong:0<g → r+i<2*g → w+r<a+2*g → u=0 ∧ 0<n ∧
   (a+2*g-w-r≤n ∨ 2*g-r-i≤2*n))
 (source:g=0 → e=1 → i+v=0)
 (polar : g = 0 → (w ≤ 0 ∨ 1 ≤ i ∨ 2 ≤ a))
 (node:0<g → i≤e)
 (three:v=1 → a=1 ∧ 2≤middle)
 (first:0≤fd) (cn:0≤cross) (cl:2*cross≤r+i)
 (mass:middle+a-y₀+4*cross=2*r) (yn:0≤y₀) (yl:y₀≤1)
 (charge:LogContactZero72 r e w g a z middle fd cross u n D h ∨
    LogContact72 r e w g a z middle fd cross u n D χ h) :
 0≤11*k+9*r-4*e-3*w-11*g+23*i-30*v+11*D+3*h :=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at cs ord gd zd
 have dl:-1≤D:=by clear * - lo;omega
 have so1:4*v-3*i≤2*k-w:=by clear * - so bn;omega
 have hl:-i-1≤h:=by clear * - low;omega
 have hv:-i-1+2*v≤h:=by
  by_cases q:v=1
  ·have m:=(three q).2
   clear * - m mlow q ii
   omega
  clear * - q ii iv vn hl
  omega
 have re:e≤r:=by clear * - rn er en eu;omega
 have sh:=mid.shift
 rcases cs with ⟨gz,wi,zero,vr,dd⟩|⟨ge,zz,ve,cs⟩
 ·have sp:=one gz
  have sm:=mid.small gz
  have src:=source gz
  clear * - ii vn iv en eu er re rn ki so1 an sh low dl gz wi vr dd sp sm src hv
  by_cases q:v=1
  ·obtain ⟨r2,wn,ww⟩:=vr q
   have h2:e=0:=by omega
   by_cases ww1:w<0
   ·specialize ww ww1;omega
   omega
  have vv:v=0:=by omega
  by_cases hh:r=1 ∧ k=0 ∧ w=0 ∧ i=0
  ·have p:=sp hh.1 hh.2.1 hh.2.2.1 hh.2.2.2
   omega
  rcases (show i=0 ∨ i=1 by omega) with j|j
  ·by_cases k0:k=0
   ·by_cases w0:w=0 <;> omega
   have kn:0<k:=by omega
   by_cases w0:w≤0
   ·omega
   have r2:2≤r:=by
    by_contra hr
    exact sm (by omega) (by omega)
   omega
  by_cases k0:k= -1
  ·by_cases w0:w≤0 <;> omega
  omega
 have ge2:g%2=0:=by clear * - ge gd;omega
 have gg:32≤g:=by clear * - gd ge;omega
 rcases cs with ⟨gr,wr,alt,_,_⟩|⟨kr,dg,vr,uz,nn,alt⟩|⟨w0,w1,w2,av⟩
 ·clear * - ii vn iv en eu so1 ki gg dl hv gr wr alt er ge2
  by_cases h0:g=r <;> omega
 ·obtain ⟨nd,dc⟩:=near uz nn (by omega)
  have nd8:=near8 uz nn (by omega)
  have dn:n≤D+1:=by clear * - nd;omega
  have dc':D+e≤0 ∨ 8≤D+2*e:=by clear * - dc en;omega
  have ni:=node (by omega)
  have Dg:D+e≤0 ∨ (D+2*e)%8=0:=by clear * - dc;omega
  have kp:0≤k:=by clear * - kr so1 ii iv vn ni er en eu rn;omega
  have ke:k=0 → i=e → -i≤h:=by clear * - low er kr;intro hh he;omega
  clear * - ii vn iv en eu er re rn so1 gg an dl dn dc' nd8 nn ni dg hl kr vr alt ve ke kp Dg nd ge2
  have it:i=0 ∨ i=1:=by omega
  have vt:v=0 ∨ v=1:=by omega
  have et:e=0 ∨ e=1:=by omega
  have kc:k=0 ∨ 0<k:=by omega
  have rt:(r-e)/2≤1 ∨ 2≤(r-e)/2:=by omega
  rcases kc with hk|hk <;> rcases alt with h1|h1 <;> rcases it with hi|hi <;> rcases vt with hv|hv <;> rcases et with he|he <;> first | omega | (rcases rt with ht|ht <;> by_cases hwp:w≤0 <;> omega)
 ·have gl:g=32 ∨ g=64 ∨ 96≤g:=by clear * - gd ge;omega
  clear * - ii vn iv en eu so1 an gg gl dl er lo hl high middleLower ord zz w0 w1 w2 av tw
  by_cases pp:0<u ∧ r+i<2*g
  ·specialize high pp.1 pp.2
   rw[min_le_iff,min_le_iff] at high
   rcases high with (f|f)|f
   ·omega
   ·have it:i=0 ∨ i=1:=by omega
    have vt:v=0 ∨ v=1:=by omega
    have et:e=0 ∨ e=1:=by omega
    have dc:(e+u)%8=0 ∧ -e≤D ∨ (e+u)%8=1 ∧ e-1≤D:=by clear * - tw lo en eu;omega
    have rt:(r+i)/2≤11 ∨ (r+i)/2=12 ∨ (r+i)/2=13 ∨ 14≤(r+i)/2:=by omega
    rcases gl with h0|h0|h0 <;> rcases it with hi|hi <;> rcases vt with hv|hv <;> rcases et with he|he <;> rcases dc with d|d <;> first | omega | (rcases rt with ht|ht|ht|ht <;> by_cases hu:(e+u)/8≤5 <;> omega)
   omega
  omega
end ProximityPrize.SubmissionBinaryLower.T60
