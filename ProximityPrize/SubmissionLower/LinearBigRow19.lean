import Mathlib.Tactic
import ProximityPrize.SubmissionLower.LinearBigRun19
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 24000
namespace mZK
open Finset
def len(i d c:ℕ):=368-4*i-3*d-2*c+1
def length(i d c b:ℕ):=
 let g:=i+d+c+b
 min (703-g) (889-2*g)+1
structure Cell where
 aDc:ℕ
 gXi:ℕ
def qt(x:ℕ):ℕ:=x*x+x
def cell(i d c b:ℕ):Cell:=
 let n:=len i d c
 let s:=n-1-b
 let g:=i+d+c+b
 let B:=889-2*g
 let l:=min (703-g) B+1
 let e:=102-i-d
 let f:=175-i-d-c
 let r:=Nat.min e f
 let v₀:=204-2*i-2*d-c
 let t:=Nat.min (f+r) (Nat.min (2*v₀) (v₀+Nat.min e c))
 let x:=min (3*s) (2*s+r)
 let q:=min x (n-1+Nat.min c r)
 let q:=min q ((6*s+3*b)/4)
 let q:=min q ((4*s+2*b+r)/3)
 let q:=min q (s+t)
 let u:=min q ((2*s+b+t)/2)
 let U:=525-u
 let y:=min (Nat.min r (t/2)) (u/3)
 let z:=min (t-y) ((u-y)/2)
 let v:=u-y-z
 let h:=525-(B+y+z)
 let A:=min (2*B+y+h-525) ((3*B+h-525)/2)
 let C:=3*B+h-525-A
 let W:=max (y+z) (2*u-(2*s+b))
 let P:=max (3*u-(4*s+2*b)) (max ((W+1)/2) (W-e))
 let Y:=min i (min (f-P) (B-(U+v)))
 let k:=U+1-l
 let gap:=k-h
 let fail:=min 1 (5*i+v-U)
 let hI:=h-i
 let h5:=h+1-5*i
 let k5:=k-5*i
 let reg:=qt y+qt z+qt v+qt (U-h)+2*h*l+qt (l-1-A)+qt (l-1-C)
 let penalty:=5*qt h+h5*h5+5*(h+1)+2*(k*k+5*k5)+18
 let aqm:=5*qt hI+(h+1)*(h+1)+5*h5+2*(k5*k5+5*k)
 ⟨10*reg+penalty+30*i*(i+1)+10*Y*Y+20*i*(gap+526*fail),
  aqm+10*Y+20*i*(U+1+Y)⟩
def plus(i d c b:ℕ):=(cell i d c b).aDc
def minus(i d c b:ℕ):=(cell i d c b).gXi
def idx(i d c b:ℕ):=
 let l:=length i d c b
 l*l+2*(i+d+c+b)*l-l
def mZQ(i d c:ℕ):ℕ:=
 let L:=range (len i d c)
 132167*10*(∑b∈L,idx i d c b) +
  262144*((∑b∈L,plus i d c b)-(∑b∈L,minus i d c b)) +
  20*(525*178276-14*46109)*(704*len i d c - ∑b∈L,length i d c b)
end mZK
