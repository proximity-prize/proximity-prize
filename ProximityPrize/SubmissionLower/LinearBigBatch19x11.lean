import Mathlib.Data.Nat.Basic
import Mathlib.Tactic
set_option autoImplicit false
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 32000

namespace LinearBig19

local infixl:65 " +% " => Nat.add
local infixl:65 " -% " => Nat.sub
local infixl:70 " *% " => Nat.mul
local infixl:70 " /% " => Nat.div
def blk (n : Nat) := Nat.shiftLeft 1 (Nat.mul 32 n)
def unit (n : Nat) := Nat.div (Nat.sub (blk n) 1) 4294967295
def ramp (n : Nat) :=
  Nat.div (Nat.sub (Nat.mul n (blk n)) (Nat.mul 4294967296 (unit n))) 4294967295
def ps (v x y : Nat) :=
  let d := Nat.sub (Nat.add v x) y
  let q := Nat.land d v
  Nat.land d (Nat.sub q (Nat.shiftRight q 14))
def mn (v x y : Nat) := Nat.sub x (ps v x y)
def mx (v x y : Nat) := Nat.add y (ps v x y)
def hf (u x : Nat) := Nat.land u (Nat.shiftRight x 1)
def qr (u x : Nat) := Nat.land u (Nat.shiftRight x 2)
def th (u x : Nat) := Nat.land u (Nat.shiftRight (Nat.mul x 5462) 14)
def sm (x : Nat) := Nat.div (Nat.mod x 4294967295) 2
def dot (n x y : Nat) :=
  let t := Nat.mul 32 n
  let L := Nat.land x (Nat.sub (Nat.shiftLeft 1 t) 1)
  let r := Nat.shiftRight y t
  Nat.land 4294967295 (Nat.shiftRight (Nat.mul L r) (Nat.sub t 32))
def sq (n x : Nat) := dot n x x
def tp (n x : Nat) := sq n x  +%  sm x

structure Blocks where
  n : Nat
  b : Nat
  c : Nat
  br : Nat
  cr : Nat

def appendB (Z : Blocks) (w c : Nat) : Blocks :=
  let n := w -% 2 *% c +% 1
  let o := unit n
  let y := ramp n
  let z := c *% o
  let u := 32 *% Z.n
  let v := 32 *% n
  ⟨Z.n +% n, Z.b +% Nat.shiftLeft y u, Z.c +% Nat.shiftLeft z u,
    Nat.shiftLeft Z.br v +% ((n -% 1) *% o -% y), Nat.shiftLeft Z.cr v +% z⟩

def block (w c : Nat) : Nat → Blocks
  | 0 => ⟨0,0,0,0,0⟩
  | j+1 => appendB (block w c j) w (c+j)
def Xlane (Z : Blocks) := Z.b  +%  Nat.shiftLeft Z.br (32 *% Z.n)
def Ylane (Z : Blocks) := Z.c  +%  Nat.shiftLeft Z.cr (32 *% Z.n)

def scene (i d n b c : Nat) :=
  let a := unit (2 *% n)
  let a14 := 16384 *% a
  let am := 4095 *% a
  let s := (368 -% 4 *% i -% 3 *% d) *% a -% 2 *% c -% b
  let g := (i +% d) *% a +% c +% b
  let B := 889 *% a -% 2 *% g
  let l := mn a14 (703 *% a -% g) B +% a
  let e := 102 -% i -% d
  let f := (175 -% i -% d) *% a -% c
  let r := mn a14 (e *% a) f
  let v₀ := (204 -% 2 *% i -% 2 *% d) *% a -% c
  let t := mn a14 (f +% r) (mn a14 (2 *% v₀) (v₀ +% mn a14 (e *% a) c))
  let x := mn a14 (3 *% s) (2 *% s +% r)
  let q := mn a14 x ((368 -% 4 *% i -% 3 *% d) *% a -% 2 *% c +% mn a14 c r)
  let q := mn a14 q (qr am (6 *% s +% 3 *% b))
  let q := mn a14 q (th am (4 *% s +% 2 *% b +% r))
  let q := mn a14 q (s +% t)
  let u := mn a14 q (hf am (2 *% s +% b +% t))
  let U := 525 *% a -% u
  let y := mn a14 (mn a14 r (hf am t)) (th am u)
  let z := mn a14 (t -% y) (hf am (u -% y))
  let v := u -% y -% z
  let h := ps a14 (525 *% a) (B +% y +% z)
  let A := mn a14 (2 *% B +% y +% h -% 525 *% a) (hf am (3 *% B +% h -% 525 *% a))
  let C := 3 *% B +% h -% 525 *% a -% A
  let W := mx a14 (y +% z) (ps a14 (2 *% u) (2 *% s +% b))
  let P := mx a14 (ps a14 (3 *% u) (4 *% s +% 2 *% b)) (mx a14 (hf am (W +% a)) (ps a14 W (e *% a)))
  let Y := mn a14 (i *% a) (mn a14 (ps a14 f P) (ps a14 B (U +% v)))
  let k := ps a14 (U +% a) l
  let gap := ps a14 k h
  let fail := mn a14 a (ps a14 (5 *% i *% a +% v) U)
  let hI := ps a14 h (i *% a)
  let h5 := ps a14 (h +% a) (5 *% i *% a)
  let k5 := ps a14 k (5 *% i *% a)
  let reg := tp n y +% tp n z +% tp n v +% tp n (U -% h) +% 2 *% dot n h l +%
    tp n (ps a14 (l -% a) A) +% tp n (ps a14 (l -% a) C)
  let penalty := 5 *% tp n h +% sq n h5 +% 5 *% sm (h +% a) +% 2 *% (sq n k +% 5 *% sm k5) +% 18 *% n
  let discount := 5 *% tp n hI +% sq n (h +% a) +% 5 *% sm h5 +% 2 *% (sq n k5 +% 5 *% sm k)
  let fee := 10 *% reg +% penalty +% 30 *% n *% i *% (i +% 1) +% 10 *% sq n Y +% 20 *% i *% (sm gap +% 526 *% sm fail)
              -%  (discount +% 10 *% sm Y +% 20 *% i *% (sm U +% n +% sm Y))
  let idx := sq n l +% 2 *% dot n g l -% sm l
  132178 *% 10 *% idx +% 262144 *% fee +% 20 *% (525 *% 178286 -% 14 *% 46108) *% (704 *% n -% sm l)

def cmax (i d : Nat) :=
  Nat.min (175 -% i -% d) (Nat.min (204 -% 2 *% i -% 2 *% d) ((368 -% 4 *% i -% 3 *% d) /% 2))

def loop (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => loop f n + f n

def groupCost (i d len c : Nat) :=
  let X := block (368 -% 4 *% i -% 3 *% d) c len
  scene i d X.n (Xlane X) (Ylane X)

def stride (i d : Nat) := 4096  /%  (368 -% 4 *% i -% 3 *% d +% 1)
def batched (i d : Nat) :=
  let n := cmax i d +% 1
  let t := stride i d
  loop (fun j => groupCost i d (Nat.min t (n -% j *% t)) (j *% t)) ((n +% t -% 1) /% t)
def upper (i d c : Nat) := groupCost i d 1 c
def band (i d : Nat) := loop (upper i d) (cmax i d + 1)
def dmax (i : Nat) := Nat.min (102-i) ((368-4*i)/3)
def page (i : Nat) := loop (band i) (dmax i+1)
def fastPage (i : Nat) := loop (batched i) (dmax i+1)
def pass (i n : Nat) := loop (fun j => fastPage (i+j)) n
end LinearBig19
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 24000
namespace LinearBig19
open Finset
def len(i d c:ℕ):=368-4*i-3*d-2*c+1
def length(i d c b:ℕ):=
 let g:=i+d+c+b
 min (703-g) (889-2*g)+1
structure Cell where
 debit:ℕ
 refund:ℕ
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
 let discount:=5*qt hI+(h+1)*(h+1)+5*h5+2*(k5*k5+5*k)
 ⟨10*reg+penalty+30*i*(i+1)+10*Y*Y+20*i*(gap+526*fail),
  discount+10*Y+20*i*(U+1+Y)⟩
def plus(i d c b:ℕ):=(cell i d c b).debit
def minus(i d c b:ℕ):=(cell i d c b).refund
def idx(i d c b:ℕ):=
 let l:=length i d c b
 l*l+2*(i+d+c+b)*l-l
def expanded(i d c:ℕ):ℕ:=
 let L:=range (len i d c)
 132178*10*(∑b∈L,idx i d c b) +
  262144*((∑b∈L,plus i d c b)-(∑b∈L,minus i d c b)) +
  20*(525*178286-14*46108)*(704*len i d c - ∑b∈L,length i d c b)
end LinearBig19
end
section
set_option Elab.async false
set_option maxHeartbeats 75000000
set_option maxRecDepth 45000
namespace LinearBig19
theorem batch2 : pass 4 2 = 3166210133679692568 := by decide +kernel
end LinearBig19
end
section
set_option Elab.async false
set_option maxHeartbeats 75000000
set_option maxRecDepth 45000
namespace LinearBig19
theorem batch3 : pass 6 2 = 2955679388036501152 := by decide +kernel
end LinearBig19
end
section
set_option Elab.async false
set_option maxHeartbeats 75000000
set_option maxRecDepth 45000
namespace LinearBig19
theorem batch4 : pass 8 3 = 4059746554906495784 := by decide +kernel
end LinearBig19
end
section
set_option Elab.async false
set_option maxHeartbeats 75000000
set_option maxRecDepth 45000
namespace LinearBig19
theorem batch5 : pass 11 3 = 3639299098103356064 := by decide +kernel
end LinearBig19
end
section
set_option Elab.async false
set_option maxHeartbeats 75000000
set_option maxRecDepth 45000
namespace LinearBig19
theorem batch6 : pass 14 3 = 3249356024908209208 := by decide +kernel
end LinearBig19
end
section
set_option Elab.async false
set_option maxHeartbeats 75000000
set_option maxRecDepth 45000
namespace LinearBig19
theorem batch8 : pass 21 5 = 3918582635936667888 := by decide +kernel
end LinearBig19
end
section
set_option Elab.async false
set_option maxHeartbeats 75000000
set_option maxRecDepth 45000
namespace LinearBig19
theorem batch9 : pass 26 6 = 3684091712697831864 := by decide +kernel
end LinearBig19
end
section
set_option Elab.async false
set_option maxHeartbeats 75000000
set_option maxRecDepth 45000
namespace LinearBig19
theorem batch10 : pass 32 10 = 4156124449173409064 := by decide +kernel
end LinearBig19
end
section
set_option Elab.async false
set_option maxHeartbeats 75000000
set_option maxRecDepth 45000
namespace LinearBig19
theorem batch11 : pass 42 51 = 4031406894343104680 := by decide +kernel
end LinearBig19
end
