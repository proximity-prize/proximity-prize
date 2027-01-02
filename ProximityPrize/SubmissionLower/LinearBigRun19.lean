import Mathlib.Data.Nat.Basic
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 32000
namespace mZK
local infixl:65 " +% " => Nat.add
local infixl:65 " -% " => Nat.sub
local infixl:70 " *% " => Nat.mul
local infixl:70 " /% " => Nat.div
def blk(n:Nat):=Nat.shiftLeft 1 (Nat.mul 32 n)
def unit(n:Nat):=Nat.div (Nat.sub (blk n) 1) 4294967295
def aOe(n:Nat):=
 Nat.div (Nat.sub (Nat.mul n (blk n)) (Nat.mul 4294967296 (unit n))) 4294967295
def ps(v x y:Nat):=
 let d:=Nat.sub (Nat.add v x) y
 let q:=Nat.land d v
 Nat.land d (Nat.sub q (Nat.shiftRight q 14))
def mn(v x y:Nat):=Nat.sub x (ps v x y)
def mx(v x y:Nat):=Nat.add y (ps v x y)
def hf(u x:Nat):=Nat.land u (Nat.shiftRight x 1)
def qr(u x:Nat):=Nat.land u (Nat.shiftRight x 2)
def th(u x:Nat):=Nat.land u (Nat.shiftRight (Nat.mul x 5462) 14)
def sm(x:Nat):=Nat.div (Nat.mod x 4294967295) 2
def dot(n x y:Nat):=
 let t:=Nat.mul 32 n
 let L:=Nat.land x (Nat.sub (Nat.shiftLeft 1 t) 1)
 let r:=Nat.shiftRight y t
 Nat.land 4294967295 (Nat.shiftRight (Nat.mul L r) (Nat.sub t 32))
def sq(n x:Nat):=dot n x x
def tp(n x:Nat):=sq n x  +%  sm x
structure Blocks where
 n:Nat
 b:Nat
 c:Nat
 br:Nat
 cr:Nat
def m0t(Z:Blocks)(w c:Nat):Blocks:=
 let n:=w -% 2 *% c +% 1
 let o:=unit n
 let y:=aOe n
 let z:=c *% o
 let u:=32 *% Z.n
 let v:=32 *% n
 ⟨Z.n +% n,Z.b +% Nat.shiftLeft y u,Z.c +% Nat.shiftLeft z u,
  Nat.shiftLeft Z.br v +% ((n -% 1) *% o -% y),Nat.shiftLeft Z.cr v +% z⟩
def block(w c:Nat):Nat→Blocks
 | 0=>⟨0,0,0,0,0⟩
 | j+1=>m0t (block w c j) w (c+j)
def m0r(Z:Blocks):=Z.b  +%  Nat.shiftLeft Z.br (32 *% Z.n)
def m0s(Z:Blocks):=Z.c  +%  Nat.shiftLeft Z.cr (32 *% Z.n)
def aCF(i d n b c:Nat):=
 let a:=unit (2 *% n)
 let a14:=16384 *% a
 let am:=4095 *% a
 let s:=(368 -% 4 *% i -% 3 *% d) *% a -% 2 *% c -% b
 let g:=(i +% d) *% a +% c +% b
 let B:=889 *% a -% 2 *% g
 let l:=mn a14 (703 *% a -% g) B +% a
 let e:=102 -% i -% d
 let f:=(175 -% i -% d) *% a -% c
 let r:=mn a14 (e *% a) f
 let v₀:=(204 -% 2 *% i -% 2 *% d) *% a -% c
 let t:=mn a14 (f +% r) (mn a14 (2 *% v₀) (v₀ +% mn a14 (e *% a) c))
 let x:=mn a14 (3 *% s) (2 *% s +% r)
 let q:=mn a14 x ((368 -% 4 *% i -% 3 *% d) *% a -% 2 *% c +% mn a14 c r)
 let q:=mn a14 q (qr am (6 *% s +% 3 *% b))
 let q:=mn a14 q (th am (4 *% s +% 2 *% b +% r))
 let q:=mn a14 q (s +% t)
 let u:=mn a14 q (hf am (2 *% s +% b +% t))
 let U:=525 *% a -% u
 let y:=mn a14 (mn a14 r (hf am t)) (th am u)
 let z:=mn a14 (t -% y) (hf am (u -% y))
 let v:=u -% y -% z
 let h:=ps a14 (525 *% a) (B +% y +% z)
 let A:=mn a14 (2 *% B +% y +% h -% 525 *% a) (hf am (3 *% B +% h -% 525 *% a))
 let C:=3 *% B +% h -% 525 *% a -% A
 let W:=mx a14 (y +% z) (ps a14 (2 *% u) (2 *% s +% b))
 let P:=mx a14 (ps a14 (3 *% u) (4 *% s +% 2 *% b)) (mx a14 (hf am (W +% a)) (ps a14 W (e *% a)))
 let Y:=mn a14 (i *% a) (mn a14 (ps a14 f P) (ps a14 B (U +% v)))
 let k:=ps a14 (U +% a) l
 let gap:=ps a14 k h
 let fail:=mn a14 a (ps a14 (5 *% i *% a +% v) U)
 let hI:=ps a14 h (i *% a)
 let h5:=ps a14 (h +% a) (5 *% i *% a)
 let k5:=ps a14 k (5 *% i *% a)
 let reg:=tp n y +% tp n z +% tp n v +% tp n (U -% h) +% 2 *% dot n h l +%
  tp n (ps a14 (l -% a) A) +% tp n (ps a14 (l -% a) C)
 let penalty:=5 *% tp n h +% sq n h5 +% 5 *% sm (h +% a) +% 2 *% (sq n k +% 5 *% sm k5) +% 18 *% n
 let aqm:=5 *% tp n hI +% sq n (h +% a) +% 5 *% sm h5 +% 2 *% (sq n k5 +% 5 *% sm k)
 let fee:=10 *% reg +% penalty +% 30 *% n *% i *% (i +% 1) +% 10 *% sq n Y +% 20 *% i *% (sm gap +% 526 *% sm fail)
       -%  (aqm +% 10 *% sm Y +% 20 *% i *% (sm U +% n +% sm Y))
 let idx:=sq n l +% 2 *% dot n g l -% sm l
 132167 *% 10 *% idx +% 262144 *% fee +% 20 *% (525 *% 178276 -% 14 *% 46109) *% (704 *% n -% sm l)
def mZO(i d:Nat):=
 Nat.min (175 -% i -% d) (Nat.min (204 -% 2 *% i -% 2 *% d) ((368 -% 4 *% i -% 3 *% d) /% 2))
def loop(f:Nat→Nat):Nat→Nat
 | 0=>0
 | n+1=>loop f n+f n
def mZU(i d len c:Nat):=
 let X:=block (368 -% 4 *% i -% 3 *% d) c len
 aCF i d X.n (m0r X) (m0s X)
def abb(i d:Nat):=4096  /%  (368 -% 4 *% i -% 3 *% d +% 1)
def mZL(i d:Nat):=
 let n:=mZO i d +% 1
 let t:=abb i d
 loop (fun j=>mZU i d (Nat.min t (n -% j *% t)) (j *% t)) ((n +% t -% 1) /% t)
def upper(i d c:Nat):=mZU i d 1 c
def band(i d:Nat):=loop (upper i d) (mZO i d+1)
def mZP(i:Nat):=Nat.min (102-i) ((368-4*i)/3)
def page(i:Nat):=loop (band i) (mZP i+1)
def mZS(i:Nat):=loop (mZL i) (mZP i+1)
def pass(i n:Nat):=loop (fun j=>mZS (i+j)) n
end mZK
