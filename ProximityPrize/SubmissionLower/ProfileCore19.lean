import Mathlib.Data.Nat.Basic
/- Conditional numerical exclusions for the 703, 368, 15 auxiliary relation.
   The truncation order, Sylvester costs and bidegrees are independent of the
   geometric construction of the prices.  See the accompanying Simple.md. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
namespace aaa.adI.Mix.Profile
/- The two staircases store one plus the last affordable second coordinate. -/
def qrY:Nat:=0x410410820830c30c41041451451451471c71c820820820828a28a28a28a30c30c30c30c38e38f3cf3d04104114514524924924d34d35145145555555965965975d75d861861865965969a69a69b6db6db71c71c71d75d75d79e79e79e7df7df7e08208208218618618628a28a28a28e38e38e3924924924925965965965965965
def qr0:Nat:=0x2c58d1a3468d1a3468f5ebd7af5ebd7af61c3870e1d5ab56ad5ab56ad5ab56ad5b56ad5ab56ae5cb973162c58f1e3c793264c9972e5cb97366cd9b366cd9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7
def qrZ(x y:Nat):Bool:=decide (y<((qrY >>> (6*x))%64))
def boh(x y:Nat):Bool:=decide (y<((qr0 >>> (7*x))%128))
structure Edge where
 x:Nat
 y:Nat
 c:Nat
structure qrF where
 a:Edge
 b:Edge
def segment:Nat→ qrF
 | 0=>⟨⟨1,0,165⟩,⟨6,23,990⟩⟩
 | 1=>⟨⟨6,23,990⟩,⟨71,335,13223⟩⟩
 | 2=>⟨⟨71,335,13223⟩,⟨271,1353,52255⟩⟩
 | 3=>⟨⟨271,1353,52255⟩,⟨129,683,25809⟩⟩
 | 4=>⟨⟨129,683,25809⟩,⟨1,6,217⟩⟩
 | _=>⟨⟨1,6,217⟩,⟨0,1,36⟩⟩
/-- Lower bound on the order of every coefficient from index i onwards. -/
def Edge.force(p:Edge)(n w r i:Nat):Nat:=
 r-(p.x*n+p.y*w-(p.x*(i+r)+p.y*(4*i+2*r)))/(p.c-p.x-2*p.y)
/-- An exposed top coefficient with equality would give a linear equation. -/
def Edge.linear(p:Edge)(n w r q:Nat):Bool:=
 decide (p.x*(2*(n-r))+p.y*(2*(w-2*r-2*q)+1)<p.c+p.x*212+p.y*91)
def qrW(n w r i t:Nat):Bool:=
 let e:=r-t
 let j:=max i e
 decide (j+t≤n) && decide (4*j+2*t≤w) &&
  !qrZ ((n-j-t+e-1)/e) ((w-4*j-2*t+e-1)/e)
def advance(n w r i t:Nat):Nat→Nat
 | 0=>t
 | fuel+1=>
  if r≤t then r
  else if qrW n w r i t then t
  else advance n w r i (t+1) fuel
def qrF.lower(p:qrF)(n w r i t:Nat):Nat:=
 advance n w r i (max t (min (p.a.force n w r i) (p.b.force n w r i))) r
/-- Upper bounds on ordinary and index degree, and a lower bound on contact. -/
structure Law where
 n:Nat
 w:Nat
 t:Nat
def absent:Law:=⟨0,0,0⟩
def Law.aKV(v:Law):Bool:=
 if v.t=0 then false
 else if v.n<v.t∨v.w<2*v.t then true
 else if v.t≤2 then boh v.n v.w
 else
  let k:=4261412864/v.t+1
  boh (k*v.n/2130706433) (k*v.w/2130706433)
/-- Only use resultants when the X degree per order is at most twice the cap. -/
def resultant(n w t size:Nat):Law:=
 if size≤2*t then ⟨n,w,t⟩ else absent
def cut(a b:Law)(x y:Nat):Bool:=
 decide ((2000*b.n-x*b.t)*(2000*a.w-y*a.t) <
     (x*a.t-2000*a.n)*(y*b.t-2000*b.w))
def aax(a b:Law):Bool:=
 if a.t=0 then false else if b.t=0 then false else
 cut a b 201997 101997 || cut b a 201997 101997 ||
 cut a b 217997 97997 || cut b a 217997 97997
structure cfp where
 q:Nat
 z:Nat
 d:Nat
 tail:Nat
 aGe:Law
 self:Law
def qrX(n w q z d a:Nat):Law:=
 let k:=2*q-1
 resultant (k*n-q*q) (k*w-4*q*q) (k*z+d*(d-1)+a) k
def qrV(n w v u:Nat)(f g:cfp):Law:=
 if f.q=0 then absent else if g.q=0 then absent else
 resultant (g.q*n+f.q*v-f.q*g.q) (g.q*w+f.q*u-4*f.q*g.q)
  (f.z*g.q+g.z*f.q+f.d*g.d+min f.tail g.tail) (f.q+g.q)
/-- z is the minimum height reached so far and l its last occurrence. -/
def collect(p:qrF)(square:Bool)(n w r q t z l:Nat):Nat→ List cfp
 | 0=>[]
 | fuel+1=>
  let t':=p.lower n w r q t
  let h:=max t' (r-q)
  if n<q+h then [] else if w<4*q+2*h then [] else
  let z':=min z h
  let l':=if h≤z then q else l
  let more:=collect p square n w r (q+1) t' z' l' fuel
  let extra:=if 0<q∧h+q=r∧p.a.linear n w r q∧p.b.linear n w r q then 1 else 0
  let aGe:Law:=⟨n-q,w-4*q,h+extra⟩
  if aGe.aKV then more else
  let d:=r-z'
  let a:=q-l'
  let self:=if square && decide (2≤q) then qrX n w q z' d a else absent
  if self.aKV || aax aGe self then more else
  ⟨q,z',d,a,aGe,self⟩ :: more
def options(p:qrF)(square:Bool)(n w r q:Nat):List cfp:=
 collect p square n w r 0 0 r 0 (min (min n (w/4)) q+1)
def separate(n w v u m:Nat)(f g:cfp):Bool:=
 if 24< m*f.q+g.q then true else
 let c:=qrV n w v u f g
 c.aKV || aax f.aGe g.aGe || aax f.aGe g.self ||
  aax f.self g.aGe || aax f.self g.self ||
  aax c f.aGe || aax c f.self || aax c g.aGe || aax c g.self
def direct(p:qrF)(n w r m v u s:Nat):Bool:=
 let F:=options p true n w r (24/m)
 if F.isEmpty then true else if s=0 then false else
 let G:=options p (decide (m=2∨m=3∧r=1)) v u s 24
 if G.isEmpty then true else
 F.all (fun f=>G.all (fun g=>separate n w v u m f g))
def regular(p:qrF):Bool:=
 decide (6≤p.lower 703 368 15 25 0) &&
  Law.aKV ⟨678,268,6⟩ && (options p true 703 368 15 24).isEmpty
end aaa.adI.Mix.Profile
