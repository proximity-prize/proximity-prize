import ProximityPrize.SubmissionBinaryLower.CombTiny73
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
namespace ProximityPrize.SubmissionBinaryLower.ucG.uzx
open ucw Polynomial ProximityPrize.SubmissionBinaryLower.ucG.utT
variable {F:Type} [Field F] [CharP F 2] (η:BF64 →+* F) (x y:F)
structure Row where
 a:Table
 b:Table
 c:Table
def cond (d e f:F) (p:Row):Prop:=
 kze η x y p.a*d+kze η x y p.b*e+kze η x y p.c*f=0
def minor (p q r:Row):Table:=
 join (times p.a (join (times q.b r.c) (times q.c r.b)))
  (join (times p.b (join (times q.c r.a) (times q.a r.c)))
   (times p.c (join (times q.a r.b) (times q.b r.a))))
private theorem vanish (a b c d e f g h i u v w:F)
 (p:a*u+b*v+c*w=0) (q:d*u+e*v+f*w=0) (r:g*u+h*v+i*w=0)
 (nz:¬(u=0/\v=0/\w=0)):
 a*(e*i+f*h)+(b*(f*g+d*i)+c*(d*h+e*g))=0:=by
 suffices a*(e*i-f*h)+(b*(f*g-d*i)+c*(d*h-e*g))=0 by
  simpa only[sub_eq_add_neg,CharTwo.neg_eq] using this
 by_contra bad
 apply nz
 refine ⟨(mul_eq_zero.mp ?_).resolve_left bad,(mul_eq_zero.mp ?_).resolve_left bad,
  (mul_eq_zero.mp ?_).resolve_left bad⟩
 ·linear_combination (e*i-f*h)*p+(c*h-b*i)*q+(b*f-c*e)*r
 ·linear_combination (f*g-d*i)*p+(a*i-c*g)*q+(c*d-a*f)*r
 ·linear_combination (d*h-e*g)*p+(b*g-a*h)*q+(a*e-b*d)*r
theorem needed {u v w:F} (bad:¬(u=0/\v=0/\w=0))
 {p q r:Row} (hp:cond η x y u v w p) (hq:cond η x y u v w q) (hr:cond η x y u v w r) :
 kze η x y (minor p q r)=0:=by
 simp only[minor,join_eq,times_eq]
 exact vanish _ _ _ _ _ _ _ _ _ _ _ _ hp hq hr bad
def row0:Row:=⟨[(0,0,elt 0x429ffa205f7149de),(1,0,elt 0x4957a42163d02944)],
 [(0,0,elt 0xf6e7846a99cbb867),(1,0,elt 0x8613a057820cf752)],
 [(0,0,elt 0xf3233b82445a26aa),(1,0,elt 0x2b2fd16944269610)]⟩
def row1:Row:=⟨[(0,0,elt 0x934ce373a5b2b6fc),(2,0,elt 0x3ecda15d9e5e0a45)],
 [(0,0,elt 0x39368351fcf8dcf),(2,0,elt 0x9cc1eceb5055a313)],
 [(0,0,elt 0xab72224003727c4a),(2,0,elt 0xe206672c13c8d31c)]⟩
def row2:Row:=⟨[(0,0,elt 0xbc7ac186f9477c39),(4,0,elt 0x2aae7194e5710c8a)],
 [(0,0,elt 0xb06fc1e85da86bbb),(4,0,elt 0x7e8403eaee2298c7)],
 [(0,0,elt 0x9140ccac0d16efd4),(4,0,elt 0x42fa2cb1dc735082)]⟩
def row3:Row:=⟨[(0,0,elt 0x3033c58f7d4a1fc4),(8,0,elt 0xf5f15e5558ec7d59)],
 [(0,0,elt 0x391f5d012e8742d3),(8,0,elt 0x3994f574d0059b09)],
 [(0,0,elt 0xe1de39f381a51c48),(8,0,elt 0x40f0c3c55d4b4351)]⟩
def row4:Row:=⟨[(0,0,elt 0x6f01c86b17db313b),(16,0,elt 0x7f05363a283ae44d)],
 [(0,0,elt 0xf3a8e1cde49a5d08),(16,0,elt 0x511761c708a4a9a3)],
 [(0,0,elt 0xe92306e930218d7d),(16,0,elt 0x47eefbebde9044d6)]⟩
def row5:Row:=⟨[(32,0,elt 0xd26336e6dc0a895b)],
 [(32,0,elt 0xbf40ebc8abdb30a)],
 [(0,0,1),(32,0,elt 0xb5b84afb444ce89e)]⟩
private theorem a7:minor row0 row1 row2=m012:=by decide +kernel
private theorem a8:minor row1 row2 row3=(twice K0r):=by decide +kernel
private theorem a9:minor row2 row3 row4=(twice (twice K0p)):=by decide +kernel
private theorem ab:minor row3 row4 row5=(twice (twice (twice K0s))):=by decide +kernel
theorem onlyZero (u v w:F)
 (h0:cond η x y u v w row0)
 (h1:cond η x y u v w row1)
 (h2:cond η x y u v w row2)
 (h3:cond η x y u v w row3)
 (h4:cond η x y u v w row4)
 (h5:cond η x y u v w row5)
 : u=0/\v=0/\w=0:=by
 by_contra nz
 apply uAd6 η x y
 ·have t:=needed η x y nz h0 h1 h2
  rw[a7] at t
  exact t
 ·have t:=needed η x y nz h1 h2 h3
  rw[a8,twice_eq,pow_eq_zero_iff (by decide)] at t
  exact t
 ·have t:=needed η x y nz h2 h3 h4
  rw[a9,twice_eq,pow_eq_zero_iff (by decide),twice_eq,pow_eq_zero_iff (by decide)] at t
  exact t
 ·have t:=needed η x y nz h3 h4 h5
  rw[ab,twice_eq,pow_eq_zero_iff (by decide),twice_eq,pow_eq_zero_iff (by decide),twice_eq,pow_eq_zero_iff (by decide)] at t
  exact t
end ProximityPrize.SubmissionBinaryLower.ucG.uzx
