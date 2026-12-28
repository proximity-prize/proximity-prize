import ProximityPrize.SubmissionBinaryLower.CombJoint73
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
namespace ProximityPrize.SubmissionBinaryLower.ucG.utT
open ucw Polynomial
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
def row0:Row:=⟨[(0,0,elt 0x3b57b1b89169f006),(1,0,elt 0xee9781f0fc6f6f8)],
 [(0,0,elt 0xa16c0cb7f31a441f),(1,0,elt 0x55f0c2ee4bb601e)],
 [(0,0,elt 0x5da9c963f3cfd290),(1,0,elt 0x4604a54f7c68fe53)]⟩
def row1:Row:=⟨[(0,0,elt 0xbf09caa0725b0f54),(0,1,elt 0xee9781f0fc6f6f8),(2,0,elt 0x7f484eab398e64e6)],
 [(0,0,elt 0x553c583e243e1bd7),(0,1,elt 0x55f0c2ee4bb601e),(2,0,elt 0x73b384c34ffb3dee)],
 [(0,0,elt 0x725204af484d875c),(0,1,elt 0x4604a54f7c68fe53),(2,0,elt 0x73bae23d2f978667)]⟩
def row2:Row:=⟨[(0,0,elt 0x3dee6715b2fe18d),(0,2,elt 0x7f484eab398e64e6),(4,0,elt 0x6d6275e193fdcc4a)],
 [(0,0,elt 0x948c15590dc32902),(0,2,elt 0x73b384c34ffb3dee),(4,0,elt 0x8a3ffa57c1e8952)],
 [(0,0,elt 0xbe47e64faee96bd6),(0,2,elt 0x73bae23d2f978667),(4,0,elt 0xace5aae0f10026d1)]⟩
def row3:Row:=⟨[(0,0,elt 0x2666d47d2e1de1f4),(0,4,elt 0x6d6275e193fdcc4a),(8,0,elt 0xf7c40732f4d426d6)],
 [(0,0,elt 0x4a690e019dbbed9),(0,4,elt 0x8a3ffa57c1e8952),(8,0,elt 0x6392b66713c5e648)],
 [(0,0,elt 0x1f94d1fe43b479c7),(0,4,elt 0xace5aae0f10026d1),(8,0,elt 0x21c8e89c19cece14)]⟩
def row4:Row:=⟨[(0,8,elt 0xf7c40732f4d426d6),(16,0,elt 0xb0229d679c8e4a85)],
 [(0,0,1),(0,8,elt 0x6392b66713c5e648),(16,0,elt 0xd0dc75ac22b50459)],
 [(0,0,elt 0x42f5ae8b514a0712),(0,8,elt 0x21c8e89c19cece14),(16,0,elt 0x235da84adbd5db52)]⟩
def row5:Row:=⟨[(0,16,elt 0xb0229d679c8e4a85)],
 [(0,16,elt 0xd0dc75ac22b50459)],
 [(0,0,1),(0,16,elt 0x235da84adbd5db52)]⟩
private theorem a7:minor row0 row1 row2=m012:=by decide +kernel
private theorem a8:minor row0 row1 row3=kXC:=by decide +kernel
private theorem a9:minor row0 row2 row3=kXD:=by decide +kernel
private theorem ab:minor row2 row3 row5=(twice kXA):=by decide +kernel
private theorem ai:minor row2 row4 row5=(twice kXB):=by decide +kernel
private theorem aj:minor row3 row4 row5=(twice (twice kXz)):=by decide +kernel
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
 ·have t:=needed η x y nz h0 h1 h3
  rw[a8] at t
  exact t
 ·have t:=needed η x y nz h0 h2 h3
  rw[a9] at t
  exact t
 ·have t:=needed η x y nz h2 h3 h5
  rw[ab,twice_eq,pow_eq_zero_iff (by decide)] at t
  exact t
 ·have t:=needed η x y nz h2 h4 h5
  rw[ai,twice_eq,pow_eq_zero_iff (by decide)] at t
  exact t
 ·have t:=needed η x y nz h3 h4 h5
  rw[aj,twice_eq,pow_eq_zero_iff (by decide),twice_eq,pow_eq_zero_iff (by decide)] at t
  exact t
end ProximityPrize.SubmissionBinaryLower.ucG.utT
