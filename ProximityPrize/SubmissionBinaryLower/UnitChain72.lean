import ProximityPrize.SubmissionBinaryLower.UnitDiagonal72
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.Ew.Ns
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
def ulC(a w:ℤ)(B:ℕ)(b:ℤ):Prop:=
 ∀z:ℤ,b<=z->z<=16500 ->
  ∃ (N:ℕ),2097152<=(N:ℤ)+z /\ ∃ (s d m e:ℤ)(x y p:ℝ),m<=765000/\s<=483/\2*d+z<=873318 /\
   1000*w+746000+1000*s+2882*z<=m*1000/\10000*s<=e+7*z /\
   10*a-18*z<=10000*s /\
   umd.level (B-7651) d ((e:ℝ)/10000) m x y p N
def hEs(l c B:ℕ):Prop:=
 ∃ (a:ℤ)(r:ℕ),l<=r/\8100000*(l:ℤ)+10000*a+1200000*max 0 ((c:ℤ)-851)<=2420250*(c:ℤ) /\
 ulC (453628-a) (507592+2*r) B c /\
 ulC (453730-a) (507379+2*r) B c /\
 ulC (453778-a) (507308+2*r) B c /\
 ulC (453845-a) (507196+2*r) B c /\
 ulC (453939-a) (507039+2*r) B c /\
 ulC (454074-a) (506818+2*r) B c /\
 ulC (454273-a) (506502+2*r) B c /\
 ulC (454560-a) (506036+2*r) B c /\
 ulC (454958-a) (505363+2*r) B c /\
 ulC (455249-a) (504430+2*r) B c /\
 ulC (455540-a) (503754+2*r) B c /\
 ulC (455935-a) (503066+2*r) B c /\
 ulC (456330-a) (502148+2*r) B c /\
 ulC (456815-a) (501215+2*r) B c /\
 ulC (457300-a) (500087+2*r) B c /\
 ulC (457800-a) (498941+2*r) B c /\
 ulC (458300-a) (497778+2*r) B c
def uvC(l c B:ℕ):Prop:=
 (∃B' ≤B,lft l c B')/\(c<=16500->hEs l c B)
lemma unZ{a w:ℤ}{B:ℕ}:ulC a w B 16501:=by
 intro z l h;omega
lemma una{a w c c':ℤ}{B:ℕ}(b:c<=c')(t:ulC a w B c):ulC a w B c':=
 fun z l h=>t z (b.trans l) h
def ekW(N:ℕ)(a w:ℤ)(B:ℕ)(b h s d m e x y p:ℤ):Bool:=
 let g:=2*x*10000-e
 let f:=(x^2+2*y+p)*10000-2*x*e
 let c:=2*x*y*10000-e*(x^2+2*y)+p*g
 let j:=y^2*10000-2*x*y*e+p*f
 decide (2097152<=(N:ℤ)+b/\m<=765000/\s<=483/\2*d+h<=873318 /\
  1000*w+746000+1000*s+2882*h<=m*1000/\10000*s<=e+7*b /\
  10*a-18*b<=10000*s /\
  0<d/\0<=e/\0<=m/\0<=x/\0<=y/\((N:ℤ)+2)*p<=3*d^2 /\
  0<=g/\0<=f/\0<=c/\0<=j /\
  (N:ℤ)*(m*(m^2+x*m+y)^2)*10000<((B-7651:ℕ):ℤ)*(c*d^2-(N:ℤ)*e*y^2))
set_option maxHeartbeats 3500000 in
lemma udZ{a w:ℤ}{B:ℕ}{f:ℤ}(N:ℕ)(c s d m e x y p:ℤ)
  (v:ekW N a w B f c s d m e x y p=true)(t:ulC a w B (c+1)):ulC a w B f:=by
 intro z g j
 by_cases h:z<=c
 case neg=>exact t z (by omega) j
 simp only[ekW,decide_eq_true_eq] at v
 obtain⟨u0,u1,u2,u3,u4,u5,u6,dt,en,mn,xn,yn,pp,c4,c3,c2,c1,top⟩:=v
 refine⟨N,by omega,s,d,m,e,x,y,p,u1,u2,by omega,by omega,by omega,by clear*-g u6;omega,?_⟩
 unfold umd.level umd.cap umd.c1 umd.c2 umd.c3 umd.c4
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·exact_mod_cast dt
 ·exact div_nonneg (by exact_mod_cast en) (by norm_num)
 ·exact_mod_cast mn
 ·exact_mod_cast xn
 ·exact_mod_cast yn
 ·exact_mod_cast pp
 ·have b:=Int.cast_nonneg (R:=ℝ) c4
  push_cast at b
  linarith only[b]
 ·have b:=Int.cast_nonneg (R:=ℝ) c3
  push_cast at b
  linarith only[b]
 ·have b:=Int.cast_nonneg (R:=ℝ) c2
  push_cast at b
  linarith only[b]
 ·have b:=Int.cast_nonneg (R:=ℝ) c1
  push_cast at b
  linarith only[b]
 ·have b:=(Int.cast_lt (R:=ℝ)).mpr top
  push_cast at b
  linarith only[b]
lemma jV{a w:ℤ}{B:ℕ}{c:ℤ}(b s x y:ℤ)
  (t:ulC a w B (b+1))
  (v:let N:ℕ:=2097152-c.toNat
     let d:ℤ:=(873318-b)/2
     let m:=w+746+s+(2882*b+999)/1000
     let e:=10000*s-7*c
     let p:=3*d^2/((N:ℤ)+2)
     ekW N a w B c b s d m e x y p=true:=by decide+kernel):
  ulC a w B c:=
 udZ (2097152-c.toNat) b s ((873318-b)/2) (w+746+s+(2882*b+999)/1000)
  (10000*s-7*c) x y (3*((873318-b)/2)^2/(((2097152-c.toNat:ℕ):ℤ)+2)) v t
