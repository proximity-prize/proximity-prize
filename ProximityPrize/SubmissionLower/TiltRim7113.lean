import ProximityPrize.SubmissionLower.TiltCost7113
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
/-!
# Exact fourth-cap correction
Each unit of gain removes one coefficient from the base cost. Index the
units by k from 1 to the smaller of the gain and the base cost. Lowering
the fourth cap discards some monomials and also some units of gain.
The units that disappear are enumerated by removed triples (B,C,D).
Those of level q=0 form the lower bands. For q positive, put
t = min(c,z-d,⌊q/2⌋) and δ = min(z-d,⌊q/2⌋)-t. The new exponent D is d+δ,
and C+2D equals c+2d+q-t, the first fourth cap allowing the unit. The
remaining choices form two sides of a rectangle with their shared
corner counted once. The maps walk and retrace certify these counts.
Finally move the overlapping layers by (b,c,d) ↦ (b-r,c-r,d+r).
A reflection in the first coordinate cancels the linear remainder.
This gives the integer rebate used in all three interpolation profiles.
-/
noncomputable section
namespace aaa.adH.Tilt
section
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR
open scoped Classical
section
variable{a w z p R L m i j d s q e b c f t k h x:ℕ}
def vd8(w i b c d k:ℕ):=
 max (k-i) (k+(k-(w-(2*c+3*d)))-(w-(b+2*c+3*d)))
def vd2(z c d q:ℕ):=min c (min (z-d) (q/2))
theorem veF(hw:b+2*c+3*d≤w)(he:z≥d)(hp:c+d≤p)
  (hq:q=vd8 w i b c d k):
  k≤asd.bhn i b c (w-(b+2*c+3*d)) (z-d) (p-(c+d))↔
   3*q≤2*k∧2*q≤k+min (z-d) (p-(c+d)) ∧
   q≤p-(c+d)+min (z-d) (p-(c+d))∧k≤w-(2*c+3*d)+min c (min (z-d) (p-(c+d))):=by
 unfold vd8 at hq
 unfold asd.bhn asd.aaK asd.limit
 dsimp only
 simp only[le_min_iff,Nat.le_div_iff_mul_le (by decide:0<4),Nat.le_div_iff_mul_le
  (by decide:0<3),Nat.le_div_iff_mul_le (by decide:0<2)]
 have hs:w-(2*c+3*d)=w-(b+2*c+3*d)+b:=by omega
 rw[hs] at hq ⊢
 generalize w-(b+2*c+3*d)=v at hq ⊢
 generalize min (z-d) (p-(c+d))=r
 generalize p-(c+d)=u
 clear hw he hp
 constructor
 · intro h
   repeat' apply And.intro
   all_goals omega
 intro h
 repeat' apply And.intro
 all_goals omega
theorem veE(hw:b+2*c+3*d≤w)(hq:q=vd8 w i b c d k)
  (ho:k≤asd.bhn i b c (w-(b+2*c+3*d)) (z-d) (p-(c+d))):
  c+2*d≤R∧k≤asd.aQA.m0h i b c (w-(b+2*c+3*d))
   (z-d) (p-(c+d)) (R-(c+2*d))↔c+2*d+q-vd2 z c d q≤R:=by
 have hs:w-(2*c+3*d)=w-(b+2*c+3*d)+b:=by omega
 unfold vd8 at hq
 rw[hs] at hq
 unfold asd.aQA.m0h vd2
 dsimp only
 rw[le_min_iff,and_iff_right ho]
 generalize w-(b+2*c+3*d)=v at hq ⊢
 generalize z-d=e
 clear hw ho
 omega
end
section
variable{a w z p R L m i j d s q e b c f t k h:ℕ}{x:Shape}
structure Rim(a w z p R m:ℕ):Prop where
 agE:m+w≤a+R
 aSA:2*w≤ m+R
 first:2*z≤R
 second:p≤R
 arP:3*z≤w
 top:R+1≤p+z
 side:2*R+2≤w+z
abbrev Triple:=ℕ×ℕ×ℕ
def dropped(w z p R:ℕ):Finset Triple:=
 (range (w+1) ×ˢ range (w+1) ×ˢ range (w+1)).filter fun ⟨b,c,d⟩=>
  b+2*c+3*d≤w∧d≤z∧c+d≤p∧R<c+2*d
theorem veD:(b,c,d)∈dropped w z p R↔
  b+2*c+3*d≤w∧d≤z∧c+d≤p∧R<c+2*d:=by
 simp only[dropped,mem_filter,mem_product,mem_range]
 omega
def veN(w z p m:ℕ)(x:Shape):=
 min (m-x 0) (asd.bhn (x 0) (x 1) (x 2) (w-(x 1+2*x 2+3*x 3)) (z-x 3) (p-(x 2+x 3)))
def veM(w z p R m:ℕ)(x:Shape):=
 if x 2+2*x 3≤R then
  min (m-x 0) (asd.aQA.m0h (x 0) (x 1) (x 2) (w-(x 1+2*x 2+3*x 3))
   (z-x 3) (p-(x 2+x 3)) (R-(x 2+2*x 3))) else 0
abbrev Token:=Σ _x:Shape,ℕ
def veo(a w z p R m:ℕ):Finset Token:=
 (bgQ.ayn a w z p).sigma fun x=>
  Ico (veM w z p R m x) (veN w z p m x)
theorem ven:(⟨vec i b c d,k⟩:Token)∈veo a w z p R m↔
  i+b+c+d≤a∧b+2*c+3*d≤w∧d≤z∧c+d≤p∧i+(k+1)≤ m ∧
  let q:=vd8 w i b c d (k+1)
  3*q≤2*(k+1)∧2*q≤k+1+min (z-d) (p-(c+d)) ∧
  q≤p-(c+d)+min (z-d) (p-(c+d))∧k+1≤w-(2*c+3*d)+min c (min (z-d) (p-(c+d))) ∧
  R<c+2*d+q-vd2 z c d q:=by
 rw[veo,mem_sigma,bgQ.inside,mem_Ico,adW,ad8]
 change (_∧_∧_∧_)∧_↔_
 simp only[veM,veN]
 change (i+b+c+d≤a∧b+2*c+3*d≤w∧d≤z∧c+d≤p) ∧
  (if c+2*d≤R then min (m-i) (asd.aQA.m0h i b c (w-(b+2*c+3*d))
   (z-d) (p-(c+d)) (R-(c+2*d))) else 0)≤k ∧
   k< min (m-i) (asd.bhn i b c (w-(b+2*c+3*d)) (z-d) (p-(c+d)))↔_
 rw[lt_min_iff,Nat.lt_iff_add_one_le (m:=k) (n:=asd.bhn ..)]
 constructor
 · rintro ⟨⟨ha,hw,hz,hp⟩,hn,hm,hk⟩
   obtain⟨h₁,h₂,h₃,h₄⟩:=(veF hw hz hp rfl).mp hk
   refine⟨ha,hw,hz,hp,by omega,h₁,h₂,h₃,h₄,lt_of_not_ge fun hg=> ?_⟩
   obtain⟨hc,hd⟩:=(veE hw rfl hk).mpr hg
   rw[if_pos hc] at hn
   omega
 rintro ⟨ha,hw,hz,hp,hm,h₁,h₂,h₃,h₄,hh⟩
 have hk:=(veF hw hz hp rfl).mpr ⟨h₁,h₂,h₃,h₄⟩
 refine⟨⟨ha,hw,hz,hp⟩,?_,by omega,hk⟩
 split
 next hc=>
  by_contra! hd
  exact hh.not_ge ((veE hw rfl hk).mp ⟨hc,by omega⟩)
 exact Nat.zero_le _
theorem vep(x:Shape):vec (x 0) (x 1) (x 2) (x 3)=x:=by
 ext r
 fin_cases r<;>rfl
end
end
section
open Finset
section
variable{a w z p R m i b c d B C D L l k q t δ v r:ℕ}
def veJ(z C D v:ℕ):=min (z-D) (min v C/2)
def slots(m w z B C D v:ℕ):=
 m+1+3*B+min (veJ z C D v) B-(2*(w-(2*C+3*D))+2*v)
theorem vem(ht:t=min c (min (z-d) (q/2)))
  (hj:δ=min (z-d) (q/2)-t)(hz:d≤z)
  (hc:C=c+q-t-2*δ)(hd:D=d+δ)(hv:v=q-δ):
  δ=v-C∧t=veJ z C D v∧q=v+δ ∧
  c+q=C+t+2*δ∧D≤z∧v≤C+D∧(0<q→1≤v):=by
 unfold veJ
 repeat' apply And.intro
 all_goals omega
theorem veL(ht:t=veJ z C D v)(hj:δ=v-C)(hz:D≤z)
  (hv:v≤C+D)(hc:c=C+2*δ+t-(v+δ))(hd:d=D-δ):
  t=min c (min (z-d) ((v+δ)/2))∧δ=min (z-d) ((v+δ)/2)-t ∧
  c+(v+δ)=C+t+2*δ∧D=d+δ∧d≤z:=by
 unfold veJ at ht
 repeat' apply And.intro
 all_goals omega
theorem vd3(hw:b+2*c+3*d≤w)(hk:1≤k)
  (hq:q=vd8 w i b c d k)
  (h₁:3*q≤2*k)(h₂:2*q≤k+min (z-d) (p-(c+d)))
  (h₃:q≤p-(c+d)+min (z-d) (p-(c+d)))
  (h₄:k≤w-(2*c+3*d)+min c (min (z-d) (p-(c+d))))
  (hp:c+d≤p)(ht:t=min c (min (z-d) (q/2)))
  (hj:δ=min (z-d) (q/2)-t)
  (hc:c+q=C+t+2*δ)(hd:D=d+δ)
  (hb:B=w-(2*c+3*d)+t-k):
  B+2*C+3*D≤w∧C+D≤p∧k+B=w-(2*c+3*d)+t:=by
 have hh:k≤w-(2*c+3*d)+t:=by
  unfold vd8 at hq
  omega
 have h₅:2*q≤k+t+δ:=by omega
 have h₆:q≤p-(c+d)+t+δ:=by omega
 omega
theorem vex(hw:B+2*C+3*D≤w)(hp:C+D≤p)
  (ht:t=min c (min (z-d) (q/2)))(hj:δ=min (z-d) (q/2)-t)
  (hc:c+q=C+t+2*δ)(hd:D=d+δ)
  (hk:k=w-(2*c+3*d)+t-B)(hx:1≤q):
  2*c+3*d≤w∧c+d≤p∧1≤k∧k+B=w-(2*c+3*d)+t ∧
  3*q≤2*k∧2*q≤k+min (z-d) (p-(c+d)) ∧
  q≤p-(c+d)+min (z-d) (p-(c+d))∧k≤w-(2*c+3*d)+min c (min (z-d) (p-(c+d))):=by
 have ha:2*t+2*δ≤q:=by omega
 have hb:2*q≤k+t+δ:=by omega
 have hh:q≤p-(c+d)+t+δ:=by omega
 repeat' apply And.intro
 all_goals omega
end
section
variable{a w z p R m i b c d B C D L l k q t δ v r A F:ℕ}
def width(w c d k q:ℕ):=
 let L:=w-(2*c+3*d)
 L-(k-q+(k-L))
theorem vdZ(hw:b+2*c+3*d≤w)(hi:i+k≤ m)
  (hq:q=vd8 w i b c d k)(hk:q≤k)(hv:0<q)
  (hf:F=width w c d k q)(ha:A=k-q)(hr:r=b+i-A):
  r≤F+m-k-A∧b=min r F∧i=A+(r-min r F):=by
 unfold vd8 at hq
 unfold width at hf
 dsimp only at hf
 omega
theorem veu(h₁:m+w≤a+R)(h₂:2*w≤ m+R)
  (hc:c+q=C+t+2*δ)(hd:D=d+δ)(hy:R<C+2*D)
  (hw:B+2*C+3*D≤w)(hk:k+B=w-(2*c+3*d)+t)
  (ht:t≤c)(hj:2*t+2*δ≤q)(hv:q=v+δ)
  (hf:F=width w c d k q)(ha:A=k-q):
  2*c+3*d≤w∧q≤k∧2*k≤ m+q∧F+A+(k-(w-(2*c+3*d)))=w-(2*c+3*d) ∧
  m-k+F+c+d≤a ∧
  F+m-k-A+1+2*(w-(2*C+3*D))+2*v=m+1+3*B+min t B:=by
 have h:2*c+3*d≤w:=by omega
 have h₃:2*q≤k+t+δ:=by omega
 have h₄:2*k≤ m+q:=by omega
 unfold width at hf
 dsimp only at hf
 have h₅:F+A+(k-(w-(2*c+3*d)))=w-(2*c+3*d):=by omega
 exact⟨h,by omega,h₄,h₅,by omega,by omega⟩
theorem veH(hw:2*c+3*d≤w)(hk:q≤k)(hm:2*k≤ m+q)
  (hf:F+A+(k-(w-(2*c+3*d)))=w-(2*c+3*d))
  (ha:A=k-q)(hg:m-k+F+c+d≤a)(hr:r≤F+m-k-A)
  (hb:b=min r F)(hi:i=A+(r-min r F)):
  q=vd8 w i b c d k∧i+b+c+d≤a∧b+2*c+3*d≤w ∧
  i+k≤ m∧r=b+i-A:=by
 unfold vd8
 omega
end
end
section
open aaa.adI abk.Geometry.anM Finset abk.Geometry abk.agR
open scoped Classical
variable{a w z p R m i b c d B C D L l k q t δ v r A F:ℕ}
section
abbrev kCn:=Σ _u:Triple,Σ _v:ℕ,ℕ
def high(w:ℕ)(u:Token):=
 0<vd8 w (u.1 0) (u.1 1) (u.1 2) (u.1 3) (u.2+1)
def dOq(w z p R m:ℕ):Finset kCn:=
 (dropped w z p R).sigma fun ⟨B,C,D⟩=>
  (Icc 1 (C+D)).sigma fun v=>range (slots m w z B C D v)
def bfx(w z i b c d k:ℕ):kCn:=
 let q:=vd8 w i b c d k
 let t:=vd2 z c d q
 let δ:=min (z-d) (q/2)-t
 ⟨(w-(2*c+3*d)+t-k,c+q-t-2*δ,d+δ),q-δ,b+i-(k-q)⟩
def vef(w z B C D v r:ℕ):Token:=
 let δ:=v-C
 let q:=v+δ
 let t:=veJ z C D v
 let c:=C+2*δ+t-q
 let d:=D-δ
 let k:=w-(2*c+3*d)+t-B
 let F:=width w c d k q
 ⟨vec (k-q+(r-min r F)) (min r F) c d,k-1⟩
theorem veP(h:Rim a w z p R m)
  (hx:(⟨vec i b c d,k⟩:Token)∈veo a w z p R m)
  (hq:0<vd8 w i b c d (k+1)):
  let y:=bfx w z i b c d (k+1)
  y∈dOq w z p R m ∧
   vef w z y.1.1 y.1.2.1 y.1.2.2 y.2.1 y.2.2=⟨vec i b c d,k⟩:=by
 obtain⟨_,hw,hz,hp,hm,h₁,h₂,h₃,h₄,hy⟩:=ven.mp hx
 let q:=vd8 w i b c d (k+1)
 let t:=vd2 z c d q
 let δ:=min (z-d) (q/2)-t
 let B:=w-(2*c+3*d)+t-(k+1)
 let C:=c+q-t-2*δ
 let D:=d+δ
 let v:=q-δ
 let r:=b+i-(k+1-q)
 have ht:t=min c (min (z-d) (q/2)):=rfl
 have hj:δ=min (z-d) (q/2)-t:=rfl
 obtain⟨jv,tv,qv,cc,dd,vv,pos⟩:=vem (C:=C) (D:=D) (v:=v) ht hj hz rfl rfl rfl
 obtain⟨ww,pp,kk⟩:=vd3 (B:=B) hw (by omega:1≤k+1) rfl h₁ h₂ h₃ h₄ hp ht hj cc rfl rfl
 change R<c+2*d+q-t at hy
 have y:R<C+2*D:=by unfold D;omega
 have hd:D=d+δ:=rfl
 obtain⟨_,qk,_,_,_,agx⟩:=veu h.agE h.aSA cc hd y ww kk
  (by omega) (by omega) qv rfl rfl
 obtain⟨sr,br,ir⟩:=vdZ (r:=r) hw hm (show q=_ from rfl) qk hq rfl rfl rfl
 change (⟨(B,C,D),v,r⟩:kCn)∈dOq w z p R m∧vef w z B C D v r=_
 constructor
 · rw[dOq,mem_sigma,veD]
   refine⟨⟨ww,dd,pp,y⟩,?_⟩
   change (⟨v,r⟩:Σ _:ℕ,ℕ)∈(Icc 1 (C+D)).sigma _
   rw[mem_sigma,mem_Icc,mem_range,slots,←tv]
   dsimp only
   exact⟨⟨pos hq,vv⟩,by omega⟩
 have ci:C+2*δ+t-q=c:=by omega
 have di:D-δ=d:=by omega
 have ki:w-(2*c+3*d)+t-B=k+1:=by omega
 unfold vef
 dsimp only
 rw[←jv,←qv,←tv,ci,di,ki,←ir,←br,Nat.add_sub_cancel]
end
section
theorem veK(h:Rim a w z p R m)
  (hx:(⟨(B,C,D),v,r⟩:kCn)∈dOq w z p R m):
  let u:=vef w z B C D v r
  u∈(veo a w z p R m).filter (high w) ∧
   bfx w z (u.1 0) (u.1 1) (u.1 2) (u.1 3) (u.2+1)=⟨(B,C,D),v,r⟩:=by
 simp only[dOq,mem_sigma,veD,mem_Icc,mem_range] at hx
 obtain⟨⟨hw,hz,hp,hy⟩,⟨vp,vn⟩,hr⟩:=hx
 let δ:=v-C
 let q:=v+δ
 let t:=veJ z C D v
 let c:=C+2*δ+t-q
 let d:=D-δ
 let k:=w-(2*c+3*d)+t-B
 let F:=width w c d k q
 let b:=min r F
 let i:=k-q+(r-b)
 have qv:q=v+δ:=rfl
 have qp:1≤q:=by omega
 obtain⟨ht,hj,hc,hd,hz'⟩:=veL (t:=t) (δ:=δ) (c:=c) (d:=d) rfl rfl hz vn rfl rfl
 obtain⟨_,pp,kk,ke,h₁,h₂,h₃,h₄⟩:=vex (k:=k) hw hp ht hj hc hd rfl qp
 obtain⟨ww,qk,hk,hf,hg,agx⟩:=veu (F:=F) h.agE h.aSA hc hd hy hw ke
  (by omega) (by omega) qv rfl rfl
 have bound:r≤F+m-k-(k-q):=by
  unfold slots at hr
  change m+1+3*B+min t B-(2*(w-(2*C+3*D))+2*v)>r at hr
  omega
 obtain⟨eq,ha,wb,hm,ri⟩:=veH (b:=b) (i:=i) ww qk hk hf rfl hg bound rfl rfl
 change (⟨vec i b c d,k-1⟩:Token)∈(veo a w z p R m).filter (high w) ∧
  bfx w z i b c d (k-1+1)=_
 rw[mem_filter,ven]
 change (_∧0<vd8 w i b c d (k-1+1))∧_
 rw[Nat.sub_add_cancel kk,←eq]
 constructor
 · exact⟨⟨ha,wb,hz',pp,hm,h₁,h₂,h₃,h₄,by
    rw[show vd2 z c d (v+δ)=t from ht.symm]
    omega⟩,qp⟩
 have tv:vd2 z c d q=t:=ht.symm
 have jv:min (z-d) (q/2)-t=δ:=hj.symm
 have vq:q-δ=v:=by omega
 have ci:c+q-t-2*δ=C:=by omega
 have bi:w-(2*c+3*d)+t-k=B:=by omega
 unfold bfx
 dsimp only
 rw[←eq,tv,jv,vq,ci,bi,←hd,←ri]
theorem syH(h:Rim a w z p R m):
    #((veo a w z p R m).filter (high w)) = #(dOq w z p R m) := by
 refine card_bij' (fun u _=>bfx w z (u.1 0) (u.1 1) (u.1 2) (u.1 3) (u.2+1))
  (fun y _=>vef w z y.1.1 y.1.2.1 y.1.2.2 y.2.1 y.2.2) ?_ ?_ ?_ ?_
 · rintro ⟨x,k⟩ hu
   obtain⟨hx,hq⟩:=mem_filter.mp hu
   exact(veP h (by rw[vep];exact hx) hq).1
 · rintro ⟨⟨B,C,D⟩,v,r⟩ hy
   exact(veK h hy).1
 · rintro ⟨x,k⟩ hu
   obtain⟨hx,hq⟩:=mem_filter.mp hu
   have he:=(veP (i:=x 0) (b:=x 1) (c:=x 2) (d:=x 3) (k:=k)
    h (by rw[vep];exact hx) hq).2
   rw[vep] at he
   exact he
 · rintro ⟨⟨B,C,D⟩,v,r⟩ hy
   exact(veK h hy).2
end
section
def veB(w z p R m:ℕ):Finset kCn:=
 (dropped w z p R).sigma fun x=>
  (range x.1).sigma fun k=>Icc (k+1) (m-(k+1))
theorem veA(h:Rim a w z p R m):
    #((veo a w z p R m).filter (fun u => ¬high w u)) = #(veB w z p R m) := by
 have ha:=h.agE
 refine card_bij' (fun u _=>⟨(w-(u.1 1+2*u.1 2+3*u.1 3),u.1 2,u.1 3),u.2,u.1 0⟩)
  (fun y _=>⟨vec y.2.2 (w-(y.1.1+2*y.1.2.1+3*y.1.2.2)) y.1.2.1 y.1.2.2,y.2.1⟩) ?_ ?_ ?_ ?_
 · rintro ⟨x,k⟩ hu
   obtain⟨hx,hq⟩:=mem_filter.mp hu
   obtain⟨_,hw,hz,hp,hm,_,_,_,_,hy⟩:=ven.mp
    (show(⟨vec (x 0) (x 1) (x 2) (x 3),k⟩:Token)∈veo a w z p R m by
     rw[vep];exact hx)
   change ¬ 0<vd8 w (x 0) (x 1) (x 2) (x 3) (k+1) at hq
   simp only[veB,mem_sigma,mem_range,mem_Icc,veD]
   unfold vd2 vd8 at *
   omega
 · rintro ⟨⟨B,C,D⟩,k,i⟩ hy
   simp only[veB,mem_sigma,mem_range,mem_Icc,veD] at hy
   have he:vd8 w i (w-(B+2*C+3*D)) C D (k+1)=0:=by unfold vd8;omega
   rw[mem_filter,ven]
   change (_∧ ¬0<vd8 w i (w-(B+2*C+3*D)) C D (k+1))
   rw[he]
   simp only[vd2]
   omega
 · rintro ⟨x,k⟩ hu
   obtain⟨hx,_⟩:=mem_filter.mp hu
   have hw:=(bgQ.inside.mp (mem_sigma.mp hx).1).2.1
   rw[ad8] at hw
   dsimp only at hw
   change (⟨vec (x 0) (w-(w-(x 1+2*x 2+3*x 3)+2*x 2+3*x 3)) (x 2) (x 3),k⟩:Token)=_
   rw[show w-(w-(x 1+2*x 2+3*x 3)+2*x 2+3*x 3)=x 1 by omega,vep]
 · rintro ⟨⟨B,C,D⟩,k,i⟩ hy
   simp only[veB,mem_sigma,mem_range,mem_Icc,veD] at hy
   change (⟨(w-(w-(B+2*C+3*D)+2*C+3*D),C,D),k,i⟩:kCn)=_
   rw[show w-(w-(B+2*C+3*D)+2*C+3*D)=B by omega]
end
section
def vd4(a w z p R:ℕ):=(bgQ.ayn a w z p).filter fun x=>R<x 2+2*x 3
theorem base(h:Rim a w z p R m):
  (∑x∈vd4 a w z p R,(m-x 0))= #(dropped w z p R)*bgQ.tri m:=by
 let s:=(dropped w z p R).sigma fun y=>range (a+1-(y.1+y.2.1+y.2.2))
 have e:(∑x∈vd4 a w z p R,(m-x 0))= ∑y∈s,(m-y.2):=by
  refine sum_bij' (fun x _=>⟨(x 1,x 2,x 3),x 0⟩)
   (fun y _=>vec y.2 y.1.1 y.1.2.1 y.1.2.2) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only[vd4,mem_filter,bgQ.inside,adW,ad8] at hx
    simp only[s,mem_sigma,mem_range,veD]
    omega
  · rintro ⟨⟨b,c,d⟩,i⟩ hy
    simp only[s,mem_sigma,mem_range,veD] at hy
    rw[vd4,mem_filter,bgQ.inside,ad8,adW]
    change (i+b+c+d≤a∧b+2*c+3*d≤w∧d≤z∧c+d≤p)∧R<c+2*d
    omega
  · intro x _
    exact vep x
  · rintro ⟨⟨b,c,d⟩,i⟩ _
    rfl
  · intro x _
    rfl
 rw[e]
 unfold s
 rw[sum_sigma,←smul_eq_mul,←sum_const]
 refine sum_congr rfl ?_
 rintro ⟨b,c,d⟩ hy
 have hh:=h.agE
 rw[veD] at hy
 rw[bgQ.kby,bgQ.triangle]
 symm
 exact sum_subset (range_mono (by dsimp only;omega)) fun i _ hi=>by rw[mem_range] at hi;omega
theorem vea(x:Shape):
  bgQ.charge w z p m x + #(Ico (veM w z p R m x) (veN w z p m x)) =
  (if x 2+2*x 3≤R then vdN w z p R m x else 0) +
  (if R<x 2+2*x 3 then m-x 0 else 0):=by
 rw[Nat.card_Ico,bgQ.charge,asd.bg6.fee,asd.bg6.auT,veM,veN,
  vdN,asd.aQA.fee,asd.aQA.auT,asd.aQA.m0h]
 generalize asd.bhn (x 0) (x 1) (x 2) (w-(x 1+2*x 2+3*x 3)) (z-x 3) (p-(x 2+x 3))=u
 let g:=min (2*(R-(x 2+2*x 3))) ((R-(x 2+2*x 3))+min (z-x 3) (x 2))
 generalize min (x 0+g) (min ((w-(x 1+2*x 2+3*x 3))+g) ((w-(x 1+2*x 2+3*x 3))+(x 1+g)/2))=v
 split<;>split<;>omega
theorem delta(h:Rim a w z p R m):
  bgQ.aav a w z p m + #(veo a w z p R m) =
  flat a w z p R m + #(dropped w z p R)*bgQ.tri m:=by
 rw[bgQ.biB h.arP,veo,card_sigma,←sum_add_distrib,←base h,flat,awu,
  vd4,sum_filter,sum_filter,←sum_add_distrib]
 exact sum_congr rfl fun x _=>vea x
end
end
section
open Finset
section
variable{a w z p R m i b c d B C D L l k q t δ v r A F:ℕ}
theorem akA(h:2*b≤ m):
  ∑i∈range b,(m+1-2*(i+1))=b*(m-b):=by
 induction b with
 | zero=>simp
 | succ b ih=>
  rw[sum_range_succ,ih (by omega)]
  zify [show b≤ m by omega,show b+1≤ m by omega,show 2*(b+1)≤ m+1 by omega]
  ring
theorem ladder'(h:2*b≤ m):
  ∑i∈Icc 1 b,(m+1-2*i)=b*(m-b):=by
 have he:Icc 1 b=Ico 1 (b+1):=by ext x;simp only[mem_Icc,mem_Ico];omega
 rw[he,sum_Ico_eq_sum_range,Nat.add_sub_cancel,←akA h]
 exact sum_congr rfl fun i _=>by rw[add_comm 1 i]
def plus(z b c d:ℕ):= ∑v∈Icc 1 (c+d),min (veJ z c d v) b
theorem levels(h:Rim a w z p R m)(hb:(b,c,d)∈dropped w z p R):
  (∑v∈Icc 1 (c+d),slots m w z b c d v) =
   (c+d)*(m+3*b-2*(w-(2*c+3*d))-(c+d))+plus z b c d:=by
 have hh:=h.aSA
 rw[veD] at hb
 have hl:2*(c+d)≤ m+3*b-2*(w-(2*c+3*d)):=by omega
 rw[←ladder' hl,plus,←sum_add_distrib]
 refine sum_congr rfl fun v hv=> ?_
 rw[mem_Icc] at hv
 unfold slots
 omega
theorem veC(h:Rim a w z p R m)(hb:(b,c,d)∈dropped w z p R):
  (∑k∈range b,#(Icc (k+1) (m-(k+1))))=b*(m-b):=by
 have hh:=h.aSA
 rw[veD] at hb
 rw[←akA (by omega:2*b≤ m)]
 refine sum_congr rfl fun k hk=> ?_
 rw[mem_range] at hk
 rw[Nat.card_Icc]
 omega
def vev(R c d:ℕ):=c+2*d-(R+1)
def extra(w z p R:ℕ):Finset kCn:=(dropped w z p R).sigma fun ⟨b,c,d⟩=>
 (Icc 1 (c+d)).sigma fun v=>Icc 1 (min (veJ z c d v) b)
def aCr(w z p R:ℕ):Finset kCn:=(dropped w z p R).sigma fun ⟨_,c,d⟩=>
 (Icc 1 (vev R c d)).sigma fun r=>Icc (2*r) (c+d)
theorem vew(h:Rim a w z p R m):
    #(extra w z p R) = #(aCr w z p R) := by
 have h₁:=h.first
 have h₂:=h.second
 refine card_bij'
  (fun y _=>⟨(y.1.1-y.2.2,y.1.2.1-y.2.2,y.1.2.2+y.2.2),y.2.2,y.2.1⟩)
  (fun y _=>⟨(y.1.1+y.2.1,y.1.2.1+y.2.1,y.1.2.2-y.2.1),y.2.2,y.2.1⟩)
  ?_ ?_ ?_ ?_
 · rintro ⟨⟨b,c,d⟩,v,r⟩ hy
   simp only[extra,aCr,mem_sigma,mem_Icc,veD,veJ,vev] at hy ⊢
   omega
 · rintro ⟨⟨b,c,d⟩,r,v⟩ hy
   simp only[extra,aCr,mem_sigma,mem_Icc,veD,veJ,vev] at hy ⊢
   omega
 · rintro ⟨⟨b,c,d⟩,v,r⟩ hy
   simp only[extra,mem_sigma,mem_Icc,veD,veJ] at hy
   change (⟨(b-r+r,c-r+r,d+r-r),v,r⟩:kCn)=_
   rw[Nat.sub_add_cancel (by omega:r≤b),Nat.sub_add_cancel (by omega:r≤c),
    Nat.add_sub_cancel]
 · rintro ⟨⟨b,c,d⟩,r,v⟩ hy
   simp only[aCr,mem_sigma,mem_Icc,veD,vev] at hy
   change (⟨(b+r-r,c+r-r,d-r+r),r,v⟩:kCn)=_
   rw[Nat.add_sub_cancel,Nat.add_sub_cancel,Nat.sub_add_cancel (by omega:r≤d)]
theorem veG(h:Rim a w z p R m):
  (∑y∈dropped w z p R,plus z y.1 y.2.1 y.2.2) =
  ∑y∈dropped w z p R,vev R y.2.1 y.2.2*((y.2.1+y.2.2)-vev R y.2.1 y.2.2):=by
 have h₁:=h.first
 have h₂:=h.second
 trans #(extra w z p R)
 · rw[extra,card_sigma]
   refine sum_congr rfl ?_
   rintro ⟨b,c,d⟩ hy
   simp only[card_sigma,Nat.card_Icc,Nat.add_sub_cancel,plus]
 rw[vew h,aCr,card_sigma]
 refine sum_congr rfl ?_
 rintro ⟨b,c,d⟩ hy
 rw[veD] at hy
 simp only[card_sigma,Nat.card_Icc]
 exact ladder' (by unfold vev;omega)
end
section
open scoped Classical
variable{a w z p R m i b c d B C D L l k q t δ v r A F:ℕ}
section
def j9B(w R m b c d:ℕ):=
 (c+d)*(m+3*b-2*(w-(2*c+3*d))-(c+d)) +
 vev R c d*(c+d-vev R c d)+b*(m-b)
theorem veO(h:Rim a w z p R m):
    #(veo a w z p R m) =
   ∑y∈dropped w z p R,j9B w R m y.1 y.2.1 y.2.2:=by
 rw[←card_filter_add_card_filter_not (high w),syH h,veA h,dOq,veB,
  card_sigma,card_sigma]
 simp only[j9B,sum_add_distrib]
 rw[←veG h]
 congr 1
 · rw[←sum_add_distrib]
   refine sum_congr rfl ?_
   rintro ⟨b,c,d⟩ hy
   simp only[card_sigma,card_range]
   exact levels h hy
 refine sum_congr rfl ?_
 rintro ⟨b,c,d⟩ hy
 rw[card_sigma]
 exact veC h hy
def vey(b c d:ℕ):ℤ:=4*((c:ℤ)+d)*b
def flip(w:ℕ)(y:Triple):Triple:=(w-(y.1+2*y.2.1+3*y.2.2),y.2)
theorem veI(w z p R:ℕ):
  (∑y∈dropped w z p R,vey (flip w y).1 y.2.1 y.2.2) =
  ∑y∈dropped w z p R,vey y.1 y.2.1 y.2.2:=by
 have hf (y:Triple) (hy:y∈dropped w z p R):flip w y∈dropped w z p R:=by
  rcases y with ⟨b,c,d⟩
  simp only[flip,veD,Prod.mk.injEq] at hy ⊢
  omega
 have hinv (y:Triple) (hy:y∈dropped w z p R):flip w (flip w y)=y:=by
  rcases y with ⟨b,c,d⟩
  rw[veD] at hy
  change (w-(w-(b+2*c+3*d)+2*c+3*d),c,d)=_
  rw[show w-(w-(b+2*c+3*d)+2*c+3*d)=b by omega]
 exact sum_bij' (fun y _=>flip w y) (fun y _=>flip w y) hf hf hinv hinv (fun _ _=>rfl)
def vez(m R b c d:ℕ):=
 vdx m (R+1-d:ℕ) (vev R c d) b
theorem vet(h:Rim a w z p R m)(hy:(b,c,d)∈dropped w z p R):
  2*(j9B w R m b c d:ℤ)+vez m R b c d+vey (w-(b+2*c+3*d)) c d =
   2*(bgQ.tri m:ℤ)+vey b c d:=by
 have h₁:=h.first
 have h₂:=h.second
 have h₃:=h.aSA
 rw[veD] at hy
 have he:2*(bgQ.tri m:ℤ)=(m:ℤ)*(m+1):=by
  rw[bgQ.kby]
  exact_mod_cast bgQ.j9S m
 rw[he]
 unfold j9B vez vey vdx vev
 push_cast [Nat.cast_sub (by omega:b≤ m),Nat.cast_sub (by omega:d≤R+1),
  Nat.cast_sub (by omega:2*c+3*d≤w),Nat.cast_sub (by omega:b+2*c+3*d≤w),
  Nat.cast_sub (by omega:R+1≤c+2*d),Nat.cast_sub (by omega:c+2*d-(R+1)≤c+d),
  Nat.cast_sub (by omega:2*(w-(2*c+3*d))≤ m+3*b),
  Nat.cast_sub (by omega:c+d≤ m+3*b-2*(w-(2*c+3*d)))]
 ring
theorem balance(h:Rim a w z p R m):
  2*(#(veo a w z p R m):ℤ) +
   (∑y∈dropped w z p R,vez m R y.1 y.2.1 y.2.2) =
  2*((#(dropped w z p R)*bgQ.tri m:ℕ):ℤ):=by
 apply add_right_cancel (b:=(∑y∈dropped w z p R,vey y.1 y.2.1 y.2.2))
 rw[veO h,Nat.cast_sum,mul_sum,←sum_add_distrib]
 conv_lhs=>rw[←veI]
 rw[←sum_add_distrib]
 have he:2*((#(dropped w z p R)*bgQ.tri m:ℕ):ℤ) =
   ∑_y∈dropped w z p R,2*(bgQ.tri m:ℤ):=by
  rw[sum_const,nsmul_eq_mul,Nat.cast_mul]
  ring
 rw[he,←sum_add_distrib]
 refine sum_congr rfl ?_
 rintro ⟨b,c,d⟩ hy
 exact vet h hy
end
section
abbrev ves:=Σ _j:ℕ,Σ _i:ℕ,ℕ
def corner(B H:ℕ):Finset ves:=
 (range (min B H+1)).sigma fun j=>
  (range (min ((B-j)/2) (H-j)+1)).sigma fun i=>range ((B-j)-2*i+1)
theorem reindex(h:Rim a w z p R m):
  (∑y∈dropped w z p R,vez m R y.1 y.2.1 y.2.2)=vdM w z p R m:=by
 let B:=w+z-(2*R+2)
 let H:=p+z-(R+1)
 have h₁:=h.first
 have h₂:=h.second
 have h₃:=h.top
 have h₄:=h.side
 trans ∑y∈corner B H,vdx m (R+1-z+y.1:ℕ) y.2.1 y.2.2
 · refine sum_bij'
    (fun x _=>⟨z-x.2.2,vev R x.2.1 x.2.2,x.1⟩)
    (fun y _=>(y.2.2,R+1+y.2.1-2*(z-y.1),z-y.1)) ?_ ?_ ?_ ?_ ?_
   · rintro ⟨b,c,d⟩ hy
     simp only[corner,veD,mem_sigma,mem_range,vev,B,H] at hy ⊢
     omega
   · rintro ⟨j,i,b⟩ hy
     simp only[corner,veD,mem_sigma,mem_range,B,H] at hy ⊢
     omega
   · rintro ⟨b,c,d⟩ hy
     rw[veD] at hy
     change (b,R+1+vev R c d-2*(z-(z-d)),z-(z-d))=_
     rw[show z-(z-d)=d by omega,show R+1+vev R c d-2*d=c by unfold vev;omega]
   · rintro ⟨j,i,b⟩ hy
     simp only[corner,mem_sigma,mem_range,B,H] at hy
     change (⟨z-(z-j),vev R (R+1+i-2*(z-j)) (z-j),b⟩:ves)=_
     rw[show z-(z-j)=j by omega,show vev R (R+1+i-2*(z-j)) (z-j)=i by unfold vev;omega]
   · rintro ⟨b,c,d⟩ hy
     rw[veD] at hy
     change vdx m (R+1-d:ℕ) (vev R c d) b=vdx m (R+1-z+(z-d):ℕ) _ _
     rw[show R+1-z+(z-d)=R+1-d by omega]
 simp only[corner,sum_sigma,vdM,vdI,vdK,B,H]
theorem fui(h:Rim a w z p R m)(n:gcx w z p R m=36*(C:ℤ)):
  cut a w z p R m C:=by
 have h₁:=balance h
 rw[reindex h] at h₁
 rw[bky] at n
 have h₂:=delta h
 unfold cut
 omega
end
end
end
end aaa.adH.Tilt
end
