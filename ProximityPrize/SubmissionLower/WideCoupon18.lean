import ProximityPrize.SubmissionLower.WidePay18
import ProximityPrize.SubmissionLower.Coupon18
set_option autoImplicit false
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 6400000
set_option maxRecDepth 25000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel.Tilt.Four.Wide18
open Finset Aster71.Swell Aster71.Contact Aster71.Biv
variable{a b c d e g h i j k l m n p q r s t u v w x y z R B G Z₀ q₀ J₀ L₀ J₁ L₁ t₀ r₀ L δ:ℕ}
def Regular(a w z p R:ℕ):=w≤a∧R=2*z∧z≤p∧p≤R∧3*z≤w∧2*p≤w+1
def strips(w z p R i j:ℕ):=
 j≤z∨(z≤ i∧j≤p∧j≤w-R)∨(p≤ i∧j≤w-R)∨(w-R≤ i∧j≤p) ∨
  (w-R≤ i∧p≤ i∧j≤w+1-p)∨w+1-p≤ i
theorem strip(h₀:Regular a w z p R)(h₁:strips w z p R i j)(h₂:j≤w+1)
  (c d h e:ℕ):
  fifthPanel (token a w z p R c d h e) i j =
   720*∑t∈Ico i j,token a w z p R c d h e t:=by
 apply fifthPanel_eq
 intro r hr
 have reach (k:ℕ) (hk:k<many (j-i) 2 r):i+r+2*k<j:=by
  have:=(within (by decide:0<2) hr).mp hk
  omega
 rcases h₀ with ⟨ha,hR,hp,hp',hw,hw'⟩
 refine token_fits ?_ ?_ ?_ ?_ ?_ ?_ _ _ _ _
 · exact⟨↑(i+r),2,fun k _=>by dsimp only;omega⟩
 · refine⟨↑(a-(i+r)),-2,fun k hk=> ?_⟩
   have:=reach k hk
   dsimp only
   omega
 · rcases h₁ with v|⟨v,v',v''⟩|⟨v,v'⟩|⟨v,v'⟩|⟨v,t,v'⟩|v
   · refine⟨↑(min (i+r) p),2,fun k hk=> ?_⟩
     have:=reach k hk
     dsimp only[reach3,last3]
     omega
   · refine⟨↑(min (i+r) p),2,fun k hk=> ?_⟩
     have:=reach k hk
     dsimp only[reach3,last3]
     omega
   · refine⟨↑(min (i+r) p),0,fun k hk=> ?_⟩
     have:=reach k hk
     dsimp only[reach3,last3]
     omega
   · refine⟨↑(min (i+r) p),2,fun k hk=> ?_⟩
     have:=reach k hk
     dsimp only[reach3,last3]
     omega
   · refine⟨↑(min (i+r) p),0,fun k hk=> ?_⟩
     have:=reach k hk
     dsimp only[reach3,last3]
     omega
   · refine⟨↑(min (i+r) p),0,fun k hk=> ?_⟩
     have:=reach k hk
     dsimp only[reach3,last3]
     omega
 · rcases h₁ with v|⟨v,v',v''⟩|⟨v,v'⟩|⟨v,v'⟩|⟨v,t,v'⟩|v
   · refine⟨↑(min R (w-(i+r))),0,fun k hk=> ?_⟩
     have:=reach k hk
     dsimp only[reach3,last3]
     omega
   · refine⟨↑(min R (w-(i+r))),0,fun k hk=> ?_⟩
     have:=reach k hk
     dsimp only[reach3,last3]
     omega
   · refine⟨↑(min R (w-(i+r))),0,fun k hk=> ?_⟩
     have:=reach k hk
     dsimp only[reach3,last3]
     omega
   · refine⟨↑(min R (w-(i+r))),-2,fun k hk=> ?_⟩
     have:=reach k hk
     dsimp only[reach3,last3]
     omega
   · refine⟨↑(min R (w-(i+r))),-2,fun k hk=> ?_⟩
     have:=reach k hk
     dsimp only[reach3,last3]
     omega
   · refine⟨↑(min R (w-(i+r))),-2,fun k hk=> ?_⟩
     have:=reach k hk
     dsimp only[reach3,last3]
     omega
 · rcases h₁ with v|⟨v,v',v''⟩|⟨v,v'⟩|⟨v,v'⟩|⟨v,t,v'⟩|v
   · refine⟨↑(last3 z (min (i+r) p) (min R (w-(i+r)))),2,fun k hk=> ?_⟩
     have:=reach k hk
     dsimp only[reach3,last3]
     omega
   · refine⟨↑(last3 z (min (i+r) p) (min R (w-(i+r)))),0,fun k hk=> ?_⟩
     have:=reach k hk
     dsimp only[reach3,last3]
     omega
   · refine⟨↑(last3 z (min (i+r) p) (min R (w-(i+r)))),0,fun k hk=> ?_⟩
     have:=reach k hk
     dsimp only[reach3,last3]
     omega
   · refine⟨↑(last3 z (min (i+r) p) (min R (w-(i+r)))),-1,fun k hk=> ?_⟩
     have:=reach k hk
     dsimp only[reach3,last3]
     omega
   · refine⟨↑(last3 z (min (i+r) p) (min R (w-(i+r)))),-1,fun k hk=> ?_⟩
     have:=reach k hk
     dsimp only[reach3,last3]
     omega
   · refine⟨↑(last3 z (min (i+r) p) (min R (w-(i+r)))),-1,fun k hk=> ?_⟩
     have:=reach k hk
     dsimp only[reach3,last3]
     omega
 · rcases h₁ with v|⟨v,v',v''⟩|⟨v,v'⟩|⟨v,v'⟩|⟨v,t,v'⟩|v
   · refine⟨↑(reach3 z (min (i+r) p) (min R (w-(i+r)))),2,fun k hk=> ?_⟩
     have:=reach k hk
     dsimp only[reach3,last3]
     omega
   · refine⟨↑(reach3 z (min (i+r) p) (min R (w-(i+r)))),-2,fun k hk=> ?_⟩
     have:=reach k hk
     dsimp only[reach3,last3]
     omega
   · refine⟨↑(reach3 z (min (i+r) p) (min R (w-(i+r)))),0,fun k hk=> ?_⟩
     have:=reach k hk
     dsimp only[reach3,last3]
     omega
   · refine⟨↑(reach3 z (min (i+r) p) (min R (w-(i+r)))),-4,fun k hk=> ?_⟩
     have:=reach k hk
     dsimp only[reach3,last3]
     omega
   · refine⟨↑(reach3 z (min (i+r) p) (min R (w-(i+r)))),-2,fun k hk=> ?_⟩
     have:=reach k hk
     dsimp only[reach3,last3]
     omega
   · refine⟨↑(reach3 z (min (i+r) p) (min R (w-(i+r)))),0,fun k hk=> ?_⟩
     have:=reach k hk
     dsimp only[reach3,last3]
     omega
def rapidFull(a w z p R c d h e:ℕ):=
 let f:=token a w z p R c d h e
 let I:=min p (w-R)
 let J:=max p (w-R)
 (fifthPanel f 0 z+fifthPanel f z I+fifthPanel f I J +
  fifthPanel f J (w+1-p)+fifthPanel f (w+1-p) (w+1)).toNat/8640
theorem rapidFull_eq(h₀:Regular a w z p R)(c d h e:ℕ):
  rapidFull a w z p R c d h e=full a w z p R c d h e:=by
 have hs:=fun {i j} (hx:strips w z p R i j) (hy:j≤w+1)=>strip h₀ hx hy c d h e
 obtain⟨ha,hR,hp,hp',hw,hw'⟩:=h₀
 dsimp only[rapidFull]
 rw[hs (i:=0) (j:=z) (by unfold strips;omega) (by omega),
  hs (i:=z) (j:=min p (w-R)) (by unfold strips;omega) (by omega),
  hs (i:=min p (w-R)) (j:=max p (w-R)) (by unfold strips;omega) (by omega),
  hs (i:=max p (w-R)) (j:=w+1-p) (by unfold strips;omega) (by omega),
  hs (i:=w+1-p) (j:=w+1) (by unfold strips;omega) le_rfl]
 repeat rw[←mul_add,sum_Ico_consecutive _ (by omega) (by omega)]
 rw[←range_eq_Ico,full,rectangle_eq]
 simp only[token,←mul_sum,←Nat.cast_sum]
 omega
def economic(a w z p R₀ L c d h e:ℕ):=
 rapidFull a w z p R₀ c d h e-fastRows a w (a+w-L) c d h e
def localOK(a w z p R₀ L:ℕ):=
 checksFit a w z p (a+w-L) 0 &&
  decide (a+w-L≤R₀∧w≤a∧R₀=2*z∧z≤p∧p≤R₀∧3*z≤w∧2*p≤w+1)
theorem localOK_sound(hh:localOK a w z p J₀ L=true):
  Fit a w z p (a+w-L)∧a+w-L≤J₀∧Regular a w z p J₀:=by
 rw[localOK,Bool.and_eq_true,decide_eq_true_eq] at hh
 exact⟨(fit_sound hh.1).toFit,hh.2⟩
def cornerB(b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e δ c L h:ℕ):=
 let n:=limitAt (131071+h) L m e
 decide ((l+1)*(n*economic (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) 1 0 0 0+131071*economic a w z q₀ J₀ L₀ 0 1 0 0+h*economic a w z q₀ J₀ L₀ 0 0 1 0+262144*δ+c)
  +h*economic a w z q₀ J₀ L₀ 0 0 0 1 <
  (l+1)*(n*economic a w z q₀ J₀ L₀ 1 0 0 0+L*economic (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) 1 0 0 0+131071*economic (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) 0 1 0 0+
   h*economic (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) 0 0 1 0)+h*economic (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) 0 0 0 1)
theorem corner_soundB(ha:localOK a w z q₀ J₀ L₀=true)
  (ht:localOK (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁)=true)
  (hc:cornerB b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e δ c L h=true):
  GoodB b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e δ c L h:=by
 obtain⟨hf,hj,hr⟩:=localOK_sound ha
 obtain⟨hf',hj',hr'⟩:=localOK_sound ht
 dsimp only[GoodB,debitC,creditC]
 rw[count_value hf hj,count_value hf' hj',degree_value hf hj,degree_value hf' hj',
  depth_value hf hj,depth_value hf' hj',poles_value hf hj,poles_value hf' hj']
 simp only[cornerB,economic,rapidFull_eq hr,rapidFull_eq hr',decide_eq_true_eq] at hc
 exact hc
end Aster71.Bevel.Tilt.Four.Wide18
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel.Tilt.Four.Wide18
open Contact Banner Biv
variable{a b c e g h i j l m p q u w y z J r L δ:ℕ}
structure Funding(b u g r y z p J L h l a w m e δ c:ℕ):Prop where
 meter:Mixed b u a w z p J (a+w-y) r (b+g) m e δ
 labels:a≤l
 root:a≤a+w-y
 rest:a-b≤a+w-y-(b+g)
 whole:L+131071*(a-b)≤limitAt (131071+h) L m e
 outer:localOK a w z p J (a+w-y)=true
 inner:localOK (a-b) (w-u) (z-2) (p-r) (J-4) (a+w-y-(b+g))=true
 extra:GoodB b u a w z p J (a+w-y) 2 r 4 (b+g) l m e δ c L h
private def wAtom {α : Type} (x : ℕ) (f : ℕ → α) : α := Nat.casesOn (Nat.add x 1) (f 0) f
private theorem wAtom_eq {α : Type} (x : ℕ) (f : ℕ → α) : wAtom x f = f x := rfl
private def cornerBF (e0 e1 e2 e3 f0 f1 f2 f3 l m e δ c L h : ℕ) : Bool :=
 wAtom (limitAt (Nat.add 131071 h) L m e) fun n =>
 Nat.blt
  (Nat.add (Nat.mul (Nat.add l 1)
    (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul n f0) (Nat.mul 131071 e1)) (Nat.mul h e2)) (Nat.mul 262144 δ)) c))
   (Nat.mul h e3))
  (Nat.add (Nat.mul (Nat.add l 1)
    (Nat.add (Nat.add (Nat.add (Nat.mul n e0) (Nat.mul L f0)) (Nat.mul 131071 f1)) (Nat.mul h f2)))
   (Nat.mul h f3))
private theorem cornerBF_eq (b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e δ c L h : ℕ) :
  cornerBF (economic a w z q₀ J₀ L₀ 1 0 0 0) (economic a w z q₀ J₀ L₀ 0 1 0 0)
   (economic a w z q₀ J₀ L₀ 0 0 1 0) (economic a w z q₀ J₀ L₀ 0 0 0 1)
   (economic (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) 1 0 0 0)
   (economic (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) 0 1 0 0)
   (economic (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) 0 0 1 0)
   (economic (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) 0 0 0 1)
   l m e δ c L h =
  cornerB b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e δ c L h := by
 unfold cornerBF cornerB
 rw [wAtom_eq]
 apply Bool.eq_iff_iff.mpr
 simp only [Nat.blt_eq, decide_eq_true_eq]; rfl
def passes(b u g r y z p J a w l c i:ℕ)(x:Swell.Block):Bool:=
 wAtom (Nat.sub (Nat.add a w) y) fun U =>
 wAtom (Nat.add b g) fun t =>
 let m:=x.depth
 let e:=x.scale
 let j:=x.top
 let δ:=x.charge
 decide (a≤U∧a-b≤U-t∧(i=132024*b∨132145*b≤ i)∧132145*b≤j ∧
  e*(j+178295-131071-953)+j+131071*(a-b)≤m*178295) &&
 localOK a w z p J U && localOK (a-b) (w-u) (z-2) (p-r) (J-4) (U-t) &&
 (wAtom (economic a w z p J U 1 0 0 0) fun e0 =>
  wAtom (economic a w z p J U 0 1 0 0) fun e1 =>
  wAtom (economic a w z p J U 0 0 1 0) fun e2 =>
  wAtom (economic a w z p J U 0 0 0 1) fun e3 =>
  wAtom (economic (a-b) (w-u) (z-2) (p-r) (J-4) (U-t) 1 0 0 0) fun f0 =>
  wAtom (economic (a-b) (w-u) (z-2) (p-r) (J-4) (U-t) 0 1 0 0) fun f1 =>
  wAtom (economic (a-b) (w-u) (z-2) (p-r) (J-4) (U-t) 0 0 1 0) fun f2 =>
  wAtom (economic (a-b) (w-u) (z-2) (p-r) (J-4) (U-t) 0 0 0 1) fun f3 =>
  cornerBF e0 e1 e2 e3 f0 f1 f2 f3 l m e δ c i 953 &&
  cornerBF e0 e1 e2 e3 f0 f1 f2 f3 l m e δ c (max i (132145*b)) 1074 &&
  cornerBF e0 e1 e2 e3 f0 f1 f2 f3 l m e δ c j 953 &&
  cornerBF e0 e1 e2 e3 f0 f1 f2 f3 l m e δ c j 1074) &&
 mixedTest b u a w z p J r g y m e δ
private theorem lower_line18(hf:953≤h)(hh:h≤1074)(hline:OnLine p q 953 h 1074)
  (hi:i=(131071+953)*b∨132145*b≤ i):
  OnLine p q i (max i ((131071+h)*b)) (max i (132145*b)):=by
 rcases hi with hi|hi
 · rw[hi,max_eq_right (Nat.mul_le_mul_right b (Nat.add_le_add_left hf 131071)),
    max_eq_right (Nat.mul_le_mul_right b (by decide:131071+953≤132145))]
   exact((OnLine.fixed p q 131071).add hline).right b
 have hx:=(Nat.mul_le_mul_right b (show 131071+h≤132145 by omega)).trans hi
 rw[max_eq_left hx,max_eq_left hi]
 exact OnLine.fixed ..
theorem coupon18{x:Swell.Block}(ht:a≤l)(hx:passes b u g r y z p J a w l c i x=true)
  (hf:953≤h)(hh:h≤1074)(hl:i≤L)(hr:L≤x.top)(hd:(131071+h)*b≤L):
  Biv.allowed (131071+h) L x.depth x.scale ∧
  Funding b u g r y z p J L h l a w x.depth x.scale x.charge c:=by
 rcases x with ⟨m,e,j,δ⟩
 simp only[passes,wAtom_eq,cornerBF_eq,Bool.and_eq_true,decide_eq_true_eq] at hx
 obtain⟨⟨⟨⟨⟨hL,hL',hi,hj,hk⟩,hA⟩,hB⟩,⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩⟩,hm⟩:=hx
 change L≤j at hr
 have ha {x y:ℕ} (hlo:953≤y) (hhi:y≤1074) (hx:x≤j):
   Biv.allowed (131071+y) x m e:=by
  have hv:=Nat.mul_le_mul_left e (show x+178295-(131071+y)≤j+178295-131071-953 by omega)
  exact⟨by omega,(Nat.add_le_add hv hx).trans ((Nat.le_add_right ..).trans hk)⟩
 have hw:L+131071*(a-b)≤limitAt (131071+h) L m e:=by
  have hv:=Nat.mul_le_mul_left e (show L+178295-(131071+h)≤j+178295-131071-953 by omega)
  unfold limitAt
  omega
 refine⟨ha hf hh hr,mixedTest_sound hm,ht,hL,hL',hw,hA,hB,?_⟩
 obtain⟨p,q,hp,hq⟩:=weights hf hh
 have hleft:=max_le hl hd
 have hj':=max_le (hl.trans hr) hj
 have hlow:=ha hf hh (hleft.trans hr)
 have htop:=ha hf hh le_rfl
 have hstep:953≤1074:=by decide
 have h₄:=moveWithHeight hp (lower_line18 hf hh hq hi) hq (OnLine.fixed ..)
  (ha le_rfl hstep (hl.trans hr)) hlow (ha hstep le_rfl hj')
  (corner_soundB hA hB h₀) (corner_soundB hA hB h₁)
 have h₅:=moveWithHeight hp (OnLine.fixed p q j) hq (OnLine.fixed ..)
  (ha le_rfl hstep le_rfl) htop (ha hstep le_rfl le_rfl)
  (corner_soundB hA hB h₂) (corner_soundB hA hB h₃)
 obtain⟨r,s,hrs,hline⟩:=weights hleft hr
 exact moveWithHeight hrs hline (OnLine.fixed r s h) (OnLine.fixed ..) hlow (ha hf hh hr) htop h₄ h₅
end Aster71.Bevel.Tilt.Four.Wide18
end
end
