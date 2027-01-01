import ProximityPrize.SubmissionLower.YBClip18
import ProximityPrize.SubmissionLower.YBJoin18
import ProximityPrize.SubmissionLower.YBLane18
import ProximityPrize.SubmissionLower.FieldPairs18
import ProximityPrize.SubmissionLower.MicroPairs18
import ProximityPrize.SubmissionLower.WideCoupon18
import ProximityPrize.SubmissionLower.TallPair18
import ProximityPrize.SubmissionLower.TallCost18
import ProximityPrize.SubmissionLower.TallFull12
import ProximityPrize.SubmissionLower.EightJoin18
import ProximityPrize.SubmissionLower.YJoint18
import ProximityPrize.SubmissionLower.TallWindow18
import ProximityPrize.SubmissionLower.DirectHigh18
import ProximityPrize.SubmissionLower.TwinTail8
set_option linter.all false

set_option Elab.async false

private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
section
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 2600000
set_option maxRecDepth 25000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Hinge
open Finset
variable{a w p P R b m k v r t j u δ:ℕ}
theorem tail_shift8(hv:m+P+R≤a+v)(hp:4≤P)(hb:b≤a)(hj:j≤m):
  tail a m P R≤tail (a-b) (m-j) (P-4) R+triangle (R+1)*(v*(j+4-b)):=by
 unfold tail tailLoss
 refine tail_mono _ fun d t _ _=> ?_
 refine(loss_lip _ _ _).trans (Nat.add_le_add_left ?_ _)
 exact Nat.mul_le_mul (by omega) (by omega)
theorem four_shift8(hp:4≤p)(hw:2*p≤w)(hb:b≤a)(hj:j≤m):
  correction a w p m≤correction (a-b) (w-8) (p-4) (m-j) +
   tower w p*(peak a w p m*(j+4-b)):=by
 rw[correction,correction,tower,show(w-8)/2-(p-4)=w/2-p by omega,sum_mul,
  ←sum_add_distrib]
 refine sum_le_sum fun i hi=> ?_
 rw[mem_range] at hi
 rw[show w-8-2*(p-4+1+i)=w-2*(p+1+i) by omega,
  show p-4+1+i=p+1+i-4 by omega]
 exact tail_shift8 (by unfold peak;omega) (by omega) hb hj
theorem three_shift8(hp:3≤p)(hw:2*(p+1)≤w)(hb:b≤a)(hj:j≤m):
  correction a w p m≤correction (a-b) (w-8) (p-3) (m-j) +
   tower w p*(peak a w p m*(j+4-b)) +
   triangle (w-2*(p+1)+1)*triangle (peak a w p m-1):=by
 have h:=four_shift8 (p:=p+1) (by omega) hw hb hj
 rw[show p+1-4=p-3 by omega] at h
 have h₁:correction a w p m=correction a w (p+1) m+tail a m (p+1) (w-2*(p+1)):=by
  unfold correction
  rw[show w/2-p=w/2-(p+1)+1 by omega,sum_range_succ']
  simp only[Nat.add_zero,Nat.add_assoc,Nat.add_comm 1,Nat.add_left_comm 1]
 have h₂:tower w (p+1)≤tower w p:=by
  unfold tower
  rw[show w/2-p=w/2-(p+1)+1 by omega,sum_range_succ']
  refine le_trans ?_ (Nat.le_add_right _ _)
  refine sum_le_sum fun i _=> ?_
  rw[show p+1+(i+1)=p+1+1+i by omega]
 rw[h₁]
 refine Nat.add_le_add (h.trans (Nat.add_le_add_left ?_ _)) (tail_max (by unfold peak;omega))
 exact Nat.mul_le_mul h₂ (Nat.mul_le_mul_right _ (by unfold peak;omega))
def budgetTail8(a w p m b r j:ℕ):=
 let v:=peak a w p m
 rows w p*(v*(j+4-b)) +
  (if r=3 then tri (w-2*(p+1)+1)*tri (v-1) else 0)
theorem both8(hp:4≤p)(hw:2*(p+1)≤w)(hb:b≤a)(hj:j≤m)(hr:r=3∨r=4):
  correction a w p m≤correction (a-b) (w-8) (p-r) (m-j)+budgetTail8 a w p m b r j:=by
 simp only[budgetTail8,rows_eq (by omega:2*p≤w),tri_eq]
 rcases hr with rfl | rfl
 · rw[if_pos rfl,←Nat.add_assoc]
   exact three_shift8 (by omega) hw hb hj
 · rw[if_neg (by decide:¬ (4:ℕ)=3),Nat.add_zero]
   exact four_shift8 hp (by omega) hb hj
def pairApproved8(a w k p b u t r m δ j:ℕ):Bool:=
 allowed a w k p m && allowed (a-b) (w-u) (k-t) (p-r) (m-j) &&
  decide (b≤a∧j≤m∧w-u-3*(k-t+1)≤w-3*(k+1)∧4≤p∧2*(p+1)+1≤w ∧
   u=8∧(r=3∨r=4) ∧
   value a w k p m+12*(pairFee a w k m b u t j+budgetTail8 a w p m b r j:ℕ) ≤
   12*(δ:ℤ)+value (a-b) (w-u) (k-t) (p-r) (m-j))
theorem pairApproved8_le(h:pairApproved8 a w k p b u t r m δ j=true):
  bill a w k p m≤δ+bill (a-b) (w-u) (k-t) (p-r) (m-j):=by
 simp only[pairApproved8,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨h₁,h₂⟩,hb,hj,hk,hp,hw,hu,hr,hg⟩:=h
 have x:=bill_value (allowed_scope h₁)
 have y:=bill_value (allowed_scope h₂)
 subst u
 have he:=both8 (w:=w) hp (by omega) hb hj hr
 have hf:Trim.errorFix (a-b) (w-8) (k-t) (m-j)≤Trim.errorFix a w k m+pairFee a w k m b 8 t j:=by
  unfold Trim.errorFix pairFee
  exact Trim.change_bound hk (Nat.sub_le k t)
 omega
end Aster71.Hinge
namespace Aster71.Bevel
open Contact Swell Biv
variable{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ t₀ L X₀ Y₀ Y₁ δ:ℕ}
def bulkTest8(b u a w z p t₀ r₀ m j δ:ℕ):Bool:=
 decide (3*z≤w∧3*(z-t₀)≤w-u) && Hinge.pairApproved8 a w z p b u t₀ r₀ m δ j
theorem bulkTest8_sound(hh:bulkTest8 b u a w z p t₀ r₀ m j δ=true):
  bulk a w z p m≤δ+bulk (a-b) (w-u) (z-t₀) (p-r₀) (m-j):=by
 rw[bulkTest8,Bool.and_eq_true,decide_eq_true_eq] at hh
 obtain⟨⟨hz,hk⟩,hh⟩:=hh
 rw[bulk,bulk,←Hinge.bill_eq hz,←Hinge.bill_eq hk]
 exact Hinge.pairApproved8_le hh
def rebateTest8(b u a w z p t₀ r₀ Y₀ Y₁ m j δ:ℕ):=
 let out:=fastLine (a-b) (w-u) Y₁ (m-j)+shock a w z Y₀ m (a-b) (w-u) (z-t₀) Y₁ (m-j)
 let income:=fastLine a w Y₀ m+δ
 decide (out≤ income) && bulkTest8 b u a w z p t₀ r₀ m j (income-out)
theorem rebate8_sound(hc:Y₁≤Y₀)(h:Fits a w z p Y₀ m)
  (h':Fits (a-b) (w-u) (z-t₀) (p-r₀) Y₁ (m-j))
  (he:rebateTest8 b u a w z p t₀ r₀ Y₀ Y₁ m j δ=true):
  bill a w z p (a+w-Y₀) m ≤
  δ+bill (a-b) (w-u) (z-t₀) (p-r₀) (a-b+(w-u)-Y₁) (m-j):=by
 simp only[rebateTest8,Bool.and_eq_true,decide_eq_true_eq,fastLine_eq] at he
 have hb:=bulkTest8_sound he.2
 rw[add_comm δ]
 refine compare_bill (d:=m-j+(w-u)+a+4*z-(m+w+(a-b)+4*(z-t₀)))
  (X₀:=m-j+(w-u)+Y₁-(a-b+4*(z-t₀))) hc h h' (by omega) (by omega) ?_
 unfold bulk at hb
 unfold shock at he hb
 omega
end Aster71.Bevel
end
end
section
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 2600000
set_option maxRecDepth 25000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel.Tilt.Four
open Finset
variable{a b c d e h i j k l m n p q r s t u v w x y z R B G Z₀ L M C δ:ℕ}
variable{X₀ Y₀:Quadratic}
def fourthTest8(X₀ Y₀:Quadratic)(b u A w z p R r G y θ j δ:ℕ):=
 let U:=A+w-y
 let v:=A-b+(w-u)-(U-(b+G))
 let allow:=72*(δ:ℤ)+X₀.cost θ-Y₀.cost (θ-j:ℕ)
 decide (y≤A+w∧b+G≤U∧U-(b+G)≤A-b+(w-u)∧v≤y∧y≤R∧v≤R-4∧0≤allow) &&
  rimCheck A w z p R θ && rimCheck (A-b) (w-u) (z-2) (p-r) (R-4) (θ-j) &&
  checksFit A w z p y θ && checksFit (A-b) (w-u) (z-2) (p-r) v (θ-j) &&
  rebateTest8 b u A w z p 2 r y v θ j (allow.toNat/72)
theorem fourthTest8_sound(hx:Rates w z p R X₀)(hy:Rates (w-u) (z-2) (p-r) (R-4) Y₀)
  (h₀:fourthTest8 X₀ Y₀ b u a w z p R r G y m j δ=true):
  bill a w z p R (a+w-y) m≤δ +
   bill (a-b) (w-u) (z-2) (p-r) (R-4) (a+w-y-(b+G)) (m-j):=by
 simp only[fourthTest8,Bool.and_eq_true,decide_eq_true_eq] at h₀
 obtain⟨⟨⟨⟨⟨⟨_,_,hv,hvy,hR,hR',hA⟩,h₁⟩,h₂⟩,h₃⟩,h₄⟩,h₅⟩:=h₀
 have ho:=difference (rim_sound h₁) (fit_sound h₃) hR hx
 have hi:=difference (rim_sound h₂) (fit_sound h₄) hR' hy
 have hb:=rebate8_sound hvy (fit_sound h₃) (fit_sound h₄) h₅
 rw[Nat.sub_sub_self hv] at hb hi
 omega
def barTest8(X₀ Y₀:Quadratic)(b u a w z p R r g y m e δ M B C j:ℕ):=
 let t:=payAt m e 0 j
 let θ:=anchor w u R t j
 let A:=raisedDegree a w b u R θ j
 let f:=tightened b u a w z p R r g y θ j
 decide (a≤A∧a+w-y≤A+w-f∧t≤θ∧θ≤m∧B*Vault.work M j≤δ+C) &&
  hotTest (A-b) (w-u) (z-2) (p-r) m &&
  fourthTest8 X₀ Y₀ b u A w z p R r g f θ j (δ+C-B*Vault.work M j)
end Aster71.Bevel.Tilt.Four
end
noncomputable section
namespace Aster71.Bevel.Tilt.Four.Wide18
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Biv
open scoped Classical Pointwise
variable{k:Type} [Field k]{a b c d e g h i j l m n p q r s t u v w z J G L y δ:ℕ}
 {H R:Form k}{α β:k}
variable{ι:Type}{pin msg:ι→k}{μ:ι→ℕ}
def mixedTest8(b u a w z p J r g y m e δ:ℕ):=
 decide (b≤a∧u≤w∧2≤z∧r≤p∧4≤J∧b+g≤a+w-y∧w≤a∧w-u≤a-b) &&
 Biv.hot (a-b) (w-u) m &&
 Tests.check (fun j=>
  decide (Biv.costFast a w (m-e*j)≤δ+Biv.costFast (a-b) (w-u) (m-e*j-j)) ||
  barTest8 (samples w z p J) (samples (w-u) (z-2) (p-r) (J-4))
   b u a w z p J r g y m e δ 0 0 0 j) (b+u+1)
theorem mixedTest8_sound(h:mixedTest8 b u a w z p J r g y m e δ=true):
  Mixed b u a w z p J (a+w-y) r (b+g) m e δ:=by
 simp only[mixedTest8,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨ha,hw,hz,hp,hJ,hL,hs,hs'⟩,hb⟩,ht⟩:=h
 refine⟨ha,hw,hz,hp,hJ,hL,fun j hj=> ?_⟩
 have hh:=Tests.checked ht (Nat.lt_succ_of_le hj)
 simp only[Bool.or_eq_true,decide_eq_true_eq] at hh
 rcases hh with hh|hh
 · obtain⟨n,hn,hb⟩:=Biv.hot_sound hs' hb
   exact .inl ⟨n,hn,hb,by rwa[Biv.cost_fast hs,Biv.cost_fast hs']⟩
 simp only[barTest8,Bool.and_eq_true,decide_eq_true_eq,zero_mul,add_zero,Nat.sub_zero] at hh
 obtain⟨⟨⟨hA,hU,hθ,hm,hB⟩,ht⟩,hf⟩:=hh
 have hc:=fourthTest8_sound (sampled ..) (sampled ..) hf
 exact .inr ⟨_,_,_,hA,hU,by simpa only[payAt,Sprig.supplement,Nat.sub_zero,mul_zero,zero_mul,add_zero]
  using hθ,hm,hotTest_sound ht,hc⟩
def passes8(b u g r y z p J a w l c i:ℕ)(x:Swell.Block):Bool:=
 let U:=a+w-y
 let t:=b+g
 let m:=x.depth
 let e:=x.scale
 let j:=x.top
 let δ:=x.charge
 decide (a≤U∧a-b≤U-t∧(i=132024*b∨132145*b≤ i)∧132145*b≤j ∧
  e*(j+178295-131071-953)+j+131071*(a-b)≤m*178295) &&
 localOK a w z p J U && localOK (a-b) (w-u) (z-2) (p-r) (J-4) (U-t) &&
 cornerB b u a w z p J U 2 r 4 t l m e δ c i 953 &&
 cornerB b u a w z p J U 2 r 4 t l m e δ c (max i (132145*b)) 1074 &&
 cornerB b u a w z p J U 2 r 4 t l m e δ c j 953 &&
 cornerB b u a w z p J U 2 r 4 t l m e δ c j 1074 &&
 mixedTest8 b u a w z p J r g y m e δ
private theorem lower_linePair8(hf:953≤h)(hh:h≤1074)(hline:OnLine p q 953 h 1074)
  (hi:i=(131071+953)*b∨132145*b≤ i):
  OnLine p q i (max i ((131071+h)*b)) (max i (132145*b)):=by
 rcases hi with hi|hi
 · rw[hi,max_eq_right (Nat.mul_le_mul_right b (Nat.add_le_add_left hf 131071)),
    max_eq_right (Nat.mul_le_mul_right b (by decide:131071+953≤132145))]
   exact((OnLine.fixed p q 131071).add hline).right b
 have hx:=(Nat.mul_le_mul_right b (show 131071+h≤132145 by omega)).trans hi
 rw[max_eq_left hx,max_eq_left hi]
 exact OnLine.fixed ..
theorem couponPair8{x:Swell.Block}(ht:a≤l)(hx:passes8 b u g r y z p J a w l c i x=true)
  (hf:953≤h)(hh:h≤1074)(hl:i≤L)(hr:L≤x.top)(hd:(131071+h)*b≤L):
  Biv.allowed (131071+h) L x.depth x.scale ∧
  Funding b u g r y z p J L h l a w x.depth x.scale x.charge c:=by
 rcases x with ⟨m,e,j,δ⟩
 simp only[passes8,Bool.and_eq_true,decide_eq_true_eq] at hx
 obtain⟨⟨⟨⟨⟨⟨⟨⟨hL,hL',hi,hj,hk⟩,hA⟩,hB⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩:=hx
 change L≤j at hr
 have ha {x y:ℕ} (hlo:953≤y) (hhi:y≤1074) (hx:x≤j):
   Biv.allowed (131071+y) x m e:=by
  have hv:=Nat.mul_le_mul_left e (show x+178295-(131071+y)≤j+178295-131071-953 by omega)
  exact⟨by omega,(Nat.add_le_add hv hx).trans ((Nat.le_add_right ..).trans hk)⟩
 have hw:L+131071*(a-b)≤limitAt (131071+h) L m e:=by
  have hv:=Nat.mul_le_mul_left e (show L+178295-(131071+h)≤j+178295-131071-953 by omega)
  unfold limitAt
  omega
 refine⟨ha hf hh hr,mixedTest8_sound hm,ht,hL,hL',hw,hA,hB,?_⟩
 obtain⟨p,q,hp,hq⟩:=weights hf hh
 have hleft:=max_le hl hd
 have hj':=max_le (hl.trans hr) hj
 have hlow:=ha hf hh (hleft.trans hr)
 have htop:=ha hf hh le_rfl
 have hstep:953≤1074:=by decide
 have h₄:=moveWithHeight hp (lower_linePair8 hf hh hq hi) hq (OnLine.fixed ..)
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
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Swell.TwinLane18
open Contact Banner Bevel.Tilt.Four
variable{b u g r p i j:ℕ}{row:Lane18}
structure Window where
 a:ℕ
 w:ℕ
 l:ℕ
 y:ℕ
 z:ℕ
 pair:ℕ
 J:ℕ
 block:Block
 tier:Tiers
def slot(r:ℕ):=if r=2 then 4 else r
def hint(r:ℕ):=if r=2 then 6 else 8
def test(o:Tiers)(row:Lane18)(b u g r y z t J a w l e p:ℕ):Bool:=
 let start:=Wide18.initial b u g (slot r) y z t J a w l
 decide (0<e∧12*b*a<2130706433∧l<4000000∧(r=2→w-u≤2*(t-4)+1)) &&
 Ledger18.test o (Lane18.nodeTest row b u a w l e p)
  (fun k=>min start ((l-k)*Brunn18.cutTall b u a w J (k+1)))
  start l (Angular18.last 6 (hint r) u w)
def passes(b u g r p i:ℕ)(row:Lane18)(x:Window):Bool:=
 decide (x.a≤x.l∧x.w≤x.a∧3*x.J≤2*x.w) &&
 (if r=2 then Wide18.passes else Wide18.passes8) b u g (slot r) x.y x.z x.pair x.J x.a x.w x.l x.tier.cap i x.block &&
 test x.tier row b u g r x.y x.z x.pair x.J x.a x.w x.l x.block.scale p
def ready(b u g r p j:ℕ)(row:Lane18):ℕ→ List Window→Bool
 | i,[]=>decide (j< i)
 | i,x::xs=>passes b u g r p i row x && ready b u g r p j row (x.block.top+1) xs
structure Fund(b u g r p i j:ℕ) (row:Lane18):Prop where
 get:∀L h,953≤h→h≤1074→i≤L→ L≤j→(131071+h)*b≤L →
  ∃(a w l y z t J m e δ:ℕ) (o:Tiers),w≤a∧3*J≤2*w∧test o row b u g r y z t J a w l e p=true ∧
   Biv.allowed (131071+h) L m e∧Wide18.Funding b u g (slot r) y z t J L h l a w m e δ o.cap
theorem ready_sound{xs:List Window}(h:ready b u g r p j row i xs=true):
  Fund b u g r p i j row:=by
 induction xs generalizing i with
 | nil=>
  rw[ready,decide_eq_true_eq] at h
  exact⟨fun L _ _ _ hi hj=>by omega⟩
 | cons x xs ih=>
  simp only[ready,passes,Bool.and_eq_true,decide_eq_true_eq] at h
  refine⟨fun L h₀ hf hg hi hj hd=> ?_⟩
  by_cases he:L≤x.block.top
  · have hm':=h.1.1.2
    have hok:Biv.allowed (131071+h₀) L x.block.depth x.block.scale ∧
      Wide18.Funding b u g (slot r) x.y x.z x.pair x.J L h₀ x.l x.a x.w x.block.depth x.block.scale x.block.charge x.tier.cap:=by
     split at hm'
     · exact Wide18.coupon18 h.1.1.1.1 hm' hf hg hi he hd
     · exact Wide18.couponPair8 h.1.1.1.1 hm' hf hg hi he hd
    obtain⟨ha,hm⟩:=hok
    exact⟨_,_,_,_,_,_,_,_,_,_,_,h.1.1.1.2.1,h.1.1.1.2.2,h.1.2,ha,hm⟩
  exact(ih h.2).get L h₀ hf hg (Nat.lt_of_not_ge he) hj hd
end Aster71.Swell.TwinLane18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 35000000
set_option maxRecDepth 65000
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3200000
set_option maxRecDepth 36000
noncomputable section
namespace Aster71.Hinge
open Biv Banner Contact 
def pairApproved8Rush18(a w k p b u t r m δ j:ℕ):Bool:=
 allowed a w k p m && allowed (a-b) (w-u) (k-t) (p-r) (m-j) &&
  decide (b≤a∧j≤m∧w-u-3*(k-t+1)≤w-3*(k+1)∧4≤p∧2*(p+1)+1≤w ∧
   u=8∧(r=3∨r=4) ∧
   valueRush18 a w k p m+12*(pairFee a w k m b u t j+budgetTail8 a w p m b r j:ℕ) ≤
   12*(δ:ℤ)+valueRush18 (a-b) (w-u) (k-t) (p-r) (m-j))
theorem pairApproved8Rush18_eq : pairApproved8Rush18=pairApproved8:=by
 funext a w k p b u t r m δ j
 simp only[pairApproved8Rush18,pairApproved8,valueRush18_eq] <;> try rfl
end Aster71.Hinge
namespace Aster71.Bevel
open Biv Banner Contact 
def bulkTest8Rush18(b u a w z p t₀ r₀ m j δ:ℕ):Bool:=
 decide (3*z≤w∧3*(z-t₀)≤w-u) && Hinge.pairApproved8Rush18 a w z p b u t₀ r₀ m δ j
theorem bulkTest8Rush18_eq : bulkTest8Rush18=bulkTest8:=by
 funext b u a w z p t₀ r₀ m j δ
 simp only[bulkTest8Rush18,bulkTest8,Hinge.pairApproved8Rush18_eq] <;> try rfl
end Aster71.Bevel
namespace Aster71.Bevel
open Biv Banner Contact 
def rebateTest8Rush18(b u a w z p t₀ r₀ Y₀ Y₁ m j δ:ℕ):=
 let out:=Flat.lineF (a-b) (w-u) Y₁ (m-j)+shock a w z Y₀ m (a-b) (w-u) (z-t₀) Y₁ (m-j)
 let income:=Flat.lineF a w Y₀ m+δ
 decide (out≤ income) && bulkTest8Rush18 b u a w z p t₀ r₀ m j (income-out)
theorem rebateTest8Rush18_eq : rebateTest8Rush18=rebateTest8:=by
 funext b u a w z p t₀ r₀ Y₀ Y₁ m j δ
 simp only[rebateTest8Rush18,rebateTest8,Flat.lineF_eq,bulkTest8Rush18_eq] <;> try rfl
end Aster71.Bevel
namespace Aster71.Bevel.Tilt.Four
open Biv Banner Contact 
def fourthTest8Rush18(X₀ Y₀:Quadratic)(b u A w z p R r G y θ j δ:ℕ):=
 TicketCost18.atom (A+w-y) fun U=>
 TicketCost18.atom (A-b+(w-u)-(U-(b+G))) fun v=>
 let allow:=72*(δ:ℤ)+X₀.cost θ-Y₀.cost (θ-j:ℕ)
 decide (y≤A+w∧b+G≤U∧U-(b+G)≤A-b+(w-u)∧v≤y∧y≤R∧v≤R-4∧0≤allow) &&
  rimCheck A w z p R θ && rimCheck (A-b) (w-u) (z-2) (p-r) (R-4) (θ-j) &&
  checksFit A w z p y θ && checksFit (A-b) (w-u) (z-2) (p-r) v (θ-j) &&
  rebateTest8Rush18 b u A w z p 2 r y v θ j (allow.toNat/72)
theorem fourthTest8Rush18_eq : fourthTest8Rush18=fourthTest8:=by
 funext X₀ Y₀ b u A w z p R r G y θ j δ
 simp only[fourthTest8Rush18,fourthTest8,rebateTest8Rush18_eq] <;> try rfl
end Aster71.Bevel.Tilt.Four
namespace Aster71.Bevel.Tilt.Four
open Biv Banner Contact 
def barTest8Rush18(X₀ Y₀:Quadratic)(b u a w z p R r g y m e δ M B C j:ℕ):=
 TicketCost18.atom (payAt m e 0 j) fun t=>
 TicketCost18.atom (anchor w u R t j) fun θ=>
 TicketCost18.atom (raisedDegree a w b u R θ j) fun A=>
 TicketCost18.atom (tightened b u a w z p R r g y θ j) fun f=>
 decide (a≤A∧a+w-y≤A+w-f∧t≤θ∧θ≤m∧B*Vault.work M j≤δ+C) &&
  hotTestRush18 (A-b) (w-u) (z-2) (p-r) m &&
  fourthTest8Rush18 X₀ Y₀ b u A w z p R r g f θ j (δ+C-B*Vault.work M j)
theorem barTest8Rush18_eq : barTest8Rush18=barTest8:=by
 funext X₀ Y₀ b u a w z p R r g y m e δ M B C j
 simp only[barTest8Rush18,barTest8,fourthTest8Rush18_eq,hotTestRush18_eq] <;> try rfl
end Aster71.Bevel.Tilt.Four
namespace Aster71.Bevel.Tilt.Four.Wide18
open Biv Banner Contact 
def mixedTest8Rush18(b u a w z p J r g y m e δ:ℕ):=
 decide (b≤a∧u≤w∧2≤z∧r≤p∧4≤J∧b+g≤a+w-y∧w≤a∧w-u≤a-b) &&
 Biv.hot (a-b) (w-u) m &&
 Tests.check (fun j=>
  decide (Biv.TicketCost18.fastCost4 a w (m-e*j)≤δ+Biv.TicketCost18.fastCost4 (a-b) (w-u) (m-e*j-j)) ||
  barTest8Rush18 (samplesRush18 w z p J) (samplesRush18 (w-u) (z-2) (p-r) (J-4))
   b u a w z p J r g y m e δ 0 0 0 j) (b+u+1)
theorem mixedTest8Rush18_eq : mixedTest8Rush18=mixedTest8:=by
 funext b u a w z p J r g y m e δ
 simp only[mixedTest8Rush18,mixedTest8,TicketCost18.fastCost4_eq,barTest8Rush18_eq,samplesRush18_eq] <;> try rfl
end Aster71.Bevel.Tilt.Four.Wide18
namespace Aster71.Bevel.Tilt.Four.Wide18
open Biv Banner Contact 
def passes8Rush18(b u g r y z p J a w l c i:ℕ)(x:Swell.Block):Bool:=
 let U:=a+w-y
 let t:=b+g
 let m:=x.depth
 let e:=x.scale
 let j:=x.top
 let δ:=x.charge
 decide (a≤U∧a-b≤U-t∧(i=132024*b∨132145*b≤ i)∧132145*b≤j ∧
  e*(j+178295-131071-953)+j+131071*(a-b)≤m*178295) &&
 localOK a w z p J U && localOK (a-b) (w-u) (z-2) (p-r) (J-4) (U-t) &&
 cornerBRush18 b u a w z p J U 2 r 4 t l m e δ c i 953 &&
 cornerBRush18 b u a w z p J U 2 r 4 t l m e δ c (max i (132145*b)) 1074 &&
 cornerBRush18 b u a w z p J U 2 r 4 t l m e δ c j 953 &&
 cornerBRush18 b u a w z p J U 2 r 4 t l m e δ c j 1074 &&
 mixedTest8Rush18 b u a w z p J r g y m e δ
theorem passes8Rush18_eq : passes8Rush18=passes8:=by
 funext b u g r y z p J a w l c i x
 simp only[passes8Rush18,passes8,mixedTest8Rush18_eq,cornerBRush18_eq] <;> try rfl
end Aster71.Bevel.Tilt.Four.Wide18
end
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3200000
set_option maxRecDepth 36000
noncomputable section
namespace Aster71.Swell.TwinLane18
open Contact Banner Bevel.Tilt.Four
variable {b u g r p i j:ℕ}{row:Lane18}
def viaTest18(c:ℕ)(o:Tiers)(row:Lane18)(b u g r y z t J a w l e p:ℕ):Bool:=
 let start:=Wide18.initialRush18 b u g (slot r) y z t J a w l
 decide (0<e∧12*b*a<2130706433∧l<4000000∧(r=2→w-u≤2*(t-4)+1)) &&
 Ledger18.viaTest18 c o (Lane18.nodeTest row b u a w l e p)
  (fun k c=>min start ((l-k)*Ledger18.sample18 (Brunn18.singleTall b u a w J (k+1)) c))
  start l (Angular18.last 6 (hint r) u w)
def viaPass18(c:ℕ)(b u g r p i:ℕ)(row:Lane18)(x:Window):Bool:=
 decide (x.a≤x.l∧x.w≤x.a∧3*x.J≤2*x.w) &&
 (if r=2 then Wide18.passesRush18 else Wide18.passes8Rush18) b u g (slot r) x.y x.z x.pair x.J x.a x.w x.l x.tier.cap i x.block &&
 viaTest18 c x.tier row b u g r x.y x.z x.pair x.J x.a x.w x.l x.block.scale p
def viaReady18(b u g r p j:ℕ)(row:Lane18):ℕ→List ℕ→List Window→Bool
 | i,_,[]=>decide (j< i)
 | i,v,x::xs=>viaPass18 (v.headD 0) b u g r p i row x &&
    viaReady18 b u g r p j row (x.block.top+1) v.tail xs
theorem via18{xs:List Window}(v:List ℕ)
 (h:viaReady18 b u g r p j row i v xs=true):Fund b u g r p i j row:=by
 apply ready_sound (xs:=xs)
 induction xs generalizing i v with
 | nil=>exact h
 | cons x xs ih=>
  simp only[viaReady18,viaPass18,Wide18.passesRush18_eq,Wide18.passes8Rush18_eq,viaTest18,Wide18.initialRush18_eq,Bool.and_eq_true] at h
  simp only[ready,passes,test,Bool.and_eq_true]
  refine ⟨⟨h.1.1,h.1.2.1,Ledger18.of_via18 ?_ h.1.2.2⟩,ih _ h.2⟩
  intro k c
  exact min_le_min le_rfl (Nat.mul_le_mul_left _ (Ledger18.best18 (Brunn18.singleTall b u x.a x.w x.J (k+1)) c))
end Aster71.Swell.TwinLane18
end
end
namespace Aster71.Swell.TwinLane18
private def ns3O:List Window:=[⟨579400,233111,2815257,74564,62567,116555,125134,⟨520135,7725,2123755,2948253575103129263815⟩,⟨2537563112597839113610708,259767178,(Aster71.Swell.pairs18 46 4856 59857430 558587 4856 836 2 893052 0x3b38fd5dd10e731cad072ffa8300b51f1f247093d5683d9c4534ebc8d61f6c120ffef426857ce3c6f76bff8531e7129fd157f7f57696f3e97661db32bc43c835c88d209fe8880226f754d64e6f7b25e6b47b40244fb7b6333f70ae82fdb8a16e0c2e8b36be14b0c8c88443dc1ad7c)⟩⟩]
theorem nCN8:Fund 16 8 2 2 88998729605 2112384 2123755 ⟨8,28,6,1,2,88258⟩:=
 via18 (xs:=ns3O) [12207812] (by decide+kernel)
private def ns3P:List Window:=[⟨473191,191643,2327867,62056,51853,88206,103706,⟨425441,6358,2123755,1328090339665782929154⟩,⟨1163434286762844694803431,282144874,(Aster71.Swell.pairs18 61 4055 49323146 474243 4055 894 2 755216 0x5bcaf2b5c399b9e578f5adc9e3054f6c95de74015cd3f5b46392c0661919e2df24aff3a2ee9f82983a5a2963058bc50038cdc5d07c3e45cf32790d4e169c317f23843599adec159ecb9be608e9f1b71ae20df98d2d87f3d5902d82d20c3aadc91bb4b0b3afe3f3264b01487d7cc11930498bd5bcd112e739c5b4ec68853e0bcea8f4a2c12ab2c6631f3af17a128260f1f4fee0ed)⟩⟩]
theorem nCN9:Fund 16 8 2 3 88998729605 2112384 2123755 ⟨8,28,6,1,2,88258⟩:=
 via18 (xs:=ns3P) [305195312] (by decide+kernel)
private def ns3Q:List Window:=[⟨627168,254004,2963542,81566,69855,101622,139710,⟨562102,8253,2123755,4108786924536289857420⟩,⟨3699870711149530032608920,373754641,(Aster71.Swell.mesh18 220873 15 1 65515993 5210061 [2926585,2131530,1478570,1014892,704647,498753,363963,270059,205386,412314,582324,5187,4329,2622,4285,2844,2554,2323,2140,1989])⟩⟩]
theorem nCO0:Fund 16 8 2 4 88998729605 2112384 2123755 ⟨8,28,6,1,2,88258⟩:=
 via18 (xs:=ns3Q) [4063] (by decide+kernel)
end Aster71.Swell.TwinLane18
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 35000000
set_option maxRecDepth 65000
namespace Aster71.Swell.TwinLane18
private def ns3R:List Window:=[⟨617062,248265,3009616,81318,67588,124132,135176,⟨554229,8228,2128438,3816692247533696922047⟩,⟨3270559471202669955723648,276691793,(Aster71.Swell.pairs18 87 2789 63759725 138706 2789 1003 2 286246 0x1ceea346786aa8bcd70b47397dcb6b137c6d15fc014268b87f4403fd7d3525f71938dd64e5356b36a105cf0b2fb98ddbdc898bdd1420a06af19f5ff1341d7fb3b93f395ab9c5614b9bb11cbe4e15e674d7d3ba8a8d65e34e56d7454b9a12990f5f6c6fe757af3aae8f023b8e8108b17d5f1a504f4de75c4756cda97ccd6656905329241f9e72cd7efd71df89c4b5351a4ba8702ef519b1fef596a1e111d70348839eb39507626776f1f986a6c7649fb70c6876c1bc252cb081eb5c489e26d23079b44)⟩⟩]
theorem nCO1:Fund 16 8 3 2 88998729605 2112384 2128438 ⟨8,28,6,1,2,88258⟩:=
 via18 (xs:=ns3R) [1862645187377929693] (by decide+kernel)
private def ns3S:List Window:=[⟨242048,97658,1198022,32380,26510,44706,53020,⟨217611,3243,2128438,90410522799718555005⟩,⟨78688167976335263611178,143814552,(Aster71.Swell.pairs18 87 1463 25235690 109257 1463 1008 2 197646 0xfa3ba942dfb715d30905f5b2482448c35ad4b0917a599554db5784c3039d5fb178f6ecf0052721ee11c2043b8dbacd5588458aef3163292e34a3be0ba89fa06004763271519236d74a35e30daaa92e6a6dfef637c4acf6c50b3798713dd6599c448e7eba9cee318578b022a32924613af75a2aff74ac02b9af272e400270a5b193114869e7efd7234fdaa49320b47d56598100c4d9c855d58e8acfc194b729e64a1ff96340e3ff6bfcf8cd370485bf002cf97d4dd737d12b1dee3e2ab3810)⟩⟩]
theorem nCO2:Fund 16 8 3 3 88998729605 2112384 2128438 ⟨8,28,6,1,2,88258⟩:=
 via18 (xs:=ns3S) [4768383789062] (by decide+kernel)
private def ns3T:List Window:=[⟨642026,260020,3044180,86710,71540,104029,143080,⟨575523,8445,2128438,4515765718389741536292⟩,⟨4067363184551918372468161,382646763,(Aster71.Swell.mesh18 75368 5 1 67177881 5324850 [2993005,2182676,1514893,1039565,723571,511744,373478,277181,209813,430647,590552,6389,4432,2704,4352,1827,3673,2363,1099,3092])⟩⟩]
theorem nCO3:Fund 16 8 3 4 88998729605 2112384 2128438 ⟨8,28,6,1,2,88258⟩:=
 via18 (xs:=ns3T) [4063] (by decide+kernel)
end Aster71.Swell.TwinLane18
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 35000000
set_option maxRecDepth 65000
namespace Aster71.Swell.TwinLane18
private def ns3U:List Window:=[⟨805391,324034,3938077,113937,88349,162017,176698,⟨723515,10735,2136829,11088564225980428204425⟩,⟨9488321628745766798303892,361175659,(Aster71.Swell.pairs18 109 2919 83311181 100484 2919 1012 2 241160 0x42d1f71fef186c44a7b6ae326541e3a5fa1229aadeda8f330df8cdf0334cf577776d2d8f1d5e7f4360d63b593d88b9db936ebb1ff9f7dee97feb34d66778c35c142f2fa3e95f671caac7b6579b9208206306d8164ef5124040420cf1705cb9f0e16b4f382f109ba4541a9891e3f3bd7f90ccc2fa0438756939a6770e9d00df83ac73f7011b312b18283b787cf2b5226f5b82bd11e478d1e15d1d9e99b486d51ccd0adf5d4f25bda779a946fb7ecb7f6c18e0f182d532ca79433f2bf9d18a5e67256e545c73f3584df8232090fbeb63180030b77815c8124e95e80852d202d55eb867d80685fc7ec744166bbd52752c32ad3498)⟩⟩]
theorem nCO4:Fund 16 8 4 2 88998729605 2112384 2136829 ⟨8,28,6,1,2,88258⟩:=
 via18 (xs:=ns3U) [145519152402877807617343] (by decide+kernel)
private def ns3V:List Window:=[⟨228122,92039,1130813,32267,25009,42135,50018,⟨205134,3055,2136829,71406723838750661616⟩,⟨61901989838181908196082,135547334,(Aster71.Swell.pairs18 137 882 23787761 33588 882 1065 2 95820 0x308d4059a7d99384c40d42c2fb59045895d28071627154938757dfe5241cac75a167bd65bdf441c54ccdf9268c9d527aa3253f7812a02fab4fe07843bf7d667a41acf78b4cc4002058c9af60957af6605fa32f15b08d6cdffd7fd743462b2e8fd9b3eccc4faf6f729de3f27888369a9140ad895f73d1d929b69da901c725d17428ab565ab7af9dd9325591f73bfb58c9b9e88ed59da008515937f09c78b0781c9bec90055bdde274206fd31b9377764b3ef937eda59466c3abce29a835f86921eeda16248131b5349c570879ce2a48c9bc52fea08e294db564b19e79a1e190ce9a1f4d8129edb02a6708e46e17bcae504f3fc02ec49d571419865d00b99129031e57b331a37a268a5699c20b81d82965153ffa6a9a9328b3e9a72f)⟩⟩]
theorem nCO5:Fund 16 8 4 3 88998729605 2112384 2136829 ⟨8,28,6,1,2,88258⟩:=
 via18 (xs:=ns3V) [232830644607543945318] (by decide+kernel)
private def ns3W:List Window:=[⟨763585,309255,3622795,109441,85368,123718,170736,⟨684679,10039,2136829,9052963321081121216501⟩,⟨8154770543231265564448691,455115467,(Aster71.Swell.mesh18 304773 17 1 79921077 6331136 [3559708,2595138,1801734,1236654,860483,609810,443062,329605,250656,516875,697963,6131,5075,4294,3704,2176,3965,2611,2383,2199])⟩⟩]
theorem nCO6:Fund 16 8 4 4 88998729605 2112384 2136829 ⟨8,28,6,1,2,88258⟩:=
 via18 (xs:=ns3W) [4063] (by decide+kernel)
end Aster71.Swell.TwinLane18
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 35000000
set_option maxRecDepth 65000
namespace Aster71.Swell.TwinLane18
private def ns3X:List Window:=[⟨735601,295957,3577299,114751,80892,147978,161784,⟨660875,9799,2133396,7725717484269068735003⟩,⟨6637024581927418744708467,329820768,(Aster71.Swell.pairs18 61 4697 75944080 382734 4697 885 2 670198 0x13a4df339cc1330b9db6fff0a8aac919021a7fec0dae82d3905a4d42e8ee8bb5e3f9b316da8eeca344946532442c2651697e3ea7f5ce36a179c8773c29c534cf86834eb41e13d0b6f4753715b6f20eff13630707a135e696293913cf507dc2ab3d1f335f4b653ec8076a9a7d9223677152f42b2fdcef98b02d552e51d370b65af0ae1bbb257d51ee046e775c6f6487c29a78f9)⟩⟩]
theorem nCO7:Fund 16 8 5 2 88998729605 2112384 2133396 ⟨8,28,6,1,2,88258⟩:=
 via18 (xs:=ns3X) [23841918945343] (by decide+kernel)
private def ns3Y:List Window:=[⟨494199,199262,2439835,77559,54372,90287,108744,⟨444366,6615,2133396,1571310583552037086635⟩,⟨1367565652888383086674416,293428937,(Aster71.Swell.pairs18 87 2985 51445582 223178 2985 1028 2 401530 0xf9d456f627ba704f42b2b178fb7c9ce5274d9e418857dbfdd86bee7e349bf56c33772d971974281c40d7ecc5eef41bef4a7c967889bf514c13b6f6680637729c15feb326c234ab38b1b51dc47a6119297e84390552fdc715d4afbead332488973f615007fb41e6b8fde89ecda7dc8b6bbb186ff83591f36862b611c7ed0c36dbca48a092933cc8b2ce73db0ae0ca72d9a55c0b4c12e1c6e91d44fe532f51060690fc2a148ac6feab1a671b1c2b80132976cd58036704f76cd8152afbde43f3d94892afd234203304160)⟩⟩]
theorem nCO8:Fund 16 8 5 3 88998729605 2112384 2133396 ⟨8,28,6,1,2,88258⟩:=
 via18 (xs:=ns3Y) [119209594726568] (by decide+kernel)
private def ns3Z:List Window:=[⟨630417,254877,2982915,99257,70071,101953,140142,⟨565167,8272,2133396,4187590219266610661541⟩,⟨3760819709561939140412246,375086060,(Aster71.Swell.mesh18 310285 21 1 65849148 5219181 [2934783,2138342,1485626,1019032,709312,501633,366136,270727,207662,427731,573355,4166,5442,2653,4312,1793,3644,1266,3226,926])⟩⟩]
theorem nCO9:Fund 16 8 5 4 88998729605 2112384 2133396 ⟨8,28,6,1,2,88258⟩:=
 via18 (xs:=ns3Z) [4063] (by decide+kernel)
end Aster71.Swell.TwinLane18
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel.Tilt.Four.Wide18
open Finset Module MvPolynomial Contact Census Banner Koala73.Geometry Koala73.Loom Raw
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k E Φ:Type} [Field k][Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E][CharP k 2130706433]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H R:Form k}
 {a b c e g i j l m n p q u w z r d J h t y δ:ℕ}
 {ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}{D:Polynomial k}
 {o:Swell.Tiers}{N:ℕ→ℕ→Bool}{L:ℕ→ℕ}{P:ℕ→ Polynomial Φ→ Prop}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
theorem chooseSplit(hh:Atom R H)(hD:0<D.natDegree)(S:Axis k)
  (hf:∀i,Precision (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hp:principal φ (toE H))
  (hz:Clipped.endWeight H=2)(ht:topPair H=r)(hb:r=2→w-Raw.index H≤2*(p-4)+1)(hJ:topTag H=4)
  (hg:topSlope H=H.totalDegree+g)
  (hM:Funding H.totalDegree (Raw.index H) g (Swell.TwinLane18.slot r) y z p J (altitude (131071+D.natDegree) H)
   D.natDegree l a w m e δ o.cap)
  (htest:Ledger18.test o N (fun k=>min (initial H.totalDegree (Raw.index H) g (Swell.TwinLane18.slot r) y z p J a w l) (L k)) (initial H.totalDegree (Raw.index H) g (Swell.TwinLane18.slot r) y z p J a w l) l t=true)
  (hbound:∀i y,N i y=true→ ∀U:Submodule E (Polynomial Φ),U≤Angle18.roof φ l a w (J+1) →
    (∀h∈U,h≠0→ ¬P i h)→finrank E U≤L i)
  (hend:∀h∈roof φ l a w (w+1),h≠0→ P t h):
  ∃i y,N i y=true∧ ∃h∈towerSpace φ pin msg (fun i=>m-e*μ i) H D (S.swap l) l a w
   (131071+D.natDegree)
   (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a) y,
   h∈roof φ l a w (w+1)∧h≠0∧P i h:=by
 by_cases hr:r=2
 · rw[hr] at ht hb hM htest
   rw[show Swell.TwinLane18.slot 2=4 from rfl] at hM htest
   exact chooseTall (P:=P) (N:=N) (L:=L) (o:=o) (r:=4) hh hD S hf hc hp hz (ht.le.trans (by decide)) (hb rfl) hJ hg hM htest hbound hend
 simp only[Swell.TwinLane18.slot,if_neg hr] at hM htest
 exact chooseLayer (P:=P) (N:=N) (L:=L) (o:=o) (r:=r) hh hD S hf hc hp hz ht hJ hg hM htest hbound hend
end Aster71.Bevel.Tilt.Four.Wide18
end
namespace Aster71.Swell.TwinLane18
open Finset Module Biv Contact Census Plane Pool Deck Gauge MvPolynomial Koala73.Geometry Koala73.Loom
open Banner Raw Divisor18 Bevel.Tilt.Four
open scoped Classical
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{P₀:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ₀:Derivation ℤ Φ Φ}
 {a b u w n i p l j m e c d:ℕ}{f h:Polynomial Φ}{V:Submodule E (Polynomial Φ)}
 {o:Tiers}{row:Lane18}
variable{q trim r z t J:ℕ}
variable{k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][Infinite E][CharP Φ 2130706433]
 {R H:Form k}{D:Polynomial k}{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
 {π:Labels k →ₗ[k] Labels k}{δ:ℕ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
theorem interpolate_trimmed{x:Fin 4→E}(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (S:Axis k)(hlarge:w≤a)(hcut:3*J≤2*w)
  (hf:∀i,Precision (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hφ:principal φ (toE H))(hr:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 (toE H))≠0)(hd:Follows φ (toE H) d₀ δ₀)
  (hv:(toE H).totalDegree<2130706433)
  (hg:(toE H).degreeOf 3=2)(hx:eval x (toE H)=0)(hse:eval x (pderiv 3 (toE H))≠0)
  (hb:8≤H.totalDegree)(hb':H.totalDegree≤64)(hu:6≤Raw.index H)
  (hu':Raw.index H≤18)(hug:Raw.index H≤H.totalDegree)
  (hz:Clipped.endWeight H=2)(hr':Bevel.topPair H=r)(hJ:topTag H=4)
  (hQ:width (toE H)≤hint r)(hcheck:test o row H.totalDegree (Raw.index H) (YClip18.excess H) r trim z t J a w l e p=true)
  (hM:Wide18.Funding H.totalDegree (Raw.index H) (YClip18.excess H) (slot r) trim z t J (altitude (131071+D.natDegree) H)
   D.natDegree l a w m e δ o.cap):
  ∃i y,Lane18.nodeTest row H.totalDegree (Raw.index H) a w l e p i y=true ∧
   ∃h∈towerSpace φ pin msg (fun i=>m-e*μ i) H D (S.swap l) l a w (131071+D.natDegree)
   (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a) y,
   h∈roof φ l a w (w+1)∧h≠0∧Guarded E δ₀ h i:=by
 have hne:(toE H)≠0:=base_ne hh.prime.ne_zero
 have h₂:(toE H).totalDegree≤a:=(base_degree _).le.trans hM.meter.size
 have h₃:idx (toE H)≤w:=(base_index _).le.trans hM.meter.width
 have hJ':Angle18.width (toE H)=4:=by
  have htag:Angle18.scale=Bevel.Tilt.tag4:=by funext i;fin_cases i<;>rfl
  rw[Angle18.width,htag,←topTag,FourthMotion.base_tag,hJ]
 simp only[test,Bool.and_eq_true,decide_eq_true_eq] at hcheck
 obtain⟨⟨he,hc',hl,hfrac⟩,hcheck⟩:=hcheck
 have hsm:12*(toE H).totalDegree*a<2130706433:=by rwa[base_degree]
 have htest:Lane18.nodeTest row H.totalDegree (Raw.index H) a w l e p
   (Angular18.last 6 (hint r) (Raw.index H) w) o.z=true:=by
  have htest:=hcheck
  simp only[Ledger18.test,Bool.and_eq_true] at htest
  exact htest.1.1
 have hpos:0<Angular18.last 6 (hint r) (Raw.index H) w:=by
  simp only[Lane18.nodeTest,Bool.and_eq_true,decide_eq_true_eq] at htest
  exact htest.1.1.1
 refine Wide18.chooseSplit (P:=fun i h=>Guarded E δ₀ h i)
  (L:=fun k=>(l-k)*Brunn18.cutTall H.totalDegree (Raw.index H) a w J (k+1))
  hh hD S hf hc hφ hz hr' hfrac hJ (YClip18.slope_eq H) hM hcheck ?_ ?_
 · intro i y hnode S hs hbad
   have hi:0< i:=by
    simp only[Lane18.nodeTest,Bool.and_eq_true,decide_eq_true_eq] at hnode
    exact hnode.1.1.1
   have hh':=Brunn18.cut_boundTall hφ hr hn hd hg hx hse
    (by rwa[base_degree]) (by rwa[base_degree]) (by rwa[base_index]) (by rwa[base_index])
    (by rwa[base_degree,base_index]) hJ' hcut
    hlarge h₂ h₃ hi hl hsm hs hbad
   rwa[base_degree,base_index] at hh'
 intro h h₀ hz
 by_contra hbad
 have hfit:=Angular18.Fits.short (φ:=φ) (δ₀:=δ₀) hg hQ (le_rfl:Angle18.width (toE H)≤_)
 have hh:=Angular18.detect hφ hr hn hd hv hfit hpos hsm hl h₀ hz hbad
 rw[base_index] at hh
 exact Angular18.endpoint hφ hr hn hQ h₀ hz hh
end Aster71.Swell.TwinLane18
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Lane18
variable{I₀:Finset K}{row:Lane18}{loss:ℕ}{o:Tiers}
namespace TwinLane18
open Bevel.Tilt.Four
open Deck
variable{δ₀:Derivation ℤ Φ Φ}
theorem forbid{trim z t J:ℕ}
  (τ:JetTrace18 ρ fam D S)
  (hA:Atom R H)(h:Full fam jets (toE H) H.totalDegree (Raw.index H) I₀)
  (g:MidConcrete k fam jets)(hR:ShortEq k (toE H))
  (hφ:principal φ (toE H))(hf:Fractions φ.toRingHom)
  (hs:I₀⊆hits fam jets H)
  (he:∀z∈I₀,eval (jets z) (pderiv 3 (toE H))≠0)
  (ht₀:1<I₀.card)
  (ht:2379734000000*(2*(Raw.index H-3)+1)^2*H.totalDegree<I₀.card)
  (hd:Follows φ (toE H) g.d δ₀)
  (hrun:Runs18 (toE H) g.d jets I₀ row.s row.t)
  (hdg:(toE H).degreeOf 3=2)(hhz:row.hazard=2)
  (hbl:8≤H.totalDegree)(hbh:H.totalDegree≤39)(hu:6≤Raw.index H)
  (hu':Raw.index H≤18)(hug:Raw.index H≤H.totalDegree)
  (hz₀:Clipped.endWeight H=2)(hJ:topTag H=4)(hpair:Bevel.topPair H=r)
  (hQ:width (toE H)≤hint r)
  (ok:Lane18.Allowed H.totalDegree (Raw.index H) row)
  (hcost:1000000*((p:ℚ)+4)<I₀.card)
  (hp:test o row H.totalDegree (Raw.index H) (YClip18.excess H) r
   trim z t J a w l e p=true)
  (ha:Biv.allowed (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e)
  (hlarge:w≤a)(hcut:3*J≤2*w)
  (hf₀:Wide18.Funding H.totalDegree (Raw.index H) (YClip18.excess H) (slot r)
   trim z t J (altitude (131071+D.natDegree) H)
   D.natDegree l a w m e δ o.cap):False:=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 choose μ hμ using fun i=>precision_exists hA (grid ρ i) (word ρ fam i)
 have hsep:φ (pderiv 3 (toE H))≠0:=fun h₀=>
  partial_out h.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp h₀))
 have hb:(toE H).totalDegree<2130706433:=
  h.degree.le.trans_lt (h.small.trans_lt (by decide))
 obtain⟨z,hz⟩:=h.nonempty
 obtain⟨j,y,hnode,P,hP,hr,hne,hg⟩:=interpolate_trimmed hA τ.positive S hlarge hcut
  hμ IRSProfile.card_index hφ hf hsep hd hb hdg (h.vanishes _ hz) (he _ hz) hbl (hbh.trans (by decide)) hu hu' hug hz₀ hpair hJ hQ hp hf₀
 simp only[test,Bool.and_eq_true,decide_eq_true_eq] at hp
 refine Direct18.reject (ρ:=ρ) h g hrun ok hφ hf he ht₀ ht hR hd hcost hr hne hg hp.1.1 hp.1.2.2.1 hnode τ.tight ?_
 intro z hz i' j' h1 h2
 have hvis:z∈visible (toE H) (toE (1:Form k)) jets (hits fam jets H):=by
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hs hz,he z hz⟩,by simp⟩
 have hx:altitude (131071+D.natDegree) (1:Form k)=0:=by
  simp[Raw.altitude,weightedTotalDegree,support_one,Finsupp.weight_apply]
 have heq:(toE H).degreeOf 3=H.degreeOf 3:=by
  rw[degreeOf,degreeOf,degrees_map_of_injective _ (IsFractionRing.injective ..)]
 rw[heq] at hdg
 exact τ.naK2 (.inr ⟨hhz,by omega⟩) hμ (fun i=>naL1 _ _) hφ
  (by rw[hx,add_zero];exact ha) (by rw[hx,add_zero])
  (by simp only[add_zero];exact le_rfl) hP hvis h1 h2
def Covered(b u g n j:ℕ):Prop:=
 ∃(m p c q₀:ℕ) (row:Lane18),720*m+Angular18.screenRate b u≤720*n ∧
  Lane18.Allowed b u row∧Grant18 b u m p 0∧(q₀=132024*b∨ ∀r:ℕ,2≤r→ r≤4→Fund b u g r p (132024*b) (q₀-1) row) ∧
  TallLane18.Fund b u g 4 p q₀ c row ∧
  BMSmall18.Fund b u g p (c+1) j row ∧
  row.hazard=2∧row.q=u∧row.s=2*b-4∧row.t=2*u-10
variable{G:MvPolynomial Coord E}
local notation "screen" => visible (toE H) G jets (hits fam jets H)
theorem solo_visible
  (τ:JetTrace18 ρ fam D S)
  (hh:Raw.Rich fam jets R H n)(g:MidConcrete k fam jets)
  (hφ:principal φ (toE H))(hf:Fractions φ.toRingHom)
  (hd:Follows φ (toE H) g.d δ₀)
  (hdg:(toE H).degreeOf 3=2)
  (hbl:8≤H.totalDegree)(hbh:H.totalDegree≤39)(hu:6≤Raw.index H)
  (hu':Raw.index H≤18)(hug:Raw.index H≤H.totalDegree)
  (hz₀:Clipped.endWeight H=2)(hJ:topTag H=4)(hpair:Bevel.topPair H≤4)(hu₈:Raw.index H≤8)
  (hG:G∈flat.frame E (H.totalDegree-2) (Raw.index H-6))(hno:¬ (toE H)∣G)
  (hrun:Runs18 (toE H) g.d jets screen (2*H.totalDegree-4) (2*Raw.index H-10))
  (hplans:Covered H.totalDegree (Raw.index H) (YClip18.excess H) n j)
  (hj:j≤1100000000)
  (hh₁:altitude (131071+D.natDegree) H≤j):False:=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 obtain⟨m₀,p,M,q₀,row,hcost,hok,hc,hfront,hr,hsuffix,hz,hq,hs',ht'⟩:=hplans
 have hQ:width (toE H)≤row.q:=hq.symm ▸ (width_bound _).trans hh.full.index.le
 rw[←hs',←ht'] at hrun
 have hv:=Angular18.regular hc hh.full g.toMidSetup hh.large hcost hG hno
 have ht:=hc.large.trans_lt hv
 have hs:screen⊆hits fam jets H:=(filter_subset _ _).trans (filter_subset _ _)
 have h':=hh.full.restrict hs (card_pos.mp (lt_trans (by decide) ht))
 have hR:ShortEq k (toE H):=
  (polyBox_map (E:=E) (altitude_iff.mp hh₁)).short hj ((base_degree H).le.trans hh.full.small)
 have he:∀z∈screen,eval (jets z) (pderiv 3 (toE H))≠0:=
  fun _ hz=>(mem_filter.mp (mem_filter.mp hz).1).2
 have hdeg:=altitude_degree (131071+D.natDegree) hh.prime.ne_zero
 have hd₀:=Nat.mul_le_mul_right H.totalDegree (show 132024≤131071+D.natDegree by
  have:=τ.floor;omega)
 rw[zero_add] at hv
 by_cases hlo:altitude (131071+D.natDegree) H<q₀
 · have hpair₀:2≤Bevel.topPair H:=by
    rw[←hz₀,Clipped.endWeight_eq,degreeOf_eq_sup]
    refine Finset.sup_le fun ν hν=> ?_
    have h₀:=Finset.le_sup (f:=Finsupp.weight DoubleCut.tag) hν
    change Finsupp.weight DoubleCut.tag ν≤Bevel.topPair H at h₀
    rw[DoubleCut.tag_eq] at h₀
    omega
   have hmax:width (toE H)≤hint (Bevel.topPair H):=by
    unfold hint
    split
    next hpair'=>
     refine Finset.sup_le fun ν hν=> ?_
     rw[Raw.base_support] at hν
     have h₀:Finsupp.weight DoubleCut.tag ν≤Bevel.topPair H:=Finset.le_sup hν
     rw[DoubleCut.tag_eq] at h₀
     change Banner.tail ν≤6
     rw[Banner.tail_eq]
     omega
    next=>
     rw[hq] at hQ
     exact hQ.trans (by omega)
   obtain hpair₁|hp:=hfront
   · exact False.elim ((Nat.not_lt_of_ge (hd₀.trans hdeg)) (hpair₁ ▸ hlo))
   obtain⟨a,w,l,trim,z,t,J,m,e,δ,o,hlarge,hcut',htest,ha,hpay⟩:=
    (hp _ hpair₀ hpair).get _ _ τ.floor τ.tight (hd₀.trans hdeg) (by omega) hdeg
   exact forbid τ hh.toAtom h' g hR hφ hf hs he ((by decide:1<10000000000000000).trans ht)
    (hc.smooth.trans_lt (by rwa[zero_add])) hd hrun hdg hz hbl hbh hu hu' hug hz₀ hJ rfl hmax hok
    (by exact_mod_cast hv) htest ha hlarge hcut' hpay
 by_cases hcut:altitude (131071+D.natDegree) H≤M
 · obtain⟨a,w,l,trim,z,t,J,m,e,δ,o,hlarge,hcut',hfrac,htest,ha,hpay⟩:=
    hr.get _ _ τ.floor τ.tight (Nat.le_of_not_gt hlo) hcut hdeg
   exact TallLane18.forbid τ hh.toAtom h' g hR hφ hf hs he ((by decide:1<10000000000000000).trans ht)
    (hc.smooth.trans_lt (by rwa[zero_add])) hd hrun hdg hz hbl hbh hu hu' hug hz₀ hJ hpair hQ hok
    (by exact_mod_cast hv) htest ha hlarge hcut' hfrac hpay
 obtain⟨a,w,l,trim,m,e,δ,o,hlarge,hsmall,htest,ha,hpay⟩:=
  hsuffix.get _ _ τ.floor τ.tight (Nat.lt_of_not_ge hcut) hh₁ hdeg
 exact BMSmall18.forbid τ hh.toAtom h' g hR hφ hf hs he ((by decide:1<10000000000000000).trans ht)
  (hc.smooth.trans_lt (by rwa[zero_add])) hd hrun hdg hz hbl hbh (by omega) hQ hok
  (by exact_mod_cast hv) htest ha hlarge hsmall hpay
end TwinLane18
end Aster71.Swell
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Lane18
variable{I₀:Finset K}{row:Lane18}{loss:ℕ}{o:Tiers}
namespace TwinLane18
open Deck
variable{δ₀:Derivation ℤ Φ Φ}
theorem tall_bound{q₁:ℕ}(hq₁:q₁≤q)
  (hl:Reach18.High b u (unit18*q₁) j)
  (hs:∀γ≤u,YClip18.Strong b u γ (unit18*q₁) j)
  (h₀:LineResult18 b u q₁)
  (hbl:8≤b)(hbh:b≤39)(hu:7≤u∧u≤8)
  (hplan:∀γ≤u,Covered b u γ (unit18*q) j):Bound18 b u q:=by
 intro k E _ _ _ _ _ _ _ _ ρ fam F H g p r hb hi
 have r₀:Raw.Rich fam (fieldJet E ρ fam) F H (unit18*q₁):=
  ⟨r.toAtom,r.full,lt_of_le_of_lt (Nat.mul_le_mul_left _ hq₁) r.large⟩
 have hlow:=h₀ p r₀ hb hi
 subst b u
 obtain⟨_,_,_,_,_,c,h₁,h₂⟩:=p.chord
 obtain⟨_,_,hτ⟩:=nau9 ρ c h₁ h₂
 obtain⟨L,hL,hEL,φ,hφ,hf⟩:=field (E:=E) r.full.prime
 have hx:=p.widebox r.toAtom
 obtain⟨δ₀,hd⟩:=has_shift hφ hf g.d
 have hstrong:=hs _ (YClip18.excess_le H)
 have hu':Raw.index H≤17:=by omega
 obtain⟨hdg,hm⟩:=YClip18.rigid hτ r₀ g c.fixed hx hl hu' hφ hf hstrong
 have hdeg:(MvPolynomial.map (σ:=Fin 4) (algebraMap (Polynomial k) E) H).degreeOf 3=2:=by omega
 have hz₀:Clipped.endWeight H=2:=by
  rw[Clipped.endWeight_eq]
  rwa[degreeOf,degrees_map_of_injective _ (IsFractionRing.injective ..)] at hdeg
 have hpair:Bevel.topPair H≤4:=by
  refine Finset.sup_le fun ν hν=> ?_
  have hi:Contact.ord ν≤Raw.index H:=Finset.le_sup (f:=Contact.ord) hν
  rw[DoubleCut.tag_eq]
  rw[Contact.ord_eq] at hi
  omega
 obtain⟨hG,hno⟩:=Flux18.screening r.full hdeg
 rcases Flux18.run_or_guard r.full g hφ hf hd hdeg hbl hbh (by omega) with hrun|h
 · let _:CharP L 2130706433:=charP_of_injective_ringHom (algebraMap E L).injective _
   let P:=MvPolynomial.map (σ:=Fin 4) (algebraMap (Polynomial k) E) H
   have hn:φ (pderiv 3 P)≠0:=fun h=>
    partial_out r.full.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp h))
   have hlead:∀ν∈P.support,ν 3=2→ν 2=0:=
    fun ν hν he=>Plane.leading_of_not_multiplicity hφ hn hd (hm _ hd) ν hν (he.trans hdeg.symm)
   have hcap:width P≤Raw.index H:=(width_bound _).trans r.full.index.le
   have htag:Angle18.scale=Bevel.Tilt.tag4:=by funext i;fin_cases i<;>rfl
   have hJ:Bevel.Tilt.Four.topTag H=4:=by
    have hrange:=Angle18.width_range hdeg hlead
    have hlin:Angle18.width P=4:=by change 4≤Angle18.width P∧Angle18.width P≤ max 4 ((width P+1)/2) at hrange;omega
    dsimp[P] at hlin
    rwa[Angle18.width,htag,←Bevel.Tilt.Four.topTag,FourthMotion.base_tag] at hlin
   exact solo_visible hτ r g hφ hf hd hdeg hbl hbh (by omega) (by omega) (by omega) hz₀ hJ hpair (by omega) hG hno hrun
    (hplan _ (YClip18.excess_le H)) hl.bound (hl.low r₀ g hx hτ)
 exact YClip18.safe_impossible hτ r₀ g hx hl hφ hf hstrong hd hdeg h
end TwinLane18
end Aster71.Swell
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 22000000
set_option maxRecDepth 60000
namespace Aster71.Swell.FluxTall18
open Contact Reach18
theorem high16_8:High 16 8 81200000000000000 3123446:=by
 refine⟨by decide,by decide+kernel,[⟨4814,2690,4779,68,3124301,35355504609283⟩,⟨4631,2643,4609,66,3135698,31653187925846⟩,⟨3815,2146,3796,54,3160872,14186147531475⟩,⟨4280,2452,4243,59,3218115,23530295861978⟩,⟨4217,2468,4229,59,3337596,23623738923563⟩,⟨4359,2712,4435,61,3465798,31739990803318⟩,⟨1977,1265,2029,27,3809534,1469381927206⟩,⟨1831,1280,1925,24,4279080,1418069785493⟩],?_⟩
 decide+kernel
end Aster71.Swell.FluxTall18
namespace Aster71.Swell.YClip18
private def naP3:Lane18:=⟨8,30,11,2,2,88154⟩
private def nAE2:List Window:=[
 ⟨1043733,436086,3287045,129679,⟨953323,14268,2278466,35858682828135673828812⟩,⟨25920469487971123377700639,340496910,(Aster71.Swell.pairs18 29 18757 138957925 854604 18756 0 3 2169786 0x6d674d1cb833424471992d70d187079f5f26224ad4cc54e1755ec367598710ecec37bbeaba7a74d26a3a24edcb7ac7d157eec3e78b82a429c7e1c737b6cf85a79f661bf2827c73a2669d24e2)⟩⟩,
 ⟨1012432,427421,3251776,125700,⟨926997,13565,2355356,32917227830248933851005⟩,⟨25359125004170399029575195,334811863,(Aster71.Swell.mesh18 237456 5 2 144638674 24098488 [10395399,5993154,3437815])⟩⟩,
 ⟨878467,379003,2700940,111534,⟨814201,11989,2458189,19900134349473740599037⟩,⟨15101893804014501444375038,295109155,(Aster71.Swell.mesh18 210557 5 2 124245113 21993864 [9208250,5184383,2926974])⟩⟩,
 ⟨940853,413849,2835229,120348,⟨876701,12659,2559965,27784357761398529640329⟩,⟨20870527132725995919080007,321923340,(Aster71.Swell.mesh18 229916 5 2 133013260 24447436 [10038056,5569463,3112766])⟩⟩,
 ⟨804222,365997,2292566,109157,⟨761339,11117,2682173,16289941642517753246170⟩,⟨12098459775511055300040727,282613348,(Aster71.Swell.mesh18 121999 3 2 112667815 22467447 [8825889,4736719,2590784])⟩⟩,
 ⟨1424196,675079,3709610,206676,⟨1361829,19653,2810075,178527646280309931157092⟩,⟨137998277883832147640108146,517515367,[(225027,214726445),(450053,299023908),(675079,402732354)]⟩⟩,
 ⟨1496946,739345,3500658,231287,⟨1447013,20589,2954753,243906821045417266252602⟩,⟨186051570527580522609042580,562537629,[(246449,222777996),(492897,318871349),(739345,434781793)]⟩⟩,
 ⟨876939,438463,1815749,130237,⟨855006,11831,3123446,30444925215213241907105⟩,⟨22279968961615593032262510,331566895,[(146155,126426431),(292309,185247169),(438463,255058609)]⟩⟩]
private theorem nsG6:Fund 16 8 0 81063318089 0 2112384 3123446 naP3:=
 ready_sound (zs:=nAE2) (by rw [←YClip18.readyRush18_eq]; exact Kq)
private def nAE3:List Window:=[
 ⟨994211,406862,3186585,126082,⟨895800,13338,2158276,27638200875010553958899⟩,⟨21377749523862976571723370,318888767,(Aster71.Swell.mesh18 154995 4 2 137938644 17009265 [8332480,5346602,3320681,2099535])⟩⟩,
 ⟨1062862,444415,3383070,132370,⟨972102,14537,2293295,38742125267357749202791⟩,⟨28610489310927517884027678,347301067,(Aster71.Swell.mesh18 45581 2 2 143696190 5614600 [3665068,3077765,2468441,1927309,1483533,1142300,881534,689294,542081,434338])⟩⟩,
 ⟨1020588,432077,3264030,129028,⟨936144,13703,2372165,34301633642784400400402⟩,⟨26362165848538466182586373,338239191,(Aster71.Swell.mesh18 96017 2 2 145701558 24439523 [10507652,6043423,3458156])⟩⟩,
 ⟨875725,377625,2711569,111313,⟨812419,11947,2470485,19684050884981841426766⟩,⟨14917623598833154585790293,294226391,(Aster71.Swell.mesh18 125875 3 2 124215819 21846540 [9176697,5179776,2928446])⟩⟩,
 ⟨1317836,581048,3965330,172932,⟨1229595,17761,2571826,107721491626206836453053⟩,⟨80835844649826716655518020,451838336,(Aster71.Swell.mesh18 645609 5 1 186380756 34385801 [14090526,7805948,4356833])⟩⟩,
 ⟨736864,334721,2122410,99789,⟨697806,10172,2689988,11457128931239132993770⟩,⟨8501615637371897380058554,258704878,(Aster71.Swell.mesh18 185956 5 2 103608305 20447720 [8078713,4355366,2389341])⟩⟩,
 ⟨441834,207662,1165817,63179,⟨422144,6064,2815504,1627237138984521378088⟩,⟨1250694615912095182187070,159422556,[(69221,66601190),(138441,92370727),(207663,124170318)]⟩⟩,
 ⟨1550291,765089,3673673,233132,⟨1498518,21300,2957448,280381249105959286811896⟩,⟨214003087512776737364191836,582645652,[(255029,231619481),(510059,330718907),(765089,450461413)]⟩⟩,
 ⟨1507975,753702,3227375,222395,⟨1469945,20327,3123446,266069108421911753926161⟩,⟨195580599913094906067542795,571038067,[(251235,219628666),(502469,319982470),(753703,439551832)]⟩⟩]
private theorem nsG7:Fund 16 8 1 81063318089 0 2112384 3123446 naP3:=
 ready_sound (zs:=nAE3) (by rw [←YClip18.readyRush18_eq]; exact Kq)
private def nAE4:List Window:=[
 ⟨983222,402364,3177919,125932,⟨887205,13191,2175860,26534309512692348501807⟩,⟨20173493796628714645719126,315604674,(Aster71.Swell.mesh18 208633 7 2 134672509 10365631 [5878159,4319336,3021234,2085633,1453885,1032754])⟩⟩,
 ⟨1036486,432928,3321516,132241,⟨948322,14163,2299811,35012339518667621973730⟩,⟨25846715614477962471115723,338564698,(Aster71.Swell.mesh18 155410 7 2 140543605 5445672 [3560710,2992428,2405312,1878320,1450146,1114937,863202,674797,530931,425621])⟩⟩,
 ⟨1050433,444376,3359980,131199,⟨964916,14098,2390817,38585927469186202562383⟩,⟨28693803249235975646773810,347891205,(Aster71.Swell.mesh18 230417 7 2 144987528 11745177 [6570801,4766215,3293484,2251568,1558203,1101067])⟩⟩,
 ⟨910116,393228,2843532,118989,⟨845473,12434,2483348,23116265289278580550403⟩,⟨17534616549897136725237840,306566680,(Aster71.Swell.mesh18 43692 1 2 129718479 22690629 [9556593,5406912,3060858])⟩⟩,
 ⟨942143,414783,2851086,121040,⟨879738,12684,2584185,28129977383199068261374⟩,⟨21057030951135377298851829,322740678,(Aster71.Swell.mesh18 46087 1 2 133493275 24473126 [10062091,5588481,3124531])⟩⟩,
 ⟨1368521,619776,3998422,181132,⟨1296228,18851,2698246,135730249998509971720593⟩,⟨100613391431423686885852469,479667401,(Aster71.Swell.mesh18 68864 1 2 193356337 37598682 [14976735,8122816,4471276])⟩⟩,
 ⟨1406175,659896,3752005,195706,⟨1343761,19276,2821355,166667621962450985681237⟩,⟨128023291320840530414263892,507062331,[(219965,212618492),(439931,294224266),(659897,395090516)]⟩⟩,
 ⟨1580345,777333,3796778,232454,⟨1527153,21664,2960809,300984696293220422442850⟩,⟨229411764695590193237151856,592596814,[(259111,236733538),(518223,336981021),(777333,458374353)]⟩⟩,
 ⟨893898,446840,1892879,128881,⟨871260,12044,3123446,32872322133089572856600⟩,⟨24119550103930620006235436,338349665,[(148947,129764830),(297893,189405478),(446841,260377648)]⟩⟩]
private theorem nsG8:Fund 16 8 2 81063318089 0 2112384 3123446 naP3:=
 ready_sound (zs:=nAE4) (by rw [←YClip18.readyRush18_eq]; exact Kq)
private def nAE5:List Window:=[
 ⟨424727,174790,1371436,55801,⟨385068,5726,2221649,943152913878382822308⟩,⟨701438321008316179490054,137005897,(Aster71.Swell.mesh18 107563 12 2 57496540 2167770 [1424037,1202786,970022,762646,590298,455220,354797,276149,220098,175395])⟩⟩,
 ⟨1106448,463330,3598577,144673,⟨1014647,15150,2322244,45914459422088214003317⟩,⟨33931209350903141472804449,362729357,(Aster71.Swell.mesh18 47521 2 2 151267384 5792891 [3794324,3195929,2571986,2014735,1555432,1200514,928377,726982,572532,459095])⟩⟩,
 ⟨1074933,455816,3427891,135991,⟨989783,14456,2415019,42727404697887927758533⟩,⟨31645024125873825970281245,356663031,(Aster71.Swell.mesh18 236349 7 2 148288331 12082676 [6748794,4888755,3372229,2303299,1593633,1124851])⟩⟩,
 ⟨890389,384731,2820719,114365,⟨829107,12170,2510920,21302379709258765093051⟩,⟨15657798127080315282341784,300289224,(Aster71.Swell.mesh18 199490 7 2 123336482 10349474 [5734021,4122950,2822794,1918686,1320812,929896])⟩⟩,
 ⟨904275,400156,2724197,118407,⟨847152,12224,2613910,24268753431087393791415⟩,⟨18107469073097880356909315,311097655,(Aster71.Swell.mesh18 177847 4 2 128162123 23712987 [9702785,5369188,2993674])⟩⟩,
 ⟨1379797,623420,3999460,181891,⟨1298254,18389,2706473,139773805989661037758939⟩,⟨108323012543792319206704741,483462835,[(207807,210554866),(415613,284918180),(623421,378400616)]⟩⟩,
 ⟨929565,436397,2513393,127151,⟨888655,12741,2826579,31893988594809492376734⟩,⟨24535150098164786593696640,335645227,[(145465,141241647),(290931,195024486),(436397,261609525)]⟩⟩,
 ⟨1045369,510254,2543064,148162,⟨1009299,14264,2963709,56767102278391198628687⟩,⟨43053803169190981229688288,389465885,[(170085,156553583),(340169,221999390),(510255,301467001)]⟩⟩,
 ⟨1007086,503523,2157260,139371,⟨981455,13562,3123446,53001199992704837734600⟩,⟨38949590475715540506433562,381529376,[(167841,146747110),(335683,213783608),(503523,293659453)]⟩⟩]
private theorem nsG9:Fund 16 8 3 81063318089 0 2112384 3123446 naP3:=
 ready_sound (zs:=nAE5) (by rw [←YClip18.readyRush18_eq]; exact Kq)
private def nAE6:List Window:=[
 ⟨994080,409587,3216427,135276,⟨904543,13423,2261726,28606156402557519638794⟩,⟨20617444704654318062494321,321051997,(Aster71.Swell.pairs18 40 13003 133415768 379400 13002 0 3 1101030 0x8a77d603762b5d8254b68a90f559cf4229170a587c4cbe3092c8c6c6715ced2fb0995a12b60f1db8883ee6c1c96d659d0221f7f517b06e82976f20ca6f3de2016b90d4a056bb7ab4726c22f33e8529cfb9a9d6fcbfde430e6bb9cd5558778d5ee4fdc026)⟩⟩,
 ⟨1120480,468585,3695478,148613,⟨1029145,15329,2343233,48374462037571403151944⟩,⟨35287585637546144481526078,367351411,(Aster71.Swell.mesh18 115091 7 2 153204500 2628551 [1934641,1776994,1585905,1384734,1186999,1004885,846444,708138,594839,497837,420920,355372,301189,259124,220900,192604])⟩⟩,
 ⟨962229,409354,3080451,123473,⟨887870,12972,2434617,27726882961715478584055⟩,⟨20520379635908921484794882,320321375,(Aster71.Swell.mesh18 60645 2 2 133153776 10852764 [6060982,4391185,3027656,2069216,1429335,1011854])⟩⟩,
 ⟨817934,353392,2626979,105204,⟨762314,11178,2522069,15203517136632860915838⟩,⟨11186108940131438160512122,276164226,(Aster71.Swell.mesh18 157063 6 2 114039232 9443689 [5251871,3788535,2603244,1773576,1222209,863135])⟩⟩,
 ⟨866080,381927,2627791,112597,⟨811520,11680,2622510,20315110736429859160947⟩,⟨15115183793186840209506590,297186430,(Aster71.Swell.mesh18 127309 3 2 122945887 22529714 [9266107,5146133,2877950])⟩⟩,
 ⟨770703,347332,2280185,99371,⟨725267,10249,2714392,13558070840706197325661⟩,⟨10511908770301202951035016,269869111,[(115777,118336496),(231555,159487416),(347333,211379052)]⟩⟩,
 ⟨972588,455405,2653720,129654,⟨929782,13307,2831649,38063925931109252831626⟩,⟨29235180509799218436589931,350559202,[(151801,148042417),(303603,203981083),(455405,273344915)]⟩⟩,
 ⟨1470056,714114,3628822,198342,⟨1418627,19999,2966455,219996889854299315764458⟩,⟨166485697996979748155651375,545737609,[(238039,220632478),(476077,311756935),(714115,422685118)]⟩⟩,
 ⟨1572448,786029,3421370,208468,⟨1532221,21164,3123446,314971650814327129314265⟩,⟨231911875179833099410537428,596144652,[(262009,230240590),(524019,334510449),(786029,458983767)]⟩⟩]
private theorem nsH0:Fund 16 8 4 81063318089 0 2112384 3123446 naP3:=
 ready_sound (zs:=nAE6) (by rw [←YClip18.readyRush18_eq]; exact Kq)
private def nAE7:List Window:=[
 ⟨971962,396265,3153794,149999,⟨877692,12989,2193463,25241122199692714351289⟩,⟨19089115738737843731646852,311077725,(Aster71.Swell.mesh18 469647 8 1 133189525 10165179 [5777152,4254781,2980835,2061481,1438788,1023884])⟩⟩,
 ⟨396732,164545,1290856,58052,⟨362441,5384,2297908,740771858217283787669⟩,⟨546503864052735850181571,128960140,(Aster71.Swell.mesh18 42191 5 2 54061268 2043195 [1342064,1132462,914545,716523,555312,428946,332840,261426,205155,164871])⟩⟩,
 ⟨1099649,460832,3627779,153205,⟨1006645,14631,2369652,45285203108779060575720⟩,⟨33855866381993302188871549,362183692,(Aster71.Swell.mesh18 102407 3 2 153484188 11930441 [6748191,4946635,3451808,2378417,1654676,1176772])⟩⟩,
 ⟨923135,392834,2970478,123378,⟨853527,12451,2458187,23614739240791024781577⟩,⟨17419546898655840286623888,307520568,(Aster71.Swell.mesh18 145494 5 2 128070595 10390850 [5810884,4214043,2909834,1988229,1377170,973283])⟩⟩,
 ⟨824590,355648,2672244,107817,⟨764154,10917,2533609,15679388880533516987379⟩,⟨11863269079151613822211573,278952534,(Aster71.Swell.mesh18 197582 5 2 119357239 20203215 [8649779,4955547,2831281])⟩⟩,
 ⟨904608,398062,2772670,116845,⟨847937,12181,2631207,24118240214179643051677⟩,⟨17924676306348607678998117,310062123,(Aster71.Swell.mesh18 44229 1 2 128867457 23362453 [9661661,5389994,3022490])⟩⟩,
 ⟨794498,357047,2374506,99151,⟨747825,10546,2722284,15249852549669132066137⟩,⟨11802007362036367090967148,277711653,[(119015,122265174),(238031,164399842),(357047,217627863)]⟩⟩,
 ⟨522208,242786,1442216,65984,⟨498926,7113,2837024,3121610176540109901761⟩,⟨2386681671236160057869368,187145903,[(80929,79521342),(161857,109172592),(242787,146040841)]⟩⟩,
 ⟨1488827,724469,3713393,187005,⟨1437278,20268,2969148,232471897438005900949827⟩,⟨176325775685277554665217794,553987008,[(241489,224452866),(482979,316709005),(724469,429128873)]⟩⟩,
 ⟨859420,429698,1890180,106011,⟨837381,11564,3123446,28127122833477325056556⟩,⟨20741418091825543088363248,326102196,[(143233,126287757),(286465,183151763),(429699,251118529)]⟩⟩]
private theorem nsH1:Fund 16 8 5 81063318089 0 2112384 3123446 naP3:=
 ready_sound (zs:=nAE7) (by rw [←YClip18.readyRush18_eq]; exact Kq)
private def nAE8:List Window:=[
 ⟨854669,351253,2684702,165733,⟨770382,11460,2164268,15232351808736769015758⟩,⟨11896295719928796204414950,274782806,(Aster71.Swell.mesh18 39028 1 2 119528888 19704140 [8543036,4945282,2844101])⟩⟩,
 ⟨885914,369296,2874089,149199,⟨810665,12055,2311208,18652896269100136784516⟩,⟨13608615533900016137896714,289244534,(Aster71.Swell.mesh18 51831 4 2 120001614 2086340 [1533380,1406599,1253802,1093423,935862,791760,664287,557586,466164,391019,328239,279171,236492,202049,172605,150862])⟩⟩,
 ⟨931166,391670,3052051,145906,⟨853904,12414,2386270,23532013334130577711428⟩,⟨17553509241448609569309997,307550524,(Aster71.Swell.mesh18 203088 7 2 129747553 10195219 [5749845,4204980,2924654,2012812,1398482,991229])⟩⟩,
 ⟨977476,415958,3173418,133736,⟨904593,13181,2469859,29758572013625324094071⟩,⟨21947644389905207636647126,325890927,(Aster71.Swell.mesh18 92435 3 2 136186248 10955742 [6140806,4462301,3088711,2114362,1463761,1037554])⟩⟩,
 ⟨1021424,440294,3316465,134751,⟨947365,13517,2545343,36962413613410576113907⟩,⟨27899774515034612863909513,345425255,(Aster71.Swell.mesh18 97843 2 2 147938411 24985574 [10707018,6141904,3508084])⟩⟩,
 ⟨894393,391760,2768757,108528,⟨838387,12007,2639708,22875614604828092803543⟩,⟨16950671277364442358705795,305527411,(Aster71.Swell.mesh18 435289 5 1 127714312 22848514 [9514115,5335558,3002480])⟩⟩,
 ⟨762214,341743,2293861,89667,⟨717637,10103,2729762,12878216540367614580485⟩,⟨9946521944018043676828699,266008970,[(113915,117455411),(227829,157668411),(341743,208534848)]⟩⟩,
 ⟨866875,403430,2423027,100903,⟨828629,11814,2841615,23781044091101676703349⟩,⟨18216505883816279881298463,311235214,[(134477,132647098),(268953,181773378),(403431,242940721)]⟩⟩,
 ⟨1539180,748253,3881910,171904,⟨1485927,20940,2971427,265223566480216122038049⟩,⟨201251071279311248567339500,572632559,[(249417,232795121),(498835,327784475),(748253,443711994)]⟩⟩,
 ⟨984951,492421,2187106,105379,⟨959654,13251,3123446,48531507715378172936809⟩,⟨35827703348751753706304706,373917503,[(164141,145171826),(328281,210191352),(492421,287993635)]⟩⟩]
private theorem nsH2:Fund 16 8 6 81063318089 0 2112384 3123446 naP3:=
 ready_sound (zs:=nAE8) (by rw [←YClip18.readyRush18_eq]; exact Kq)
private def nAE9:List Window:=[
 ⟨495562,207827,1570982,93153,⟨453799,6759,2314431,1849411877419636265754⟩,⟨1424597565087521339649740,162380853,(Aster71.Swell.mesh18 230919 5 1 70187407 11739049 [5055156,2910320,1667494])⟩⟩,
 ⟨750393,317328,2427264,138323,⟨689235,10029,2399843,10055944905016154114705⟩,⟨7486446041004143283427902,248777506,(Aster71.Swell.mesh18 94023 4 2 104114020 8340292 [4680382,3405378,2357829,1617109,1120451,793424])⟩⟩,
 ⟨823686,351470,2675679,139087,⟨762981,11109,2480865,15115549620639514632401⟩,⟨11150863756422880613998839,275356144,(Aster71.Swell.mesh18 130174 5 2 114911493 9270132 [5192302,3771039,2607533,1783550,1236568,874395])⟩⟩,
 ⟨800128,344783,2595709,109820,⟨742648,10583,2555665,13937419755832177328691⟩,⟨10493254183789287448595359,270487593,(Aster71.Swell.mesh18 191546 5 2 115825614 19568548 [8385005,4808491,2748324])⟩⟩,
 ⟨958234,420344,2999190,111447,⟨898896,12876,2646446,30276593474007990735206⟩,⟨22482710565165266367986610,328093366,(Aster71.Swell.mesh18 467049 5 1 137583391 24426871 [10211102,5743647,3238629])⟩⟩,
 ⟨1043470,466519,3155649,106646,⟨982493,13808,2735033,45027865061350000017178⟩,⟨34694279540847264845037224,363359309,[(155507,160848464),(311013,215608196),(466519,284952755)]⟩⟩,
 ⟨1478341,682554,3999932,142105,⟨1411845,20052,2844038,198016897721207148035605⟩,⟨149721412622022058212463356,525574263,[(227519,222634286),(455037,306260307),(682555,410081510)]⟩⟩,
 ⟨728225,347728,1855150,63460,⟨701457,9809,2973014,12811403107343499688990⟩,⟨9597297672347979778100770,266562727,[(115909,109403498),(231819,153180790),(347729,206825854)]⟩⟩,
 ⟨1612991,806036,3612030,124051,⟨1571413,21692,3123446,348803574978414544812452⟩,⟨257684334190222459509892651,612385459,[(268679,238319672),(537357,344526967),(806037,471751160)]⟩⟩]
private theorem nsH3:Fund 16 8 7 81063318089 0 2112384 3123446 naP3:=
 ready_sound (zs:=nAE9) (by rw [←YClip18.readyRush18_eq]; exact Kq)
private def nAF0:List Window:=[
 ⟨801819,329454,2358282,164687,⟨725829,10731,2218098,11933702858392083067070⟩,⟨9490209534932950275376983,256310543,[(109819,117104087),(219637,154858960),(329455,203182371)]⟩⟩,
 ⟨447799,190071,1375723,94966,⟨410668,5982,2382061,1279854310724361204244⟩,⟨946635790540548059944185,148319673,(Aster71.Swell.mesh18 42238 3 2 60708863 5131807 [2838771,2035838,1392434,945547,649198,457966])⟩⟩,
 ⟨796714,341273,2566756,158961,⟨738331,10748,2485741,13342323108840436627831⟩,⟨9843079024498511166328875,267133461,(Aster71.Swell.mesh18 176956 7 2 110875372 9058152 [5056790,3659708,2524093,1721864,1191742,840633])⟩⟩,
 ⟨413637,178456,1335624,75257,⟨383966,5461,2561848,998541210078172492139⟩,⟨751125081921256059485137,139959382,(Aster71.Swell.mesh18 99142 5 2 59784181 10153757 [4340958,2483381,1418460])⟩⟩,
 ⟨1049126,458886,3306011,47307,⟨984090,14078,2649264,43284621914885023618233⟩,⟨32098654060589051789829838,358458941,(Aster71.Swell.mesh18 152962 3 2 150895829 26555107 [11151050,6292895,3556976])⟩⟩,
 ⟨1072617,479526,3260614,59567,⟨1010112,14197,2736589,50292707711408867361010⟩,⟨38772035066808150307605477,373648296,[(159843,165655856),(319685,221856503),(479527,293074890)]⟩⟩,
 ⟨1116238,516711,3159786,27784,⟨1066541,15167,2844986,64730434252933339918909⟩,⟨49448607127346880022901132,399147385,[(172237,171086274),(344475,233671534),(516711,311790471)]⟩⟩,
 ⟨1063395,506308,2721300,45398,⟨1023973,14302,2973453,57915402412958507300910⟩,⟨43314815062550259692672776,388310988,[(168769,159747318),(337539,223354707),(506309,301379662)]⟩⟩,
 ⟨1014948,507434,2273451,41868,⟨988888,13655,3123446,54739709011339703589362⟩,⟨40454680220102594724839420,385516576,[(169145,150016036),(338289,216883121),(507435,296979454)]⟩⟩]
private theorem nsH4:Fund 16 8 8 81063318089 0 2112384 3123446 naP3:=
 ready_sound (zs:=nAF0) (by rw [←YClip18.readyRush18_eq]; exact Kq)
theorem nm5f(g:ℕ)(hg:g≤8):Strong 16 8 g 81200000000000000 3123446:=by
 have ok:Lane18.Allowed 16 8 naP3:=by
  refine⟨by decide,by decide,by decide,by decide,218,3689386,180400,?_⟩
  constructor<;>decide+kernel
 have grant:Grant18 16 8 81200000000000000 81063318089 0:=by
  constructor<;>decide+kernel
 have covered:Fund 16 8 g 81063318089 0 2112384 3123446 naP3:=by
  interval_cases g
  · exact nsG6
  · exact nsG7
  · exact nsG8
  · exact nsG9
  · exact nsH0
  · exact nsH1
  · exact nsH2
  · exact nsH3
  · exact nsH4
 have pay:Supply 16 8 g 81200000000000000 3123446 naP3 0:=⟨ok,81063318089,grant,covered⟩
 exact⟨naP3,0,pay,by decide,by decide,by decide,by decide,by decide,.inr (by decide)⟩
end Aster71.Swell.YClip18
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 35000000
set_option maxRecDepth 65000
namespace Aster71.Swell.TallLane18
private def net7:List YClip18.Window:=[
 ⟨728557,307066,3603764,0,⟨672528,9753,2457091,8990070539128352821160⟩,⟨8023433992252243839640229,452087053,(Aster71.Swell.mesh18 105657 8 1 78185472 3485093 [2222352,1825927,1430761,1091783,825116,625575,476106,368522,288539,228973,184089,149835,123365,577108,270704,4183,3671,3265,2939,2673,2459,3350,1056,2002,1896,1805,1727,1659])⟩⟩,
 ⟨869550,367150,3999810,0,⟨798838,11321,2467258,18344598877978557801020⟩,⟨16351197818764920570053018,539882326,(Aster71.Swell.mesh18 101986 5 1 91084626 7192291 [4046516,2952118,2051862,1408839,979588,695119,505156,376849,284854,724090,661892,6933,6784,3733,4121,3595,3182,3927,1518,2379,2202])⟩⟩,
 ⟨725950,307808,3332909,0,⟨668339,9484,2485372,9019476211582824006731⟩,⟨8036047282257320525217499,452547199,(Aster71.Swell.mesh18 205205 12 1 76110639 6049662 [3398495,2474287,1717576,1177675,818236,581246,420603,314568,237465,609379,545716,5925,5987,3092,4670,2088,2820,3621,1258,3227,936])⟩⟩,
 ⟨699511,297097,3510284,0,⟨645476,9157,2509055,7838301317760328474777⟩,⟨7128447597624124890446735,437845640,(Aster71.Swell.mesh18 187640 9 1 77695983 8774052 [4430295,2922148,1857719,1193592,790472,542147,384539,1337116,128068,8291,6559,5341,4456,3800,3304,2920])⟩⟩,
 ⟨686512,293747,3364416,0,⟨635759,9041,2538656,7424869862411942324765⟩,⟨6826322765986298657617141,432525499,(Aster71.Swell.mesh18 130554 5 1 77488114 13581073 [5705741,3224607,1825380,1084818,684888,1597987,300022,10736,6929,7281,4985,4118])⟩⟩,
 ⟨671781,290319,3200774,0,⟨625196,8919,2579336,7002727863769007488346⟩,⟨6413126814485758982694532,427030932,(Aster71.Swell.mesh18 206449 8 1 75246835 13637327 [5632007,3141400,1762643,1042866,654718,1521291,288594,9921,7419,5776,4653,3864])⟩⟩,
 ⟨646586,282266,3011312,0,⟨605217,8658,2628466,6194606408495616729098⟩,⟨5646183628995595809511475,414819796,(Aster71.Swell.mesh18 100361 4 1 72053133 13441135 [5467496,3015767,1677970,988731,619014,1431025,274544,9124,6846,6426,3257,3610])⟩⟩,
 ⟨831088,366375,3779290,0,⟨776904,10877,2673779,17400490470274891174788⟩,⟨16082542204399964665215304,538386048,(Aster71.Swell.mesh18 122125 3 1 95604707 25915941 [8335339,3916223,1981630,2067394,1441293,18804,13757,8010,6831])⟩⟩,
 ⟨790391,355062,3360464,0,⟨745027,10494,2739750,14985302819356578645059⟩,⟨13762536632904977937837023,520658294,(Aster71.Swell.mesh18 118354 3 1 89406458 25862474 [7911152,3608109,1797304,1852501,1288681,15568,11636,6547,5778])⟩⟩,
 ⟨743861,341200,2997740,0,⟨707913,10037,2814932,12453165890203955551636⟩,⟨11736213371639331062785904,499486811,(Aster71.Swell.mesh18 50548 1 1 90564652 39689031 [8016462,2994708,3103812,441081,15252,9766])⟩⟩,
 ⟨625705,292402,2300087,0,⟨597198,8296,2902717,6588186805953658290779⟩,⟨6135230548120049575926905,427342388,(Aster71.Swell.mesh18 173275 4 1 74842919 34909035 [6495187,2352692,2671703,65535,11384,7396])⟩⟩,
 ⟨718576,351626,2372177,0,⟨696335,9828,3002942,12855609871654339643978⟩,⟨12863838824202616767073750,512465156,(Aster71.Swell.mesh18 78139 1 1 105940901 73802525 [7259137,2809647,22662])⟩⟩,
 ⟨1250166,648228,3314069,0,⟨1223477,17124,3123446,135958247750853074824213⟩,⟨136478339772409995887852714,941311848,(Aster71.Swell.mesh18 432152 3 1 185895377 140094032 [11216289,3341645,26923])⟩⟩]
private theorem ok_16:BMSmall18.ready 16 8 0 88998729605 3123446 ⟨8,28,6,1,2,88258⟩ 2450001 net7=true:=by
 rw [←BMSmall18.readyRush18_eq]
 decide+kernel
private theorem nu1R:net7.all (fun x=>decide (x.trim=0))=true:=by
 decide+kernel
theorem nns6(g:ℕ):BMSmall18.Fund 16 8 g 88998729605 2450001 3123446 ⟨8,28,6,1,2,88258⟩:=
 BMSmall18.ready_sound (BMSmall18.ready_zero ok_16 nu1R)
private def ng5Z:List Window:=[
 ⟨441917,180139,2102168,55757,49275,90069,98550,⟨397627,5957,2127963,1031139280563568151111⟩,⟨907285772436405405419322,264931803,(Aster71.Swell.pairs18 46 5003 45514341 824141 5003 897 2 1205726 0x10b5cdb6bd1c2cc5ec0353b39a27fde39aa48297c8fed24941ff697f50e76553d36ac3cf4dafcb13a3f8aae082913cceed1d84049f9225a2aa526c4f1629b1169f78a790e6af1cc4b6ffd52ae22e2dd86b5f84eeb99f18c0e494ed7391ff49cb10b846fb30a087286eff7a5298416cd5d5482a5)⟩⟩,
 ⟨436375,177881,2142038,54328,48643,88940,97286,⟨393662,5887,2160577,986252840546484381531⟩,⟨876760518516175294687864,261828291,(Aster71.Swell.mesh18 168317 22 1 46015839 1985200 [1273994,1052487,828977,637408,483676,367730,280838,219231,171383,136305,109805,88542,74856,61575,430395,17393,3643,2335,2149,1996,797,2840,1681,1609,473,2569,1449,1411])⟩⟩,
 ⟨432120,175744,2089138,54526,48189,87872,96378,⟨391699,5831,2217375,955956781757824741347⟩,⟨844554293581977965353168,258577077,(Aster71.Swell.mesh18 126926 13 1 45620357 3289045 [1894346,1414321,1002677,702549,493315,355101,258386,195058,147316,116514,361938,250921,4511,1906,3699,1286,3220,908,2920,665,2721])⟩⟩,
 ⟨462567,194193,2187614,60414,52879,97096,105758,⟨423465,6397,2278621,1350936317687182475919⟩,⟨1204261753664524400439694,285321200,(Aster71.Swell.mesh18 21577 2 1 48979254 3741589 [2123497,1563174,1093524,757762,527769,377487,273518,205695,155031,122286,409659,232532,2352,4037,1543,3424,1066,3049,767,2807,571])⟩⟩,
 ⟨562924,234409,2678875,70260,63874,117204,127748,⟨513619,7520,2319736,2940554256927048096820⟩,⟨2616482064812348777004906,344793509,(Aster71.Swell.mesh18 246746 15 1 60470730 7014553 [3508618,2293854,1449555,926396,611550,417562,297462,624003,504727,5018,5960,4037,3423,1893,3694,2355])⟩⟩,
 ⟨536859,232131,2441425,73891,63987,116065,127974,⟨495067,7378,2379996,2664926948823145271329⟩,⟨2404044002604565802939112,340727582,(Aster71.Swell.mesh18 146609 9 1 57434303 7228798 [3508552,2234404,1381031,870060,568699,386646,272627,610820,419361,5296,4281,3567,3049,2666,2376,2151])⟩⟩,
 ⟨635870,274361,2830174,86578,74366,137180,148732,⟨589904,8746,2450000,5268707069991318911988⟩,⟨4717115481113205289974853,402496833,(Aster71.Swell.mesh18 121938 5 1 69084583 13225396 [5304637,2895968,1601342,938311,587617,942155,671938,7960,4934,5802,2782,4313])⟩⟩]
theorem ng58:Fund 16 8 0 4 88998729605 2112384 2450000 ⟨8,28,6,1,2,88258⟩:=
 via18 (xs:=ng5Z) [12226568,19688,3938,812,162,813,32] (by decide+kernel)
end Aster71.Swell.TallLane18
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 35000000
set_option maxRecDepth 65000
namespace Aster71.Swell.TwinLane18
open Contact
theorem njy8 (g : ℕ) (hg : g≤8) : Covered 16 8 g 89192000000000000 3123446 := by
  let start (k : ℕ) : ℕ :=
    match k with
    | 2 => 2123756
    | 3 => 2128439
    | 4 => 2136830
    | 5 => 2133397
    | _ => 2112384
  refine ⟨89135411516654452,88998729605,2450000,start g,⟨8,28,6,1,2,88258⟩,by decide +kernel,?_,?_,?_,?_,TallLane18.nns6 g,rfl,rfl,rfl,rfl⟩
  · refine ⟨by decide,by decide,by decide,by decide,373,6312950,98400,?_⟩
    constructor <;> decide +kernel
  · constructor <;> decide +kernel
  · interval_cases g
    · left; rfl
    · left; rfl
    · right
      intro r hr hh
      interval_cases r
      · exact nCN8
      · exact nCN9
      · exact nCO0
    · right
      intro r hr hh
      interval_cases r
      · exact nCO1
      · exact nCO2
      · exact nCO3
    · right
      intro r hr hh
      interval_cases r
      · exact nCO4
      · exact nCO5
      · exact nCO6
    · right
      intro r hr hh
      interval_cases r
      · exact nCO7
      · exact nCO8
      · exact nCO9
    · left; rfl
    · left; rfl
    · left; rfl
  · interval_cases g
    · exact TallLane18.ng58
    · exact TallLane18.ng59
    · exact TallLane18.ng6a
    · exact TallLane18.ng6b
    · exact TallLane18.ng6c
    · exact TallLane18.ng6d
    · exact TallLane18.ng6e
    · exact TallLane18.ng6f
    · exact TallLane18.ng6g
end Aster71.Swell.TwinLane18
namespace Aster71.Swell.FluxTall18
open Contact
theorem nB44 : Bound18 16 8 89192 :=
  TwinLane18.tall_bound (q₁:=81200) (by decide) high16_8 YClip18.nm5f DirectDone18.npB3
    (by decide) (by decide) (by decide) TwinLane18.njy8
end Aster71.Swell.FluxTall18
namespace Aster71.Swell.FluxTwin18
open Contact
def prices : List (ℕ × ℕ × ℕ) := [(16,8,89192)]
theorem settled : Settled18 prices := naa1 FluxTall18.nB44 nae2
theorem length : prices.length = 1 := by decide +kernel
theorem unique : (prices.map fun p => (p.1,p.2.1)).Nodup := by decide +kernel
end Aster71.Swell.FluxTwin18
end
