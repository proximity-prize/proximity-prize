-- Adapted for 71.19 from iwantaname21, PR 1027 (FundTax103a).
import ProximityPrize.SubmissionLower.FixedManyCells19
set_option autoImplicit false
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset Track19
namespace Thread19
def msb(n i e:ℕ):=if (n >>> (e+i-1))=0 then e else e+i
def flt(n:ℕ):=
 let k:=(n-1)/65535
 let e:=msb k 1 (msb k 2 (msb k 4 (msb k 8 (msb k 16 (msb k 32 0)))))
 (Glide19.ceil n (1 <<< e) <<< 6)+e
def atPoint(p:Glide19)(A:Anchor19)(E V:Extent19)
  (R:LinearBill19)(i:ℕ):=
 let b:=if i%2=0 then E.b0 else E.b1
 let u:=if i/2%2=0 then E.u0 else E.u1
 let x:=if i/4%2=0 then V.b0 else V.b1
 let y:=if i/8%2=0 then V.u0 else V.u1
 let n:=(R.eval b u x y).toNat
 let d:=720*n
 let k:=netM18 p.v b u p.s x y
 let c:=netM18 p.v b u p.s A.r A.w
 let h:=netH18 p.v b u p.s
 let z:=netM18 p.v b u p.s 144503 63003+(p.base+p.grad*(n/naa8))
 let l:=144500/(A.r+V.b0)+1
 let B:=base19 h k c z d p.f l
 let P:=premI h z (k+c) l
 let a:=if B=0 then P else min P (Glide19.ceil (P^2*(c*p.f+d)) (4*B*d))
 Glide19.ceil (p.f*a) d
def restore(G:Track19)(A:Anchor19)(H:Drift19)(E V:Extent19)
  (m i code c:ℕ)(wide:Bool):=
 let w:=(c >>> 8) <<< 44
 let p:=if code=0 then
   if wide then Glide19.decode E V 5440 117 5821000000 354069 w
   else Glide19.decode E V 7320 185 2370000000 354069 w
  else Glide19.solar E V ((code <<< 3)+(w <<< 9)) false
 let L:=if m=0 then G.low A H E i else if m=1 then Track19.flat E i else lowH H E i
 let M:=if m=0 then G.high A H E i else if m=1 then L else highH H E
 let a:=atPoint p A E V L (c%16)
 let b:=if m=1 then a else atPoint p A E V M ((c >>> 4)%16)
 flt (max a b)+(flt b <<< 22)+w
def unwind(G:Track19)(A:Anchor19)(H:Drift19)
  (E V:Extent19)(m z:ℕ):=
 let code:=(z >>> 3)%64
 let W:=if m=0 then (width H).window E V else V
 let left:=restore G A H E W m (z%8) code ((z >>> 9)%16777216) false
 let right:=if code=0 then restore G A H E W m (z%8) code (z >>> 33) true else 0
 z%512+(left <<< 9)+(right <<< 69)
def parse(G:Track19)(A:Anchor19)(H:Drift19)(V:Extent19)(m:ℕ):
  ℕ→Extent19→ℕ→Grade19×ℕ
 | 0,_,_=>(.skip,0)
 | d+1,E,n=>
  let head:=n%4
  let rest:=n >>> 2
  if head=0 then (.skip,rest)
  else if head=3 then
   let z:=if (rest >>> 3)%64=0 then 57 else 33
   (.pay (unwind G A H E V m (rest%(1 <<< z))),rest >>> z)
  else
   let w:=head==2
   let l:=parse G A H V m d (E.chop w false) rest
   let r:=parse G A H V m d (E.chop w true) l.2
   (.fork w l.1 r.1,r.2)
def grade(G:Track19)(A:Anchor19)(H:Drift19)(W:Field19)(m n:ℕ):=
 let E:=if m=0 then W.E else if m=1 then naD1 else whole H
 (parse G A H W.V m 20 E n).1
end Thread19
end Aster71.Layers
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset Track19
namespace Field19
variable{Fx Fy:Field19}{j g B U:ℕ}
def left(Fx:Field19)(n:ℕ):Field19:=
 let k:=n/4
 if n%4=0 then {Fx with V:={Fx.V with b1:=k}} else
 if n%4=1 then {Fx with V:={Fx.V with u1:=k}} else
 if n%4=2 then {Fx with E:={Fx.E with b1:=k}} else
 {Fx with E:={Fx.E with u1:=k}}
def right(Fx:Field19)(n:ℕ):Field19:=
 let k:=n/4+1
 if n%4=0 then {Fx with V:={Fx.V with b0:=k}} else
 if n%4=1 then {Fx with V:={Fx.V with u0:=k}} else
 if n%4=2 then {Fx with E:={Fx.E with b0:=k}} else
 {Fx with E:={Fx.E with u0:=k}}
theorem contains.split(n:ℕ)(h:Fx.contains j g B U):
  (Fx.left n).contains j g B U∨(Fx.right n).contains j g B U:=by
 unfold contains Extent19.has at *
 unfold left right
 dsimp only
 split_ifs<;>dsimp only<;>omega
end Field19
inductive Road19
 | stop
 | ticket (Fy:Field19) (G:Track19) (F:Anchor19) (p l r:ℕ)
 | fork (n:ℕ) (s t:Road19)
 | divide (m:ℕ) (s t:Road19)
namespace Road19
abbrev Keys:=List (Anchor19×ℕ)
def yes(L:Keys)(m:ℕ):=L.filter (fun x=>m.testBit x.2)
def no(L:Keys)(m:ℕ):=L.filter (fun x=> !(m.testBit x.2))
def check(H:Drift19)(L:Keys)(Fx:Field19):Road19→Bool
 | .stop=>L.all fun p=>decide (Fx.irrelevant p.1 H)
 | .ticket Fy G F p l r=>
   decide (G.tile F H Fy.V Fy.E (l != 0) (Thread19.grade G F H Fy 0 p) (Thread19.grade G F H Fy 1 l) (Thread19.grade G F H Fy 2 r)) &&
   L.all fun x=>decide (Fx.irrelevant x.1 H ∨
    ((Fx.restrict x.1 H).within Fy∧G.pools x.1 F))
 | .fork n s t=>check H L (Fx.left n) s && check H L (Fx.right n) t
 | .divide n s t=>check H (yes L n) Fx s && check H (no L n) Fx t
universe v
def rules(H:Drift19)(L:Keys)(Fx:Field19):Prop:=
 ∀{α:Type v} {j g:ℕ} {t:ℚ} {D K S:Finset α}
  {b u:α→ℕ}{m:α→ℚ}{see:α→Bool}{wide:Bool}{A:Anchor19}{k:ℕ},
  (A,k)∈L→ ShiftMix19 j g t D K S b u m see→ A.covers wide D K b u m see →
  assigned H K b u m →
  Fx.contains j g (j+(∑i∈K,b i)+∑i∈S,b i) (g+(∑i∈K,u i)+∑i∈S,u i) →
  na6t wide j g t D K S b u m see
variable{H:Drift19}{L:Keys}{Fx:Field19}{R:Road19}
theorem rules.fork(n:ℕ)(hs:rules.{v} H L (Fx.left n))(ht:rules.{v} H L (Fx.right n)):
  rules.{v} H L Fx:=by
 intro α j g t D K S b u m see wide A k hk h hf hh hx
 exact(hx.split n).elim (hs hk h hf hh) (ht hk h hf hh)
theorem rules.divide(n:ℕ)(hs:rules.{v} H (yes L n) Fx)(ht:rules.{v} H (no L n) Fx):
  rules.{v} H L Fx:=by
 intro α j g t D K S b u m see wide A k hk h hf hh hx
 by_cases hn:n.testBit k=true
 · exact hs (List.mem_filter.mpr ⟨hk,hn⟩) h hf hh hx
 exact ht (List.mem_filter.mpr ⟨hk,by simpa using hn⟩) h hf hh hx
theorem check.sound(hc:check H L Fx R=true):rules.{v} H L Fx:=by
 induction R generalizing L Fx with
 | stop=>
  intro α j g t D K S b u m see wide A k hk h hf hh hx
  simp only[check,List.all_eq_true,decide_eq_true_eq] at hc
  exact(((Field19.real h hf hh).live hx).1 (hc _ hk)).elim
 | ticket Fy G F p l r=>
  intro α j g t D K S b u m see wide A k hk h hf hh hx
  simp only[check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hc
  have ha:=(Field19.real h hf hh).live hx
  have hb:=(hc.2 _ hk).resolve_left ha.1
  have hs:=ha.2.up hb.1
  exact tile.sound hc.1 hb.2 h hf hh hs.2 hs.1
 | fork n s t ih il=>
  simp only[check,Bool.and_eq_true] at hc
  exact rules.fork n (ih hc.1) (il hc.2)
 | divide n s t ih il=>
  simp only[check,Bool.and_eq_true] at hc
  exact rules.divide n (ih hc.1) (il hc.2)
end Road19
end Aster71.Layers
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Finset Tests
namespace Gross19
def value(z k:ℚ)(n:ℕ):= ∑i∈range n,fourth (z-i*k)
def slope(z k:ℚ)(n:ℕ):= ∑i∈range n,4*(i:ℚ)*(max 0 (z-i*k))^3
variable{z k h p q:ℚ}{n:ℕ}
theorem support(z p q:ℚ)(n:ℕ):
  value z p n≤value z q n+(q-p)*slope z p n:=by
 unfold value slope
 rw[mul_sum,←sum_add_distrib]
 apply sum_le_sum
 intro i hi
 linarith only[support_fourth (le_max_left 0 (z-i*p)) (z-i*q),contact_fourth (z-i*p)]
theorem lower(z k:ℚ)(n:ℕ):
  k*slope z k n+n*fourth (z-((n-1:ℕ):ℚ)*k)≤value z k n:=by
 unfold slope value
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[sum_range_succ,sum_range_succ,Nat.cast_succ,Nat.succ_sub_one]
  cases n with
  | zero=>simp
  | succ n=>
   rw[Nat.succ_sub_one] at ih
   push_cast at ih ⊢
   have hx:=support_fourth (le_max_left 0 (z-(n+1:ℚ)*k)) (z-n*k)
   have hy:=contact_fourth (z-(n+1:ℚ)*k)
   have hp:0≤(n:ℚ)+1:=by positivity
   linarith only[ih,mul_le_mul_of_nonneg_left hx hp,congrArg (fun x:ℚ=>((n:ℚ)+1)*x) hy]
theorem lower'(z k:ℚ)(n:ℕ):k*slope z k n≤value z k n:=
 (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (fourth_pos _))).trans (lower z k n)
theorem step(z:ℚ)(n:ℕ)(hp:p≤q)(hk:k≤p):
  p*value z p n≤q*value z q n+(q-p)^2*slope z k n:=by
 have hs:slope z p n≤ slope z k n:=by
  unfold slope
  refine sum_le_sum (fun i _=> ?_)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  gcongr
 have hn:0≤q-p:=sub_nonneg.mpr hp
 by_cases hq:0≤q
 · linarith only[mul_le_mul_of_nonneg_left (support z p q n) hq,
    mul_le_mul_of_nonneg_left (lower' z p n) hn,mul_le_mul_of_nonneg_left hs (sq_nonneg (q-p))]
 have hx:value z q n≤value z p n:=by
  unfold value
  refine sum_le_sum fun i _=> ?_
  unfold fourth
  gcongr
 have hm:0≤value z p n:=sum_nonneg fun i _=>fourth_pos _
 have hs':0≤ slope z k n:=sum_nonneg (fun _ _=>by positivity)
 linarith only[mul_le_mul_of_nonpos_left hx (le_of_not_ge hq),mul_le_mul_of_nonneg_right hp hm,
  mul_nonneg (sq_nonneg (q-p)) hs']
theorem steps(z:ℚ)(n:ℕ)(k:ℚ)(hq:0≤q)(i:ℕ):
  k*value z k n≤(k+i*q)*value z (k+i*q) n+i*q^2*slope z k n:=by
 induction i with
 | zero=>simp
 | succ i ih=>
  have hi:k≤k+i*q:=le_add_of_nonneg_right (by positivity)
  have hj:=step z n (show k+i*q≤k+i*q+q by linarith only[hq]) hi
  rw[Nat.cast_succ,show k+((i:ℚ)+1)*q=k+i*q+q by ring]
  linarith only[ih,hj]
theorem mono(z:ℚ)(n:ℕ)(hp:p≤q):p*value z p n≤q*value z q n:=by
 by_contra! hx
 let gap:=p*value z p n-q*value z q n
 have hg:0<gap:=sub_pos.mpr hx
 obtain⟨i,hi⟩:=exists_nat_gt ((q-p)^2*slope z p n/gap)
 have ho:(0:ℚ)≤slope z p n:=sum_nonneg fun _ _=>by positivity
 have hi':0<(i:ℚ):=lt_of_le_of_lt (by positivity) hi
 have hh:=steps z n p (div_nonneg (sub_nonneg.mpr hp) hi'.le) i
 rw[mul_div_cancel₀ _ hi'.ne',add_sub_cancel] at hh
 have ht:=(div_lt_iff₀ hg).mp hi
 have he:(i:ℚ)*(i*((q-p)/i)^2*slope z p n)=(q-p)^2*slope z p n:=by field_simp
 dsimp only[gap] at ht
 linarith only[ht,mul_le_mul_of_nonneg_left hh hi'.le,he]
theorem monotone(h z:ℚ)(n:ℕ)(hp:p≤q):p*gross h z p n≤q*gross h z q n:=by
 unfold gross
 rw[←mul_div_assoc,←mul_div_assoc]
 exact div_le_div_of_nonneg_right (mono z n hp) (by positivity)
end Gross19
end Aster71.Layers
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3300000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers.Gross19
open Finset Tests
variable{k c d t e B A M h z:ℚ}
theorem cube_bound(a x:ℚ)(ha:0≤a)(hx:0≤x):
  27*a^2*(x-a)≤4*x^3:=by
 linarith only[mul_nonneg (sq_nonneg (2*x-3*a)) (show 0≤x+3*a by positivity)]
theorem rate(hk:0<k)(hc:0<c)(hd:0<d)(he:1≤e)
  (ht:0≤t)(hb:0≤B)(hs:4*B*d^2≤t*k^2*(16*d+27*c)):
  B*(e*d-k)≤t*e*(k+e*c)*(c+e*d):=by
 have he':0<e:=by linarith only[he]
 rcases le_total (e*d) k with h₀|h₀
 · exact(mul_nonpos_of_nonneg_of_nonpos hb (sub_nonpos.mpr h₀)).trans (by positivity)
 have hx:=cube_bound k (e*d) hk.le (by positivity)
 have hq:k^2*(16*d+27*c)*(e*d-k)≤4*d^2*e*(k+e*c)*(c+e*d):=by
  linarith only[mul_nonneg (sq_nonneg (e*d-2*k)) (show 0≤4*k*d by positivity),
   mul_le_mul_of_nonneg_left hx hc.le,show 0≤4*d^2*e*c*(k+e*c) by positivity]
 apply le_of_mul_le_mul_left _ (show 0<4*d^2 by positivity)
 linarith only[mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr h₀),
  mul_le_mul_of_nonneg_left hq ht]
theorem price(hk:0<k)(hc:0<c)(hd:0<d)(he:1≤e)
  (ha:B*(c+d)=A)(hv:(k+c)*A≤(k+e*c)*M)
  (hs:B*(e*d-k)≤t*e*(k+e*c)*(c+e*d)):
  B-e*M/(c+e*d)≤t*c*e*(e-1):=by
 have he':0<e:=by linarith only[he]
 rw[sub_le_comm,le_div_iff₀ (by positivity:0<c+e*d)]
 apply le_of_mul_le_mul_left _ (show 0<k+e*c by positivity)
 rw[←ha] at hv
 linarith only[mul_le_mul_of_nonneg_left hv he'.le,mul_le_mul_of_nonneg_left hs
  (show 0≤c*(e-1) from mul_nonneg hc.le (sub_nonneg.mpr he))]
theorem bound(hk:0<k)(hc:0<c)(hd:0<d)(hh:0<h)(ht:0≤t)(N m:ℕ)
  (hs:4*(gross h z (k+c) N/(c+d))*d^2≤t*k^2*(16*d+27*c)):
  Bound h k c z d N m (gross h z (k+c) N/(c+d)) (d*t):=by
 refine⟨by positivity,?_⟩
 intro i hi _
 have he:1≤(i:ℚ):=by exact_mod_cast hi
 have hp:=rate hk hc hd he ht (div_nonneg (gross_pos h z (k+c) N) (by positivity)) hs
 have hv:=monotone h z N (show k+c≤k+i*c by gcongr;exact le_mul_of_one_le_left hc.le he)
 have hx:=price hk hc hd he (div_mul_cancel₀ _ (by positivity:(c+d)≠0)) hv hp
 exact(bill_split hi hc hd hh k z N).trans
  (split_price hc hd he (by linarith only[mul_le_mul_of_nonneg_left hx hd.le]))
end Aster71.Layers.Gross19
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests
namespace Gross19
variable{h k c z d f n N m μ t:ℕ}
def raw(h k c z d f n:ℕ):=rawI h z (k+c) f (c*f+d) n
def sharp(h k c z d f n μ t:ℕ):Prop:=
 let b:=raw h k c z d f n
 0<h∧0<k∧0<c∧0<d∧0<f∧b+2+k*t≤μ ∧
  4*(b+1)*d^2≤t*k^2*f*(16*d+27*c*f)
instance:Decidable (sharp h k c z d f n μ t):=by unfold sharp;dsimp only;infer_instance
theorem sharp.sound(ha:sharp h k c z d f n μ t)(m:ℕ):
  Chord19 h k c z ((d:ℚ)/f) n m k μ t:=by
 obtain⟨hh,hk,hc,hd,hf,hμ,hs⟩:=ha
 have hb:=rawI_ok hh (show 0<k+c by omega) hf (show 0<c*f+d by omega) z n
 rw[add_ratio hf,Nat.cast_add] at hb
 have hx:4*((raw h k c z d f n:ℚ)+1)*d^2≤t*(k:ℚ)^2*f*(16*d+27*c*f):=by exact_mod_cast hs
 have ht:4*(gross h z (k+c) n/((c:ℚ)+d/f))*(d/(f:ℚ))^2≤t*(k:ℚ)^2*(16*(d/(f:ℚ))+27*c):=by
  apply le_trans (mul_le_mul_of_nonneg_right
   (mul_le_mul_of_nonneg_left hb.2 (by norm_num:(0:ℚ)≤4)) (sq_nonneg _))
  have hf':=Nat.cast_pos (α:=ℚ) |>.mpr hf
  unfold raw at hx
  field_simp
  linarith only[hx]
 have hz:0<(d:ℚ)/f:=by positivity
 have hx':=bound (by positivity) (by positivity) hz (by positivity) (Nat.cast_nonneg _) n m ht
 refine⟨by positivity,hz,_,hx',?_⟩
 have hy:(raw h k c z d f n:ℚ)+2+k*t≤μ:=by exact_mod_cast hμ
 unfold raw at hy
 linarith only[hy,hb.2]
def charge(h k c z d f n μ t:ℕ):=sharp h k c z d f n μ t∨naY8 h k c z d f n μ t
instance:Decidable (charge h k c z d f n μ t):=by unfold charge;infer_instance
theorem charge.sound(ha:charge h k c z d f n μ t)(m:ℕ):
  Chord19 h k c z ((d:ℚ)/f) n m k μ t:=by
 exact ha.elim (fun h=>h.sound m) (fun h=>h.sound m)
end Gross19
end Aster71.Layers
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset
namespace ShiftBill19
open OnePlan19
def hotImprint(G:ShiftBill19)(V:Extent19)(p:Glide19)(l:ℕ)
  (R:LinearBill19)(j g B U:ℕ):Prop:=
 let n:=R.eval j g B U
 let a:=G.fee.eval j g B U-G.tax*(n+1)
 let k:=netM18 p.v j g p.s B U
 let z:=netM18 p.v j g p.s 144503 63003+(p.base+p.grad*(n.toNat/naa8))
 let h:=netH18 p.v j g p.s
 0<n∧n.toNat/naa8*naa8=n.toNat∧0≤a ∧
  Gross19.charge h k (netM18 p.v j g p.s G.r G.w) z (720*n.toNat) p.f (144500/(G.r+V.b0)+1) a.toNat l
variable{G:ShiftBill19}{p:Glide19}{l:ℕ}{R:LinearBill19}{E V:Extent19}
 {j g B U:ℕ}{wide:Bool}{Q:Reach19}
instance:Decidable (G.hotImprint V p l R j g B U):=by unfold hotImprint;dsimp only;infer_instance
theorem hotImprint.sound(h:G.hotImprint V p l R j g B U)(hs:33*p.v≤p.s):
  G.Node V p l j g B U (R.eval j g B U):=by
 obtain⟨hl,hr,ht,hc⟩:=h
 have hi:=hc.sound V.b1
 rw[of_nat ht,Nat.cast_mul,of_nat hl.le,Nat.cast_ofNat,
   Nat.cast_add,naX1 hs,nag6 hs,nag6 hs,nag6 hs] at hi
 have eq:(((R.eval j g B U).toNat/naa8:ℕ):ℚ)=((R.eval j g B U):ℚ)/naa8:=by
  rw[eq_div_iff (show(naa8:ℚ)≠0 by norm_num[naa8]),←Nat.cast_mul,hr,of_nat hl.le]
 refine⟨Int.cast_pos.mpr hl,?_⟩
 unfold net
 rw[div_mul_eq_mul_div]
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,eq,Int.cast_sub,Int.cast_natCast,Int.cast_mul,Int.cast_add,Int.cast_one] at hi
 exact hi
def hotCorners(G:ShiftBill19)(E V:Extent19)(p:Glide19)(l:ℕ)(R:LinearBill19):Prop:=
 OnePlan19.vertices E (fun j g=>OnePlan19.vertices V (fun B U=>G.hotImprint V p l R j g B U))
instance:Decidable (G.hotCorners E V p l R):=by unfold hotCorners;infer_instance
theorem hotCorners.sound(h:G.hotCorners E V p l R)(he:E.has j g)(hv:V.has B U)
  (hs:33*p.v≤p.s):G.Node V p l j g B U (R.eval j g B U):=by
 obtain⟨h₁,h₂,h₃,h₄⟩:=h
 have aux {a b:ℕ} (hh:vertices V (fun B U=>G.hotImprint V p l R a b B U)):
   G.Node V p l a b B U (R.eval a b B U):=by
  obtain⟨p₀,p₁,p₂,p₃⟩:=hh
  have hd:vertices V (fun B U=>G.Node V p l a b B U (R.eval a b B U)):=
   ⟨p₀.sound hs,p₁.sound hs,p₂.sound hs,p₃.sound hs⟩
  exact hd.all (fun ha hb=>Node.other ha hb) hv
 have hd:vertices E (fun j g=>G.Node V p l j g B U (R.eval j g B U)):=
  ⟨aux h₁,aux h₂,aux h₃,aux h₄⟩
 exact hd.all (fun ha hb=>Node.axis ha hb) he
end ShiftBill19
end Aster71.Layers
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset
namespace ShiftBill19
variable{G:ShiftBill19}{V E:Extent19}{j g B U r w:ℕ}
 {R S:LinearBill19}{p:Glide19}{m:ℚ}{see wide:Bool}
def hotGlide(G:ShiftBill19)(E V:Extent19)(p:Glide19)(R S:LinearBill19):Prop:=
 let k:=netM18 p.v E.b1 E.u1 p.s V.b1 V.u1
 let y:=netM18 p.v E.b1 E.u1 p.s 144503 63003
 let a:=max (144503*20*p.v) (63003*p.s)
 let q:=p.s*p.v
 0<p.v∧33*p.v≤p.s∧0<p.f∧0<p.rate∧0<p.base ∧
  assures p.pivot p.base p.grad (p.rate*y*a) k p.f q∧p.last≤p.slope ∧
  G.hotCorners E V p p.slope R∧G.hotCorners E V p p.last S
instance:Decidable (G.hotGlide E V p R S):=by unfold hotGlide;dsimp only;infer_instance
theorem hotGlide.sound(h:G.hotGlide E V p R S)(he:E.has j g)(hv':V.has B U)
  (hmin:0<V.b0)(hb₀:G.r≤r)(hu₀:G.w≤w)
  (hlo:(R.eval j g B U:ℚ)≤ m)(hhi:m≤(S.eval j g B U:ℚ))
  (hT:naL4 j g p.s p.v p.f p.rate wide see):
  ∃μ,μ+G.tax*m≤G.fee.eval j g B U∧nav1 wide see j g B U r w m μ:=by
 let n:= ⌊m⌋₊
 let l:=R.eval j g B U
 let u:=S.eval j g B U
 have hn':m<(n:ℚ)+1:=Nat.lt_floor_add_one m
 have hd₁:=(h.2.2.2.2.2.2.2.1).sound he hv' h.2.1
 have hd₂:=(h.2.2.2.2.2.2.2.2).sound he hv' h.2.1
 have hnm:(n:ℚ)≤ m:=Nat.floor_le (hd₁.pos.le.trans hlo)
 have hlpos:0≤l:=by exact_mod_cast hd₁.pos.le
 have hupos:0≤u:=by exact_mod_cast hd₂.pos.le
 have hh₁:(l.toNat:ℚ)≤ m:=(of_nat hlpos).le.trans hlo
 have hh₂:(n:ℚ)≤(u.toNat:ℚ):=hnm.trans (hhi.trans_eq (of_nat hupos).symm)
 obtain⟨x,y,hx,hy,hadd,hnc⟩:=na0H (Nat.le_floor hh₁) (Nat.cast_le.mp hh₂)
 rw[of_nat hlpos,of_nat hupos] at hnc
 have h₀:Chord19 (naE2 p.v j g p.s) (nad6 p.v j g p.s B U)
   (nad6 p.v j g p.s G.r G.w)
   (nad6 p.v j g p.s 144503 63003+line p.base p.grad n) ((720/p.f)*n)
   (144500/(G.r+V.b0)+1) V.b1 (nad6 p.v j g p.s B U) (G.net j g B U n)
   (x*p.slope+y*p.last):=by
  refine hd₁.chord.between hd₂.chord hx hy hadd ?_ ?_ ?_ ?_ (Nat.cast_le.mpr h.2.2.2.2.2.2.1)
  · unfold line
    rw[hnc]
    dsimp only[l,u]
    linear_combination -(nad6 p.v j g p.s 144503 63003+p.base)*hadd
  · rw[hnc]
    dsimp only[l,u]
    ring
  · unfold net
    rw[hnc]
    dsimp only[l,u]
    linear_combination ((G.fee.eval j g B U:ℚ)-G.tax)*hadd
  exact mul_le_mul_of_nonneg_left (hlo.trans hhi) (by positivity)
 have hl:=Nat.cast_pos (α:=ℚ) |>.mp (show(0:ℚ)<n from hd₁.pos.trans_le
  (by rw[←of_nat hlpos];exact Nat.cast_le.mpr (Nat.le_floor hh₁)))
 refine⟨G.net j g B U n,?_,n,p.s,p.v,p.f,p.rate,line p.base p.grad n,hnm,hT,?_⟩
 · unfold net
   linarith only[mul_le_mul_of_nonneg_left hn'.le (Nat.cast_nonneg G.tax)]
 intro box l hg
 obtain⟨hv,hs,hf,hr,her,hm,_⟩:=h
 obtain⟨hb,hb',hw,hw'⟩:=hv'
 have hd:144500/(r+B)≤144500/(G.r+V.b0):=
  Nat.div_le_div_left (Nat.add_le_add hb₀ hb) (by omega)
 have hc:=h₀.forward (nad6.grow hs le_rfl le_rfl hb₀ hu₀) le_rfl
  (Nat.succ_le_succ hd) hb'
 let a:=max (144503*20*p.v) (63003*p.s)
 let q:=p.s*p.v
 have hq:0<q:=Nat.mul_pos (by omega) hv
 have h₁:144503*20*q≤a*p.s:=by
  dsimp[q,a]
  exact(show 144503*20*(p.s*p.v)=144503*20*p.v*p.s by ring).le.trans
   (Nat.mul_le_mul_right _ (le_max_left _ _))
 have h₂:63003*q≤a*p.v:=by
  rw[show 63003*q=63003*p.s*p.v by unfold q;ring]
  exact Nat.mul_le_mul_right _ (le_max_right _ _)
 have h₃:=Nat.cast_pos (α:=ℚ) |>.mpr hg.pos
 have ha:0≤(a:ℚ)/q:=by positivity
 refine⟨hl,Nat.cast_pos.mpr hf,Nat.cast_pos.mpr hr,?_,?_,?_⟩
 · rw[hg.volume_eq]
   exact h₀.pos
 · have heps:(0:ℚ)<line p.base p.grad n:=by unfold line;positivity
   refine⟨heps,(a:ℚ)/q,ha,?_,?_,?_⟩
   · rw[div_mul_eq_mul_div,le_div_iff₀ h₃]
     have h₄:=mul_le_mul_of_nonneg_left (horizontalI hq h₁) h₃.le
     have h₅:=congrArg (fun x=>((a:ℚ)/q)*x) hg.hor
     linarith only[h₄,h₅]
   · rw[hg.vert,Nat.cast_mul l p.v,←mul_assoc,div_mul_cancel₀ _ h₃.ne']
     exact verticalI hq h₂
   rw[hg.mixed_eq,hg.mixed_eq,←nag6 hs,←nag6 hs]
   apply nbh9 hf hq
   have hg₁:=netM18.grow hs he.2.1 he.2.2.2 (le_refl 144503) (le_refl 63003)
   have hg₂:=netM18.grow hs he.2.1 he.2.2.2 hb' hw'
   have hv₁:=hm.sound n
   rw[Nat.cast_mul,Nat.cast_mul] at hv₁
   refine le_trans ?_ hv₁
   gcongr
 rw[hg.volume_eq,hg.mixed_eq,hg.mixed_eq,hg.mixed_eq]
 intro J
 exact hc.valid
end ShiftBill19
end Aster71.Layers
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset
namespace Track19
variable{G:Track19}{A:Anchor19}{H:Drift19}{E V:Extent19}
 {p:Glide19}{j g B U R W i:ℕ}{t:ℚ}{s:Grade19}
def hotUpgrade(G:Track19)(A:Anchor19)(H:Drift19)(V E:Extent19)
  (p:Glide19)(i:ℕ):Prop:=
 p.modest E∧testFlat E i∧(G.extra A).hotGlide E V p (lowH H E i) (highH H E)
instance:Decidable (G.hotUpgrade A H V E p i):=by unfold hotUpgrade;infer_instance
def hotCheck(G:Track19)(A:Anchor19)(H:Drift19)(V E:Extent19):Grade19→Bool
 | .skip=>decide E.openLow
 | .pay a=>decide (G.hotUpgrade A H V E (Glide19.strip E V a false) (a%8))
 | .fork u l r=>G.hotCheck A H V (E.chop u false) l && G.hotCheck A H V (E.chop u true) r
theorem hotCheck.sound(h:G.hotCheck A H V E s=true)
  (hp:Frugal19 j g t)(hv:V.has B U)(he:E.has j g)
  (hz:G.valid A V)(hr:A.r≤R)(hw:A.w≤W)(wide:Bool)
  (hh:Over H j g t)(ht:t≤((naa8*nau9 j g:ℕ):ℚ)):
  ∃μ,μ+G.tax*(t-income j g)≤G.refund j g+G.k*(naa8:ℚ) ∧
   nag3 wide j g B U R W t μ:=by
 induction s generalizing E with
 | skip=>
  simp[hotCheck,hp.not_open he] at h
 | pay a=>
  simp only[hotCheck,decide_eq_true_eq] at h
  have hT:=h.1.ticket he h.2.2.2.1 wide
  have hl:((lowH H E (a%8)).eval j g B U:ℚ)≤t:=by
   unfold lowH
   split
   · have ha:=hh.2.1
     unfold income naf4 at ha
     unfold LinearBill19.eval
     dsimp only
     push_cast at ha ⊢
     linarith only[ha]
   exact flat_ok hp.low he h.2.1
  have hu:t≤((highH H E).eval j g B U:ℚ):=by
   let w:=if E.u1≤31 then 19100 else if E.u1≤32 then 22900 else 24126
   have ht₀:t≤((naa8*(200*j+1500*g+w):ℕ):ℚ):=by
    refine ht.trans (Nat.cast_le.mpr (Nat.mul_le_mul_left _ ?_))
    have hx:=he.2.2.2
    unfold nau9 w
    split_ifs<;>omega
   have ht₁:=hh.2.2
   unfold income naf4 at ht₁
   unfold highH LinearBill19.eval
   dsimp only
   have km:(min (H.hi:ℤ) (if E.u1≤31 then 19100 else if E.u1≤32 then 22900 else 24126))=((min H.hi w:ℕ):ℤ):=by
    unfold w;split_ifs<;>omega
   rw[km]
   change t≤((↑naa8*((↑(min H.hi w:ℕ):ℤ)+200*j+1500*g+0*B+0*U):ℤ):ℚ)
   cases le_total H.hi w with
   | inl h=>rw[min_eq_left h];push_cast at ht₁ ⊢;linarith only[ht₁]
   | inr h=>rw[min_eq_right h];push_cast at ht₀ ⊢;linarith only[ht₀]
  obtain⟨μ,hμ,hp⟩:=h.2.2.sound he hv hz.1 hr hw hl hu (see:=false) (.inl hT)
  refine⟨μ,?_,hp.simple⟩
  unfold extra LinearBill19.eval at hμ
  unfold income refund naf4
  dsimp only at hμ
  push_cast at hμ ⊢
  linarith only[hμ]
 | fork u _ _ hl hr'=>
  simp only[hotCheck,Bool.and_eq_true] at h
  rcases he.chop u with hx|hx
  · exact hl h.1 hx
  exact hr' h.2 hx
section
variable{α:Type*}{j g B U R W c v:ℕ}{μ t e z:ℚ}{G:Track19}
  {V:Extent19}{F:Anchor19}{H:Drift19}{K:Finset α}{b u:α→ℕ}{m:α→ℚ}
  {s:Grade19}
theorem assigned.hotBill(h:assigned H K b u m)
  (hk:∀i∈K,Frugal19 (b i) (u i) (m i)∧b i≤33∧25≤u i ∧
    m i≤((naa8*nau9 (b i) (u i):ℕ):ℚ))
  (hv:V.has B U)(hz:G.valid F V)(hr:F.r≤R)(hw:F.w≤W)
  (hc:if H.u=0 then G.k=0 else G.hotCheck F H V (whole H) s=true)
  (wide:Bool):
  ∃η:α→ℚ,
   ((∑i∈K,η i)+G.tax*drift K b u m ≤
    G.refund (∑i∈K,b i) (∑i∈K,u i)+G.k*(naa8:ℚ)) ∧
   (∀i∈K,nag3 wide (b i) (u i) B U R W (m i) (η i)):=by
 classical
 rcases h with ⟨rfl,h₀,_⟩|⟨i,rfl,hh,hi⟩
 · rw[if_pos h₀] at hc
   exact⟨fun _=>0,by simp[hc,drift,refund,income,naf4],by simp⟩
 rw[if_neg hh.ne'] at hc
 obtain⟨hp,hb,hu,hc'⟩:=hk i (mem_singleton_self _)
 have hj:=hp.ux
 have htop:=hp.extent.2.2.2
 have hmin:=hi.1
 have he:(whole H).has (b i) (u i):=by
  unfold whole HighBand19.band width Extent19.has
  dsimp only
  exact⟨by omega,hb,hmin,htop⟩
 obtain⟨μ,hμ,hm⟩:=hotCheck.sound hc hp hv he hz hr hw wide hi hc'
 refine⟨fun _=>μ,?_,?_⟩
 · simpa only[drift,sum_singleton] using hμ
 simpa using hm
end
end Track19
end Aster71.Layers
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset
namespace Track19
variable(G:Track19)(A:Anchor19)(H:Drift19)(V E:Extent19)
variable{j g B U R W i:ℕ}{t e z:ℚ}{pay wide:Bool}
def hotP(a:ℕ)(wide:Bool):Prop:=
 let F:=(width H).window E V
 let p:=Glide19.solar E F a wide
 p.primary E wide∧(G.prime A F).hotGlide E F p (G.low A H E (a%8)) (G.high A H E (a%8))
instance (a:ℕ):Decidable (G.hotP A H V E a wide):=by unfold hotP;dsimp only;infer_instance
def hotCollect(a:ℕ):Prop:=
 let F:=(width H).window E V
 testFlat E ((a%8)%4)∧(G.low A H E (a%8)).ordered (G.high A H E (a%8)) E F ∧
  G.hotP A H V E a false∧(if (a >>> 3)%64=0 then G.hotP A H V E a true else True)
instance (a:ℕ):Decidable (G.hotCollect A H V E a):=by unfold hotCollect;dsimp only;infer_instance
def hotAudit(G:Track19)(A:Anchor19)(H:Drift19)(V E:Extent19)(pay:Bool):Grade19→Bool
 | .skip=> !decide (G.eligible A H V E)
 | .pay a=>pay && decide (G.hotCollect A H V E a)
 | .fork u l r=>G.hotAudit A H V (E.chop u false) pay l && G.hotAudit A H V (E.chop u true) pay r
variable{G A H V E}
theorem hotCollect.take{a:ℕ}(h:G.hotCollect A H V E a)(wide:Bool):G.hotP A H V E a wide:=by
 obtain⟨_,_,hp,hq⟩:=h
 cases wide
 · exact hp
 split at hq
 · exact hq
 rename_i he
 unfold hotP at *
 dsimp only at *
 obtain⟨eq,hr⟩:=Glide19.solar.other (E:=E) (V:=(width H).window E V) he
 rw[eq]
 refine⟨?_,hp.2⟩
 rcases hp.1 with hf|other
 · have hu:=hf.1
   rw[hr] at hu
   cases hu
 exact .inr other
theorem hotAudit.sound{s:Grade19}(h:G.hotAudit A H V E pay s=true)
  (hp:G.Subject A H j g B U t e z)(hv:V.has B U)(he:E.has j g)
  (hz:G.valid A V)(hr:A.r≤R)(hw:A.w≤W):
  pay=true∧ ∀wide,G.Offered A j g B U R W t e z wide:=by
 induction s generalizing E with
 | skip=>
  have h':=hp.eligible hv he
  simp[hotAudit,h'] at h
 | pay a=>
  simp only[hotAudit,Bool.and_eq_true,decide_eq_true_eq] at h
  have hV:=hp.window hv he
  have hx:0<((width H).window E V).b0:=hz.1.trans_le (le_max_left _ _)
  have hy:0<((width H).window E V).u0:=hz.2.1.trans_le (le_max_left _ _)
  refine⟨h.1,fun wide=> ?_⟩
  have hq:=h.2.take wide
  have hm:=hp.edge (i:=a%8) he h.2.1
  have hm':=h.2.2.1.sound he hV
  have ht:=hq.1.ticket he (hp.first.pocket.upper hp.first.us hp.first.ux) hq.2.2.1
  obtain⟨μ,hμ,hpaid⟩:=hq.2.sound he hV hx hr hw (le_min hm.1 hm') (min_le_right ..)
    (see:=false) (.inl ht)
  refine⟨_,μ,hV,hx,hy,(hpaid.raise (min_le_left ..)).simple,?_⟩
  have hn:=le_min (show((G.peak A).eval j g B U:ℚ)+e-z≤t from by linarith only[hp.total]) hm.2
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _))) hμ
 | fork u _ _ hl hr'=>
  simp only[hotAudit,Bool.and_eq_true] at h
  rcases he.chop u with hx|hx
  · exact hl h.1 hx
  exact hr' h.2 hx
end Track19
end Aster71.Layers
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset
namespace Track19
variable{α:Type*}{j g:ℕ}{t:ℚ}{G:Track19}
  {V E:Extent19}{A F:Anchor19}{H:Drift19}{D K S:Finset α}
  {b u:α→ℕ}{m:α→ℚ}{see:α→Bool}
  {wide pay:Bool}{s l r:Grade19}
def hotTile(G:Track19)(F:Anchor19)(H:Drift19)(V E:Extent19)
  (pay:Bool)(s l r:Grade19):Prop:=
 G.valid F V∧G.hotAudit F H V E pay s=true ∧
  (pay=true→G.baseCheck F V naD1 l=true ∧
   (if H.u=0 then G.k=0 else G.hotCheck F H V (whole H) r=true))
instance:Decidable (G.hotTile F H V E pay s l r):=by unfold hotTile;infer_instance
theorem hotTile.sound(hv:G.hotTile F H V E pay s l r)(hpool:G.pools A F)
  (h:ShiftMix19 j g t D K S b u m see)(hf:A.covers wide D K b u m see)
  (hh:assigned H K b u m)(he:E.has j g)
  (hV:V.has (j+(∑i∈K,b i)+∑i∈S,b i) (g+(∑i∈K,u i)+∑i∈S,u i)):
  na6t wide j g t D K S b u m see:=by
 obtain⟨ξ,e,ha,hξ,hξ'⟩:=hf
 let B:=j+(∑i∈K,b i)+∑i∈S,b i
 let U:=g+(∑i∈K,u i)+∑i∈S,u i
 have hj:j≤B:=by unfold B;omega
 have hg:g≤U:=by unfold U;omega
 obtain⟨v,h₀,h₁,hcost,hpay⟩:=hpool.apply ha hV hv.1 h.hB h.hU hj hg
  (g-j+(∑i∈K,(u i-b i))+(∑i∈S,(u i-b i))+(∑i∈D,(u i-b i)))
 have hr:=hpool.1.trans ha.small
 have hw:=hpool.2.1.trans ha.few
 have hq:=income_sum fun i hi=>(h.extra i hi).2
 have⟨hk,hk'⟩:=totalU fun i hi=>(h.second i hi).1
 have⟨hs,hs'⟩:=totalU fun i hi=>(h.extra i hi).1
 have hD:=h.hD
 obtain⟨hu,hleft,hright⟩:=hh.total
 have hd:j+(H.u+2)/3≤B:=by unfold B;omega
 have hw₁:g+H.u≤U:=by unfold U;omega
 have hp:G.Subject F H j g B U t v (drift K b u m):=by
  refine⟨h.first,hd,hw₁,by unfold B U;omega,by unfold B U;omega,h₁,h₀,hleft,hright,?_⟩
  have hp:=hpay.trans h.mass
  rw[show B-j=(∑i∈K,b i)+(∑i∈S,b i) by unfold B;omega,
    show U-g=(∑i∈K,u i)+(∑i∈S,u i) by unfold U;omega,income_add] at hp
  unfold drift
  linarith only[hp,hq]
 obtain⟨hy,offer⟩:=hotAudit.sound hv.2.1 hp hV he hv.1 hr hw
 obtain⟨W,hμ,hV',hz,hz',hhotGlide,hcharge⟩:=offer wide
 obtain⟨ha₀,ha₁⟩:=hv.2.2 hy
 obtain⟨η,hη,hη'⟩:=hh.hotBill h.second hV hv.1 hr hw ha₁ wide
 have hminor (i) (hi:i∈S):=baseCheck.sound ha₀ (h.extra i hi).1 hV
  (h.extra i hi).1.extent hv.1 hr hw wide
 refine⟨hμ,η,fun i=>G.refund (b i) (u i),ξ,?_,hhotGlide,hη',hminor,hξ'⟩
 rw[refund_sum]
 have hh':=hξ.trans hcost
 have hη₀:=le_sub_iff_add_le.mpr hη
 refine le_trans (add_le_add (add_le_add (add_le_add le_rfl hη₀) le_rfl) hh') ?_
 exact balance (j:=j) (g:=g) (B:=∑i∈K,b i) (U:=∑i∈K,u i)
  (c:=∑i∈S,b i) (v:=∑i∈S,u i) hV' hz hz' hr hw hcharge
end Track19
end Aster71.Layers
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset Track19
namespace Cable19
def msb(n i e:ℕ):=if (n >>> (e+i-1))=0 then e else e+i
def flt(n:ℕ):=
 let k:=(n-1)/65535
 let e:=msb k 1 (msb k 2 (msb k 4 (msb k 8 (msb k 16 (msb k 32 0)))))
 (Glide19.ceil n (1 <<< e) <<< 6)+e
def atPoint(p:Glide19)(A:Anchor19)(E V:Extent19)
  (R:LinearBill19)(i:ℕ)(m:ℕ):=
 let b:=if i%2=0 then E.b0 else E.b1
 let u:=if i/2%2=0 then E.u0 else E.u1
 let x:=if i/4%2=0 then V.b0 else V.b1
 let y:=if i/8%2=0 then V.u0 else V.u1
 let n:=(R.eval b u x y).toNat
 let d:=720*n
 let k:=netM18 p.v b u p.s x y
 let c:=netM18 p.v b u p.s A.r A.w
 let h:=netH18 p.v b u p.s
 let z:=netM18 p.v b u p.s 144503 63003+(p.base+p.grad*(n/naa8))
 let l:=144500/(A.r+V.b0)+1
 let B:=base19 h k c z d p.f l
 let P:=premI h z (k+c) l
 let a:=if B=0 then P else min P (Glide19.ceil (P^2*(c*p.f+d)) (4*B*d))
 let co:=Glide19.ceil (p.f*a) d
 if m=1 then co else
 let b:=Gross19.raw h k c z d p.f l
 let ct:=Glide19.ceil (4*(b+1)*d^2) (k^2*p.f*(16*d+27*c*p.f))
 if b+k*ct<B+k*co then ct else co
def restore(G:Track19)(A:Anchor19)(H:Drift19)(E V:Extent19)
  (m i code c:ℕ)(wide:Bool):=
 let w:=(c >>> 8) <<< 44
 let p:=if code=0 then
   if wide then Glide19.decode E V 5440 117 5821000000 354069 w
   else Glide19.decode E V 7320 185 2370000000 354069 w
  else Glide19.solar E V ((code <<< 3)+(w <<< 9)) false
 let L:=if m=0 then G.low A H E i else if m=1 then Track19.flat E i else lowH H E i
 let M:=if m=0 then G.high A H E i else if m=1 then L else highH H E
 let a:=atPoint p A E V L (c%16) m
 let b:=if m=1 then a else atPoint p A E V M ((c >>> 4)%16) m
 flt (max a b)+(flt b <<< 22)+w
def unwind(G:Track19)(A:Anchor19)(H:Drift19)
  (E V:Extent19)(m z:ℕ):=
 let code:=(z >>> 3)%64
 let W:=if m=0 then (width H).window E V else V
 let left:=restore G A H E W m (z%8) code ((z >>> 9)%16777216) false
 let right:=if code=0 then restore G A H E W m (z%8) code (z >>> 33) true else 0
 z%512+(left <<< 9)+(right <<< 69)
def parse(G:Track19)(A:Anchor19)(H:Drift19)(V:Extent19)(m:ℕ):
  ℕ→Extent19→ℕ→Grade19×ℕ
 | 0,_,_=>(.skip,0)
 | d+1,E,n=>
  let head:=n%4
  let rest:=n >>> 2
  if head=0 then (.skip,rest)
  else if head=3 then
   let z:=if (rest >>> 3)%64=0 then 57 else 33
   (.pay (unwind G A H E V m (rest%(1 <<< z))),rest >>> z)
  else
   let w:=head==2
   let l:=parse G A H V m d (E.chop w false) rest
   let r:=parse G A H V m d (E.chop w true) l.2
   (.fork w l.1 r.1,r.2)
def grade(G:Track19)(A:Anchor19)(H:Drift19)(W:Field19)(m n:ℕ):=
 let E:=if m=0 then W.E else if m=1 then naD1 else whole H
 (parse G A H W.V m 20 E n).1
end Cable19
end Aster71.Layers
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset Track19
namespace Road19
def traceRun(H:Drift19)(L:Keys)(Fx:Field19):Road19→Bool
 | .stop=>L.all fun p=>decide (Fx.irrelevant p.1 H)
 | .ticket Fy G F p l r=>
   decide (G.hotTile F H Fy.V Fy.E (l != 0) (Cable19.grade G F H Fy 0 p) (Cable19.grade G F H Fy 1 l) (Cable19.grade G F H Fy 2 r)) &&
   L.all fun x=>decide (Fx.irrelevant x.1 H ∨
    ((Fx.restrict x.1 H).within Fy∧G.pools x.1 F))
 | .fork n s t=>traceRun H L (Fx.left n) s && traceRun H L (Fx.right n) t
 | .divide n s t=>traceRun H (yes L n) Fx s && traceRun H (no L n) Fx t
universe v
variable{H:Drift19}{L:Keys}{Fx:Field19}{R:Road19}
theorem traceRun.sound(hc:traceRun H L Fx R=true):rules.{v} H L Fx:=by
 induction R generalizing L Fx with
 | stop=>
  intro α j g t D K S b u m see wide A k hk h hf hh hx
  simp only[traceRun,List.all_eq_true,decide_eq_true_eq] at hc
  exact(((Field19.real h hf hh).live hx).1 (hc _ hk)).elim
 | ticket Fy G F p l r=>
  intro α j g t D K S b u m see wide A k hk h hf hh hx
  simp only[traceRun,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hc
  have ha:=(Field19.real h hf hh).live hx
  have hb:=(hc.2 _ hk).resolve_left ha.1
  have hs:=ha.2.up hb.1
  exact hotTile.sound hc.1 hb.2 h hf hh hs.2 hs.1
 | fork n s t ih il=>
  simp only[traceRun,Bool.and_eq_true] at hc
  exact rules.fork n (ih hc.1) (il hc.2)
 | divide n s t ih il=>
  simp only[traceRun,Bool.and_eq_true] at hc
  exact rules.divide n (ih hc.1) (il hc.2)
end Road19
end Aster71.Layers
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 34000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers.Road19
open Finset Tests Track19

universe v

def assign : List Anchor19 → ℕ → Keys
 | [],_ => []
 | a::L,i => (a,i)::assign L (i+1)

theorem assign.member {L : List Anchor19} {A : Anchor19} (h : A∈L) (i : ℕ) :
    ∃ j, (A,j) ∈ assign L i := by
  induction L generalizing i with
  | nil => simp at h
  | cons a L ih =>
    rcases List.mem_cons.mp h with rfl|hr
    · exact ⟨i,List.mem_cons.mpr (.inl rfl)⟩
    obtain ⟨j,hj⟩ := ih hr (i+1)
    exact ⟨j,List.mem_cons.mpr (.inr hj)⟩

def pick (L : List Anchor19) (n : ℕ) := yes (assign L 0) n
def route (h : ℕ) (L : List Anchor19) (n : ℕ) (Fx : Field19) :=
  rules.{v} (Track19.band h) (pick L n) Fx

variable {L : List Anchor19} {h m n k : ℕ} {Fx : Field19} {R : Road19}

theorem route.test (R : Road19) (hx : traceRun (Track19.band h) (pick L n) Fx R = true) :
    route.{v} h L n Fx := traceRun.sound hx

theorem route.fork (a : ℕ) (hl : route.{v} h L n (Fx.left a)) (hr : route.{v} h L n (Fx.right a)) :
    route.{v} h L n Fx := rules.fork a hl hr

theorem route.join (a b : ℕ) (hl : route.{v} h L a Fx) (hr : route.{v} h L b Fx)
    (hc : a ||| b = n) : route.{v} h L n Fx := by
  intro α j g t D K S B u w s wide A idx hx
  obtain ⟨hm,hx⟩ := List.mem_filter.mp hx
  change n.testBit idx = true at hx
  rw [←hc,Nat.testBit_or,Bool.or_eq_true] at hx
  exact hx.elim (fun hy => hl (List.mem_filter.mpr ⟨hm,hy⟩))
    (fun hz => hr (List.mem_filter.mpr ⟨hm,hz⟩))

variable {α : Type v} {j g : ℕ} {t : ℚ} {D K S : Finset α} {b u : α → ℕ}
  {w : α → ℚ} {s : α → Bool} {wide : Bool}

def complete (L : List Anchor19) (a d : ℕ) :=
  (assign L 0).all fun p => a.testBit p.2 && (d.testBit p.2 || p.1.need)

theorem finish (h : ShiftMix19 j g t D K S b u w s)
    (hf : ∃ A ∈ L, A.covers wide D K b u w s)
    (hl : route.{v} 0 L m Field19.full) (hr : route.{v} 1 L n Field19.full)
    (ok : complete L n m = true) : na6t wide j g t D K S b u w s := by
  obtain ⟨A,hi,hf⟩ := hf
  obtain ⟨idx,hx⟩ := assign.member hi 0
  have hs := List.all_eq_true.mp ok _ hx
  change (n.testBit idx && (m.testBit idx || A.need)) = true at hs
  rw [Bool.and_eq_true,Bool.or_eq_true] at hs
  obtain ⟨hn,hm⟩ := hs
  rcases Track19.bands h with hh|hh
  · have hr := Field19.real h hf hh
    have hl' : m.testBit idx = true := hm.resolve_right fun he =>
      (show ¬0<(Track19.band 0).u by decide) (hr.gate he)
    exact hl (List.mem_filter.mpr ⟨hx,hl'⟩) h hf hh hr.first
  exact hr (List.mem_filter.mpr ⟨hx,hn⟩) h hf hh (Field19.real h hf hh).first

end Aster71.Layers.Road19
end
end
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 56000
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
noncomputable section
namespace Aster71.Tests.Fleet19
open Aster71.Tests Aster71.Layers Aster71.Census
variable {a b c d e u v l i j w f n n' m L₀ s t z h k r B A κ κ' g γ ε p q σ σ' mode:ℕ}
local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub
local infixl:70 " *ₙ " => Nat.mul
local infixl:70 " /ₙ " => Nat.div
local infixl:70 " %ₙ " => Nat.mod
local infixr:80 " ^ₙ " => Nat.pow
-- Reducing x to a numeral before substituting it keeps the kernel's
-- expressions small. The ordinary reduction proof is atomN_eq below.
def atomN {α:Type} (x:ℕ)(f:ℕ→α):α:=Nat.casesOn (Nat.add x 1) (f 0) f
def jflipN(x:PairN):PairN:=(x.2,x.1)
def jplusN(x y:PairN):PairN:=(x.1 +ₙ y.1,x.2 +ₙ y.2)
def jtimesN(x y:PairN):PairN:=(x.1 *ₙ y.1 +ₙ x.2 *ₙ y.2,x.1 *ₙ y.2 +ₙ x.2 *ₙ y.1)
-- Expand descFactorial only for the four fixed binomial indices.
def jseries(n:ℕ)(f:ℕ→ PairN):PairN:=
 atomN n fun n=>
 if n=0 then (0,0) else
 let b:=((n -ₙ 1) *ₙ (n *ₙ 1)) /ₙ 2
 let c:=((n -ₙ 2) *ₙ ((n -ₙ 1) *ₙ (n *ₙ 1))) /ₙ 6
 let d:=((n -ₙ 3) *ₙ ((n -ₙ 2) *ₙ ((n -ₙ 1) *ₙ (n *ₙ 1)))) /ₙ 24
 let e:=((n -ₙ 4) *ₙ ((n -ₙ 3) *ₙ ((n -ₙ 2) *ₙ ((n -ₙ 1) *ₙ (n *ₙ 1))))) /ₙ 120
 let t0:=f 0
 let t1:=f 1
 let t2:=f 2
 let t3:=f 3
 let t4:=f 4
 let u:=n +ₙ c +ₙ e
 let v:=b +ₙ d
 let w:=b +ₙ 3 *ₙ d
 let x:=2 *ₙ c +ₙ 4 *ₙ e
 let y:=c +ₙ 6 *ₙ e
 (u *ₙ t0.1 +ₙ v *ₙ t0.2 +ₙ (w *ₙ t1.1 +ₙ x *ₙ t1.2 +ₙ
  (y *ₙ t2.1 +ₙ 3 *ₙ d *ₙ t2.2 +ₙ (d *ₙ t3.1 +ₙ 4 *ₙ e *ₙ t3.2 +ₙ
   (e *ₙ t4.1 +ₙ 0 *ₙ t4.2)))),
  u *ₙ t0.2 +ₙ v *ₙ t0.1 +ₙ (w *ₙ t1.2 +ₙ x *ₙ t1.1 +ₙ
  (y *ₙ t2.2 +ₙ 3 *ₙ d *ₙ t2.1 +ₙ (d *ₙ t3.2 +ₙ 4 *ₙ e *ₙ t3.1 +ₙ
   (e *ₙ t4.2 +ₙ 0 *ₙ t4.1)))))
def jlane(n m r:ℕ):=(n +ₙ m -ₙ 1 -ₙ r) /ₙ m
def jenter(a b p q:ℕ):=
 if q<p then (b -ₙ a +ₙ (p -ₙ q) -ₙ 1) /ₙ (p -ₙ q) else 0
def jleave(a b p q n:ℕ):=
 if p<q then min n ((a +ₙ (q -ₙ p) -ₙ b) /ₙ (q -ₙ p))
  else if p=q∧a<b then 0 else n
def jBase(a w:ℕ):PairN :=
 (a *ₙ (24 *ₙ w ^ₙ 3 +ₙ 252 *ₙ w ^ₙ 2 +ₙ 792 *ₙ w),
  11 *ₙ w ^ₙ 4 +ₙ 94 *ₙ w ^ₙ 3 +ₙ 132 *ₙ w ^ₙ 2)
def jGrade(a w b u n r:ℕ):PairN :=
 let i := jlane n 6 r
 let x := a -ₙ r *ₙ b
 let y := w -ₙ r *ₙ u
 atomN (y %ₙ 6) fun v =>
 let g := b *ₙ gradeA v +ₙ u *ₙ gradeB v
 (i *ₙ (x *ₙ gradeA v +ₙ y *ₙ gradeB v +ₙ gradeC v +ₙ 3 *ₙ g),3 *ₙ i ^ₙ 2 *ₙ g)
-- The two lengths used by the degree and cutoff corrections.
def fixedTotal (f:ℕ→PairN) (m:ℕ) : PairN :=
 let x:=f 0
 let y:=f 1
 let z:=f 2
 let a:=f 3
 let b:=f 4
 let c:=f 5
 bif Nat.beq m 6 then
  (0 +ₙ x.1 +ₙ y.1 +ₙ z.1 +ₙ a.1 +ₙ b.1 +ₙ c.1,0 +ₙ x.2 +ₙ y.2 +ₙ z.2 +ₙ a.2 +ₙ b.2 +ₙ c.2)
 else bif Nat.beq m 2 then
  (0 +ₙ x.1 +ₙ y.1,0 +ₙ x.2 +ₙ y.2)
 else totalN f m
theorem fixedTotal_eq (f:ℕ→PairN) (m:ℕ) : fixedTotal f m=totalN f m:=by
 by_cases h:m=6
 · subst m; rfl
 by_cases g:m=2
 · subst m; rfl
 simp only [fixedTotal, Bool.cond_eq_ite, Nat.beq_eq, if_neg h, if_neg g]
def jBulk(a w b u n:ℕ) :=
 jplusN (jseries n (fun i=>jBase (a -ₙ i *ₙ b) (w -ₙ i *ₙ u)))
  (fixedTotal (jGrade a w b u n) 6)

def jAOne(x:ℕ):PairN := (18 *ₙ x *ₙ (x +ₙ 2) ^ₙ 2 *ₙ (x +ₙ 4),0)
def jATwo(x:ℕ):PairN := (9 *ₙ x ^ₙ 2 *ₙ (x +ₙ 2) ^ₙ 2,18 *ₙ x *ₙ (x +ₙ 2) ^ₙ 2)
def jAThree(x:ℕ):PairN := (2 *ₙ x ^ₙ 4 +ₙ 72 *ₙ x,8 *ₙ x ^ₙ 3 +ₙ 12 *ₙ x ^ₙ 2)
def jROne(x p q n:ℕ):PairN := (n *ₙ 54 *ₙ (x %ₙ 2),0)
def jRTwo(x p q n:ℕ):PairN :=
 let r:=27 *ₙ (x %ₙ 2)
 (r *ₙ n *ₙ (1 +ₙ 2 *ₙ x +ₙ 2 *ₙ (p *ₙ n +ₙ q)), r *ₙ n *ₙ 2 *ₙ (q *ₙ n +ₙ p))
def jRThree(x p q n:ℕ):PairN :=
 let r:=32 *ₙ (x %ₙ 3)
 (n *ₙ (coefPlus (x %ₙ 6) +ₙ 3 *ₙ r *ₙ (q *ₙ n +ₙ p)),
  n *ₙ (54 +ₙ r *ₙ (x +ₙ 3 *ₙ (p *ₙ n +ₙ q))))
def jCut(f:ℕ→PairN)(g:ℕ→ℕ→ℕ→ℕ→PairN)(m a b p q n:ℕ): PairN :=
 let lo:=jenter a b p q
 let n0:=jleave a b p q n -ₙ lo
 if n0=0 then (0,0) else
 let x:=fun i=>a +ₙ (lo +ₙ i) *ₙ p -ₙ (b +ₙ (lo +ₙ i) *ₙ q)
 jplusN (jseries n0 (fun i=>f (x i))) (fixedTotal (fun i=>g (x i) p q (jlane n0 m i)) m)
def jQuick(a w b u n:ℕ):PairN:=
 atomN a fun a => atomN w fun w => atomN b fun b => atomN u fun u => atomN n fun n =>
 jplusN (jplusN (jBulk a w b u n)
  (jCut jAOne jROne 2 w (a +ₙ 1) b u n))
  (jplusN (jflipN (jCut jATwo jRTwo 2 w (2 *ₙ (a +ₙ 1)) (2 *ₙ b) u n))
   (jCut jAThree jRThree 6 w (3 *ₙ (a +ₙ 1)) (3 *ₙ b) u n))


def jtailI(a w b u n:ℕ):=
 atomN a fun a=>atomN w fun w=>atomN b fun b=>atomN u fun u=>atomN n fun n=>
 jQuick (a -ₙ b) (w -ₙ u) b u (min n (min (a /ₙ b) (w /ₙ u)))
def jheadI(a w b u z:ℕ):PairN:=
 if b=0∨u=0 then headI a w b u z else jtailI a w b u z
def jfloorN(a w b u r t z:ℕ):PairN:=
 jplusN (jheadI a w b u z)
  (jtailI (a -ₙ z *ₙ b) (w -ₙ z *ₙ u) (b +ₙ r) (u +ₙ t) (a -ₙ z))
def joccI(a w b u r t z:ℕ):=
 let x:=atomN b fun b => atomN u fun u => atomN r fun r => atomN t fun t => jfloorN a w b u r t z
 (x.1 -ₙ x.2) /ₙ 864
def jfourthPos(k x:ℕ):=6 *ₙ x ^ₙ 5 +ₙ 10 *ₙ k ^ₙ 2 *ₙ x ^ₙ 3
def jfourthNeg(k x:ℕ):=15 *ₙ k *ₙ x ^ₙ 4 +ₙ k ^ₙ 4 *ₙ x
def jthirdPos(k x:ℕ):=x ^ₙ 4 +ₙ k ^ₙ 2 *ₙ x ^ₙ 2
def jthirdNeg(k x:ℕ):=2 *ₙ k *ₙ x ^ₙ 3
def jpowerI(z k n m:ℕ):=
 atomN z fun z => atomN k fun k => atomN n fun n => atomN m fun m =>
 let x:=z +ₙ k
 let y:=x -ₙ (n -ₙ (n -ₙ (z /ₙ k +ₙ 1))) *ₙ k
 if m=4∧0<k then
  (jfourthPos k x +ₙ jfourthNeg k y -ₙ (jfourthNeg k x +ₙ jfourthPos k y)) /ₙ (30 *ₙ k)
 else if m=3∧0<k then
  (jthirdPos k x +ₙ jthirdNeg k y -ₙ (jthirdNeg k x +ₙ jthirdPos k y)) /ₙ (4 *ₙ k)
 else
  let g:=jseries (min n (z /ₙ k +ₙ 1)) (fun i=>((z -ₙ i *ₙ k) ^ₙ m,0))
  g.1 -ₙ g.2
def jnormI(h:ℕ):=24 *ₙ 720 *ₙ h ^ₙ 2
def jgrossI(h z k n:ℕ):=jpowerI z k n 4 /ₙ jnormI h
def jrawI(h z k f q n:ℕ):=
 atomN h fun h => atomN z fun z => atomN k fun k => atomN f fun f => atomN q fun q => atomN n fun n =>
 jpowerI z k n 4 *ₙ f /ₙ (jnormI h *ₙ q)
def jcenterI(h z k f q n:ℕ):=
 atomN h fun h => atomN z fun z => atomN k fun k => atomN f fun f => atomN q fun q => atomN n fun n =>
 jpowerI (z *ₙ (2 *ₙ f) -ₙ q) (k *ₙ (2 *ₙ f)) n 4 *ₙ f /ₙ (jnormI h *ₙ (2 *ₙ f) ^ₙ 4 *ₙ q)
def jpremI(h z k n:ℕ):=
 atomN h fun h => atomN z fun z => atomN k fun k => atomN n fun n =>
 (z *ₙ jpowerI z k n 3 -ₙ jpowerI z k n 4) /ₙ (6 *ₙ 720 *ₙ k *ₙ h ^ₙ 2) +ₙ 1
theorem atomN_eq {α:Type} (x:ℕ)(f:ℕ→α):atomN x f=f x:=rfl
theorem jflipN_eq : jflipN = flipN := rfl
theorem jplusN_eq : jplusN = plusN := rfl
theorem jtimesN_eq : jtimesN = timesN := rfl
theorem jseries_eq : jseries = series := by unfold jseries; simp only [atomN_eq] <;> rfl
theorem jlane_eq : jlane = lane := rfl
theorem jenter_eq : jenter = enter := rfl
theorem jleave_eq : jleave = leave := rfl
open Finset
-- Separate the polynomial part from the periodic affine remainder.
theorem affineLaneSum (c d:ℤ) (n:ℕ) :
 (∑i∈range n, (c+2*(i:ℤ)*d)) = n*(c+n*d-d) := by
 induction n with
 | zero => simp
 | succ n ih =>
  rw [sum_range_succ,ih]
  push_cast
  ring

theorem affineSplit {f g w:ℕ→PairN} (hm:0<m)
 (hg : Fourth n (fun i=> amt (g i)))
 (hr : ∀ r:ℕ, r<m → ∃ c d:ℤ,
  amt (w r)=(lane n m r:ℤ)*(c+lane n m r*d-d) ∧
  ∀ i:ℕ, r+m*i<n → amt (f (r+m*i))-amt (g (r+m*i))=c+2*i*d) :
 amt (plusN (series n g) (totalN w m)) = ∑i∈range n, amt (f i) := by
 rw [amt_plus,amt_series hg,amt_total,add_comm,←eq_sub_iff_add_eq,←sum_sub_distrib]
 rw [←by_lane hm (fun i=>amt (f i)-amt (g i)) n]
 refine sum_congr rfl fun r hr' => ?_
 obtain ⟨c,d,hw,h⟩:=hr r (mem_range.mp hr')
 rw [hw,←affineLaneSum]
 exact sum_congr rfl fun i hi => (h i ((lane_lt hm).mp (mem_range.mp hi))).symm

theorem affineMod {x y m:ℕ} {t:ℤ} (h : (y:ℤ)=x+(m:ℤ)*t) : y%m=x%m := by
 rw [lane_mod (m:=m) h,←Int.natCast_emod,Int.toNat_natCast]

theorem baseAmount (a w:ℕ) : amt (jBase a w)=
 (a:ℤ)*(24*(w:ℤ)^3+252*w^2+792*w)-(11*w^4+94*w^3+132*w^2) := by
 change amt (a*(24*w^3+252*w^2+792*w),11*w^4+94*w^3+132*w^2)=_
 simp only [amt]
 push_cast
 rfl

theorem baseFourth {x y:ℕ→ℕ} (a b w u:ℤ)
 (hx:∀i:ℕ,i<n→(x i:ℤ)=a+i*b)
 (hy:∀i:ℕ,i<n→(y i:ℤ)=w+i*u) :
 Fourth n (fun i=>amt (jBase (x i) (y i))) := by
 apply Fourth.transfer (g:=fun i=>
  let v:=w+i*u
  (a+i*b)*(24*v^3+252*v^2+792*v)-(11*v^4+94*v^3+132*v^2))
 · intro i _
   dsimp only
   push_cast
   ring
 intro i hi
 dsimp only
 rw [baseAmount,hx i hi,hy i hi]

theorem bulkAmount (ha:∀i:ℕ,i<n→i*b≤a)(hw:∀i:ℕ,i<n→i*u≤w) :
 amt (jBulk a w b u n) =
 amt (grouped n 6 (fun i=>sourceN (a-i*b) (w-i*u))) := by
 let x:=fun i:ℕ=>a-i*b
 let y:=fun i:ℕ=>w-i*u
 have hx : ∀i:ℕ,i<n→(x i:ℤ)=(a:ℤ)+i*(-(b:ℤ)) := by
  intro i hi
  rw [show x i=a-i*b from rfl,Nat.cast_sub (ha _ hi)]
  push_cast
  ring
 have hy : ∀i:ℕ,i<n→(y i:ℤ)=(w:ℤ)+i*(-(u:ℤ)) := by
  intro i hi
  rw [show y i=w-i*u from rfl,Nat.cast_sub (hw _ hi)]
  push_cast
  ring
 unfold jBulk
 rw [fixedTotal_eq]
 change amt (jplusN (jseries n (fun i=>jBase (x i) (y i))) (totalN (jGrade a w b u n) 6)) =
  amt (grouped n 6 (fun i=>sourceN (x i) (y i)))
 rw [jplusN_eq,jseries_eq,grouped_source _ _ _ _ hx hy]
 apply affineSplit (by decide) (baseFourth _ _ _ _ hx hy)
 intro r _
 let v:=y r%6
 refine ⟨(x r:ℤ)*gradeA v+(y r:ℤ)*gradeB v+gradeC v,
  -3*((b:ℤ)*gradeA v+(u:ℤ)*gradeB v),?_,?_⟩
 · change amt (lane n 6 r*(x r*gradeA v+y r*gradeB v+gradeC v+3*(b*gradeA v+u*gradeB v)),
    3*lane n 6 r^2*(b*gradeA v+u*gradeB v))=_
   simp only [amt]
   push_cast
   ring
 intro i hi
 have hr:r<n:=by omega
 have he:(y (r+6*i):ℤ)=(y r:ℤ)+(↑(6:ℕ):ℤ)*(-((i:ℤ)*u)):=by
  rw [hy _ hi,hy _ hr]
  push_cast
  ring
 rw [amt_source,baseAmount,show y (r+6*i)%6=v from affineMod he,
    hx _ hi,hy _ hi,hx _ hr,hy _ hr]
 push_cast
 ring

theorem quickClip {F f:ℕ→PairN} {g:ℕ→ℕ→ℕ→ℕ→PairN}
 (hm:0<m) (hF:Regular m F)
 (hp:∀(l:ℕ) (x:ℕ→ℕ) (z t:ℤ), (∀i:ℕ,i<l→(x i:ℤ)=z+i*t) →
  Fourth l (fun i=>amt (f (x i))))
 (hr:∀x l:ℕ, ∃ c d:ℤ,
  amt (g x p q l)=l*(c+l*d-d) ∧
  ∀ i y:ℕ, (y:ℤ)=x+(m:ℤ)*i*((p:ℤ)-q) → amt (F y)-amt (f y)=c+2*i*d) :
 amt (jCut f g m a b p q n) = amt (clipped F m a b p q n) := by
 let lo:=enter a b p q
 let len:=leave a b p q n-lo
 let x:=fun i:ℕ=>a+(lo+i)*p-(b+(lo+i)*q)
 let z:ℤ:=a+(lo:ℤ)*p-(b+(lo:ℤ)*q)
 have hx : ∀i:ℕ,i<len→(x i:ℤ)=z+i*((p:ℤ)-q) := by
  intro i hi
  have h: b+(lo+i)*q≤a+(lo+i)*p :=
   ((Census.clip a b p q (lo+i) n).mp ⟨by omega,by unfold len at hi;omega⟩).2
  unfold x z
  rw [Nat.cast_sub h]
  push_cast
  ring
 simp only [jCut,fixedTotal_eq,jenter_eq,jleave_eq,jplusN_eq,jseries_eq,jlane_eq]
 change amt (if len=0 then (0,0) else
  plusN (series len (fun i=>f (x i))) (totalN (fun r=>g (x r) p q (lane len m r)) m))
   =amt (grouped len m (fun i=>F (x i)))
 by_cases he:len=0
 · rw [if_pos he,grouped,if_pos he]
 rw [if_neg he,hF.group hm z _ hx]
 apply affineSplit hm (hp len x z _ hx)
 intro r _
 obtain ⟨c,d,hw,h⟩:=hr (x r) (lane len m r)
 refine ⟨c,d,hw,fun i hi=>h i _ ?_⟩
 rw [hx _ hi,hx r (by omega)]
 push_cast
 ring

theorem partOne (a b p q n:ℕ) :
 amt (jCut jAOne jROne 2 a b p q n)=amt (clipped adjOne 2 a b p q n) := by
 apply quickClip (by decide) reg_one
 · intro l x z t hx
   apply Fourth.transfer (g:=fun i=>
    let y:ℤ:=z+i*t
    18*y*(y+2)^2*(y+4))
   · intro i _
     dsimp only
     push_cast
     ring
   intro i hi
   change amt (18*x i*(x i+2)^2*(x i+4),0) =_
   simp only [amt]
   push_cast
   rw [hx i hi]
   ring
 intro x l
 refine ⟨54*(x%2:ℕ),0,?_,?_⟩
 · change amt (l*54*(x%2),0)=_
   simp only [amt]
   push_cast
   ring
 intro i y hy
 have he:y%2=x%2:= affineMod (t:=(i:ℤ)*(p-q:ℤ)) (by rw[hy];ring)
 change amt (adjOne y)-amt (18*y*(y+2)^2*(y+4),0)=_
 rw [amt_one,he]
 simp only [amt]
 push_cast
 ring

theorem partTwo (a b p q n:ℕ) :
 amt (jCut jATwo jRTwo 2 a b p q n)=amt (clipped adjTwo 2 a b p q n) := by
 apply quickClip (by decide) reg_two
 · intro l x z t hx
   apply Fourth.transfer (g:=fun i=>
    let y:ℤ:=z+i*t
    9*y*(y-2)*(y+2)^2)
   · intro i _
     dsimp only
     push_cast
     ring
   intro i hi
   change amt (9*x i^2*(x i+2)^2,18*x i*(x i+2)^2)=_
   simp only [amt]
   push_cast
   rw [hx i hi]
   ring
 intro x l
 refine ⟨27*(x%2:ℕ)*(1+2*(x:ℤ)),54*(x%2:ℕ)*((p:ℤ)-q),?_,?_⟩
 · change amt ((27*(x%2))*l*(1+2*x+2*(p*l+q)),(27*(x%2))*l*2*(q*l+p))=_
   simp only [amt]
   push_cast
   ring
 intro i y hy
 have he:y%2=x%2:= affineMod (t:=(i:ℤ)*(p-q:ℤ)) (by rw[hy];ring)
 change amt (adjTwo y)-amt (9*y^2*(y+2)^2,18*y*(y+2)^2)=_
 rw [amt_two,he]
 simp only [amt]
 push_cast
 rw [hy]
 ring

theorem partThree (a b p q n:ℕ) :
 amt (jCut jAThree jRThree 6 a b p q n)=amt (clipped adjThree 6 a b p q n) := by
 apply quickClip (by decide) reg_three
 · intro l x z t hx
   apply Fourth.transfer (g:=fun i=>
    let y:ℤ:=z+i*t
    2*y^4-8*y^3-12*y^2+72*y)
   · intro i _
     dsimp only
     push_cast
     ring
   intro i hi
   change amt (2*x i^4+72*x i,8*x i^3+12*x i^2)=_
   simp only [amt]
   push_cast
   rw [hx i hi]
   ring
 intro x l
 refine ⟨(coefPlus (x%6):ℤ)-54-32*(x%3:ℕ)*x,-96*(x%3:ℕ)*((p:ℤ)-q),?_,?_⟩
 · change amt (l*(coefPlus (x%6)+3*(32*(x%3))*(q*l+p)),l*(54+(32*(x%3))*(x+3*(p*l+q))))=_
   simp only [amt]
   push_cast
   ring
 intro i y hy
 have he:y%6=x%6:= affineMod (t:=(i:ℤ)*(p-q:ℤ)) (by rw[hy];ring)
 have hd:y%3=x%3:= affineMod (t:=2*(i:ℤ)*(p-q:ℤ)) (by rw[hy];push_cast;ring)
 change amt (adjThree y)-amt (2*y^4+72*y,8*y^3+12*y^2)=_
 rw [amt_three,he,hd,←plus_eq]
 simp only [amt]
 push_cast
 rw [hy]
 ring

theorem quickAmount (ha:∀i:ℕ,i<n→i*b≤a)(hw:∀i:ℕ,i<n→i*u≤w) :
 amt (jQuick a w b u n)=amt (running a w b u n) := by
 simp only [jQuick,atomN_eq,jplusN_eq,jflipN_eq,running,amt_plus,amt_flip,
   bulkAmount ha hw,partOne,partTwo,partThree] <;> rfl

theorem jtailI_eq(a w b u n:ℕ) : amt (jtailI a w b u n)=amt (tailI a w b u n):=by
 simp only [jtailI,atomN_eq,tailI]
 refine quickAmount ?_ ?_
 · intro i hi
   have he:(i+1)*b≤a:=
    (Nat.mul_le_mul_right b (lt_min_iff.mp (lt_min_iff.mp hi).2).1).trans (Nat.div_mul_le_self ..)
   rw [Nat.succ_mul] at he
   change i*b≤a-b
   omega
 · intro i hi
   have he:(i+1)*u≤w:=
    (Nat.mul_le_mul_right u (lt_min_iff.mp (lt_min_iff.mp hi).2).2).trans (Nat.div_mul_le_self ..)
   rw [Nat.succ_mul] at he
   change i*u≤w-u
   omega

theorem jheadI_eq(a w b u z:ℕ) : amt (jheadI a w b u z)=amt (headI a w b u z):=by
 unfold jheadI
 split
 · rfl
 next h=>
  have hb:0<b:=by omega
  have hu:0<u:=by omega
  rw [jtailI_eq,tailI_eq hb hu,headI_eq hb hu,mul_sum]
  exact sum_congr rfl (fun _ _=>(debitI_eq ..).symm)

theorem jfloorN_eq(a w b u r t z:ℕ) :
 amt (jfloorN a w b u r t z)=amt (floorN a w b u r t z):=by
 simp only [jfloorN,jplusN_eq,floorN,amt_plus,jheadI_eq,jtailI_eq] <;> rfl
theorem joccI_eq : joccI=occI:=by
 funext a w b u r t z
 simp only [joccI,occI,atomN_eq]
 apply congrArg (fun x:ℕ=>x/864)
 change (jfloorN a w b u r t z).1-(jfloorN a w b u r t z).2=(floorN a w b u r t z).1-(floorN a w b u r t z).2
 have he:=jfloorN_eq a w b u r t z
 simp only [amt] at he
 omega
theorem jfourthPos_eq : jfourthPos = fourthPos := rfl
theorem jfourthNeg_eq : jfourthNeg = fourthNeg := rfl
theorem jthirdPos_eq : jthirdPos = thirdPos := rfl
theorem jthirdNeg_eq : jthirdNeg = thirdNeg := rfl
theorem jpowerI_eq : jpowerI = powerI := by unfold jpowerI; simp only [atomN_eq, jfourthNeg_eq, jfourthPos_eq, jseries_eq, jthirdNeg_eq, jthirdPos_eq] <;> rfl
theorem jnormI_eq : jnormI = normI := rfl
theorem jgrossI_eq : jgrossI = grossI := by unfold jgrossI; simp only [jnormI_eq, jpowerI_eq] <;> rfl
theorem jrawI_eq : jrawI = rawI := by unfold jrawI; simp only [atomN_eq, jnormI_eq, jpowerI_eq] <;> rfl
theorem jcenterI_eq : jcenterI = centerI := by unfold jcenterI; simp only [atomN_eq, jnormI_eq, jpowerI_eq] <;> rfl
theorem jpremI_eq : jpremI = premI := by unfold jpremI; simp only [atomN_eq, jpowerI_eq] <;> rfl
end Aster71.Tests.Fleet19
end

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 28000000
set_option maxRecDepth 56000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset Road19 Track19 ShiftBill19 OnePlan19

open Tests.Fleet19
namespace Rush19

local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub
local infixl:70 " *ₙ " => Nat.mul
local infixl:70 " /ₙ " => Nat.div
local infixl:70 " %ₙ " => Nat.mod
local infixr:80 " ^ₙ " => Nat.pow
local infix:50 " ≤ₙ " => Nat.ble
local infix:50 " =ₙ " => Nat.beq

def slab (n u : ℕ) : ℕ := (Nat.shiftRight n (8 *ₙ u)) %ₙ 256
def pass (n a w x : ℕ) := (List.range 38).all fun u =>
  let b := slab n u
  (b =ₙ 255) || ((1 ≤ₙ u) && (1 ≤ₙ b) && (joccI a w b u 0 0 0 ≤ₙ x))
def enough (n b u : ℕ) := ((u ≤ₙ 37) && (slab n u ≤ₙ 254) && (slab n u ≤ₙ b))

theorem enough.sound {n a w x b u : ℕ} (hs : pass n a w x = true)
    (h : enough n b u = true) : nae3 a w b u 0 0 0 ≤ x := by
  simp only [enough,Bool.and_eq_true,Nat.ble_eq] at h
  have hu : u ∈ List.range 38 := List.mem_range.mpr (by omega)
  have he := List.all_eq_true.mp hs u hu
  simp only [Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,joccI_eq] at he
  obtain ⟨⟨hh,hb⟩,hh'⟩ := he.resolve_left (by omega)
  have hc : nae3 a w (slab n u) u 0 0 0 ≤ x := by
    simpa only [nae3,na5V,Nat.zero_min] using hh'
  rw [nal6 (show 0 < b by omega) hh]
  rw [nal6 hb hh] at hc
  exact (naR7 _ _ _ _ _ _ h.2 le_rfl).trans hc

def fees : ℕ := 127814022044516774040373062802157184166049597159986591839551385636816045386396039641038847
def vacant : ℕ := 2304670019385997860159868320911218165067351556853376677221766241398291775089277664021708799

theorem fees.pass : pass fees 7619 3284 243501402260326 = true := by decide +kernel
theorem vacant.pass : pass vacant 540 235 187475410 = true := by decide +kernel

def openLow (E : Extent19) :=
  (1 ≤ₙ E.b0) && (1 ≤ₙ E.u0) &&
    ((3 *ₙ E.b1 +ₙ 1 ≤ₙ E.u0) || enough vacant E.b0 E.u0)

theorem openLow.sound {E : Extent19} (h : openLow E = true) : E.openLow := by
  simp only [openLow,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq] at h
  exact ⟨h.1.1,h.1.2,h.2.imp_right (enough.sound vacant.pass)⟩

def modest (p : Glide19) (E : Extent19) : Prop :=
  p.rate = 118023 ∧ 40*(E.b1-1) ≤ p.s ∧ 2*E.u1 ≤ p.v+5 ∧
    (p.f = 118023^2 ∨ (E.b1 ≤ 251 ∧ p.f = 7766500000 ∧ 0 < E.b0 ∧ 0 < E.u0 ∧
      enough fees E.b0 E.u0 = true))
instance (p : Glide19) (E : Extent19) : Decidable (modest p E) := by unfold modest; infer_instance

theorem modest.sound {p : Glide19} {E : Extent19} (h : modest p E) : p.modest E := by
  obtain ⟨h₁,h₂,h₃,h⟩ := h
  refine ⟨h₁,h₂,h₃,h.imp_right ?_⟩
  rintro ⟨a,b,c,d,h⟩
  exact ⟨a,b,c,d,decide_eq_true (enough.sound fees.pass h)⟩

def rent (A : Anchor19) (V : Extent19) : ℤ :=
  ((nag5:ℤ)-joccI 144500 63000 (V.b0+A.r) (V.u0+A.w) 0 0 0) / naa8
def head (G : Track19) (A : Anchor19) (V : Extent19) : ShiftBill19 :=
  ⟨⟨rent A V - A.C - G.k + G.tax*G.point A,G.s + (G.tax:ℤ)*200,G.t + (G.tax:ℤ)*1500,
    (G.tax:ℤ)*G.slopeB-G.s,(G.tax:ℤ)*G.slopeU-G.t⟩,G.tax,A.r,A.w⟩

theorem rent.eq (A : Anchor19) (V : Extent19) : rent A V = Track19.avail A V := by
  simp only [rent, Track19.avail,nae3,na5V,Nat.zero_min,joccI_eq]

theorem head.eq (G : Track19) (A : Anchor19) (V : Extent19) : head G A V = G.prime A V := by
  simp only [head,Track19.prime,rent.eq]

end Rush19
end Aster71.Layers
end

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 28000000
set_option maxRecDepth 56000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset Road19 Track19 ShiftBill19 OnePlan19

open Tests.Fleet19
namespace Rush19

local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub
local infixl:70 " *ₙ " => Nat.mul
local infixl:70 " /ₙ " => Nat.div
local infixl:70 " %ₙ " => Nat.mod
local infixr:80 " ^ₙ " => Nat.pow
local infix:50 " ≤ₙ " => Nat.ble
local infix:50 " =ₙ " => Nat.beq

def m (v j g s b u : ℕ) :=
  v *ₙ (20 *ₙ v *ₙ (6 *ₙ g *ₙ b +ₙ 6 *ₙ u *ₙ j) +ₙ 12 *ₙ g *ₙ u *ₙ s -ₙ 220 *ₙ g *ₙ u *ₙ v)
def h (v j g s : ℕ) :=
  (120 *ₙ j *ₙ v +ₙ 18 *ₙ g *ₙ s -ₙ 220 *ₙ g *ₙ v) *ₙ v ^ₙ 2

def p4 (z k n : ℕ) :=
 let x := z +ₙ k
 let y := x -ₙ (n -ₙ (n -ₙ (z /ₙ k +ₙ 1))) *ₙ k
 (jfourthPos k x +ₙ jfourthNeg k y -ₙ (jfourthNeg k x +ₙ jfourthPos k y)) /ₙ (30 *ₙ k)
def p3 (z k n : ℕ) :=
 let x := z +ₙ k
 let y := x -ₙ (n -ₙ (n -ₙ (z /ₙ k +ₙ 1))) *ₙ k
 (jthirdPos k x +ₙ jthirdNeg k y -ₙ (jthirdNeg k x +ₙ jthirdPos k y)) /ₙ (4 *ₙ k)
def raw (h z k f q n : ℕ) := p4 z k n *ₙ f /ₙ (17280 *ₙ h ^ₙ 2 *ₙ q)
def center (h z k f q n : ℕ) :=
 p4 (z *ₙ (2 *ₙ f) -ₙ q) (k *ₙ (2 *ₙ f)) n *ₙ f /ₙ (17280 *ₙ h ^ₙ 2 *ₙ (2 *ₙ f) ^ₙ 4 *ₙ q)
def prem (h z k n : ℕ) :=
 (z *ₙ p3 z k n -ₙ p4 z k n) /ₙ (4320 *ₙ k *ₙ h ^ₙ 2) +ₙ 1

def count (R : LinearBill19) (j g B U : ℕ) :=
 (R.offset.toNat +ₙ R.b.toNat *ₙ j +ₙ R.u.toNat *ₙ g +ₙ R.x.toNat *ₙ B +ₙ R.y.toNat *ₙ U) -ₙ
 ((-R.offset).toNat +ₙ (-R.b).toNat *ₙ j +ₙ (-R.u).toNat *ₙ g +ₙ (-R.x).toNat *ₙ B +ₙ (-R.y).toNat *ₙ U)
def base (h k c z d f n : ℕ) :=
 center h z (k +ₙ c) f (c *ₙ f +ₙ d) n
def chord (h k c z d f n μ t : ℕ) :=
 let b := base h k c z d f n
 let p := prem h z (k +ₙ c) n
 let l := d *ₙ t /ₙ f
 (1 ≤ₙ h) && (1 ≤ₙ k) && (1 ≤ₙ d) && (1 ≤ₙ f) &&
 (b +ₙ 2 +ₙ k *ₙ t ≤ₙ μ) &&
 ((p ≤ₙ l) || (p ^ₙ 2 *ₙ (c *ₙ f +ₙ d) ≤ₙ 4 *ₙ b *ₙ l *ₙ d))
def sharp (h k c z d f n μ t : ℕ) :=
 let b := raw h z (k +ₙ c) f (c *ₙ f +ₙ d) n
 (1 ≤ₙ h) && (1 ≤ₙ k) && (1 ≤ₙ c) && (1 ≤ₙ d) && (1 ≤ₙ f) &&
 (b +ₙ 2 +ₙ k *ₙ t ≤ₙ μ) &&
 (4 *ₙ (b +ₙ 1) *ₙ d ^ₙ 2 ≤ₙ t *ₙ k ^ₙ 2 *ₙ f *ₙ (16 *ₙ d +ₙ 27 *ₙ c *ₙ f))


variable {f k h' q c d n μ t : ℕ}

theorem p4_eq (hk : 0 < k) (z n : ℕ) : p4 z k n = powerI z k n 4 := by
  unfold powerI 
  rw [if_pos ⟨rfl,hk⟩]
  rfl
theorem p3_eq (hk : 0 < k) (z n : ℕ) : p3 z k n = powerI z k n 3 := by
  unfold powerI
  rw [if_neg (show ¬(3 = (4:ℕ) ∧ 0 < k) by omega),if_pos ⟨rfl,hk⟩]
  rfl

theorem raw_eq (hk : 0 < k) (h z f q n : ℕ) : raw h z k f q n = rawI h z k f q n := by
  unfold raw
  rw [p4_eq hk]
  rfl
theorem prem_eq (hk : 0 < k) (h z n : ℕ) : prem h z k n = premI h z k n := by
  unfold prem
  rw [p3_eq hk,p4_eq hk]
  rfl
theorem center_eq (hk : 0 < k) (hf : 0 < f) (h z q n : ℕ) :
    center h z k f q n = centerI h z k f q n := by
  unfold center
  rw [p4_eq (show 0 < k *ₙ (2 *ₙ f) from Nat.mul_pos hk (Nat.mul_pos (by decide) hf))]
  rfl

theorem chord.sound {h z : ℕ} (hc : chord h k c z d f n μ t = true) :
    naY8 h k c z d f n μ t := by
  simp only [chord,base,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq] at hc
  obtain ⟨⟨⟨⟨⟨hh,hk⟩,hd⟩,hf⟩,hh'⟩,hp⟩ := hc
  have hk' : 0 < k +ₙ c := Nat.add_pos_left hk _
  rw [center_eq hk' hf] at hh'
  rw [center_eq hk' hf,prem_eq hk'] at hp
  exact ⟨hh,hk,hd,hf,hh',hp⟩

theorem sharp.sound {h z : ℕ} (hc : sharp h k c z d f n μ t = true) :
    Gross19.sharp h k c z d f n μ t := by
  simp only [sharp,Bool.and_eq_true,Nat.ble_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨hh,hk⟩,hcc⟩,hd⟩,hf⟩,hh'⟩,hp⟩ := hc
  rw [raw_eq (show 0 < k +ₙ c from Nat.add_pos_left hk _)] at hh' hp
  exact ⟨hh,hk,hcc,hd,hf,hh',hp⟩

theorem count.eq (R : LinearBill19) (j g B U : ℕ) :
    count R j g B U = (R.offset + R.b*j + R.u*g + R.x*B + R.y*U).toNat := by
  have split (p q : ℕ) : p -ₙ q = ((p:ℤ) - q).toNat := by change p - q = _; omega
  have eq (a : ℤ) : (a.toNat:ℤ) = a + (-a).toNat := by omega
  unfold count
  rw [split]
  congr 1
  change ((↑(R.offset.toNat + R.b.toNat * j + R.u.toNat * g + R.x.toNat * B + R.y.toNat * U)):ℤ) -
   ((↑((-R.offset).toNat + (-R.b).toNat * j + (-R.u).toNat * g +
    (-R.x).toNat * B + (-R.y).toNat * U)):ℤ) = _
  push_cast
  rw [eq R.offset,eq R.b,eq R.u,eq R.x,eq R.y]
  ring

theorem count.eval (R : LinearBill19) (j g B U : ℕ) :
    (R.eval j g B U).toNat = naa8 * count R j g B U := by
  rw [LinearBill19.eval,count.eq]
  generalize R.offset + R.b*j + R.u*g + R.x*B + R.y*U = x
  unfold naa8
  omega

end Rush19
end Aster71.Layers
end

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 28000000
set_option maxRecDepth 56000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset Road19 Track19 ShiftBill19 OnePlan19

open Tests.Fleet19
namespace Rush19

local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub
local infixl:70 " *ₙ " => Nat.mul
local infixl:70 " /ₙ " => Nat.div
local infixl:70 " %ₙ " => Nat.mod
local infixr:80 " ^ₙ " => Nat.pow
local infix:50 " ≤ₙ " => Nat.ble
local infix:50 " =ₙ " => Nat.beq

def bill (G : ShiftBill19) (V : Extent19) (p : Glide19) (l : ℕ) (R : LinearBill19)
    (j g B U : ℕ) : Bool :=
 let n := count R j g B U
 let a := naa8 *ₙ count G.fee j g B U -ₙ G.tax *ₙ (n *ₙ naa8 +ₙ 1)
 let k := m p.v j g p.s B U
 let z := m p.v j g p.s 144503 63003 +ₙ (p.base +ₙ p.grad *ₙ (n))
 let h := h p.v j g p.s
 let c := m p.v j g p.s G.r G.w
 let d := 720000000000000 *ₙ n
 let N := 144500 /ₙ (G.r +ₙ V.b0) +ₙ 1
 (1 ≤ₙ n) && (1 ≤ₙ a) &&
  (sharp h k c z d p.f N a l || chord h k c z d p.f N a l)

def coin (G : Track19) (A : Anchor19) (p : Glide19) (V : Extent19) (L : LinearBill19)
    (j g : ℕ) : Bool :=
 let n := count L j g V.b0 V.u0
 let k := m p.v j g p.s V.b0 V.u0
 let c := m p.v j g p.s A.r A.w
 let y := m p.v j g p.s 144503 63003
 let h := h p.v j g p.s
 let a := naf4 G.s G.t j g
 let x := m p.v j g p.s V.b1 V.u1
 let z := y +ₙ (p.base +ₙ p.grad *ₙ (n))
 (1 ≤ₙ n) &&
 (x *ₙ p.slope ≤ₙ a +ₙ k *ₙ p.slope) &&
 chord h k c z (720000000000000 *ₙ n) p.f (144500 /ₙ (A.r +ₙ V.b0) +ₙ 1)
  (a +ₙ k *ₙ p.slope -ₙ x *ₙ p.slope) p.slope

def bounds (a b : ℕ) (f : ℕ → Bool) : Bool := f a && ((a =ₙ b) || f b)
def rect (E : Extent19) (f : ℕ → ℕ → Bool) : Bool :=
 bounds E.b0 E.b1 fun j => bounds E.u0 E.u1 fun g => f j g
def face (G : ShiftBill19) (E V : Extent19) (p : Glide19) (l : ℕ) (R : LinearBill19) :=
 rect E fun j g => rect V (bill G V p l R j g)

variable {G : ShiftBill19} {V E : Extent19} {p : Glide19} {l j g B U : ℕ}
  {R : LinearBill19} {F : Track19} {A : Anchor19}

theorem scaled {n : ℕ} {z : ℤ} (h : z.toNat = naa8*n) (hn : 1 ≤ n) :
    0 < z ∧ z.toNat / naa8 * naa8 = z.toNat ∧
    z.toNat / naa8 = n ∧ 720 * z.toNat = 720000000000000*n ∧
    z = ((n*naa8:ℕ):ℤ) := by
  unfold naa8 at *
  omega

theorem bill.sound (hc : bill G V p l R j g B U = true) :
    G.hotImprint V p l R j g B U := by
  simp only [bill,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq] at hc
  obtain ⟨⟨hn,ha⟩,hd⟩ := hc
  obtain ⟨hp,hr,hz,hy,hh⟩ := scaled (count.eval R j g B U) hn
  let x := G.fee.eval j g B U
  let y := G.tax * (count R j g B U * naa8 + 1)
  have hf : x.toNat = naa8 * count G.fee j g B U := count.eval ..
  have haa : 1 ≤ naa8 * count G.fee j g B U - y := ha
  have hq : (G.tax:ℤ) * (R.eval j g B U+1) = y := by
    dsimp only [y]; rw [hh]; push_cast; rfl
  have hnn : 0 ≤ x-y := by omega
  have hi : (x-y).toNat = naa8 * count G.fee j g B U - y := by omega
  refine ⟨hp,hr,by rw [hq];exact hnn,?_⟩
  unfold Gross19.charge
  rw [hz,hy,hq,hi]
  exact hd.imp sharp.sound chord.sound

theorem coin.sound (hc : coin F A p V R j g = true) :
    F.coin A p V R j g := by
  simp only [coin,Bool.and_eq_true,Nat.ble_eq] at hc
  obtain ⟨⟨hn,ha⟩,hd⟩ := hc
  obtain ⟨hp,hr,hz,hy,_⟩ := scaled (count.eval R j g V.b0 V.u0) hn
  refine ⟨hp,hr,ha,?_⟩
  rw [hz,hy]
  exact chord.sound hd

theorem bounds.sound {a b : ℕ} {f : ℕ → Bool} (h : bounds a b f = true) :
    f a = true ∧ f b = true := by
  simp only [bounds,Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq] at h
  exact ⟨h.1,h.2.elim (fun e => e ▸ h.1) id⟩

theorem rect.sound {f : ℕ → ℕ → Bool} {P : ℕ → ℕ → Prop}
    (hf : ∀ x y,f x y = true → P x y) (h : rect E f = true) : vertices E P := by
  obtain ⟨a,b⟩ := bounds.sound h
  obtain ⟨a,b'⟩ := bounds.sound a
  obtain ⟨c,d⟩ := bounds.sound b
  exact ⟨hf _ _ a,hf _ _ b',hf _ _ c,hf _ _ d⟩

theorem face.sound (h : face G E V p l R = true) : G.hotCorners E V p l R := by
  apply rect.sound _ h
  exact fun x y => rect.sound (fun _ _ => bill.sound)

end Rush19
end Aster71.Layers
end

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 28000000
set_option maxRecDepth 56000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset Road19 Track19 ShiftBill19 OnePlan19

open Tests.Fleet19
namespace Rush19

local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub
local infixl:70 " *ₙ " => Nat.mul
local infixl:70 " /ₙ " => Nat.div
local infixl:70 " %ₙ " => Nat.mod
local infixr:80 " ^ₙ " => Nat.pow
local infix:50 " ≤ₙ " => Nat.ble
local infix:50 " =ₙ " => Nat.beq

variable {G : Track19} {A : Anchor19} {H : Drift19} {E V : Extent19} {p : Glide19}
  {L M : LinearBill19} {B : ShiftBill19} {a i : ℕ} {wide pay : Bool}

def permit (E V : Extent19) (p : Glide19) : Bool :=
  let k := m p.v E.b1 E.u1 p.s V.b1 V.u1
  let y := m p.v E.b1 E.u1 p.s 144503 63003
  let x := max (144503*20*p.v) (63003*p.s)
  (1 ≤ₙ p.v) && (33 *ₙ p.v ≤ₙ p.s) && (1 ≤ₙ p.f) && (1 ≤ₙ p.rate) && (1 ≤ₙ p.base) &&
  decide (assures p.pivot p.base p.grad (p.rate*y*x) k p.f (p.s*p.v))

def loop (B : ShiftBill19) (E V : Extent19) (p : Glide19) (L M : LinearBill19) : Bool :=
  permit E V p && (p.last ≤ₙ p.slope) &&
  face B E V p p.slope L && face B E V p p.last M

theorem loop.sound (hc : loop B E V p L M = true) : B.hotGlide E V p L M := by
  simp only [loop,permit,Bool.and_eq_true,Nat.ble_eq,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩,h⟩,i⟩ := hc
  exact ⟨a,b,c,d,e,f,g,face.sound h,face.sound i⟩

def low (G : Track19) (A : Anchor19) (V E : Extent19) (p : Glide19) (i : ℕ) :=
  permit E V p && decide (modest p E) && decide (testFlat E i) &&
  rect E (coin G A p V (Track19.flat E i))

theorem low.sound (hc : low G A V E p i = true) : G.small A V E p i := by
  simp only [low,permit,Bool.and_eq_true,Nat.ble_eq,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩,h⟩,i⟩ := hc
  exact ⟨a,b,c,d,e,f,modest.sound g,h,rect.sound (fun _ _ => coin.sound) i⟩

def upper (G : Track19) (A : Anchor19) (H : Drift19) (V E : Extent19)
    (p : Glide19) (i : ℕ) :=
  decide (modest p E) && decide (testFlat E i) &&
    loop (G.extra A) E V p (lowH H E i) (highH H E)

theorem upper.sound (hc : upper G A H V E p i = true) : G.hotUpgrade A H V E p i := by
  simp only [upper,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact ⟨modest.sound hc.1.1,hc.1.2,loop.sound hc.2⟩

def main (G : Track19) (A : Anchor19) (H : Drift19) (V E : Extent19) (a : ℕ) (wide : Bool) :=
  let F := (width H).window E V
  let p := Glide19.solar E F a wide
  decide (p.primary E wide) &&
    loop (head G A F) E F p (G.low A H E (a%8)) (G.high A H E (a%8))

theorem main.sound (hc : main G A H V E a wide = true) : G.hotP A H V E a wide := by
  simp only [main,head.eq,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact ⟨hc.1,loop.sound hc.2⟩

def both (G : Track19) (A : Anchor19) (H : Drift19) (V E : Extent19) (a : ℕ) :=
  let F := (width H).window E V
  decide (testFlat E ((a%8)%4)) &&
    decide ((G.low A H E (a%8)).ordered (G.high A H E (a%8)) E F) &&
    main G A H V E a false && (if (a >>> 3)%64 = 0 then main G A H V E a true else true)

theorem both.sound (hc : both G A H V E a = true) : G.hotCollect A H V E a := by
  simp only [both,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨h,h'⟩,hl⟩,hr⟩ := hc
  refine ⟨h,h',main.sound hl,?_⟩
  split
  · rename_i h
    exact main.sound (by simpa only [if_pos h] using hr)
  · trivial

end Rush19
end Aster71.Layers
end

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 28000000
set_option maxRecDepth 56000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset Road19 Track19 ShiftBill19 OnePlan19

open Tests.Fleet19
namespace Rush19

local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub
local infixl:70 " *ₙ " => Nat.mul
local infixl:70 " /ₙ " => Nat.div
local infixl:70 " %ₙ " => Nat.mod
local infixr:80 " ^ₙ " => Nat.pow
local infix:50 " ≤ₙ " => Nat.ble
local infix:50 " =ₙ " => Nat.beq

def round (a b : ℕ) := (a +ₙ b -ₙ 1) /ₙ b
def top (a b : ℕ) := bif a ≤ₙ b then b else a
def bottom (a b : ℕ) := bif a ≤ₙ b then a else b
def msb (n i e : ℕ) := bif Nat.shiftRight n (e +ₙ i -ₙ 1) =ₙ 0 then e else e +ₙ i
def flt (n : ℕ) :=
 let k := (n -ₙ 1) /ₙ 65535
 let e := msb k 1 (msb k 2 (msb k 4 (msb k 8 (msb k 16 (msb k 32 0)))))
 Nat.shiftLeft (round n (Nat.shiftLeft 1 e)) 6 +ₙ e
def basis (p : Glide19) (A : Anchor19) (E V : Extent19) (R : LinearBill19) (i : ℕ) (mode : ℕ) :=
 let j := bif i %ₙ 2 =ₙ 0 then E.b0 else E.b1
 let g := bif i /ₙ 2 %ₙ 2 =ₙ 0 then E.u0 else E.u1
 let x := bif i /ₙ 4 %ₙ 2 =ₙ 0 then V.b0 else V.b1
 let y := bif i /ₙ 8 %ₙ 2 =ₙ 0 then V.u0 else V.u1
 let n := count R j g x y
 let d := 720000000000000 *ₙ n
 let k := m p.v j g p.s x y
 let c := m p.v j g p.s A.r A.w
 let h := h p.v j g p.s
 let z := m p.v j g p.s 144503 63003 +ₙ (p.base +ₙ p.grad *ₙ n)
 let l := 144500 /ₙ (A.r +ₙ V.b0) +ₙ 1
 let B := base h k c z d p.f l
 let P := prem h z (k +ₙ c) l
 let a := bif B =ₙ 0 then P else bottom P (round (P ^ₙ 2 *ₙ (c *ₙ p.f +ₙ d)) (4 *ₙ B *ₙ d))
 let co := round (p.f *ₙ a) d
 bif mode =ₙ 1 then co else
 let b := raw h z (k +ₙ c) p.f (c *ₙ p.f +ₙ d) l
 let ct := round (4 *ₙ (b +ₙ 1) *ₙ d ^ₙ 2) (k ^ₙ 2 *ₙ p.f *ₙ (16 *ₙ d +ₙ 27 *ₙ c *ₙ p.f))
 bif B +ₙ k *ₙ co ≤ₙ b +ₙ k *ₙ ct then co else ct
def restore (G : Track19) (A : Anchor19) (H : Drift19) (E V : Extent19)
    (m i code c : ℕ) (wide : Bool) :=
 let w := Nat.shiftLeft (Nat.shiftRight c 8) 44
 let p := bif code =ₙ 0 then
     bif wide then Glide19.decode E V 5440 117 5821000000 354069 w
     else Glide19.decode E V 7320 185 2370000000 354069 w
    else Glide19.solar E V (Nat.shiftLeft code 3 +ₙ Nat.shiftLeft w 9) false
 let L := bif m =ₙ 0 then G.low A H E i else bif m =ₙ 1 then Track19.flat E i else lowH H E i
 let M := bif m =ₙ 0 then G.high A H E i else bif m =ₙ 1 then L else highH H E
 let a := basis p A E V L (c %ₙ 16) m
 let b := bif m =ₙ 1 then a else basis p A E V M (Nat.shiftRight c 4 %ₙ 16) m
 flt (top a b) +ₙ Nat.shiftLeft (flt b) 22 +ₙ w

def unfoldWire (G : Track19) (A : Anchor19) (H : Drift19)
    (E V : Extent19) (m z : ℕ) :=
 let code := Nat.shiftRight z 3 %ₙ 64
 let W := bif m =ₙ 0 then (width H).window E V else V
 let left := restore G A H E W m (z %ₙ 8) code (Nat.shiftRight z 9 %ₙ 16777216) false
 let right := bif code =ₙ 0 then restore G A H E W m (z %ₙ 8) code (Nat.shiftRight z 33) true else 0
 z %ₙ 512 +ₙ Nat.shiftLeft left 9 +ₙ Nat.shiftLeft right 69


def treasury : ℕ := 0x600e806600000010074031000000080382199000000401d10cc000000200c00030000001007403600000018038058d000000c01c0397800000200e0066000000300794b44000000803a6109000000c01d00dd800000600f08e8c00000300784696000000803aa2c8000000c01d008a800000600ea852000000300794a94000001803a22cc00000040196125800000200e8844400000100754290000001803aa19a000000c01c11c6000000600e8863000000100740b1c0000008034644b00000040192025800000600e0823c00000100744b340000008035420a000000401a9105000000600e887280000030074434000000080326008000000c01c00d0000000600e0168400000300680c1c0000018038028d00000040190106000000600d1182c000001006c8910000001803e8108000000c01d4265000000600f20424000003007c061a000001803aa109000000c01d0165800000600c88938000003007c0a9a000001803c451b000000c01e028e800000600e00234000003006c041c000000803a00c8000000c01d00a6800000200d8803800000100744742000001803a038d000000401c01c6800000200e0063400000300740a9a00000080380108000000401b1004000000200e0155400000100708b1a00000180364108000000c01b2064000000200d90320000003006c4358000000803a03a7000000401a1146000000200d0e03c000001006d47140000008034208e000000c01a1147800000600e9046000000300740240000001803807b7000000c01e02a7800000600d8132c000003006808140000018038058b000000c01e028f800000200e0162c000003007482400000018038052b000000c01a0305800000600d20020000003006c8a16000000803805b1000000c01b20c4000000600e8144c00000100780ad2000000803e052b000000401f029d800000600d80430000001007c0a7e000000803c0137000000c01b2088000000200f0051c000003006c0a460000008036058f000000c01b02c7800000600ea042000000300740f4e000000803827a3000000401b0166800000200e01b3c000003006c432000000080382194000000401c01d2800000600e0144c0000010070037a00000080360797000000401a3205000000200c9982c00000100694c140000008036268e000000401a1006800000200d88330000001006c01140000008032600f000000c01d3084800000600ea9668000003007543300000018036278b000000c01d42c5000000600e286800000010075431000000080382189000000c01d13cd800000600e09e2c000003007442900000018038038b000000c01c03c5800000200d80a2c00000100754744000001803a25a6000000c01d11c7000000600e89a3800000300704994000001803825aa000000c01d01c7800000200eaae8c0000030074475c000000803a238e000000c01d11cf000000200d8912c0000010074172e000000803a05ae000000401c1367000000600e0869000000300704b1c000000803a2196000000401c3547800000200e9aa3c0000010070459c00000180362b93000000c01c11d5800000200cb402c0000010064a096000000803824ca000000c01b51d5800000200d1c02c000001006d5116000000803622ca000000401c51c5800000200ca8820000001006c43500000008036a2ca000000401a5144000000200e89648000003006c0338000000803a05a6000000401a1505800000600e0863000000300704218000000803a21b8000000c01d00de000000200e8069000000100744318000000803a07a7000000c01b10a6000000200d09038000001006c411a0000008034208c00000040193307000000200d09a3c0000010064401600000180360190000000401c228b800000200e0149c0000010070039a000000803805cf000000401c00e7800000200d8171c000001006c0b6e000000803845a7000000401b2084000000200e10420000001006c8b2e000000803821a9000000401a6605800000600e80a3c00000300740f560000018034068f00000040193206000000200e0123c0000010068083a000000803a07ab000000c01c00ea000000200e016ac0000030074461c000001803a23a2000000c01d1087000000600e886700000030070499c0000008034284f00000040193427800000200c8013800000300704d1e000001803e056b000000c01d02d6800000600e116a400000300788a4e0000018032200c000000c01e228c800000600e9144400000300708a2e00000080340409000000c01a0206800000600e11444000003007c026e000001803805d5000000c01f229c800000200e00674000001007002160000008038459f000000c01e009b800000200e1143c00000100788a4e000001803c25a2000000c01f0086000000600d8892c00000300744334000001803c21aa000000c01f1284800000600f28d240000030078021c000001803e054f000000c01c22c8800000600d81b3c00000300740722000001803a07bf000000c01e00a6800000600f005240000030075571600000080382797000000401d5088800000200e08ef4000001007146120000008033220a000000c01d1287000000600f2964800000300744378000001803c230e000000c01e55c9800000600ea8e4000000100744510000000803aa392000000c01a1507800000600e81cbc000003006c099e000001803c0569000000c01b2267800000600d816fc00000100708b2e000000803a4527000000c01e00b4800000200e116640000030074072a0000018038019d000000401d01ca800000200e116f400000100654496000000803a23d7000000401c1186800000200e09c2c0000010074477e000000803822c8000000401c10c7000000200d8a82c000001006845160000018036468b000000c01a2010000000200d8083c000001006004180000008038028b000000c01e02a5800000600d0882c0000010070019600000080380193000000c01c22c9800000200f0148c000001007c0266000001803e013b000000c01e009d800000200f0143c00000100780a42000001803c453b000000401e009f800000200f8050c00000100780266000000803e0543000000401e229d800000200f005bc00000100704752000000803a030b000000401c03d5800000200e01f4c00000100704616000000803a030d000000401c11d6800000200e08eac00000100704772000001803c6509000000c0191125000000600f29424000003007513260000018038ab93000000c01e5595800000600e8865800000300740b34000001803e074b000000c01d0092000000600f9152c000003007c4e96000001803e030b000000c01f0087800000600e81cac00000300780e96000001803c274b000000c01d5445800000600e2aa2c0000010064409600000080322a4b000000401d55c9800000600e8ad2c00000100741196000000803aab8b000000401d55cd800000200ea8ea800000100754350000000803a288b000000c0195505800000600ea8c2c00000300704340000001803a218a000000401d02cf000000200e8165800000100744b2c000000803a00ce000000c01d10d6000000200f08c3c00000100784756000000803a0397000000401d12d5000000600e80e5c00000100740196000000803a238a000000401d11cf800000600e28b2c00000100686416000000803a628e000000401b3105800000600e0ab2c000003006c4116000001803620c8000000c01b11cd800000600d0aa2c00000100700d160000008038048b000000401c01ea800000200e01b2c0000010070411200000180360597000000401c228d800000200e11754000001007003a60000008034620d000000c01d2290800000600e01674000003007403360000018038070f000000c01d02a7000000600e8169800000100704d1c0000008030260c00000040197104000000600e8068000000300740b4a000001803c013d000000c01c02d3800000600f0952800000300784756000001803c8509000000c01b1365800000600e08324000001007402100000008032640a00000040197005000000200e00b3c00000100684d1c0000018038018c000000401c2064000000200f0149400000300788a72000001803c0130000000401e02a3800000200f1150c000001006c0992000000803a012f000000c01d00d2000000600e2042000000100700e1e000000803801a5000000c01c50c8000000200e01e5c00000100684c160000008032e00b000000c01c11c4800000200e28e2400000300704312000001803a038b000000401d15d1800000600e89a2800000100744f26000001803a23a6000000401c0267000000600d88630000001006c4c96000000803a038f000000c01c5045000000200e0ca2c000003007042100000008038a68a000000401b5045000000200e1a23c00000100694010000000803a24ca000000401d10d0000000200e89b2c00000100744f46000000803a039f000000401c01c7800000200c8202c00000100740a52000000803605b5000000401c008f800000200d180300000030074011c000001803a210a000000401c0547800000200c08930000001006084940000008032e608000000c01a1046000000600d0883c00000300748350000001803c452f000000c01f22b4800000600f015ac000003006c891a000001803c450d000000c01f00a0800000600f80514000003007c0a7a000001803a0517000000c01c02d7800000600e116bc0000030074437000000180380118000000c01f2287800000600d080300000030070032a00000180380591000000c01c1144000000200d2892c0000030064401c0000008038a10900000040192105000000600e806700000030074477c000001803aa2ca000000401d51c8000000600e88c540000030074477e000000803a4525000000c01c22cb800000200d9133c000001007402320000008038011d00000040186425800000600e8042c000003006845160000008034208a000000c01b2244800000600e11a2c000003007c8ad6000001803806cb00000040195004000000600e004a0000003007802660000018036448f000000401a2004000000200f914ec00000100780a86000000803e4543000000401e009d800000200f014b400000100780a5200000180380527000000401e0285800000200e8042c00000100704212000000803823af000000401c00d6800000600e01c2c00000100684c14000001803c6108000000c01a1025000000600e8822000000300704212000001803e8109000000c01a5125000000600fa84a4000003006c4328000001803e0109000000c01f0085800000600c8892c000003007c8a92000001803e470b000000c01e22a4800000600e00e4c00000300740f2e000000803c2b0b000000401d1345000000200e8ac2c00000300780616000001803a25ae000000c01d12e3000000200e896280000030074074e000001803a234f000000401d0067800000200d8ca2c000001006c61160000008032780b000000401c1047800000200e2822c00000300684d16000000803620c8000000401b2245000000600d01238000003006c491c0000008032200f000000401a220a800000200e0175400000100708ba2000000803845d3000000401c228c800000200e11724000001006c019600000080362489000000401a1104800000200d98a2400000100680012000001803a0529000000c01c00ce000000200e0166400000300740326000001803822cc000000c01d5285000000600e8053000000300700348000001803c0135000000401e008c800000600e00324000001006c081c000000803a22c900000040191207000000200c898380000010068c01e00000180360513000000401a0046000000600ea962800000300744a9400000080382389000000401a0025800000600e81328000001007545940000008032024a000000401c0067000000200e08338000001006d45160000008036a28a000000401d13d3800000600e09c3c0000010068cc14000000803a011f000000401c0289800000200d816540000010070099e0000008034040f000000401a0107800000200d189380000010070011e0000018038288f000000401c1347800000600d91238000003007c0a6a0000018038450f000000401c02e2800000600f00688000003006c0814000001803a030f000000c01b1007000000200e28a2400000300794744000001803ca30a000000c01d11cb000000600e81444000001007001120000008038008d000000401b2246000000200d1103400000100708b3a000001803a07af000000c01c0265000000200cba82c000003007c0ada000000803804cb000000401c2245800000600e1048000000300708a3600000180380523000000c01d2289800000600f115ac0000010078024e00000180380120000000c01e00a1800000200f0050c000001006c8b26000000803c0533000000401d0187800000200e89eac00000100744752000000803a230f000000401c01d6800000200e0042400000100684410000001803c25aa000000c01d00d6000000600e9042400000300784a12000001803a848a000000c01d55c9800000600e8022800000300700d140000018036028b000000c01d0367800000200e8ae6c000001007942100000018038288b00000040192125800000200e8aeac00000300740b5c0000018036068e000000c01d01d7800000600e80e7c0000030068449c0000008038a2cb000000401a1127000000200e2aa2c000001006960160000008038019400000040191306000000200d0983800000100708b5e000000803a052b000000401c22d6800000200e116ec000001006c0b7a0000008034660b000000401b3244800000200d9123c0000010074091c0000008032824a000000401b1205000000600f004a0000003007802800000018036018c000000c01b0066000000200e1162c0000010074025a000001803aa188000000c01b00c4000000200ca80280000030074419400000080382a8f000000401d0267000000200e892380000030070551e0000018036228f000000c0191106000000600d09828000003007c8a62000000803c0121000000c01f1084800000600f0842800000300780a92000001803c054d000000401d5284800000200ea822000000300755596000001803aa392000000c01c02cb800000600e09b3c000001006c51160000008034a20b000000401a1345000000600e0122c00000300708916000001803806cf000000c01c03cb800000200d0183c00000300700b26000001803804cb000000c01e22b4800000600f004fc00000300780a76000000803e4533000000401e2299800000200f015bc000001006c0d1600000080382397000000c01d2385800000600f80434000003007c8a82000001803ea109000000c01f5284800000200c8802000000300795616000000803aa19200000040193025800000200e88b2000000300704514000001803a259e000000c01d10cf000000600e8963800000100755596000000803a208b00000040196525800000200e0222c000001006845140000008032620c00000040193007000000200c1883000000300700a2e000000803801a9000000401c5164800000600e08b2400000300740b1400000180382309000000c01d13d1800000600da82200000010068c01000000080364190000000401a0007800000600d80238000001006cc414000001803a0515000000401e228c800000600f814e40000030070091a0000018036260a000000c01c00c8800000600d8883800000300740116000001803626cf000000401b1367800000200ea8e440000030070061a000000803822cc00000040197c05800000200c19830000003007089120000018036048f000000c01a1205000000200e0064000000100708912000001803e0537000000c01c028d800000600f014fc00000300788a86000001803c0147000000401d0385800000200e88e44000003007d4612000001803e8529000000c01d42c9000000600e006b000000300704322000001803a0592000000c01b0044800000600f88c2c00000300700f2600000080362a4b000000c01e1186800000200e8ae2c00000100755616000000803a2308000000401a1025800000600f0042c000003006c4414000001803a234b000000c01d12cb000000200e893380000010074431c000001803a02cf000000c01c0267000000200cba12c0000030070011e000001803822cb000000c01d11c7800000600e08b3c000001006444960000008038288f000000401c1845800000200d0c02c00000100788a120000008034a40a000000401c00c8800000200d0803c0000010064d4160000008032660c000000401d228f800000200e9145c00000100700b52000000803844cd000000401c02de800000200e116e400000100708b560000008036648b000000401b1045800000600e804740000030070019a0000008036000e000000c01b0064000000200c0803000000300754190000001803a0188000000c01d13c5800000200e88e9c000001006d49140000008032600b000000401c0045000000200d8883c00000300700350000001803c0541000000c01c00cc000000600f88c2400000300788a1e0000018036000e000000c01b0146800000600e08e5c000003007043280000008036408c000000c01e0094800000200e914340000010069c016000001803e016b000000401c0285800000600d81a3c00000300780a7200000180344008000000401d2287800000200f804ac00000300780ade000000803a2109000000c01c0084800000600e28220000003006d4914000001803ca10a000000c01f5585800000600e80e4c00000300704f26000000803aa0ca000000401d5184800000200caa92c00000300740a1c000000803a23af000000c01d11d1800000600d88228000003006c55160000008032704b000000c01c0086800000200d1a82c00000100700b5e00000080380525000000401c2265800000200d98a2c0000010068c412000001803802cd000000c01c11c5800000200da9a2800000100744210000000803800cc000000401b3044000000200c81038000003006c081c0000018038450d000000c01e0298800000600f014f4000003007401900000018036240a000000c0191107000000200e8022c00000300740b3c000000803aa109000000c01d5065000000600e88e5000000100748a3a000000803644cd000000401d11c8000000600f815bc00000300780ada000001803e013f000000c01f029f800000200f014dc000003007d0a120000018040450b000000c01d1365800000600d8802800000100745726000000803cab0b000000401d5265000000200e88e5c00000300744618000000803a2a8f000000401a1c05800000200d8122c000001007043220000008032e20b000000c01c028f800000600f0049c00000300744330000001803a22ca00000040193127000000600e016a400000300700a2a0000018034220a000000c01c01ca800000600e81638000003006c8918000001803c4525000000c01d228c800000600e0143c0000010070072a0000008036200a000000c01d1387800000200d3a82c000001006c00160000008032620b000000c01a0046000000600f814ec00000100704d96000000803622cd000000c01e5084800000600e89eac00000300705616000001803a20ce000000c01c1066000000200e18a3c000003007041160000008034624b000000c01d0185800000200e0164c0000010070019a0000008034680f000000401c02cb800000200e814bc00000100708b1200000080384595000000401b02cb800000200d91324000001006c4112000000803aa0c8000000c01d12d1000000200c30928000003007c0a8a000001803e0108000000c01a0107000000200d1082800000300704f2e0000018036228e000000401d028b800000600f00c3c00000100700192000001803a0128000000c01f02a3800000200e81c3c0000010070021a0000008036048a000000c01a1125800000600d0802800000300700516000001803a268b000000c01b1146800000200e883280000030074474e0000018038270b000000401d3147800000200e18a38000001007555160000008034b80b00000040195125000000200e08e4c000001007001160000008034000b000000401c028c800000200e0146c0000010060449c0000008036058d000000c01a0006000000600c800380000030064041c0000008038a08a000000c01b1347800000200e006540000030074472400000180384110000000c01d00c8000000600e10460000003007c0286000000803c012f000000401c1167800000600e2122800000300754514000001803a21a8000000c01b0245800000600e8933800000300745516000001803a210c000000401c5445800000200e0144400000100700d1e0000008034000a000000401d0296800000200e01734000001006840120000008038048a000000c01c02d2800000200e006200000010064441e000000803805a1000000401c22d0800000600e814840000030078021a00000180382394000000401c0244800000200e8042400000100700b3a000001803e0129000000c01e0291800000600f114cc000003006c011a000001803aa08a000000401c51c8800000600f11c2c00000300755616000001803a20cc000000c01d11d7800000600e88eac00000300704d1c000001803826cb000000401c0166800000200c98838000001006ccd16000001803a01a8000000c01e0287000000600e914940000030074459c0000008032c80b000000c01f0298800000200d0002000000100740a1e000000803820c800000040193125800000200ea8420000003007443240000018038230d000000401a1407800000200d9132c0000010074023a000000803805a7000000c0190006000000600e016b400000300740b2c000000803aa190000000c01d2287800000600f014d400000300748a1a000000803a2190000000c01f0095800000600f914ec000003007c028e000001803c0537000000401e0095800000200e08330000003007543240000018036068b000000c01d11c5800000200caa12c0000010064d49600000080346208000000401c0287800000200c980280000010068c41c000001803c0545000000401c0146800000200e9145400000300744212000000803a02cf000000c01c2284800000600f8150400000300740a5e000001803a258a000000c01d12d5000000600d81224000003007002180000008038a48a000000401c1184800000600e88e6c00000100645096000001803a2308000000401b1545800000200f1142c0000010070451a00000180384108000000401d5045000000600e9147400000100700b1a000001803a2194000000c01c2289800000600e9148c00000300780a660000008036a088000000401d1165000000200e8023c00000300704190000001803a259a000000c01d1187800000200d3882c00000300704726000000803a238f000000c01e1187800000200e8142c00000100708b520000008036028f000000c01c00c4000000600ea8c24000001007c8a56000001803c2109000000c01a1004000000200d0a92c00000100744190000001803a2b0b000000401d11cd800000200e9144400000300700a160000008036268f000000401b0045800000600e08620000001007145140000008032424a000000c01d5265000000600ea864000000300700d1e0000008038a088000000401d11d1800000600e0aa2c00000100740a22000000803822cb000000401d0092800000600e08b340000010065841400000180380194000000c01f0287800000200e09e4c00000300700d160000018038208a000000401b0047800000200e016b4000001006c019a0000018034040e000000c01a0004000000600f814cc000003007c8a66000001803e270b000000c01c5145800000600e00a3c0000010074411c000001803a051b000000401a1006000000200e1144c00000300740328000001803a052d000000c01a0007000000200e08b2400000300748a360000008032e24a000000c01b1146000000200e88e2c0000010064d01600000080384515000000401d028d800000200e8148c000003007c025a000001803c0543000000c01f0286800000600e9042000000300704320000000803a20ce000000401b1047000000600e8049400000100754514000001803a010d000000401c0246800000600f81c2c00000300754b24000000803a22ce000000401e1185800000200d3202c0000010074024200000080384511000000c01e0097800000200f0149c000003007c0a16000001803aa108000000401c0147800000600e29a2800000300744a140000008036068f000000c01d0066000000200f1148c00000300700320000000803aa48a000000c01c1185800000600e88e7c000003006c411c0000008034240a000000c01d028c800000600e8147c000003006c4d1c0000008034c20a000000c01c02ca800000600f004ac0000030078021800000180382391000000c01e2084000000600e89e4c000001006c4496000000803a228e000000c01a1007000000200e9144c00000100708a1a0000008038268b000000401d1245000000600e88c3400000100700a3e00000080380589000000c01d1047000000200d8882c00000100744e16000000803a2acb000000c01d0084800000200e0164400000300740a4600000080384591000000401b0044800000600e88e5c0000030078025a000001803c030d000000401a5005000000200e8148400000100700a2e00000180382395000000c01b2046000000600e814ac00000300704518000001803a22cf000000401d0286800000200e1132400000100788a4200000080382391000000401b0267800000200e1164c0000030070099a0000008036200b000000c01b2245000000600f9150c00000300780a8e000000803a23ab00000040191427800000600e0142400000300740e1e0000008038268a000000c01c0064000000600e80c3400000100685096000000803a0519000000c01a1125000000200e88228000001006c4d16000001803c4521000000c01f02a1800000200e88e4c00000300744310000001803e452f000000c01e2291800000600f004200000030074451e00000080342008000000401a1107800000200e00320000003007c0a560000008032c84b00000040197405800000200e8145400000300780a4a00000180384088000000c01b1345800000600f01c3c000001007446120000018036208c000000401c5145800000200d8a02c00000300740e1600000080382289000000401d0093800000200c8003800000300780212000001803a228a00000040191006000000600e8149c0000030074491c000000803a230b000000401a1005800000200e014740000010068401c000001803e012f000000401b0047000000200d88a2800000100700b4a0000018036048d000000401a5405800000200e102200000010070459a0000008032200e000000c01c1046000000200e08e5400000100748a160000008034600a000000401c2285800000600e003300000010068041c000001803e052d000000c01e0290800000600d9122c0000030074099c0000008036228f00000040190006000000200e0923800000100700a12000001803ca50a000000c01c1345800000600ea9228000003007149140000008032c24a000000401b2246800000600f9142400000100780a560000008038208c000000c01c2285800000600e882280000030070491c0000008036028d000000401b2245800000600e80430000003006c45160000008034e80b000000401b1245000000200f014bc000003007946120000008032684b000000401d0284800000600e00420000003007441900000008034200a000000401a3005800000200e9148c0000010068441a000000803a228a000000401a1106000000600e88b2c00000100788a56000001803a050f00000040191127000000200d0a02c00000300744b24000000803a4521000000401b0244800000200d089280000010068041a0000008036220e000000401c1146000000600f0149c000003007446120000008036208c000000401c02ca800000600f014340000030068441c000001803c050f000000401c0264800000200d38828000003006c4d14000000803a4509000000401a0007000000600e88a38000003006c49140000008034224b000000c01c1147800000200d01034000003007c0a12000001803c070b000000c01d11c9800000600f814a400000300794210000001803e450b000000401b2244800000200e013340000010064c4140000008036048f000000c01e1285000000600f0142c00000100748a360000008034680b000000c01d0285800000200d0003000000100748a320000008038208e000000c01c0047000000200c8892800000300700a1a000001803a2190000000401d028f800000200e002380000030070411c000001803a0525000000c01f2294800000600e814740000010070551600000080384509000000401c028a800000200e002300000010064041c000001803a24ca000000c01c1147000000200c088300000010070011000000080364088000000401d1545800000200e8149400000300704d140000008034220b000000401a0006800000600f1142c000001006c451c0000008038208b00000040193125000000200d80220000001007045100000008036228c000000c01d1185800000600f114240000010068081c000000803a0527000000401b1105000000200d89a28000001006c4114000001803a048e000000401b0247000000600f114a4000001006c011a000001803a450b00000040197105000000200d88a240000010074459e000000803a051d000000401b1144000000200d81334000003007c0a5e00000180362088000000401c0286800000600e88a2c00000300744e16000001803c2309000000c01f2295800000600e8842000000300748a120000008034a20a000000c01d1245000000200c8883000000300788a56000001803c230b000000401d1165800000600e002300000010074451e0000008034620b000000c01c1044000000600d90220000003007045160000018036048e000000c01e0284800000200d88a2c00000300740a12000001803a050d000000401c1045000000200d088280000010070451400000180380088000000c01e1385800000600f08420000001006c4110000001803c052d000000c01d0084000000600e0122800000300780a5200000080382088000000c01b0046000000200d802300000010070091c0000008034620a000000c01e0297800000600f014ac000001006c451a0000008038228e000000c01b0044000000200e0a22c0000010064441c0000018036048a000000401c1245000000600e092280000010070451e0000018038048e000000401b0246800000200d08838000001007445160000008038228bc01d45c01f4701e00e01600f0101b0074030078000d803801803c0004c01e01c0200101e00e80600f9000300780f007c080f803801803c0000c01d02c01e2201e00e99600f9100b0078c3007c8001803c01803e0405c01e01c0200202e00f28600fa9007007557007d1007803c21803e0004c01e11c01f1102a00f2aa0102a80f00744b007c480d803a03803c0207c01d15c01e1501e00e88e00f8801b007443007c4c0d803a23803e2206c01d13c01f1203600e09600f0901b00740b00780805803821803c2000c01c03c01e0301e00e80e00f0181f007417007c100f803c8f80408c03c01e02c0200201600f20600fa000700790b007d0803803c2380400001c01e11c01f0301e00f00600f81007007917007d1007803a01803e0403c01e00c01f2201e00e80600f9100f00780900808807803c0780400003c01d03c01f2201e00f0860101000300784f007c8c07803c21803e4000c01e44c0204401e00f2ae00fa280f00795700815c07803c03803e0203c01e11c01f0101e00f09600f81007007443007c0005803c23803e2401c01e11c01f1000e00f08e00f8000f007913007d1007803a21803e2003c01d00c01f0003e00f00e00f8081700784b007c480d803c23803e0205c01e55401f1501e00f08a00f8880f007443007c0009803c2380402207c01d03c01f0201e00f08600f8000b00794b00814803803a07803c0603c01c03c01e0303e00f2960102900b00790b00810805803ca5803e8401c01e51c0204200e00f08e00f81007007801007c000f803c04803e0407c01e00c0200002e00f09e0101180f0078030080080b803a23803e0203c01e10c0200000e00f0860100000300784700804c07803c0380400205c01e13c01f0201e00f08601001007007807007c0c07803a01803e0006c01d44c01f4401e00ea8600fa8003007843007c4009803a21803e2004c01d54c01f5401a00f08a0100880f007543007d4005803a03803e0607c01d15c01f1503e00f3160103100700784f00808807803a01803c0007c01d00c01e0000600e90600f9000300740f007c8c07803ca3803ea401c01e40c0204000e00e80600f8000300754b007d0805803c01803e0403c01d02c01f0201e00f01200f9100f00780300800009803c4580400403c01e20c0200000e00f09601001007007403007c0009803a25803e0406c01e15c01f1501a00eaaa00faa80f00700b00780805803ca580408402c01d02c01f2201e00f1160101100b007843007c0803803c0180400401c01e51c01f5000e00f0160101100b007943007d0001803c21803e2000c01e11c0200201e00ea2e00fa200f00740f00780c0f803a03803e0203401e55401f5501e00e88e00f8881d007855007c5407803a23803e0207c01e02c01f2203e00f2860102900700748b007c8807803a01803e0002c01d23c01f2301e00f01e00f9100f007557007d1407803ca3803ea201c01d15c01f1501e00f0060100000300794b00810803803c4480404403c01d02c01f2201200e8aa00f8a80f00794300810803803c4780404603c01e51c0205100e00f08e0100180f00784b007c4805803a8b803e8a03c01d02c01e0203600f20600fa0003007801007c0007803c47803e4603c01e50c0204000600e89600f8900b00794700814803803c07803e4603c01e00c01f0002e00e89600f8100b007417007c140f803c4180404001c01e00c0200001e00ea1600fa100b00790300810001803c2780400403c01e03c0200301e00f01e00f8100f007847007c4c07803c47803e4403c01e50c0205000600f29600fa1009007845007c4407803c0180404000c01e00c01f0001e00f01e0101180f00794700814003803a07803e0607c01d11c01f1301e00e80600f8000f007843007c0001803c2780402603c01e00c01f0001600f00600f80007007803007c0009803cab8040aa03c01f22c0202201e00f01e0100100f00754b007d4805803c8580408401c01e02c01f0203600e80e00f8081f00740f007c0c07803ca1803ea000c01e03c01f0301e00f00600f90003007803007c000f803c85803e8402c01e22401f2201e00f09600f8100b00780f00808807803a27803e0603c01e02c01f2201600f1060101000300748b007c8805803c45803e4402c01d02c01f0201600f09e0100180f00780b00808806803a22803e2203c01e02c0200200e00f09e00f8180f007803007c0001803c2380402203c01e02c01f0202e00e81600f8101b00788f00808807803c05803e4403c01e02c0200202e00f00601000007007883007c8001803c0180400007c01e52c01f5201600f01600f9100700788b007c8803803c05803e0402c01e55c01f5501e00eaae00faa80f00780b0080880f803c27803e2603c01e02c0202200e00f01600f8100700744f007c4c07803c0580400403c01e11c01f1101e00f11600f9100f007447007c4407803c4580404401c01e02c01f0203e00f01600f8100f00780b0080080f803c4580404403
def counter : ℕ := 0x401b1204a00d810a50064006280324009401b020ca00c81065006c006280340031401a001ca00c810450064c41280342210c01b2210e00c88947006488c0803666084015222c200c00165006088d180306650c0192228200b91165006488b38036441140190204a00c98025006c884280324421401a0104a00c990250068c412803244184018332c200b999630068884280304459c0190030a00d000a50064005280344009401a2214e00d81025005c88a18032445940152228200d010a5005c009280340020401b0208a00c199430068004380360009401a1108a00c88947006c881080322248401a3004a00d19843006088b0803424094017222c200d19025006440128030000840190010e00d199210064003280320059c0182228200d91045006c401280320011c019002ca00c9112300644490802e4448401a0210e00b08923006400a3802c0048c0181124200c80021006c0012803200094019220ce00d11061006400a38032445140182230200c911470068882280324409c01a000ce00d1106700684493802e2248c01b1104a00d110870064889080324411401a000c200c999230058889180340008c01a0008e00d9982100548890802e000a40151124200c88825006c441280342009401a0010e00d910250068083280324449401b0204a00d91027006888208030445140153324200d010470064889280320049c0163324600c999210068883080324410c0182224200b9982300640092802e2208c0191124a00d000670068441180340009c01a1105200b00121006088b08034001040182224a00b8882b005ccc908032224940182228200d01025006044938030224a401a0008e00d110230060cc9080306608401a0004200d11065005844958034440940180024a00b11121006044958034220940182224200b88921006888208034000940173324200c089210058cc908034441140192204200b8892b0068cc108030220840161124200d088290060cc908030220a401a2204200d11025006844108032660840191104200c888290068441280346608

def steps (m n : ℕ) := bif m =ₙ 0 then (bif n %ₙ 2048 ≤ₙ 251 then 27 else 19) else 16

def payload (m n : ℕ) :=
 bif m =ₙ 0 then
   let i := n %ₙ 2048
   let x := (Nat.shiftRight treasury (57 *ₙ i)) %ₙ 144115188075855872
   let y := x +ₙ Nat.shiftLeft (Nat.shiftRight n 11 %ₙ 256) 23
   bif i ≤ₙ 251 then y +ₙ Nat.shiftLeft (Nat.shiftRight n 19 %ₙ 256) 47 else y
 else
   let x := (Nat.shiftRight counter (33 *ₙ (n %ₙ 256))) %ₙ 8589934592
   x +ₙ Nat.shiftLeft (Nat.shiftRight n 8 %ₙ 256) 23

def parse (G : Track19) (A : Anchor19) (H : Drift19) (V : Extent19) (m : ℕ) :
    ℕ → Extent19 → ℕ → Grade19 × ℕ
 | 0, _, _ => (.skip,0)
 | d+1, E, n =>
   atomN n fun n =>
   let tag := n %ₙ 4
   let rest := Nat.shiftRight n 2
   bif tag =ₙ 0 then (.skip,rest)
   else bif tag =ₙ 3 then
     let z := steps m rest
     (.pay (unfoldWire G A H E V m (payload m rest)),Nat.shiftRight rest z)
   else
     let w := tag =ₙ 2
     let l := parse G A H V m d (E.chop w false) rest
     let r := parse G A H V m d (E.chop w true) l.2
     (.fork w l.1 r.1,r.2)

def grade (G : Track19) (A : Anchor19) (H : Drift19) (W : Field19) (m n : ℕ) :=
 let E := if m=0 then W.E else if m=1 then naD1 else whole H
 (parse G A H W.V m 20 E n).1

variable {G : Track19} {A : Anchor19} {H : Drift19} {E V : Extent19} {p : Glide19}
  {s l r : Grade19} {a i : ℕ} {wide pay : Bool}

def mainCheck (G : Track19) (A : Anchor19) (H : Drift19) (V E : Extent19)
    (pay : Bool) : Grade19 → Bool
 | .skip => !decide (G.eligible A H V E)
 | .pay a => pay && atomN a (both G A H V E)
 | .fork u l r => mainCheck G A H V (E.chop u false) pay l && mainCheck G A H V (E.chop u true) pay r

theorem mainCheck.sound (h : mainCheck G A H V E pay s = true) :
    G.hotAudit A H V E pay s = true := by
  induction s generalizing E with
  | skip => exact h
  | pay a =>
    simp only [mainCheck,hotAudit,atomN_eq,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
    exact ⟨h.1,both.sound h.2⟩
  | fork u l r il ir =>
    simp only [mainCheck,hotAudit,Bool.and_eq_true] at h ⊢
    exact ⟨il h.1,ir h.2⟩

def sideCheck (G : Track19) (A : Anchor19) (V E : Extent19) : Grade19 → Bool
 | .skip => openLow E
 | .pay a => atomN a fun a => low G A V E (Glide19.strip E V a false) (a%8)
 | .fork u l r => sideCheck G A V (E.chop u false) l && sideCheck G A V (E.chop u true) r

theorem sideCheck.sound (h : sideCheck G A V E s = true) : G.baseCheck A V E s = true := by
  induction s generalizing E with
  | skip => exact decide_eq_true (openLow.sound h)
  | pay a => exact decide_eq_true (low.sound h)
  | fork u l r il ir =>
    simp only [sideCheck,baseCheck,Bool.and_eq_true] at h ⊢
    exact ⟨il h.1,ir h.2⟩

def topCheck (G : Track19) (A : Anchor19) (H : Drift19) (V E : Extent19) : Grade19 → Bool
 | .skip => openLow E
 | .pay a => atomN a fun a => upper G A H V E (Glide19.strip E V a false) (a%8)
 | .fork u l r => topCheck G A H V (E.chop u false) l && topCheck G A H V (E.chop u true) r

theorem topCheck.sound (h : topCheck G A H V E s = true) : G.hotCheck A H V E s = true := by
  induction s generalizing E with
  | skip => exact decide_eq_true (openLow.sound h)
  | pay a => exact decide_eq_true (upper.sound h)
  | fork u l r il ir =>
    simp only [topCheck,hotCheck,Bool.and_eq_true] at h ⊢
    exact ⟨il h.1,ir h.2⟩

def tile (G : Track19) (F : Anchor19) (H : Drift19) (V E : Extent19)
    (pay : Bool) (s l r : Grade19) :=
  decide (G.valid F V) && mainCheck G F H V E pay s &&
    (if pay then sideCheck G F V naD1 l &&
       (if H.u=0 then decide (G.k=0) else topCheck G F H V (whole H) r) else true)

theorem tile.sound (h : tile G A H V E pay s l r = true) : G.hotTile A H V E pay s l r := by
  simp only [tile,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,mainCheck.sound h.1.2,?_⟩
  intro hp
  have hc := h.2
  rw [if_pos hp, Bool.and_eq_true] at hc
  refine ⟨sideCheck.sound hc.1,?_⟩
  split
  · rename_i hx
    simpa only [if_pos hx,decide_eq_true_eq] using hc.2
  · rename_i hx
    exact topCheck.sound (by simpa only [if_neg hx] using hc.2)

end Rush19
end Aster71.Layers
end

set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset Track19

namespace Road19
def fastRun (H : Drift19) (L : Keys) (Fx : Field19) : Road19 → Bool
  | .stop => L.all fun p => decide (Fx.irrelevant p.1 H)
  | .ticket Fy G F p l r =>
      Rush19.tile G F H Fy.V Fy.E (l != 0) (Rush19.grade G F H Fy 0 p) (Rush19.grade G F H Fy 1 l) (Rush19.grade G F H Fy 2 r) &&
      L.all fun x => decide (Fx.irrelevant x.1 H ∨
        ((Fx.restrict x.1 H).within Fy ∧ G.pools x.1 F))
  | .fork n s t => fastRun H L (Fx.left n) s && fastRun H L (Fx.right n) t
  | .divide n s t => fastRun H (yes L n) Fx s && fastRun H (no L n) Fx t

universe v
variable {H : Drift19} {L : Keys} {Fx : Field19} {R : Road19}
theorem fastRun.sound (hc : fastRun H L Fx R = true) : rules.{v} H L Fx := by
  induction R generalizing L Fx with
  | stop =>
    intro α j g t D K S b u m see wide A k hk h hf hh hx
    simp only [fastRun,List.all_eq_true,decide_eq_true_eq] at hc
    exact (((Field19.real h hf hh).live hx).1 (hc _ hk)).elim
  | ticket Fy G F p l r =>
    intro α j g t D K S b u m see wide A k hk h hf hh hx
    simp only [fastRun,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hc
    have ha := (Field19.real h hf hh).live hx
    have hb := (hc.2 _ hk).resolve_left ha.1
    have hs := ha.2.up hb.1
    exact hotTile.sound (Rush19.tile.sound hc.1) hb.2 h hf hh hs.2 hs.1
  | fork n s t ih il =>
    simp only [fastRun,Bool.and_eq_true] at hc
    exact rules.fork n (ih hc.1) (il hc.2)
  | divide n s t ih il =>
    simp only [fastRun,Bool.and_eq_true] at hc
    exact rules.divide n (ih hc.1) (il hc.2)

theorem route.fast {h n : ℕ} {L : List Anchor19} (R : Road19)
    (hx : fastRun (Track19.band h) (pick L n) Fx R = true) :
    route.{v} h L n Fx := fastRun.sound hx

end Road19
end Aster71.Layers
end


namespace Aster71.Layers.Road19
def p (n a l r : ℕ) : Road19 :=
  .ticket ⟨⟨Nat.mod (n) 512,Nat.mod (Nat.shiftRight n 9) 256,Nat.mod (Nat.shiftRight n 17) 512,Nat.mod (Nat.shiftRight n 26) 256⟩,⟨13,3,Nat.mod (Nat.shiftRight n 34) 512,Nat.mod (Nat.shiftRight n 43) 256⟩⟩
    ⟨Nat.mod (Nat.shiftRight n 51) 268435456,Nat.mod (Nat.shiftRight n 79) 536870912,((Nat.mod (Nat.shiftRight n 108) 8589934592 : ℕ):ℤ)-268435456,Nat.mod (Nat.shiftRight n 141) 65536,Nat.mod (Nat.shiftRight n 157) 4⟩
    ⟨Nat.mod (Nat.shiftRight n 159) 256,Nat.mod (Nat.shiftRight n 167) 128,((Nat.mod (Nat.shiftRight n 174) 262144 : ℕ):ℤ)-70000,((Nat.mod (Nat.shiftRight n 192) 262144 : ℕ):ℤ)-100000,((Nat.mod (Nat.shiftRight n 210) 1048576 : ℕ):ℤ)-1000000,Nat.mod (Nat.shiftRight n 230) 262144,0,Nat.mod (Nat.shiftRight n 248) 536870912,false⟩ a l r

def deck : ℕ := 0xe81c78000000000000000000000000000000000000e03000000000000000000001f801c000000000000000000000000000000000003e00acc000000000000000000000000000db8400000000000000000000000000000000000000000060444400000100070000000000000000000000000000000008000c0000000000000000000000000000000c2040006000000000000000000000000000000010f9fd5cf000000000000000000000000000001fbfffeaff8000000000000000000000000000000000c000e0000000000000000000000000000114000005400c00000000000000000000000000000000000000400000000000000000000000000000000c00000000000000000000000000000000000000600010000000000000000000000000000000000002a0000000000000000000000000000000880000000000000000000000000000000000000000002000000000000000000000000000000000000000015700000000000000000000000000000000000000000200000000000000000000000008888000000000000000000000000000000000000000187c1aae000000c00000000040400400000000000000000000000000000000000000000080000000002300038000000000000000000000000000000010600fe0000000000000000000100040000e0000f3007f0000000084000000021800f0003f8001f8200000000000042000000ddef807e001fc000fc1000000000000210000006ef7e03fc00ffc007fffc0ffd80000037e00000046783fc1ffe01ff80000000000000004000000000003800ff800ffc0000c000000000000000000000080020000000000000000000000000000000000000000000100000000000000000000000000000000000000080000400000000000000000000000000000000060000200000000000000000000000000000000000000020000000000000000000000000000000000000010800000000000000000000000000000000000010000000000000000000000000000000000000008400000000000000000000000000000000000000c0000000000020000000008f000000000000000000000000000000000000000000000000000000007c000000000000000000000000000000e0000000000000000042800000010c00f8001f8001fc1000000000000002e000004000000000000000000000000000000000000000003080040000204000000000000000000000000000000000000000007d477c0000000000000000000000000000000033ea80e0000000000000000000000ab0057f8000000000000000000000000000d8000000000000000000000000000000000000000006ac1dffe00000000000000000000000000000000000000000000003000000000000000000000000000000000018fd5c78000000000000000000000000000000000780000000000000000000000002e80f80000000000000000020300000003ee60800000000000000000000000000000000000000200080000000000000000000000000000000000400300000000000000000000000000000000000000000000000000203e000009600000000020200200000000000000000000000000214000006ef7c07f000fe000fe080000000000010a00000377bf03fe007fe007fffe0ffec0000060000000640000000000000000000000000000000000000000000000300007000000000000000000000000000000000000000001fff5002000000000000000000020d001ec00000000000000000000000000000000000000000000001f570e000000000000000000000001c0000800000000000000000000000000000180080000000000000000000000000000000004f7ff000000000000000000000000000000000000000000000000000a0038000000000000000000000020008c0000005001c0000000000000000000000000000001fbfd5ff0000000000000000000000000045cc79fdfeaff800000000000000000010400200001020000000000000000000000000017dff800000000000000000000000000000000000000000000003fbfd5ff00000000000000000001dfffffbbb8000000000000000000000000000000000000000fdfffffffff80000000000000000003757fffff800000000000000000000000000000000000000000000018080000000000000000000000000000000007a801000000000000000000000000000000700000000000000000000000000000000000000060f00000000000000000000000000000000008fffffffffffe00000000000000000005d01e0000000000000000000000000000000000000000000000000000c07f68000000007c0000000000000000000000000000000000000000000000000000007c0000000000000004000000000001000f8001c00000000000000000000000000000000000000000001f5702000000000000000000000006017ff3e7f7fabfe00000000000000000000000000000002060002000000000000000000000000000000180000150030000000000000000000006affffff0000000000000000000000000000000000000001e3f1fab8f000000000000000000000000000000f1f8fffc7fe00000000000000000000000044450000000000000000000000000000000000000007dffff57fe000000000000000000000000000000000000000300000000000000000000000000000000000200180000000000000002c00000000000000000000000000000000000000000000000000000000000020000000403fffff60000000000000000000000000000000000000000001a007c00000000000000000000000000000000000000000000000000000e00000000000000000000000000000006021100000000000000000000000000011114000005000c0000000000000000000000000888bf7ffffffffe000000000000000000000000000000008000800000000000000000000000000000000003c003c000000000000000000003ffffffee00000000000000000000000000000000000000000000f55cf80000000000000000000000000000000000541070000000000000000000c00200000000000000000000000000000000000000000000000000141d1c00000000000000000000000000000000002a003000000000000000000000001ffa00000000000000000000000000000000000000000ffffff57fe000000000000000000000000000180001ef0fff000000000c00000000000003ffff3ffff08380000000000000000000000000000000000037c7ffe000000000000000000000000000000001fa07fe00000000000000000000000000000182060003000000000000000000000000000000030f8fd5c7800000000000000000000000000000fffffeaffc0000000000000000000000000000000000217f7000000000000000000074bfe04eee00000000000000000000000000000000000000000007fd5ff8000000000000000000000000000000000040f47000000000000000000000000000004081800040000000000000000000003fc1fe0000000000000000000000000000000000000000000b1f9f540700000000000000000000000f807ffc78fcfaa038000000000000000000007fffffffffffffd505c000000000000000000003741fc000418000000000000000000000000000000000000000037c03fc0000000000000000000000000001ffffe41fe000012c04000000024400400000000000000000000000000000000000420c001800008000000000000000000000000002106000c00004000030c000d0000004800000033083400600002000018600068000001bf00000023be1ffcffffefffff3cfffc000000000000000000020000000000000000000000000000000000000000000008001020600010000000000000000000000dd47fb0000000000000000000000000000000000000000000c7e7d541c000000000000000000000006003ff1e3f3eaa0e000000000000000000001babfffffffffff55170000000000000000001f82000000000000000000000000000000000000038ffc000100000000000000000000000000000000000000000000001400600000000000000000000000000bb00000000000000000000000000000000000000000001feaffc00000000000000000000000000000000000a8018000000000000000000000000000000c0e0007000000000000000000000000000000030f8fd5cf800000000000000000db0800400002040000000000000000000000000027bff9fdc00c101000000000000000000000000000002011ff1e7f7ffffffc0000000000000005b4100080000408000000000000000000000000005f7fe3fa001020200000000000000000000000000000c02ffe7cfefffffff8000000000000000000000100000ffffffabfe00000000000000000000000000000000000aa00e00000000000000000000000204444000001000700000000000000000000000000000708180008000000000000000000000000000000063f3fabbe00000000000000000000000000000010f8355c000000003fe000000467c7ff9ffffdfffff7dfffe00000000000000000000000000000000000000f00000008e800000000003f0001c0000000000000000000008000000000000000f000780000000000000000000000000003dffffffffffffffa8010000000000000000000000000000000000008003800000000000000000001e003f5000000000000000000000000000000000000000000000002a0000000000000000000000800000000000000000010000000000000000000800300001000004100000000000000000000000400180000800002080003c0bf018000000ff730400000000000000000000000000000000000021c0078003fc003ff7c7ffe0000000000000000000000000078000fc000000000000000000000000000000001113efffea004000000000000000000000000000000000002a001000000000000000000000000000000000000000600000000000000000006e83f0000830000000007f20000000007c0000000000000000000000000000000000000000000000000000000000f51878000000000000000000000000000000000015007000000000000000036000000000000000000000000000000000000000800000000000000000000000000000000000000000000000bb000000200040000000000000000000000000000479fdfeaffc0000000000000000000000000000000003d573c00000000000000000000001607fff3e7ffeabbe000000000000000000000000000000000000a000000000000000000000000000000000000005000c000000000000000368000000000100000000000000000000000000000000080003800010000000000000000000000000be0ff0057f800000000000000000000000000005f2fe01000000000000000000000000000000007fffd3f0000830000000000000000000000000000001607fff3e7ffffffffc00000000000000000000000000000000000000e0000000000000000000000000001fffffeaff8000000000000000000000000000000c3e3f573c00000000000000000000000000000027ffeabfe00000000000000000000000301fff9f3fff55ff00000000000000000000000580fffcf9fffaaef8000000000000000000000000000000001000080000000000000000000000000000000040600020000000000000000000000000000bb8f3fbffffffe00000000000000001f8e004000010400000000000000000000000000038ffdffd1041010000000000000000000000000000000000000008c00078000000008000000000000000f0007fc000300000000000000000000000000000000019fffaaef80000000000000001082001800078000fc00000000000000000000000000000001111fffffffffffc0000000000000000000000000000000002a00fe00000000000000000000000000008202000100000000000000000000000000000000101c000e000002000000000000000000000000000000000000000000000000000000bfffff7770000000000000000000000000000000000000000618180008000000000000000001690000000001000000000000000000000000000000000000000021f1fab8f0000000000000000001bfff4fe00020c000000000000000000000000000000580fffcf9fffffffff0000000000000000000000000000fffffffffff800000000000000036800000000080000000000000000000000000000bfffcfe00020c000000000000000000000000000000180fffcf9fffffffff00000000000000000000000000000000203ff0000000000000000000000000000001effffabff000000000000000000000000000000000002a007000000000000000000000000000000000015003f0004000000000000000000000000000000000080000003100000000001c007fe007ff800060000000000000000000000000000000000007fcfffc0000003fe00000246787fc1fff01ffe000180000000001ff0000013bbf3ffdffffffffffffffff0000000000000004220600100000000000000003c000000000000021103000800000000000000001fdf00c000001fc8000000000000000000000000
def d (i : ℕ) (l r : Road19) : Road19 :=
  .divide (Nat.mod (Nat.shiftRight deck (Nat.mul 157 i)) 182687704666362864775460604089535377456991567872) l r
end Aster71.Layers.Road19
end
