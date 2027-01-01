import ProximityPrize.SubmissionLower.CoastStock18
set_option linter.all false

set_option Elab.async false

private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
namespace Iris71.Certificate.Corridor.Auction
set_option autoImplicit false
open Finset
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
def ceiling(n d:ℕ):=(n+d-1)/d
/-- Upper bounds on the jet moments in the three exceptional ranges. -/
def quota(group horizon:ℕ):=
 match group with
 | 4 | 5=>if horizon=5200000 then 13000000000000000 else 0
 | 1=>if horizon=5400000 then 12175514329490000 else
     if horizon=5000000 then 10270927734375000 else 0
 | 2=>if horizon=5600000 then 15759884622465000 else 0
 | 3=>if horizon=5400000 then 10941160156250000 else 0
 | _=>0
variable{ι:Type*}{I:Finset ι}{r:ι→Dual.Entry}
variable{a:Lot}{n k:ℕ}
theorem ceil_ge(x d:ℕ)(hd:0<d):x≤ceiling x d*d:=by
 have h:=Nat.mod_add_div (x+d-1) d
 have h':=Nat.mod_lt (x+d-1) hd
 rw[ceiling,Nat.mul_comm]
 omega
theorem sum_steps(h:a.Full I r)(hd:0<a.denom)
  (hi:(∑i∈I,a.pay (r i))≤budget n):
  (∑i∈I,a.units (r i))*a.denom≤(a.steps+1)*n:=by
 have bound (i:ι) (h':i∈I):
   (a.units (r i):ℚ)*budget a.denom≤((a.steps:ℚ)+1)*a.pay (r i):=by
  by_cases hu:a.units (r i)=0
  · rw[hu,Nat.cast_zero,zero_mul]
    exact mul_nonneg (by positivity) (h.1 i h')
  have hlt:a.units (r i) < ⌈(((a.steps:ℚ)+1)*a.pay (r i)/budget a.denom)⌉₊ := by
   unfold Lot.units at *
   omega
  exact((lt_div_iff₀ (by unfold budget;positivity:0<budget a.denom)).mp
   (Nat.lt_ceil.mp hlt)).le
 have hq:=sum_le_sum bound
 rw[←sum_mul,←Nat.cast_sum,←mul_sum] at hq
 have hx:=hq.trans (mul_le_mul_of_nonneg_left hi (by positivity))
 apply(Nat.cast_le (α:=ℚ)).mp
 unfold budget at hx
 push_cast at hx ⊢
 linarith only[hx]
def squeeze(a:Lot)(n:ℕ):=
 if a.steps=0 then a.weight*ceiling n 100000000
 else ceiling (a.weight*100000000*n*(a.steps+1)) (a.denom*a.steps)
theorem shrink(h:a.Full I r)(hd:0<a.denom)
  (hi:(∑i∈I,a.pay (r i))≤budget n):
  (∑i∈I,a.collect (r i))≤budget (squeeze a n):=by
 unfold Lot.collect squeeze
 by_cases hs:a.steps=0
 · simp only[hs,ite_true,←mul_sum]
   refine le_trans (mul_le_mul_of_nonneg_left hi (Dual.val_nn _)) ?_
   have hu:=Nat.cast_le (α:=ℚ) |>.mpr (Nat.mul_le_mul_left a.weight (ceil_ge n 100000000 (by decide)))
   unfold value rat budget
   push_cast at hu ⊢
   linarith only[hu]
 simp only[hs,ite_false,←sum_div,←mul_sum,←Nat.cast_sum]
 apply(div_le_iff₀ (by positivity:(0:ℚ)<a.steps)).mpr
 have hh:=Nat.mul_le_mul_left (a.weight*100000000) (sum_steps h hd hi)
 have hc:=ceil_ge (a.weight*100000000*n*(a.steps+1)) (a.denom*a.steps)
  (Nat.mul_pos hd (Nat.pos_of_ne_zero hs))
 have hl:a.weight*100000000*(∑i∈I,a.units (r i)) ≤
   ceiling (a.weight*100000000*n*(a.steps+1)) (a.denom*a.steps)*a.steps:=by
  apply Nat.le_of_mul_le_mul_right _ hd
  rw[mul_assoc,show ceiling _ _*a.steps*a.denom =
   ceiling (a.weight*100000000*n*(a.steps+1)) (a.denom*a.steps)*(a.denom*a.steps) by ring]
  exact hh.trans (by rw[show a.weight*100000000*((a.steps+1)*n) =
   a.weight*100000000*n*(a.steps+1) by ring];exact hc)
 have hu:=(Nat.cast_le (α:=ℚ)).mpr hl
 unfold value rat budget
 push_cast at hu ⊢
 linarith only[hu]
def group(lane:ℕ)(i:Bin):=if lane=0 then
 if i.lo=4830∨i.lo=5380∨i.lo=5570 then 4 else
 if i.lo=6600∨i.lo=6630∨i.lo=6760 then 5 else
 if 5650≤ i.lo∧i.lo≤6190 then 1 else
 if 6220≤ i.lo∧i.lo≤6570 then 2 else
 if 6820≤ i.lo∧i.lo≤6960 then 3 else 0
 else 0
def Lot.trimmed(g:ℕ)(a:Lot):=
 if a.slot=0∧0<quota g a.stop then min a.price (squeeze a (quota g a.stop)) else a.price
def Lot.Trim(a:Lot)(g:ℕ)(I:Finset ι)(r:ι→Dual.Entry):Prop:=
 a.slot=0→0<quota g a.stop→(∑i∈I,a.pay (r i))≤budget (quota g a.stop)
theorem Lot.trim_bound{g:ℕ}(ha:a.Full I r)(hd:0<a.denom)(hr:a.Trim g I r):
  ∑i∈I,a.collect (r i)≤budget (a.trimmed g):=by
 unfold trimmed
 split
 · rename_i h
   rcases le_total a.price (squeeze a (quota g a.stop)) with hy|hy
   · rw[min_eq_left hy]
     exact total ha hd
   rw[min_eq_right hy]
   exact shrink ha hd (hr h.1 h.2)
 exact total ha hd
theorem lots_trim{g:ℕ}{l:List Lot}
  (h:∀a∈l,a.Full I r)(hd:∀a∈l,0<a.denom)(he:∀a∈l,a.Trim g I r):
  ∑i∈I,(l.map (fun a=>a.collect (r i))).sum≤budget (l.map (Lot.trimmed g)).sum:=by
 induction l with
 | nil=>simp[budget]
 | cons a l ih=>
  simp only[List.map_cons,List.sum_cons,sum_add_distrib]
  rw[show budget (a.trimmed g+(l.map (Lot.trimmed g)).sum) =
   budget (a.trimmed g)+budget (l.map (Lot.trimmed g)).sum by unfold budget;push_cast;ring]
  exact add_le_add (Lot.trim_bound (h a (by simp)) (hd a (by simp)) (he a (by simp)))
   (ih (fun x hx=>h x (List.mem_cons_of_mem _ hx)) (fun x hx=>hd x (List.mem_cons_of_mem _ hx))
    (fun x hx=>he x (List.mem_cons_of_mem _ hx)))
def Scheme.thin(s:Scheme)(g upper:ℕ):=
 s.main*upper*500000+(s.lots.map (Lot.trimmed g)).sum
theorem Scheme.thin_bound{s:Scheme}{upper limit g:ℕ}(hs:s.valid upper limit=true)
  (hc:s.Covers I r)(hq:(∑i∈I,(r i).Q)≤rat 200 upper)
  (hr:∀a∈s.lots,a.Trim g I r):
  ∑i∈I,(r i).N≤budget (s.thin g upper):=by
 simp only[valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hs
 apply le_trans (sum_le_sum hc.2)
 unfold charge
 rw[sum_add_distrib,←mul_sum]
 refine le_trans (add_le_add (mul_le_mul_of_nonneg_left hq (Dual.val_nn s.main))
  (lots_trim hc.1 hs.2 hr)) ?_
 unfold budget value rat thin
 push_cast
 exact le_of_eq (by ring)
open Settlement
def wide(d:Frame):=d.bill-d.trim +
 max d.trim (max (Frame.four 6-2435/1000*d.pay) (Frame.four 7-2499/1000*d.pay))
def adjust(k M E:ℕ)(i j:Bin):=
 budget ((fees k i).thin (group k i) i.hi)+wide (mkFrame M E i j)<26494/100
instance (k M E:ℕ) (i j:Bin):Decidable (adjust k M E i j):=by unfold adjust;infer_instance
def testWindow(k M E:ℕ):=(lane k).all fun i=>(lane k).all fun j=>
 if i.lo=j.lo∨i.hi=j.lo then decide (adjust k M E i j) else true
theorem adjust_of_test{k M E:ℕ}{i j:Bin}
  (ok:testWindow k M E=true)(hi:i∈lane k)(hj:j∈lane k)
  (adjacent:i=j∨i.hi=j.lo):
  adjust k M E i j:=by
 have h:=List.all_eq_true.mp (List.all_eq_true.mp ok i hi) j hj
 have he:i.lo=j.lo∨i.hi=j.lo:=adjacent.imp (fun h=>congrArg Bin.lo h) id
 simpa only[ite_eq_left he,decide_eq_true_eq] using h
set_option maxRecDepth 36000
set_option maxHeartbeats 4000000
theorem tight0:testWindow 0 11912438 15959=true :=Kq
theorem tight1:testWindow 1 12176043 16374=true :=Kq
theorem tight2:testWindow 2 12559854 17484=true :=Kq
theorem tight3:testWindow 3 12113000 16095=true :=Kq
theorem tight4:testWindow 4 13706000 10751=true :=Kq
end Iris71.Certificate.Corridor.Auction
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open Iris71.Geo Iris71.Dual
open scoped Classical
variable{M C G:ℕ}{N:Net Ω (Fin 5)}{E:ℚ}{L:Layers (value M)}
variable{k f:ℕ}{i j:Bin}
set_option maxHeartbeats 2100000
set_option maxRecDepth 22000
structure Statement(N:Net Ω (Fin 5)) (C M slope k:ℕ) (E:ℚ) (i j:Bin) (card:ℕ) where
 children:Children N C i j
 roots:Finset (Ideal R)
 row:Ideal R→Entry
 credit:(∑a∈roots,(row a).Q)≤children.due firstProjection E
 grid:∀a∈(fees k i).lots,GridBound roots row a
 quotes:∀a∈roots, ∃x:Quote,x.Applies (row a)∧10000000000000000≤x.score (fees k i)
 loss:(card:ℚ)/Settlement.scale≤(∑a∈roots,(row a).N)+(Settlement.mkFrame M slope i j).bill ∨
  ((card:ℚ)/Settlement.scale≤(∑a∈roots,(row a).N)+wide (Settlement.mkFrame M slope i j)) ∧
  (∀b∈(fees k i).lots,b.Trim (group k i) roots row)
theorem Statement.bound{slope card:ℕ}(a:Statement N C M slope k E i j card)(hk:k≤4)
  (s:Selection N G C E L f (Settlement.lane k) i j)
  (hf:(Settlement.mkFrame M slope i j).safe (Settlement.price k i)):
  (ok:testWindow k M slope=true)→card<264940000000000000:=by
 intro ok
 have hq:=(max_lt_iff.mp (a.children.both s)).1
 have hv:=verified k hk i s.located.row
 have cover:(fees k i).Covers a.roots a.row:=by
  constructor
  · intro b hb
    obtain⟨n,w,ℓ,lo,hi,hg,hm,hc⟩:=a.grid b hb
    exact Lot.of_grid hg hm hc
  intro b hb
  obtain⟨x,hx,hc⟩:=a.quotes b hb
  exact Quote.charge hx hv hc
 have hu:=a.credit.trans hq.le
 rcases a.loss with he|⟨he,ht⟩
 · exact Scheme.below hv cover hu hf he
 have hw:=adjust_of_test ok s.located.row s.located.chosen s.located.adjacent
 have ht':=Scheme.thin_bound hv cover hu ht
 apply(Nat.cast_lt (α:=ℚ)).mp
 unfold adjust at hw
 unfold Settlement.scale at he
 push_cast
 linarith only[ht',he,hw]
end Iris71.Certificate.Corridor.Auction
end
noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Atlas71.Multi Iris71 Iris71.Geo Iris71.Geo.Radial.Quintic
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Auction
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable{g f:Decoders}{w:K}{t:Finset K}{r:I→K}
variable{B V:Polynomial K}{a h m:ℕ}
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
theorem adjusted(h m:ℕ)(hl:1075≤h):
  testWindow (band h m) (panel h m).mass (panel h m).slope=true:=by
 unfold band panel
 split_ifs
 · exact tight0
 · exact tight1
 · exact tight2
 · exact tight3
 · exact tight4
end Atlas71.Physical.Mixed.Numeric
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
set_option backward.isDefEq.respectTransparency false
open Finset Settlement Iris71.Dual
open scoped Classical
variable{ι:Type}{I:Finset ι}{r:ι→Dual.Entry}{s:Scheme}
set_option maxHeartbeats 3400000
set_option maxRecDepth 35000
def spare(k:ℕ):=(lane k).all fun i=>decide (100000000≤(fees k i).main)
theorem spare_value{k:ℕ}(hk:k≤4){i:Bin}(hi:i∈lane k):1≤value (fees k i).main:=by
 have h:spare k=true:=by interval_cases k<;>decide+kernel
 have hv:100000000≤(fees k i).main:=of_decide_eq_true (List.all_eq_true.mp h i hi)
 exact(show(1:ℚ)≤value 100000000 by norm_num[value,rat]).trans (Dual.val_le.mpr hv)
theorem combined{upper:ℕ}{x:ℚ}{y:ℕ}(hc:s.Covers I r)
  (h₀:1≤value s.main)(hx:0≤x)
  (hq:(∑i∈I,(r i).Q)+x≤rat 200 upper)
  (hl:(∑i∈I,(s.lots.map (fun a=>a.collect (r i))).sum)≤budget y):
  (∑i∈I,(r i).N)+x≤budget (s.main*upper*500000+y):=by
 have hu:=sum_le_sum hc.2
 unfold Scheme.charge at hu
 rw[sum_add_distrib,←mul_sum] at hu
 have hh:=mul_le_mul_of_nonneg_left hq (show 0≤value s.main from Dual.val_nn s.main)
 have he:=mul_le_mul_of_nonneg_right h₀ hx
 have hy:value s.main*rat 200 upper+budget y=budget (s.main*upper*500000+y):=by
  unfold budget value rat;push_cast;ring
 rw[←hy]
 linarith only[hu,hh,he,hl]
theorem weighted{k M e:ℕ}{i j:Bin}{card:ℕ}{x:ℚ}
  (hk:k≤4)(hi:i∈lane k)(hj:j∈lane k)(hadj:i=j∨i.hi=j.lo)
  (hs:(mkFrame M e i j).safe (price k i))(ok:testWindow k M e=true)
  (hc:(fees k i).Covers I r)
  (hx:0≤x)(hq:(∑a∈I,(r a).Q)+x≤rat 200 i.hi)
  (loss:(card:ℚ)/scale≤(∑a∈I,(r a).N)+x+(mkFrame M e i j).bill ∨
   ((card:ℚ)/scale≤(∑a∈I,(r a).N)+x+wide (mkFrame M e i j)) ∧
   (∀b∈(fees k i).lots,b.Trim (group k i) I r)):
  card<264940000000000000:=by
 have hv:=verified k hk i hi
 simp only[Scheme.valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hv
 have hu (y:ℕ):=combined (y:=y) hc (spare_value hk hi) hx hq
 apply(Nat.cast_lt (α:=ℚ)).mp
 push_cast
 rcases loss with he|⟨he,ht⟩
 · obtain⟨_,_,_,_,_,_,_,_,_,_,hb⟩:=hs
   have hr:(∑a∈I,(r a).N)+x≤budget (price k i):=by
    rw[←hv.1]
    exact hu _ (Scheme.total_lots hc.1 hv.2)
   unfold budget at hr
   unfold Settlement.scale at he
   linarith only[hr,hb,he]
 have hw:=adjust_of_test ok hi hj hadj
 have hr:(∑a∈I,(r a).N)+x≤budget ((fees k i).thin (group k i) i.hi):=
  hu _ (lots_trim hc.1 hv.2 ht)
 unfold adjust at hw
 unfold Settlement.scale at he
 linarith only[hr,he,hw]
end Iris71.Certificate.Corridor.Auction
end
end
