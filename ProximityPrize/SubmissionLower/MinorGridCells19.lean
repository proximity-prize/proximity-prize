import ProximityPrize.SubmissionLower.FixedManyScene19
import ProximityPrize.SubmissionLower.FixedManyCells19
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
section
section
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers.MinorJoint19
open Tests Finset
structure Bounds{α:Type*} (I:Finset α) (b u:α→ℕ) (m:α→ℚ):Prop where
 card:2≤I.card
 hB: ∑i∈I,b i≤335
 hU: ∑i∈I,u i≤145
 hD: ∑i∈I,(u i-b i)≤81
 localFee:∀i∈I,Frugal19 (b i) (u i) (m i) ∧
  m i≤((naa8*nag0 (b i) (u i):ℕ):ℚ)
 mass:((naa8*nae2 (∑i∈I,b i) (∑i∈I,u i)
  (∑i∈I,(u i-b i)):ℕ):ℚ)≤ ∑i∈I,m i
def allTo(f:ℕ→Bool):ℕ→Bool
 | 0=>f 0
 | n+1=>f (n+1) && allTo f n
theorem allTo.atIndex{f:ℕ→Bool}{i n:ℕ}(h:allTo f n=true)(hi:i≤n):f i=true:=by
 induction n with
 | zero=>simpa[show i=0 by omega] using (show f 0=true from h)
 | succ n ih=>
  rw[allTo,Bool.and_eq_true] at h
  rcases hi.eq_or_lt with h'|h'
  · exact h' ▸ h.1
  exact ih h.2 (by omega)
def axB(a:ℕ):ℕ:=[114,800,1500,2600,6200].getD a 114
def axU(a:ℕ):ℕ:=[10900,8391,6723,5821,4488].getD a 10900
def toll(i b u:ℕ):=axB i*b+axU i*u
def good(b u n:ℕ):Prop:=
 n≤122000∧(19≤u→n≤84000) ∧
 n≤114*b+10900*u∧n≤800*b+8391*u∧n≤1500*b+6723*u ∧
 n≤2600*b+5821*u∧n≤6200*b+4488*u
instance (b u n:ℕ):Decidable (good b u n):=by unfold good;infer_instance
variable{a b u n B U:ℕ}{m:ℚ}
theorem good.toll_le(h:good b u n)(ha:a≤4):n≤toll a b u:=by
 unfold good at h
 interval_cases a<;>norm_num[toll,axB,axU,List.getD]<;>omega
theorem ax_mono(ha:a≤4):114≤axB a∧979≤axU a:=by
 interval_cases a<;>decide
private def validSmall(b u:ℕ):Bool:=
 if 3≤u∧u≤3*b then decide (good b u (nag0 b u)) else true
private theorem small_table:
 allTo (fun b=>allTo (validSmall b) 24) 61=true:=by decide+kernel
theorem goodPrice(h:Frugal19 b u m):good b u (nag0 b u):=by
 obtain⟨hb,hu⟩:=nai8.small h.small h.us h.ux
 have hu₀:=h.us
 by_cases hl:u≤24
 · by_cases hk:b≤61
   · have hn:allTo (validSmall b) 24=true:=allTo.atIndex (f:=fun j=>allTo (validSmall j) 24) small_table hk
     have hh:=allTo.atIndex hn hl
     rw[validSmall,if_pos ⟨hu₀,h.ux⟩,decide_eq_true_eq] at hh
     exact hh
   rw[nag0]
   try dsimp only
   rw[if_pos hl,if_neg hk]
   unfold good
   omega
 have h₁:¬(30≤b∧36≤u):=fun h'=>h.small
  ((nai8.checked (b:=30) (u:=36) (by decide) (by decide) (by decide+kernel)).mono h'.1 h'.2)
 have h₂:¬(22≤b∧37≤u):=fun h'=>h.small
  ((nai8.checked (b:=22) (u:=37) (by decide) (by decide) (by decide+kernel)).mono h'.1 h'.2)
 unfold nag0
 try dsimp only
 rw[if_neg hl]
 unfold nau9 good
 split_ifs<;>omega
theorem base_target(B U d:ℕ)(hx:B≤335)(hy:U≤145):
  84164+114*B+979*U≤nae2 B U d:=by
 unfold nae2
 try dsimp only
 split_ifs<;>omega
section
variable{α:Type*}{I:Finset α}{p q:α→ℕ}{w:α→ℚ}
theorem whole(h:Bounds I p q w):
  ((naa8*(84164+114*(∑i∈I,p i)+979*(∑i∈I,q i)):ℕ):ℚ)≤ ∑i∈I,w i:=
 (Nat.cast_le.mpr (Nat.mul_le_mul_left _ (base_target _ _ _ h.hB h.hU))).trans h.mass
theorem parts(h:Bounds I p q w){D:Finset α}(hd:D⊆I)(ha:a≤4):
  ∑i∈D,w i≤((naa8*toll a (∑i∈D,p i) (∑i∈D,q i):ℕ):ℚ):=by
 unfold toll
 rw[mul_sum,mul_sum,←sum_add_distrib,mul_sum,Nat.cast_sum]
 refine sum_le_sum fun i hi=> ?_
 obtain⟨hl,hu⟩:=h.localFee i (hd hi)
 exact hu.trans (Nat.cast_le.mpr (Nat.mul_le_mul_left _ ((goodPrice hl).toll_le ha)))
theorem Bounds.minimum(h:Bounds I p q w):9≤ ∑i∈I,q i:=by
 have hm:=Nat.cast_le (α:=ℚ) |>.mp ((whole h).trans (parts h (Subset.refl _) (a:=0) (by decide)))
 norm_num[toll,axB,axU,List.getD,naa8] at hm
 omega
end
end Aster71.Layers.MinorJoint19
end
end
section
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers.MinorJoint19
open Tests Finset
private def bank(z:ℕ):ℕ:=
 [0,
 0,
 0,
 1397257753201165152712593902443988712234937057944869703500972885855217693591731845006470383320621063856046006181535487725271017663606665260724864010898762272849057486699984869008904222689000600191223064155471659990482526835465180522833546340041994570231411945458726092135252723958810193617523065987383427072,
 1525839767066430631994526871320758607006995973933792685086404217793918385253241372618920274974577366180587748262071556934176965896444986158243799905356351664555962446672680120015254468644374567916339424958074595440315284159749064044230363004106873781174013009207480834434295581705410733305506541498460536832,
 1654421780931696111276459840197528501779054889922715666671835549732619076914750900231370166628533668505129490342607626143082914129283307055762735799813941056262867406645375371021604714599748535643158492571762957899877618822044687659256060568180426956635705484074835285771809640412738693105354682295625187328,
 2136175726213557440319435363589159707525035628494547104345251606729617668339873263686015760692023281214412550671016098779117200174984216018467015617728852774510298377228583879848141305197166636576071166670793977778201167198689398538539591041821140645905691579131063518561452320183527221338669934202297778176,
 2753026507396524366261295126280650482711526268132073621337760849816877786470688304152142040919936315566014134678707801463975335830653920804164524082059584819006663384652684127924445291319941704430875537179902974639618654844197893245715080477044847643259109900969848888695904451503820690695697176890775175168,
 4373588488811753623477923644024207056488708805979132932586147070017635503711246717161052175398632245862988557367064060393553303391859558515894846138540070296753534541257675071691432039952730295730000041703398246208776993048714000847063577444080940344587921118832284209014760417340360127344666454391095558144,
 6535737912627481079430053826676718427045803497971535842272370060344200534230083260473601253523792121550932797698638242831043124909780203848048415771990924067874956962584543565270836669964397643322662068973198209753730468056145570222843449515852013848501981798584371633633044761657874585943623088125648044032,
 7671545701770659479753795051754852497532323922540355512943680159136056643906750754383575296469781779430728915515179108289092528790158185133824196195787492577327702693465348365016089075408080111971724787653924602605940354762502820847078914788995081759591349995246419051486410204496284555268141491495674839040].getD z 0
def rest(r z:ℕ):ℕ:=(bank z >>> (17*r))%131072
def edge(B U:ℕ):Prop:=
 (U≤10∨(U=11∧B≠21)∨(U=12∧47≤B))
instance (B U:ℕ):Decidable (edge B U):=by unfold edge;infer_instance
def eligible(r z:ℕ):Prop:=(z=0∧r=0)∨(3≤z∧z≤3*r)
instance (r z:ℕ):Decidable (eligible r z):=by unfold eligible;infer_instance
private def valid(b u r z:ℕ):Bool:=
 if eligible r z then
  let v:=nag0 b u+rest r z
  decide ((u+z≤10→v≤rest (b+r) (u+z)) ∧
      (3≤z→edge (b+r) (u+z)→v<nae2 (b+r) (u+z) 0))
 else true
private def row(u:ℕ):Bool:=allTo (fun b=>
 if u≤3*b then allTo (fun z=>allTo (fun r=>valid b u r z) (59-b)) (12-u)
 else true) 59
private theorem ok3:row 3=true :=Kq
private theorem ok4:row 4=true :=Kq
private theorem ok5:row 5=true :=Kq
private theorem ok6:row 6=true :=Kq
private theorem ok7:row 7=true :=Kq
private theorem ok8:row 8=true :=Kq
private theorem ok9:row 9=true :=Kq
private theorem ok10:row 10=true :=Kq
private theorem rows{u:ℕ}(hu:3≤u)(hz:u≤10):row u=true:=by
 interval_cases u
 · exact ok3
 · exact ok4
 · exact ok5
 · exact ok6
 · exact ok7
 · exact ok8
 · exact ok9
 · exact ok10
theorem transition{b u r z:ℕ}(hu:3≤u)(hw:u≤3*b)(hz:u≤10)
  (hb:b+r≤59)(h₀:u+z≤12)(h:eligible r z):
  (u+z≤10→nag0 b u+rest r z≤rest (b+r) (u+z)) ∧
  (3≤z→edge (b+r) (u+z)→nag0 b u+rest r z<nae2 (b+r) (u+z) 0):=by
 have t:=rows hu hz
 unfold row at t
 have t₁:=allTo.atIndex t (by omega:b≤59)
 rw[if_pos hw] at t₁
 have t₂:=allTo.atIndex t₁ (by omega:z≤12-u)
 have t₃:=allTo.atIndex t₂ (by omega:r≤59-b)
 change valid b u r z=true at t₃
 rw[valid,if_pos h] at t₃
 exact of_decide_eq_true t₃
end Aster71.Layers.MinorJoint19
end
end
section
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers.MinorJoint19
open Tests Finset
structure Point(b u B U:ℕ) (m:ℚ):Prop where
 nice:Frugal19 b u m
 paid:m≤((naa8*nag0 b u:ℕ):ℚ)
 x:b<B
 y:u+3≤U
 fit:U-u≤3*(B-b)
 slab:∀i≤4,((naa8*(84164+114*B+979*U):ℕ):ℚ) ≤
  m+((naa8*toll i (B-b) (U-u):ℕ):ℚ)
 small:B≤59→U-u≤10→((naa8*nae2 B U 0:ℕ):ℚ) ≤
  m+((naa8*rest (B-b) (U-u):ℕ):ℚ)
variable{α:Type*}{I D:Finset α}{b u:α→ℕ}{m:α→ℚ}{i:α}
namespace Bounds
variable(h:Bounds I b u m)
include h
theorem narrow(hd:D⊆I):(∑i∈D,u i)≤3*(∑i∈D,b i):=by
 rw[mul_sum]
 exact sum_le_sum fun i hi=>(h.localFee i (hd hi)).1.ux
theorem entry(hd:D⊆I)(hn:D.Nonempty):3≤ ∑i∈D,u i:=by
 obtain⟨i,hi⟩:=hn
 exact(h.localFee i (hd hi)).1.us.trans (single_le_sum (fun _ _=>Nat.zero_le _) hi)
theorem near(hd:D⊆I):eligible (∑i∈D,b i) (∑i∈D,u i):=by
 rcases D.eq_empty_or_nonempty with rfl|hn
 · exact .inl (by simp)
 exact .inr ⟨h.entry hd hn,h.narrow hd⟩
theorem bounded(hd:D⊆I)(hb:(∑i∈D,b i)≤59)(hu:(∑i∈D,u i)≤10):
  ∑i∈D,m i≤((naa8*rest (∑i∈D,b i) (∑i∈D,u i):ℕ):ℚ):=by
 classical
 induction D using Finset.induction_on with
 | empty=>simpa only[sum_empty] using (Nat.cast_nonneg (α:=ℚ) (naa8*rest 0 0))
 | @insert i D hi ih=>
  rw[sum_insert hi] at hb hu
  rw[sum_insert hi,sum_insert hi,sum_insert hi]
  obtain⟨h₁,h₂⟩:=Finset.insert_subset_iff.mp hd
  obtain⟨hf,hq⟩:=h.localFee i h₁
  have he:=(transition hf.us hf.ux (by omega) hb (by omega) (h.near h₂)).1 hu
  refine(add_le_add hq (ih h₂ (by omega) (by omega))).trans ?_
  rw[←Nat.cast_add,←mul_add]
  exact Nat.cast_le.mpr (Nat.mul_le_mul_left _ he)
theorem point(hi:i∈I):Point (b i) (u i) (∑j∈I,b j) (∑j∈I,u j) (m i):=by
 classical
 have hd:I.erase i⊆I:=erase_subset _ _
 have hn:(I.erase i).Nonempty:=by
  apply card_pos.mp
  rw[card_erase_of_mem hi]
  have:=h.card
  omega
 have hb:=add_sum_erase _ b hi
 have hu:=add_sum_erase _ u hi
 have hm:=add_sum_erase _ m hi
 have hy:=h.entry hd hn
 have hx:=h.narrow hd
 have hb':(∑j∈I,b j)-b i= ∑j∈I.erase i,b j:=by omega
 have hu':(∑j∈I,u j)-u i= ∑j∈I.erase i,u j:=by omega
 obtain⟨hf,hq⟩:=h.localFee i hi
 refine⟨hf,hq,by omega,by omega,by omega,?_,?_⟩
 · intro a ha
   rw[hb',hu']
   exact(whole h).trans (hm.ge.trans (add_le_add le_rfl (parts h hd ha)))
 intro h₁ h₂
 rw[hb',hu']
 refine le_trans ?_ (h.mass.trans (hm.ge.trans
  (add_le_add le_rfl (h.bounded hd (by omega) (by omega)))))
 exact Nat.cast_le.mpr (Nat.mul_le_mul_left _ (nae2.mono le_rfl le_rfl (Nat.zero_le _)))
theorem not_edge(hb:(∑j∈I,b j)≤59):
  ¬edge (∑j∈I,b j) (∑j∈I,u j):=by
 intro ht
 have h₀:0<I.card:=by have:=h.card;omega
 obtain⟨a,ha⟩:=card_pos.mp h₀
 have p:=h.point ha
 have hx:=p.x
 have hy:=p.y
 have hu:(∑j∈I,u j)≤12:=by unfold edge at ht;omega
 have hn:=p.nice.us
 let r:=(∑j∈I,b j)-b a
 let z:=(∑j∈I,u j)-u a
 have eqb:b a+r= ∑j∈I,b j:=by unfold r;omega
 have equ:u a+z= ∑j∈I,u j:=by unfold z;omega
 have ht':=transition (b:=b a) (u:=u a) (r:=r) (z:=z) p.nice.us p.nice.ux
  (by omega) (by omega) (by omega) (.inr ⟨by omega,p.fit⟩)
 rw[eqb,equ] at ht'
 have hc:=ht'.2 (by omega) ht
 have hc':=(p.small hb (by omega)).trans (add_le_add p.paid le_rfl)
 rw[←Nat.cast_add,←mul_add] at hc'
 have hd:=Nat.cast_le (α:=ℚ) |>.mp hc'
 exact hd.not_gt (Nat.mul_lt_mul_of_pos_left hc (by decide))
theorem defect: ∑j∈I,u j≤(∑j∈I,b j)+81:=by
 refine le_trans ?_ (Nat.add_le_add_left h.hD _)
 rw[←sum_add_distrib]
 exact sum_le_sum fun _ _=>by omega
end Bounds
end Aster71.Layers.MinorJoint19
end
end
section
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers.MinorJoint19
open Tests Finset
variable{b u B U i:ℕ}{V E:Extent19}{m:ℚ}
def lower(V:Extent19)(i:ℕ):LinearBill19:=
 ⟨((84164:ℤ)+114*V.b1+979*V.u1)-axB i*V.b1-axU i*V.u1,axB i,axU i,0,0⟩
def upper(i:ℕ):LinearBill19:=
 if i≤12 then ⟨0,axB (i-8),axU (i-8),0,0⟩
 else ⟨if i=13 then 122000 else 84000,0,0,0,0⟩
def flatSpot(b u B U:ℕ):ℕ:=
 let n:=84164+114*B+979*U
 let q:=fun i=>n-toll i (B-b) (U-u)
 let d:=if B≤59∧U-u≤10 then nae2 B U 0-rest (B-b) (U-u) else 0
 max (nam3 b u) (max (q 0) (max (q 1) (max (q 2) (max (q 3) (max (q 4) d)))))
def shelf(E V:Extent19)(i:ℕ):LinearBill19:=
 if i=15 then ⟨flatSpot E.b0 E.u0 V.b0 V.u0,0,0,0,0⟩
 else if i<5 then lower V i else Track19.flat E (i-5)
def room(E V:Extent19):Prop:=E.b0=E.b1∧E.u0=E.u1∧V.b0=V.b1∧V.u0=V.u1
instance:Decidable (room E V):=by unfold room;infer_instance
def allow(E V:Extent19)(i:ℕ):Prop:=
 (i=15→ room E V)∧(5≤ i→i≠15→Track19.testFlat E (i-5))
instance:Decidable (allow E V i):=by unfold allow;infer_instance
theorem Point.low(h:Point b u B U m)(hv:V.has B U)(hi:i≤4):
  ((lower V i).eval b u B U:ℚ)≤ m:=by
 have hx:=h.x
 have hy:=h.y
 have hs:=h.slab i hi
 have hb:=mul_le_mul_of_nonneg_right (ax_mono hi).1 (Nat.zero_le (V.b1-B))
 have hu:=mul_le_mul_of_nonneg_right (ax_mono hi).2 (Nat.zero_le (V.u1-U))
 have hb':114*(V.b1-B)≤axB i*(V.b1-B):=hb
 have hu':979*(V.u1-U)≤axU i*(V.u1-U):=hu
 have aux:
   (lower V i).eval b u B U+(naa8:ℤ)*toll i (B-b) (U-u)
    ≤ (naa8:ℤ)*(84164+114*B+979*U):=by
  unfold lower LinearBill19.eval toll
  dsimp only
  rw[←mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h₁:114*((V.b1:ℤ)-B)≤axB i*((V.b1:ℤ)-B):=by
   rw[←Int.ofNat_sub hv.2.1];exact_mod_cast hb'
  have h₂:979*((V.u1:ℤ)-U)≤axU i*((V.u1:ℤ)-U):=by
   rw[←Int.ofNat_sub hv.2.2.2];exact_mod_cast hu'
  push_cast [Int.ofNat_sub (show b≤B by omega),Int.ofNat_sub (show u≤U by omega)]
  linarith only[h₁,h₂]
 have hh:=Int.cast_le (R:=ℚ) |>.mpr aux
 push_cast at hh hs
 linarith only[hh,hs]
theorem Point.high(h:Point b u B U m)(hi:8≤ i∧i≤14)(he:i=14→19≤u):
  m≤((upper i).eval b u B U:ℚ):=by
 have hg:=goodPrice h.nice
 apply h.paid.trans
 rw[←Int.cast_natCast,Int.cast_le,Int.natCast_mul]
 unfold LinearBill19.eval
 apply mul_le_mul_of_nonneg_left _ (by positivity)
 unfold upper
 split_ifs with a j
 · have t:=hg.toll_le (a:=i-8) (by omega)
   unfold toll at t
   dsimp only
   simp only[zero_mul,add_zero,zero_add]
   exact_mod_cast t
 · simpa using (Int.ofNat_le.mpr hg.1:(nag0 b u:ℤ)≤122000)
 · simpa using (Int.ofNat_le.mpr (hg.2.1 (he (by omega))):(nag0 b u:ℤ)≤84000)
theorem Point.spot(h:Point b u B U m):((naa8*flatSpot b u B U:ℕ):ℚ)≤ m:=by
 have hm:=(Nat.cast_nonneg _).trans h.nice.low
 have divide (a c:ℕ) (ha:((naa8*a:ℕ):ℚ)≤ m+((naa8*c:ℕ):ℚ)):
   ((naa8*(a-c):ℕ):ℚ)≤ m:=by
  by_cases hc:c≤a
  · rw[Nat.mul_sub,Nat.cast_sub (Nat.mul_le_mul_left _ hc)]
    exact sub_le_iff_le_add.mpr ha
  rw[Nat.sub_eq_zero_of_le (by omega:a≤c),mul_zero,Nat.cast_zero]
  exact hm
 unfold flatSpot
 dsimp only
 simp only[mul_max_of_nonneg _ _ (Nat.zero_le naa8),Nat.cast_max,max_le_iff]
 refine⟨h.nice.low,divide _ _ (h.slab 0 (by decide)),divide _ _ (h.slab 1 (by decide)),
  divide _ _ (h.slab 2 (by decide)),divide _ _ (h.slab 3 (by decide)),
  divide _ _ (h.slab 4 (by decide)),?_⟩
 split_ifs with h₁
 · exact divide _ _ (h.small h₁.1 h₁.2)
 simpa using hm
theorem Point.limit(h:Point b u B U m)(he:E.has b u)(hv:V.has B U)
  (hi:allow E V i):((shelf E V i).eval b u B U:ℚ)≤ m:=by
 unfold shelf
 split_ifs with h₁ h₂
 · obtain⟨a,c,d,t⟩:=hi.1 h₁
   obtain⟨ha,hc,hd,ht⟩:=he
   obtain⟨h₀,h₁,h₂,h₃⟩:=hv
   have h₄:E.b0=b:=by omega
   have h₅:E.u0=u:=by omega
   have h₆:V.b0=B:=by omega
   have h₇:V.u0=U:=by omega
   simpa[LinearBill19.eval,h₄,h₅,h₆,h₇] using h.spot
 · exact h.low hv (by omega)
 exact Track19.flat_ok h.nice.low he (hi.2 (by omega) h₁)
end Aster71.Layers.MinorJoint19
end
end
section
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers.MinorJoint19
open Tests Finset
structure Price where
 a:ℕ
 c:ℕ
 t:ℕ
def Price.bill(P:Price):ShiftBill19:=⟨⟨0,P.a,P.c,0,0⟩,P.t,0,0⟩
def outside(E V:Extent19):Prop:=
 V.b1≤E.b0∨V.u1<E.u0+3∨3*(V.b1-E.b0)<V.u0-E.u1∨E.openLow
def stop(E V:Extent19):Prop:=
 room E V∧nag0 E.b0 E.u0<flatSpot E.b0 E.u0 V.b0 V.u0
def apart(E V:Extent19):Prop:=
 19≤E.u0∧84000+2600*(V.b1-E.b0)+5821*(V.u1-E.u0)<84164+114*V.b1+979*V.u1
variable{b u B U i n:ℕ}{V E:Extent19}{m:ℚ}{P:Price}
instance:Decidable (outside E V):=by unfold outside;infer_instance
instance:Decidable (stop E V):=by unfold stop;infer_instance
instance:Decidable (apart E V):=by unfold apart;infer_instance
theorem Point.inside(h:Point b u B U m)(he:E.has b u)(hv:V.has B U):
  ¬outside E V:=by
 have hh:=h.nice.not_open he
 have ht:=h.fit
 have hx:=h.x
 have hy:=h.y
 obtain⟨a,c,e,f⟩:=he
 obtain⟨h₀,h₁,h₂,h₃⟩:=hv
 rintro (h₀|h₀|h₀|h₀)<;>first | exact hh h₀ | omega
theorem Point.run(h:Point b u B U m)(he:E.has b u)(hv:V.has B U):
  ¬stop E V:=by
 rintro ⟨⟨x,y,w,t⟩,hk⟩
 have hq:=Nat.cast_le (α:=ℚ) |>.mp (h.spot.trans h.paid)
 obtain⟨a,c,e,f⟩:=he
 obtain⟨h₀,h₁,h₂,h₃⟩:=hv
 rw[show E.b0=b by omega,show E.u0=u by omega,show V.b0=B by omega,show V.u0=U by omega] at hk
 exact hq.not_gt (Nat.mul_lt_mul_of_pos_left hk (by decide))
theorem Point.together(h:Point b u B U m)(he:E.has b u)(hv:V.has B U):
  ¬apart E V:=by
 rintro ⟨hn,hq⟩
 have hp:=h.slab 3 (by decide)
 have hw:=hp.trans (add_le_add h.paid le_rfl)
 rw[←Nat.cast_add] at hw
 have hh:=Nat.cast_le (α:=ℚ) |>.mp hw
 have hc:=(goodPrice h.nice).2.1 (hn.trans he.2.2.1)
 have hx:=h.x
 have hy:=h.y
 obtain⟨a,c,e,f⟩:=he
 obtain⟨h₀,h₁,h₂,h₃⟩:=hv
 norm_num[toll,axB,axU,List.getD,naa8] at hh
 omega
def Price.test(P:Price)(E V:Extent19)(n:ℕ):Prop:=
 let i:=if n%128=127 then 15 else n%128/16
 let j:=n%16
 let q:=Glide19.strip E V (n >>> 7) false
 let R:=shelf E V i
 let S:=if i=j then R else upper j
 allow E V i∧((i=j∧P.t=0)∨(i≠j∧8≤j∧j≤14∧(j=14→19≤E.u0))) ∧
  q.modest E∧P.bill.glide E V q R S
instance:Decidable (P.test E V n):=by unfold Price.test;dsimp only;infer_instance
def Price.funds(P:Price)(b u B U:ℕ)(m:ℚ):Prop:=
 ∀wide see, ∃μ,μ+P.t*m≤((naa8*(P.a*b+P.c*u):ℕ):ℚ) ∧
  nav1 wide see b u B U 0 0 m μ
theorem Price.test.sound(ht:P.test E V n)(h:Point b u B U m)(he:E.has b u)
  (hv:V.has B U)(hb:0<V.b0):P.funds b u B U m:=by
 let i:=if n%128=127 then 15 else n%128/16
 let j:=n%16
 let q:=Glide19.strip E V (n >>> 7) false
 let R:=shelf E V i
 let S:=if i=j then R else upper j
 obtain⟨hl,hop,hq,hg⟩:=ht
 change P.bill.glide E V q R S at hg
 intro wide see
 have hT:naL4 b u q.s q.v q.f q.rate wide see:= .inl (hq.ticket he hg.2.1 wide)
 have hlow:(R.eval b u B U:ℚ)≤ m:=h.limit he hv hl
 let m':=if i=j then (R.eval b u B U:ℚ) else m
 have hl':(R.eval b u B U:ℚ)≤ m':=by unfold m';split_ifs<;>first | exact hlow | exact le_rfl
 have hm':m'≤ m:=by unfold m';split_ifs<;>first | exact hlow | exact le_rfl
 have hu':m'≤(S.eval b u B U:ℚ):=by
  rcases hop with ⟨h₁,h₂⟩|⟨h₃,h₄,h₅,h₆⟩
  · change i=j at h₁
    simp only[m',S,if_pos h₁,le_refl]
  change i≠j at h₃
  simp only[m',S,if_neg h₃]
  exact h.high ⟨h₄,h₅⟩ (fun d=>(h₆ d).trans he.2.2.1)
 obtain⟨μ,hcost,l,s,v,f,r,ε,h₁,h₂,h₃⟩:=hg.sound he hv hb
  (le_refl 0) (le_refl 0) hl' hu' hT
 refine⟨μ,?_,l,s,v,f,r,ε,h₁.trans hm',h₂,h₃⟩
 have hc:P.t*(m':ℚ)=P.t*m:=by
  unfold m'
  rcases hop with ⟨h₁,h₂⟩|⟨h₁,_⟩
  · simp[h₂]
  change i≠j at h₁
  rw[if_neg h₁]
 simpa[Price.bill,LinearBill19.eval,hc] using hcost
def audit(P:Price)(V E:Extent19):Grade19→Bool
| .skip=>decide (outside E V)
| .pay x=>if x=1 then decide (stop E V) else if x=2 then decide (apart E V) else decide (P.test E V x)
| .fork j l r=>audit P V (E.chop j false) l && audit P V (E.chop j true) r
theorem audit_sound{s:Grade19}(ha:audit P V E s=true)
  (h:Point b u B U m)(he:E.has b u)(hv:V.has B U)(hb:0<V.b0):
  P.funds b u B U m:=by
 induction s generalizing E with
 | skip=>exact(h.inside he hv (of_decide_eq_true ha)).elim
 | pay n=>
  rw[audit] at ha
  split_ifs at ha
  · exact(h.run he hv (of_decide_eq_true ha)).elim
  · exact(h.together he hv (of_decide_eq_true ha)).elim
  exact Price.test.sound (of_decide_eq_true ha:P.test E V n) h he hv hb
 | fork j l r hl hr=>
  rw[audit,Bool.and_eq_true] at ha
  rcases he.chop j with h₁|h₂
  · exact hl ha.1 h₁
  exact hr ha.2 h₂
end Aster71.Layers.MinorJoint19
end
end
end
section
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers.MinorJoint19
open Tests Finset
def spanBox(V:Extent19):Extent19:=⟨1,3,min 130 (V.b1-1),min 37 (V.u1-3)⟩
def cash(V:Extent19)(P:Price):Prop:=
 0<V.b0∧0<V.u0∧114*P.t≤P.a∧979*P.t≤P.c ∧
 nae3 144500 63000 V.b0 V.u0 0 0 0+naa8*(P.a*V.b1+P.c*V.u1)
  ≤ nag5+naa8*P.t*(84164+114*V.b1+979*V.u1)
instance (V:Extent19) (P:Price):Decidable (cash V P):=by unfold cash;infer_instance
def Works(V:Extent19):= ∃(P:Price)(s:Grade19),cash V P∧audit P V (spanBox V) s=true
def Series(M:List Extent19):Prop:= ∀V∈M,Works V
theorem Series.nil:Series []:=by intro V h;cases h
theorem Series.entry{M:List Extent19}{V:Extent19}(P:Price)(s:Grade19)
  (ht:cash V P)(hg:audit P V (spanBox V) s=true)(h:Series M):Series (V::M):=by
 intro W hw
 rcases List.mem_cons.mp hw with rfl|hh
 · exact⟨_,_,ht,hg⟩
 exact h W hh
theorem Series.append{M R:List Extent19}(hm:Series M)(hr:Series R):Series (M++R):=by
 intro V h
 rcases List.mem_append.mp h with hh|hh
 · exact hm V hh
 exact hr V hh
end Aster71.Layers.MinorJoint19
end
end
section
set_option maxHeartbeats 26000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
section
noncomputable section
namespace Aster71.Layers.MinorJoint19
open Tests Finset
def grid00:List Extent19:=
 [⟨7,21,7,21⟩,
 ⟨8,21,8,21⟩,
 ⟨8,22,9,22⟩,
 ⟨8,23,9,23⟩,
 ⟨8,24,11,25⟩,
 ⟨9,21,9,21⟩,
 ⟨9,26,11,29⟩,
 ⟨10,21,10,21⟩,
 ⟨10,22,11,22⟩,
 ⟨10,23,11,23⟩,
 ⟨10,30,12,33⟩,
 ⟨11,21,11,21⟩,
 ⟨12,21,12,21⟩,
 ⟨12,22,13,22⟩,
 ⟨12,23,13,23⟩,
 ⟨12,24,14,25⟩,
 ⟨12,26,14,29⟩,
 ⟨12,34,15,36⟩,
 ⟨13,21,13,21⟩,
 ⟨13,30,15,31⟩,
 ⟨13,32,15,33⟩,
 ⟨13,37,18,40⟩,
 ⟨14,21,14,21⟩,
 ⟨14,22,14,23⟩,
 ⟨14,41,18,44⟩,
 ⟨15,20,15,20⟩,
 ⟨15,21,17,21⟩,
 ⟨15,22,17,23⟩,
 ⟨15,24,17,25⟩]
theorem ne73:Series grid00:=by
 unfold grid00
 refine Series.entry ⟨4697222,385389,0⟩ (.fork true (.fork true (.pay 35958354904897981850726) (.fork true (.fork false (.fork true (.pay 31458530841859527813171) (.fork false .skip .skip)) .skip) (.fork false (.fork true (.fork false .skip (.pay 34116050234821431469124)) .skip) .skip))) (.fork true (.fork true (.fork false .skip (.pay 33083883958057611764804)) (.fork false .skip (.fork true (.pay 19286847366701715498052) (.fork false (.fork false .skip .skip) .skip)))) (.fork true (.fork false .skip (.fork true (.fork false (.fork false .skip (.pay 1)) .skip) (.fork false .skip .skip))) (.fork false .skip (.fork true (.fork false .skip .skip) (.fork false .skip (.pay 1))))))) Kq Kq ?_
 refine Series.entry ⟨4656606,334539,0⟩ (.fork true (.fork true (.pay 36548532442961712587878) (.fork true (.fork false (.fork true (.fork false .skip (.pay 18989587115288462632004)) (.fork false .skip (.pay 25482647374404076971076))) .skip) (.fork false (.fork true (.fork false .skip (.pay 32713608904080790922291)) (.fork false .skip (.pay 20540365741070549984307))) .skip))) (.fork true (.fork true (.fork false (.fork true (.fork false .skip (.pay 24967479698005492704307)) (.fork false .skip (.fork false .skip (.pay 30132421513291668857907)))) (.pay 33452764057451399423044)) (.fork false .skip (.pay 21426610094503684940868))) (.fork true (.fork false .skip (.fork true (.fork false (.fork false (.pay 1) (.pay 24230426142040548385860)) .skip) (.fork false (.fork false .skip (.pay 1)) .skip))) (.fork false .skip (.fork true (.fork false (.fork false .skip (.pay 1)) .skip) (.fork false (.fork false .skip (.pay 1)) (.pay 1))))))) Kq Kq ?_
 refine Series.entry ⟨426593,5212472,437⟩ (.fork true (.fork true (.pay 19358342239514374251626) (.pay 21794436685652559407211)) (.fork true (.pay 22459756572381585811516) (.fork true (.pay 30354956174917572700220) (.fork false .skip (.fork true (.pay 36110349016456578409532) (.fork false .skip (.pay 2))))))) Kq Kq ?_
 refine Series.entry ⟨654896,3922394,0⟩ (.fork true (.fork true (.pay 23415453047613245957222) (.pay 26810990452910673373286)) (.fork true (.fork true (.pay 33231342857998004921395) (.pay 23197749779995634902067)) (.fork true (.pay 28657622465610188793907) (.fork false .skip (.pay 36184204866225945585715))))) Kq Kq ?_
 refine Series.entry ⟨220178,4646359,0⟩ (.fork true (.fork true (.pay 23489471325750464881766) (.fork true (.pay 24744628957723055694950) (.fork false (.fork false .skip (.pay 31754580364105927370854)) (.pay 25409965803108010828868)))) (.fork true (.fork true (.fork false (.fork true (.fork false .skip (.pay 27992443439763865216051)) (.pay 32346215907162506864691)) (.pay 19139603390824346756164)) (.fork false .skip (.pay 25116139809737820021828))) (.fork true (.fork false .skip (.fork true (.pay 31387833123439858099251) (.pay 34856092016713003313203))) (.fork false .skip (.pay 36849227955172871111714))))) Kq Kq ?_
 refine Series.entry ⟨462504,2048831,0⟩ (.fork true (.fork true (.pay 36400708734047217067110) (.fork true (.pay 34483513723920880051302) (.pay 19433401553349579908147))) (.fork true (.fork true (.pay 29025413925637379859507) (.fork false .skip (.pay 20983947434454808994884))) (.fork true (.fork false .skip (.fork true (.pay 23861888157695455143987) (.fork false (.fork false .skip (.pay 1)) (.fork false (.pay 1) .skip)))) (.fork false .skip (.fork true (.fork false (.fork false .skip (.pay 1)) (.fork false (.pay 1) .skip)) (.fork false (.fork false .skip (.pay 1)) (.fork false (.pay 1) (.pay 1)))))))) Kq Kq ?_
 refine Series.entry ⟨1311416,8732696,945⟩ (.fork true (.pay 24081847358417482034282) (.fork true (.fork true (.fork false (.fork true (.fork false .skip (.fork true (.pay 36182787217522972697660) .skip)) .skip) (.pay 24895015583112989516875)) (.fork false .skip (.pay 33527882005198130325565))) (.fork true (.fork false .skip (.pay 35225794673925275649086)) (.pay 20986181061279223252014)))) Kq Kq ?_
 refine Series.entry ⟨489427,2151251,0⟩ (.fork true (.fork true (.pay 36327337496117222319206) (.fork true (.pay 35073775933196229747814) (.pay 36698250108660484679731))) (.fork true (.fork true (.pay 28066517326814428735539) (.fork false (.fork false .skip (.pay 18991702575340034925619)) (.pay 21131475242729489245252))) (.fork true (.fork false (.fork false .skip (.fork true (.pay 22091038813711205017634) .skip)) (.fork true (.pay 24451790941206915523635) (.fork false (.fork false (.pay 1) (.pay 26296744272479227619379)) (.pay 28067836758124767093828)))) (.fork false .skip (.fork true (.fork false (.fork false (.pay 1) (.pay 1)) (.fork false (.pay 1) .skip)) (.fork false (.fork false (.pay 1) (.pay 1)) (.fork false (.pay 1) (.pay 1)))))))) Kq Kq ?_
 refine Series.entry ⟨384975,6099551,569⟩ (.fork true (.fork true (.pay 19579882133358468736106) (.pay 23049040321817572090987)) (.fork true (.pay 21943297717669444723771) (.fork true (.pay 31314223704826365551659) (.fork false .skip (.pay 18992817849244044436525))))) Kq Kq ?_
 refine Series.entry ⟨454237,4189273,0⟩ (.fork true (.fork true (.pay 23489486050413694690406) (.pay 27475012669653225318502)) (.fork true (.fork true (.pay 31312778964639690532915) (.pay 22755065375999623898163)) (.fork true (.pay 29248077256592081757218) (.pay 35446408058090483492898)))) Kq Kq ?_
 refine Series.entry ⟨2018559,11188006,1427⟩ (.fork true (.fork true (.pay 28581579959748261323882) (.fork true (.pay 30427889103118490149995) (.pay 21353193943361853596779))) (.fork true (.fork true (.fork true (.pay 25558722020231911778411) (.fork false .skip (.pay 27993935660972009531470))) (.fork false .skip (.pay 31389165203286419440718))) (.fork true (.pay 18994017319447883548734) (.pay 24823010185373684204590)))) Kq Kq ?_
 refine Series.entry ⟨509980,2254700,0⟩ (.fork true (.fork true (.pay 19209781136877130622054) (.fork true (.pay 35590253330016140600422) (.fork false (.fork false (.fork true (.pay 23268870098009219212339) .skip) (.pay 35443753643973635744819)) (.pay 22975329783941437006916)))) (.fork true (.fork true (.pay 27771047907041151034402) (.fork false (.fork false .skip (.pay 37068361062686758741026)) (.pay 21057642597108791321651))) (.fork true (.fork false (.fork false .skip (.fork true (.pay 22090659174520731411490) .skip)) (.fork false (.fork true (.pay 23566346697903149884467) (.pay 25927840159745764108322)) (.pay 27846419534231488570436))) (.fork false .skip (.fork false (.fork true (.fork false (.fork false (.pay 1) (.pay 1)) (.pay 1)) (.fork false (.fork false (.pay 1) (.pay 1)) (.pay 1))) (.fork true (.fork false (.pay 1) .skip) (.fork false (.pay 1) (.pay 1)))))))) Kq Kq ?_
 refine Series.entry ⟨232473,4677331,406⟩ (.fork true (.fork true (.pay 33967025208045243737194) (.pay 20171381389998601872491)) (.fork true (.pay 19950819005688714831915) (.fork true (.pay 28510091420080992102443) (.fork false (.fork false .skip (.fork true (.pay 31756887701850955392044) (.pay 34339250919014810396716))) (.fork false (.fork true (.pay 33527641432429996418091) (.pay 35815447384062460045357)) (.fork true (.pay 34634399334387485647933) (.pay 37438337929109724079165))))))) Kq Kq ?_
 refine Series.entry ⟨235590,3646179,0⟩ (.fork true (.fork true (.pay 24227167735256234599526) (.fork true (.pay 22088261131392232531046) (.fork false (.fork false .skip (.pay 36993433356550027093043)) (.pay 24376878135655316071492)))) (.fork true (.fork true (.pay 29172968509225603442739) (.pay 21131675353893454685218)) (.fork true (.pay 27329615098869917885474) (.fork false (.fork false .skip (.pay 32346960936144238748706)) (.pay 35077561278305007969314))))) Kq Kq ?_
 refine Series.entry ⟨504897,4345652,0⟩ (.fork true (.fork true (.pay 24227106584802964808806) (.pay 28729616218002057340006)) (.fork true (.fork true (.fork false (.fork true (.pay 24229452168569927771170) (.pay 31977313131435501495330)) (.pay 35223987552137646646340)) (.pay 22828744916788674241570)) (.fork true (.pay 29248052134944420865058) (.pay 36036361577478592341026)))) Kq Kq ?_
 refine Series.entry ⟨408160,4893543,0⟩ (.fork true (.fork true (.pay 25333812150010113434726) (.fork true (.pay 25778086447924070851686) (.pay 33820443420042389367910))) (.fork true (.fork true (.fork false (.fork true (.fork false .skip (.pay 26295394143071800665139)) (.pay 31829349441738154452002)) (.pay 37363668335517484131379)) (.fork false (.fork false .skip (.pay 22017021731842922325026)) (.pay 25558653305605661860915))) (.fork true (.fork false (.fork true (.fork false .skip (.pay 28510128311195435213858)) (.pay 31609541269108236363810)) (.pay 33527918843579732469811)) (.fork false (.fork false .skip (.pay 34635572697934631142434)) (.pay 37365632080520437695522))))) Kq Kq ?_
 refine Series.entry ⟨1705461,9015918,1043⟩ (.fork true (.pay 25188755022698694322282) (.fork true (.fork true (.fork false (.fork true (.fork false .skip (.pay 20762872536381613679723)) (.fork false .skip (.pay 24378474414610950136892))) (.fork true (.pay 23050157706838470566971) (.pay 26149197376319005402189))) (.fork false (.fork true (.fork false .skip (.fork true (.pay 27772685510155070547004) (.pay 28067488872610447959102))) (.fork false .skip (.pay 31166579137210370958382))) (.pay 34118336321190626796605))) (.fork true (.fork false (.fork true (.fork false .skip (.pay 31905815812745742124078)) .skip) (.pay 35447596779359991891006)) (.pay 20912314550700507268142)))) Kq Kq ?_
 refine Series.entry ⟨3840461,10900768,1436⟩ (.fork true (.fork true (.pay 33894416995884505572442) (.pay 24230617878716227265643)) (.fork true (.fork true (.fork false (.fork true (.pay 25779981213513809276014) (.fork false .skip (.pay 26371436964532563936366))) (.pay 31387778639877792739438)) (.pay 32864980639107184462958)) (.fork true (.pay 22978698106119231180846) (.pay 27848392902190134790174)))) Kq Kq ?_
 refine Series.entry ⟨381617,4728485,407⟩ (.fork true (.fork true (.pay 35737849412790645171306) (.pay 20540275721477580989547)) (.fork true (.pay 19877010144720837879851) (.fork true (.pay 29248140553000620336171) (.fork false (.fork false .skip (.pay 33822895910951799170092)) (.fork false (.pay 35446084572992465413165) (.pay 36700444680594650440765)))))) Kq Kq ?_
 refine Series.entry ⟨2760594,11011620,1318⟩ (.fork true (.fork true (.pay 28950685573081908978778) (.pay 37732658543809810408555)) (.fork true (.fork true (.fork false (.fork true (.pay 22754646787174952346732) (.fork false .skip (.pay 26739213435824487475308))) (.fork true (.pay 22017078500990972801085) (.pay 29321897129776661341245))) (.fork false (.fork true (.fork false .skip (.pay 29985833321007156765742)) .skip) (.pay 34634418193148275008574))) (.pay 20765148384723318735918))) Kq Kq ?_
 refine Series.entry ⟨2865314,11603435,1447⟩ (.fork true (.fork true (.pay 28950599213022237500506) (.pay 20467552896239057511531)) (.fork true (.fork true (.pay 29764843903290147548267) (.fork false (.fork true (.fork false .skip (.pay 26666632579722272769086)) .skip) (.pay 28658883684067307881550))) (.pay 21650279627806052059182))) Kq Kq ?_
 refine Series.entry ⟨2408018,10975235,1401⟩ (.fork true (.fork true (.pay 19581193982144547464282) (.pay 28436357782817482353770)) (.fork true (.fork true (.fork false (.fork true (.fork false .skip (.pay 28142812666552919655534)) (.pay 31610318614773504541806)) (.pay 32274325262406677562478)) (.pay 20469766661463709388910)) (.fork true (.fork false .skip (.pay 26003980987604661439550)) (.fork false .skip (.pay 34562940067562250309678))))) Kq Kq ?_
 refine Series.entry ⟨66581,3011739,0⟩ (.fork true (.fork true (.pay 22234876591088942457958) (.fork false (.fork true (.pay 33893060903264293823590) (.fork false (.pay 23047809449945011333222) (.pay 32861325969138059322419))) (.pay 36329353842043867636787))) (.fork true (.fork false (.fork true (.pay 24376876657911336018978) (.pay 35445178716386357617698)) (.pay 19729504379657524814899)) (.fork false (.fork true (.pay 23640243414280697226274) (.fork false .skip (.fork true (.pay 28141631017586364130338) (.pay 31461980106040863499281)))) (.fork true (.pay 26961054227085324067891) (.fork false (.fork true (.pay 29691057332254556955682) (.pay 32863861424864512844834)) (.pay 33970610900178497315891)))))) Kq Kq ?_
 refine Series.entry ⟨828299,6810190,732⟩ (.fork true (.fork true (.pay 21202840900646991307882) (.pay 23638975791476321560683)) (.fork true (.fork true (.pay 37732429493862030386219) (.pay 26887258630240477849643)) (.fork false (.fork true (.pay 31978159350424370881579) (.pay 34413171930187687143454)) (.fork true (.pay 34634355934504913609789) (.pay 37217242923723834926126))))) Kq Kq ?_
 refine Series.entry ⟨2732937,10666746,1381⟩ (.fork true (.fork true (.pay 19654778877103213913178) (.pay 28805298557701663893610)) (.fork true (.fork true (.fork false (.fork true (.pay 31830890674539048807534) (.pay 31684538464076503057518)) (.pay 32422281158632521729134)) (.pay 19731995608338352375918)) (.fork true (.fork false .skip (.fork true (.fork false (.pay 21871831273302893332590) (.pay 23863750431045724734542)) (.pay 25192302522030852671550))) (.fork false .skip (.fork true (.pay 28586556700703656773694) (.pay 32127931903478047444030)))))) Kq Kq ?_
 refine Series.entry ⟨43549,1982115,0⟩ (.fork true (.fork true (.fork false (.pay 36548366425462429787238) (.fork true (.pay 31973595850235878909013) (.pay 27178573374839896679526))) (.fork false (.fork true (.pay 33155563725038099638374) (.fork false (.fork true (.pay 23712042086875008607266) (.pay 33082645732297415336994)) (.pay 35517530575127847642146))) (.fork true (.pay 27917908531501027763251) (.pay 23565406976152046085171)))) (.fork true (.fork false (.fork true (.fork false (.fork true (.pay 21425864854415670191138) (.pay 26369417065547242611746)) (.pay 27845049877218018665506)) (.fork false .skip (.fork true (.pay 34559509257863155885090) (.pay 20098364476731011048482)))) (.fork true (.pay 33600301928458896221235) (.fork false (.fork true (.pay 18991548309423831589939) (.pay 21795969545622219269154)) (.pay 23492945377327846925380)))) (.fork false (.fork true (.fork false .skip (.fork true (.fork false (.fork false (.pay 1) (.pay 1)) (.pay 1)) (.fork false (.fork false .skip (.pay 1)) (.pay 1)))) (.fork false .skip (.fork false (.fork false .skip (.pay 1)) (.pay 1)))) (.fork true (.fork false (.fork true (.fork false (.fork false (.pay 1) (.pay 1)) (.fork false (.pay 25632693239729064649855) (.pay 28288870454678651282559))) (.fork false (.fork false (.pay 1) (.pay 1)) (.fork false (.pay 1) (.pay 1)))) (.fork true (.fork false (.pay 26296780178139504845875) .skip) (.fork false (.fork false (.pay 33084940491677022692479) (.pay 1)) .skip))) (.fork false (.fork false (.fork false (.pay 1) (.pay 1)) (.fork false (.pay 1) (.pay 1))) (.fork false (.fork false (.pay 1) (.pay 1)) (.pay 1))))))) Kq Kq ?_
 refine Series.entry ⟨471778,4953181,420⟩ (.fork true (.fork true (.pay 21202868221317060568154) (.pay 20761260406338198447210)) (.fork true (.fork false (.fork true (.pay 29320759056308299637803) (.pay 21279250907113918506028)) (.pay 22681395193629159924794)) (.fork false (.fork true (.pay 27403556903722920911916) (.pay 34117997988492629976091)) (.fork true (.pay 30429008757753933931581) (.pay 36700406593521175634989))))) Kq Kq ?_
 refine Series.entry ⟨854228,6879052,745⟩ (.fork true (.fork true (.pay 23933290161003390641241) (.pay 24598228438382563304554)) (.fork true (.fork true (.fork false (.fork true (.pay 29615843752847139677227) (.pay 20319963058172757287980)) (.pay 21869664444092641649722)) (.pay 26739525327645746604074)) (.fork false (.fork true (.pay 31682982295001156232235) (.pay 34486934295010805688334)) (.fork true (.pay 34561113735029023253565) (.pay 36848100524776469440558))))) Kq Kq ?_
 refine Series.entry ⟨1500406,7767385,766⟩ (.fork true (.fork true (.pay 23933256278424447165530) (.pay 27697259276606255932522)) (.fork true (.fork true (.fork false (.pay 37215737824167109077100) (.pay 22754976957134007641146)) (.pay 28436283808276452680747)) (.fork true (.pay 35151184154304347318317) (.pay 20025806877366206998558)))) Kq Kq ?_
 exact Series.nil
end Aster71.Layers.MinorJoint19
end
end
section
noncomputable section
namespace Aster71.Layers.MinorJoint19
open Tests Finset
def grid01:List Extent19:=
 [⟨15,26,17,27⟩,
 ⟨15,28,17,29⟩,
 ⟨15,45,17,48⟩,
 ⟨16,20,16,20⟩,
 ⟨16,30,20,31⟩,
 ⟨16,32,20,33⟩,
 ⟨16,34,20,36⟩,
 ⟨17,20,17,20⟩,
 ⟨17,49,19,51⟩,
 ⟨18,20,18,20⟩,
 ⟨18,21,20,21⟩,
 ⟨18,22,20,23⟩,
 ⟨18,24,20,25⟩,
 ⟨18,26,20,27⟩,
 ⟨18,28,20,29⟩,
 ⟨18,45,19,48⟩,
 ⟨18,52,20,53⟩,
 ⟨18,54,20,55⟩,
 ⟨19,20,19,20⟩,
 ⟨19,37,23,40⟩,
 ⟨19,41,23,44⟩,
 ⟨19,56,23,59⟩,
 ⟨20,20,22,20⟩,
 ⟨20,45,23,46⟩,
 ⟨20,47,23,48⟩,
 ⟨20,49,21,50⟩]
theorem ne74:Series grid01:=by
 unfold grid01
 refine Series.entry ⟨2025484,8690105,862⟩ (.fork true (.fork true (.pay 26515674383135062697050) (.pay 31829301344195348800619)) (.fork true (.fork true (.pay 22681407508160771007595) (.fork false (.fork true (.pay 26370639176570842327084) (.pay 28657749041175523173422)) (.pay 32716230825098723402813))) (.fork true (.fork false (.fork true (.pay 33306395433216769467438) (.pay 33750435666708934296606)) (.pay 19287989134569852249150)) (.pay 19953500089676534776862)))) Kq Kq ?_
 refine Series.entry ⟨2374268,10201154,1151⟩ (.fork true (.fork true (.pay 26589365587548640453722) (.pay 34707447790378224723051)) (.fork true (.fork true (.pay 24821102805107252667499) (.fork false (.fork true (.fork false .skip (.pay 28288950446138812998701)) (.pay 29247999956293483177006)) (.pay 33527827082417366574141))) (.fork true (.fork false (.fork true (.pay 34044214002914440979502) (.pay 34193091430646499640366)) (.pay 35152245860332840813630)) (.pay 20912690987996007498798)))) Kq Kq ?_
 refine Series.entry ⟨2936281,10643833,1452⟩ (.fork true (.fork true (.pay 19654729337492729242714) (.fork true (.pay 21574153928510656620651) (.fork false (.pay 28953104480779736917099) .skip))) (.fork true (.fork true (.pay 36700944210154791184494) (.pay 19731848168177688447086)) (.fork true (.pay 24011410884059313998958) (.fork false .skip (.fork true (.fork false (.fork true (.pay 25118383199647052335214) (.pay 26668149412747969498174)) (.pay 28069773428472065296462)) (.fork false (.fork true (.pay 28512761455804528397374) .skip) (.pay 31242533593382995101774))))))) Kq Kq ?_
 refine Series.entry ⟨106820,2084069,0⟩ (.fork true (.fork true (.fork false (.pay 36400620386067838215270) (.fork true (.pay 33670701389160136647765) (.pay 28432939358251745027174))) (.fork false (.fork true (.pay 34483348093449782502502) (.fork false (.fork true (.pay 22014794121578578192418) (.pay 31902080271166889010210)) (.pay 35222413790533027111970))) (.fork true (.pay 28950869218524579439667) (.pay 23565318276328862458931)))) (.fork true (.fork false (.fork true (.fork false (.fork true (.pay 20835583979826477212706) (.pay 25852908899986604237858)) (.pay 27845057389083250598946)) (.fork false .skip (.fork true (.pay 34633291906479195366434) (.pay 20098357545408056992802)))) (.fork true (.pay 33969205918047028061235) (.pay 22311930172128745694259))) (.fork false (.fork true (.fork false .skip (.fork true (.fork false (.fork false (.pay 1) (.pay 1)) (.fork false (.pay 22976520176536374354978) (.pay 23419207641573486896162))) (.fork false (.fork false .skip (.pay 1)) (.fork false (.pay 1) (.pay 1))))) (.fork false .skip (.fork false (.fork false .skip (.pay 1)) (.fork false (.pay 1) (.pay 1))))) (.fork true (.fork false (.fork true (.pay 24894917190378084246562) (.fork false (.fork false (.pay 1) (.pay 1)) (.fork false (.pay 1) (.pay 33011131489960005608575)))) (.fork true (.pay 26887040100430123508787) (.fork false (.fork false (.pay 1) (.pay 33601417747759411635327)) .skip))) (.fork false (.fork false (.fork false (.pay 1) (.pay 1)) (.fork false (.pay 1) (.pay 1))) (.fork false (.fork false (.pay 1) (.pay 1)) (.pay 1))))))) Kq Kq ?_
 refine Series.entry ⟨2208519,11517082,1428⟩ (.fork true (.fork true (.pay 32197582657892120011866) (.pay 19803389220716069528682)) (.fork true (.fork true (.fork false (.pay 26739200435193845852267) (.pay 28362582558415431083117)) (.fork false (.fork false .skip (.fork true (.fork false (.fork true (.pay 27182399850472050992174) (.pay 27109325357692021507118)) (.pay 30355255927951234376750)) (.pay 30355980585273499452462))) (.pay 30503522555275628643390))) (.pay 20396116165700730881070))) Kq Kq ?_
 refine Series.entry ⟨2376091,11410296,1390⟩ (.fork true (.fork true (.pay 32197464262449473004634) (.pay 21426616673535163573354)) (.fork true (.fork true (.fork false (.pay 28731766861521309084779) (.pay 29838685415373727541357)) (.fork false (.fork false .skip (.pay 26740380184730622428206)) (.pay 30872417643242754278462))) (.fork true (.pay 18994051448342006072366) (.pay 25192237747877054841886)))) Kq Kq ?_
 refine Series.entry ⟨2443932,10844826,1302⟩ (.fork true (.fork true (.pay 35001318555415838467162) (.pay 25411033876749014738026)) (.fork true (.fork true (.fork false (.fork true (.pay 26222655941787623238766) (.fork false .skip (.pay 26887868920852859192430))) (.pay 31018858008088797391982)) (.pay 33602781915794648665198)) (.fork true (.fork false (.fork true (.pay 19215533763024196537390) (.pay 22683400386158796342318)) (.pay 23568769792276671366206)) (.pay 28069689197374859446302)))) Kq Kq ?_
 refine Series.entry ⟨318478,3864170,334⟩ (.fork true (.fork true (.pay 21202909932404508009562) (.fork false (.pay 19138220803066441507947) (.pay 22237400717093429060666))) (.fork true (.fork false (.fork true (.pay 31681924617543844635691) (.pay 22238463303031364985900)) (.pay 23566841266494210778170)) (.fork false (.fork true (.pay 27772159838294591809563) (.fork false .skip (.pay 33158666915735288554507))) (.fork true (.pay 31683387495604536353837) (.fork false (.fork false (.pay 34044043763360430695453) (.pay 34782478938884464321581)) (.fork false (.pay 35594125439465864700973) (.pay 36405773646490280272941))))))) Kq Kq ?_
 refine Series.entry ⟨3976452,10326541,1547⟩ (.fork true (.fork true (.pay 20170981483991291864155) (.fork true (.pay 22607293229050757522539) (.fork false (.pay 29027065162021601683563) .skip))) (.fork true (.fork true (.pay 37291050095220721264750) (.pay 20100910892133756765294)) (.fork true (.pay 24232808844519720355950) (.fork false .skip (.pay 29324130105340399389806))))) Kq Kq ?_
 refine Series.entry ⟨6124,2537019,0⟩ (.fork true (.fork true (.fork false (.pay 36327206874104699823206) (.fork true (.pay 36400849594714458498133) (.pay 30646537687162372498534))) (.fork false (.fork true (.pay 35074168801713762870374) (.fork false (.fork false (.fork true (.pay 19875146235594487112806) .skip) (.pay 28950709253013616731170)) (.pay 34410759690118342648866))) (.fork true (.pay 29171807020324350338099) (.pay 22827414155832944174131)))) (.fork true (.fork false (.fork true (.pay 25409826297039417779234) (.pay 35961430686880549513250)) (.fork true (.pay 33821616783397175632947) (.pay 22385704921851367990323))) (.fork false (.fork false (.fork true (.fork false .skip (.pay 23935799669104993248273)) .skip) (.fork true (.fork true (.pay 22902743421304064844834) (.pay 26075493787365031683089)) (.fork false (.pay 29026895169638655992832) (.pay 29690956177160684315665)))) (.fork true (.fork false (.pay 27182252533763271959586) (.pay 29395762303588237714483)) (.fork false (.fork false (.fork false (.pay 30133649764279999931409) (.pay 30502570554409809749026)) (.pay 31387994760208893486114)) (.fork false (.pay 32420975643066839213090) (.pay 33601529475759617745971))))))) Kq Kq ?_
 refine Series.entry ⟨222649,3434355,0⟩ (.fork true (.fork true (.fork false (.pay 19209644867771541496934) (.pay 25481325515371485668437)) (.fork false (.pay 23933361533374940324966) (.fork true (.pay 22162065224613295039590) (.pay 20392665019158013355059)))) (.fork true (.fork false (.fork true (.fork false (.fork false .skip (.pay 20613740004857265792034)) (.pay 24155951856740151534626)) (.pay 33157893950548106224674)) (.pay 19508213432505779823667)) (.fork false (.fork true (.pay 22976121572964823409681) (.pay 30428975931123041707008)) (.fork true (.pay 27551235318771483026466) (.pay 34118173593766420948002))))) Kq Kq ?_
 refine Series.entry ⟨977380,6891863,714⟩ (.fork true (.fork true (.pay 26442073145172098098266) (.pay 24746068824291427230826)) (.fork true (.fork false (.fork true (.fork false (.pay 31829482790022293234796) (.pay 35740491107912516117547)) (.pay 24746939796181107549227)) (.pay 25780240275994769302586)) (.fork false (.fork true (.pay 32273199767337777439771) (.pay 35446277963896063403022)) (.pay 19804850779625480397869)))) Kq Kq ?_
 refine Series.entry ⟨1501771,7859024,761⟩ (.fork true (.fork true (.pay 26441933551147205338202) (.pay 27992677819639827801194)) (.fork true (.fork false (.fork true (.pay 19139644661472557540459) (.pay 26075153044208755418156)) (.pay 25485039488736815424573)) (.fork false (.fork true (.pay 35962601129955286262812) (.pay 19804566525356927230990)) (.pay 21354336819792678626349)))) Kq Kq ?_
 refine Series.entry ⟨1911347,8933311,897⟩ (.fork true (.fork true (.pay 29319476110647052805210) (.pay 32272333439859724657770)) (.fork true (.fork true (.pay 23419164241294708450411) (.fork false (.fork false .skip (.pay 29248185448024218477613)) (.pay 32789926568311022625853))) (.fork false (.fork true (.fork false .skip (.pay 36110215104727084377134)) (.pay 19436882958230599566350)) (.pay 19141664701904460252206)))) Kq Kq ?_
 refine Series.entry ⟨2177138,10370966,1172⟩ (.fork true (.fork true (.pay 29319392512695088981082) (.pay 35518910786860368798826)) (.fork true (.fork true (.pay 25632663719696815105131) (.fork false (.fork false .skip (.fork true (.pay 27846144972715084686381) (.pay 30428490861694334477358))) (.pay 33453957264514557092925))) (.fork true (.fork false (.fork false .skip (.pay 32791011865457176478766)) (.pay 35299740436970998203454)) (.pay 21281529323535650391070)))) Kq Kq ?_
 refine Series.entry ⟨3887706,10307239,1492⟩ (.fork true (.fork true (.pay 19728305137099585627226) (.pay 29174161029667694717035)) (.fork true (.fork true (.pay 37143606219289893611630) (.pay 19953169919251471206510)) (.fork true (.pay 24232729750016967838830) (.fork false .skip (.fork true (.pay 26963224855695729036398) (.fork false (.fork false (.fork true (.pay 28217544923491054324798) .skip) (.pay 30283256634089770584126)) (.pay 31464215368633083495502))))))) Kq Kq ?_
 refine Series.entry ⟨4038951,9984353,1472⟩ (.fork true (.fork true (.fork true (.pay 26589471931775279637594) (.pay 25557792008667198268523)) (.pay 30059667971568882295915)) (.fork true (.fork true (.pay 37659878473573449672814) (.pay 20248387419160528094318)) (.fork true (.pay 24380304388706417248366) (.fork false .skip (.pay 29250494369105043458158))))) Kq Kq ?_
 refine Series.entry ⟨3173238,9981138,1407⟩ (.fork true (.fork true (.pay 19802313440420991280218) (.fork true (.pay 22902308559471259296875) (.pay 31756823577502200179819))) (.fork true (.fork true (.pay 18993194849338955998318) (.pay 20322127864106602267758)) (.pay 28881286579983679163502))) Kq Kq ?_
 refine Series.entry ⟨65549,2650830,0⟩ (.fork true (.fork true (.fork false (.pay 36327183265385399460966) (.fork true (.pay 37507679202454980338773) (.pay 31679554616418117362790))) (.fork false (.fork true (.pay 35074124574947502728294) (.fork false (.fork false (.fork true (.pay 19875103732862870365286) .skip) (.fork true (.pay 21645899121599658337314) (.pay 31311662036756312106018))) (.pay 33082640032427777991714))) (.fork true (.fork false (.pay 22383637224596293821491) (.pay 20318986428072357930052)) (.pay 22089592138088869995571)))) (.fork true (.fork false (.fork true (.pay 24745760733140117627938) (.pay 36035381903863456408610)) (.pay 20541106635887575770146)) (.fork false (.fork false (.fork true (.pay 23492530606533466596369) .skip) (.fork true (.pay 25042531200384934224913) (.pay 29469584217972890018816))) (.fork false (.fork true (.pay 27256030080644142212130) (.pay 31166662541778848457762)) (.fork true (.pay 29617094064621336536115) (.pay 33380178926267343971362)))))) Kq Kq ?_
 refine Series.entry ⟨1595752,10558305,1162⟩ (.fork true (.fork true (.pay 20613797407061861475418) (.fork true (.pay 23124061283905470669930) (.pay 29986023615176893671533))) (.fork true (.fork true (.fork false (.fork true (.fork false .skip (.pay 28511576851009443857518)) (.pay 31979717648168791704686)) (.pay 33233977286786100364398)) (.pay 20838646901714791436398)) (.fork true (.fork false (.fork true (.fork false .skip (.pay 22240704635004937047086)) (.pay 24970878243650640546846)) (.pay 25634956104468775832638)) (.fork false .skip (.pay 33234828871715127561262))))) Kq Kq ?_
 refine Series.entry ⟨2206495,10770565,1389⟩ (.fork true (.fork true (.pay 20687467201889171874906) (.fork true (.pay 23123907105957676000362) (.fork false (.fork true (.pay 26075472728896333882475) (.pay 26960607578697835684974)) (.pay 31166613054446105928813)))) (.fork true (.fork true (.pay 37586275968968971070574) (.pay 20248421882244789241966)) (.fork true (.fork false (.fork true (.pay 21576637188636813887598) (.fork false .skip (.pay 23863900034656023874670))) (.pay 24601736425219523087470)) (.fork false .skip (.fork true (.pay 28291259473013557692478) (.pay 31832939829919829198910)))))) Kq Kq ?_
 refine Series.entry ⟨3410667,9173766,1355⟩ (.fork true (.fork true (.fork true (.pay 29098098820583381148762) (.pay 26885679766245475689579)) (.fork true (.pay 23713915037822047626347) (.fork false (.fork true (.pay 26296443621461751899243) (.pay 27255907867121123992686)) .skip))) (.fork true (.fork true (.pay 19361748719238137522286) (.pay 20691007470913019249774)) (.fork true (.pay 24971030046362184124526) (.fork false .skip (.pay 30061972653170482153582))))) Kq Kq ?_
 refine Series.entry ⟨74471,2802915,0⟩ (.fork true (.fork true (.fork false (.pay 20316442141066404570214) (.fork true (.pay 20906804239072807691349) (.pay 34926197001741837804646))) (.fork false (.fork true (.pay 35590462958280147215462) (.fork false (.fork false (.pay 23047885342653701170278) (.fork true (.pay 21055590029137322452070) (.pay 28286569520440270136354))) (.fork false (.fork true (.pay 23859430635371759150114) (.pay 33820376006769394590754)) (.pay 34484475206936431174690)))) (.fork true (.fork false (.pay 20243655174958618256486) (.pay 20392416564655271912516)) (.pay 22975086325620723360819)))) (.fork true (.fork false (.fork true (.fork false (.fork false .skip (.pay 22680226246265866232866)) (.pay 26516929287141371356194)) (.pay 34928421146344704911377)) (.fork true (.pay 32345831025224464147507) (.pay 22533734775776202859554))) (.fork false (.fork false (.fork true (.pay 23640083624416758932480) (.pay 28731716706824858510336)) (.fork true (.pay 25190087613560942634001) (.pay 29912269290472130094080))) (.fork false (.fork true (.pay 27403586317898248234018) (.pay 31461767346092116419601)) (.fork true (.pay 29986031057158356214835) (.pay 33896673281958644950050)))))) Kq Kq ?_
 refine Series.entry ⟨2482555,10727949,1363⟩ (.fork true (.fork true (.pay 20687871100557765059674) (.fork true (.pay 23197553362329643983978) (.fork false (.fork true (.pay 26149105879090084652139) (.pay 27034288298160440157294)) (.pay 31240268071697242268781)))) (.fork true (.fork true (.pay 18919339087552824289390) (.pay 20396120827385290753134)) (.fork true (.pay 24454238031113308342382) (.fork false .skip (.fork true (.pay 27036681873145327781950) (.pay 30799744744553536817214)))))) Kq Kq ?_
 refine Series.entry ⟨2363380,10875733,1449⟩ (.fork true (.fork true (.pay 20687797019842228724826) (.fork true (.pay 23197502696961447699562) (.fork false (.fork true (.pay 26149050586975268381803) (.pay 27034796764953111307374)) (.pay 31240219095031682049133)))) (.fork true (.fork true (.pay 18993053073848080345198) (.pay 20469846582848661029998)) (.fork true (.pay 24527971351219152357486) (.fork false .skip (.fork true (.pay 27331759409563725727854) (.pay 29914453095633023863854)))))) Kq Kq ?_
 refine Series.entry ⟨3730342,10364057,1502⟩ (.fork true (.fork true (.pay 19802380941651317564506) (.fork true (.pay 23049965793497960555627) (.pay 32199854635653199636587))) (.fork true (.fork true (.pay 18918916453098157646958) (.pay 20322216810231538975854)) (.fork true (.pay 24380348949730352695406) (.fork false .skip (.pay 29176809656212062931054))))) Kq Kq ?_
 exact Series.nil
end Aster71.Layers.MinorJoint19
end
end
section
noncomputable section
namespace Aster71.Layers.MinorJoint19
open Tests Finset
def grid02:List Extent19:=
 [⟨20,51,21,51⟩,
 ⟨20,60,24,63⟩,
 ⟨21,21,23,21⟩,
 ⟨21,22,24,23⟩,
 ⟨21,24,24,25⟩,
 ⟨21,26,24,27⟩,
 ⟨21,28,24,29⟩,
 ⟨21,30,24,31⟩,
 ⟨21,32,24,33⟩,
 ⟨21,34,27,36⟩,
 ⟨21,52,23,53⟩,
 ⟨21,54,23,55⟩,
 ⟨22,19,22,19⟩,
 ⟨22,49,23,50⟩,
 ⟨22,51,23,51⟩,
 ⟨22,64,24,66⟩,
 ⟨23,19,23,19⟩,
 ⟨23,20,25,20⟩,
 ⟨23,67,30,74⟩,
 ⟨24,19,24,19⟩,
 ⟨24,21,35,21⟩,
 ⟨24,37,33,40⟩,
 ⟨24,41,28,44⟩,
 ⟨24,45,28,46⟩]
theorem ne75:Series grid02:=by
 unfold grid02
 refine Series.entry ⟨2834140,10581784,1440⟩ (.fork true (.fork true (.pay 19876102967576610939994) (.fork true (.pay 22828479203612634260586) (.fork false (.pay 29616935312194085987435) .skip))) (.fork true (.fork true (.pay 18992664990581270062190) (.pay 20322166496560929899630)) (.pay 28438982923761004775534))) Kq Kq ?_
 refine Series.entry ⟨3360886,8632780,1250⟩ (.fork true (.fork true (.pay 21425887388518038512730) (.pay 31461987423456270361707)) (.fork true (.fork true (.pay 19657066019522776212590) (.pay 20912285048118579561582)) (.fork true (.pay 25192004176064850166894) (.fork false (.fork true (.pay 26741619887948222892142) (.fork false .skip (.pay 29324017304216588716142))) (.pay 30431336502336576161902))))) Kq Kq ?_
 refine Series.entry ⟨268844,3796015,0⟩ (.fork true (.fork true (.fork false (.pay 20316366688162470700134) (.pay 27842522566675645670485)) (.fork false (.pay 24302189489516860417126) (.fork true (.pay 24154288867546641212518) (.pay 19212282551990350193698)))) (.fork true (.fork false (.fork true (.fork false (.fork false .skip (.fork true (.pay 31016696844064778626082) (.pay 20983131508946415068194))) (.pay 22975409441378837931042)) (.pay 31534646689065724224546)) (.pay 37142178702169183036467)) (.fork false (.fork true (.pay 22754715555296726950929) (.pay 30650219520098664064000)) (.pay 32494908669725039272994)))) Kq Kq ?_
 refine Series.entry ⟨611634,6490373,505⟩ (.fork true (.fork true (.fork false (.pay 20244129283563748598890) (.pay 32123495207201976951897)) (.pay 26442984596407223526506)) (.fork true (.fork false (.fork true (.fork false (.pay 32124969344448450799724) (.fork true (.pay 30870432540970953745451) (.pay 20910326316777906578475))) (.pay 23935784152520015160363)) (.fork true (.pay 20983889168631460209722) (.pay 28879220378298079454269))) (.fork false (.fork true (.pay 32495050286477073654811) (.pay 35888908201532759352334)) (.pay 20026106085013026382893)))) Kq Kq ?_
 refine Series.entry ⟨1429436,8189677,806⟩ (.fork true (.fork true (.pay 29319496165755606082649) (.pay 28287595232082569667690)) (.fork true (.fork false (.fork true (.pay 19656039251861030052971) (.fork false (.fork false .skip (.pay 23861843526053935916076)) (.pay 27034538740584847713323))) (.fork true (.pay 21647932108902004958266) (.pay 29764603629501016384573))) (.fork false (.fork true (.pay 33896855448762430465053) (.pay 20025842853394049803278)) (.pay 21575598194485945050157)))) Kq Kq ?_
 refine Series.entry ⟨1781402,9463994,1005⟩ (.fork true (.fork true (.pay 32861196753683240002650) (.pay 32493417256699544675434)) (.fork true (.fork false (.fork true (.pay 21648174511639546569835) (.fork false (.fork true (.fork false .skip (.fork true (.pay 22459793304537544533036) (.pay 26222932402982926885932))) .skip) (.fork true (.pay 26813099508913657029677) (.pay 29322229850719865218094)))) (.fork true (.pay 23713957593645558735981) (.pay 32199558278158350754877))) (.fork false (.fork true (.pay 34339682296784989071390) (.pay 19658153991018854548494)) (.pay 19289160897020206318638)))) Kq Kq ?_
 refine Series.entry ⟨2024783,10593929,1221⟩ (.fork true (.fork true (.pay 32861669279642368353370) (.pay 36035180789480371463274)) (.fork true (.fork false (.fork true (.pay 23714115571354749641835) (.fork false (.fork true (.fork false .skip (.pay 26222689015068102174828)) .skip) (.fork true (.fork false (.pay 27181991201587005432941) (.pay 28362567376335747359789)) (.pay 29912463525493459067950)))) (.fork true (.pay 25632378550441360172141) (.pay 32716021179043712279613))) (.fork false (.fork true (.fork false .skip (.pay 32274433401522560042030)) (.pay 20691147997675221484558)) (.pay 20469727501657975358510)))) Kq Kq ?_
 refine Series.entry ⟨2164038,11480508,1414⟩ (.fork true (.fork true (.pay 36034345776091598693466) (.pay 20393497445677829399658)) (.fork true (.fork true (.fork false (.pay 27698527743343922193515) (.pay 29100360947515293901933)) (.fork false (.fork false .skip (.fork true (.pay 28436372754068558720110) (.pay 29839373727543195993134))) (.pay 29839351579000511530046))) (.pay 19731715945595439286318))) Kq Kq ?_
 refine Series.entry ⟨2307545,11077207,1303⟩ (.fork true (.fork true (.pay 36034244708945393886298) (.pay 22238177517735626876010)) (.fork true (.fork true (.pay 29543333845535710129261) (.fork false (.fork false .skip (.pay 25191106376480192858158)) (.pay 30061238302892870730814))) (.fork true (.pay 36406886950101740554286) (.pay 25413473244447935628318)))) Kq Kq ?_
 refine Series.entry ⟨2165702,10519256,1228⟩ (.fork true (.fork true (.pay 21056520373126527722586) (.pay 26961040680497481983082)) (.fork true (.fork true (.fork false (.fork false (.fork true (.pay 26001342388569646770286) (.fork false .skip (.pay 26445600958773598749806))) (.pay 30133364365913084013678)) (.pay 32199409747296760769646)) (.pay 34635730939178321775726)) (.fork false (.fork true (.fork false .skip (.pay 21281544012753605561390)) (.pay 27774657189549077496846)) (.pay 26299145341469774318638)))) Kq Kq ?_
 refine Series.entry ⟨2409301,10234471,1370⟩ (.fork true (.fork true (.pay 20761423432338308998234) (.fork true (.pay 23271170697256903255146) (.fork false (.fork true (.pay 26222707433825409311851) (.pay 27182190890156589196398)) (.pay 31388229104950941394029)))) (.fork true (.fork true (.pay 19288343739680920249454) (.pay 20617276279459446850670)) (.pay 28807846908708533766254))) Kq Kq ?_
 refine Series.entry ⟨2549799,9919224,1335⟩ (.fork true (.fork true (.pay 20761373523282694120538) (.fork true (.pay 23271703476323021628522) (.fork false (.fork true (.pay 26222669047662311253099) (.pay 27182137867291074110574)) .skip))) (.fork true (.fork true (.pay 19288278859678546732142) (.pay 20617233794315364664430)) (.pay 28955334571605089257582))) Kq Kq ?_
 refine Series.entry ⟨204447,1738222,0⟩ (.fork true (.fork true (.fork false (.pay 20316477694882877023334) (.fork true (.pay 20906889297312611902549) (.fork false (.pay 29908698868876620342374) (.pay 30131462053103117214788)))) (.fork false (.fork false (.fork true (.pay 33376959187392052864102) (.fork false (.fork false .skip (.pay 26589786252574117536895)) (.pay 24228285560341315200034))) (.fork true (.pay 36402036275357255476326) (.pay 31090828697382178726946))) (.fork false (.fork true (.pay 26589289484581034533939) (.pay 36698200023419997070387)) (.pay 23860318653400873378884)))) (.fork true (.fork false (.fork true (.fork false (.fork false .skip (.fork true (.pay 33747105185061282456610) (.pay 21794540427005742490658))) (.pay 23786786412020691837986)) (.fork false (.fork false .skip (.fork true (.pay 26959477597953695622161) (.pay 32936117881158338290705))) (.fork false (.fork true (.pay 29468161133477665121314) (.pay 34854548038686457930786)) (.pay 35519177590337743234082)))) (.fork true (.pay 29025388187988182639667) (.pay 20393824168023086736418))) (.fork false (.fork false (.fork true (.fork false .skip (.fork true (.fork false (.pay 19287149758584850883601) (.pay 19729831664489847989265)) (.fork false (.fork false .skip (.pay 1)) (.pay 1)))) (.fork false .skip (.fork false .skip (.pay 1)))) (.fork true (.fork false (.fork true (.pay 20541472130957097444369) (.fork false (.fork false (.pay 1) (.pay 1)) (.pay 29247928760639398749311))) (.fork true (.pay 21279293937594888758306) (.fork false (.pay 29469288827506591671423) (.pay 29690649105480067458175)))) (.fork false (.fork false (.fork false (.pay 1) (.pay 1)) (.pay 1)) (.fork false (.pay 1) (.pay 1))))) (.fork false (.fork true (.fork false (.fork true (.pay 22533622695932191974434) (.fork false (.fork false (.pay 29912009559375445632127) (.pay 30133370189192726193279)) (.pay 30354730977339718902911))) (.fork true (.pay 23566574921112238826530) (.fork false (.pay 29912035718962330608767) (.pay 30649882717616543769727)))) (.fork false (.fork false (.fork false (.pay 32937270573689594061951) (.pay 1)) (.pay 33601345672556003599487)) (.fork false (.pay 33822705369987201508479) (.pay 34117852202042949772415)))) (.fork true (.fork false (.fork true (.pay 24820929188125388186675) (.fork false (.fork false (.pay 31461518451784619009151) (.pay 32199368775362787288191)) (.pay 28215050827278730011699))) (.pay 28731546502384298894387)) (.fork false (.fork false (.fork false (.pay 34339212163357001262207) (.pay 34634359224111222629503)) (.pay 34855719414123747222655)) (.fork false (.pay 35150866703576441693311) (.pay 35372227104695249151103)))))))) Kq Kq ?_
 refine Series.entry ⟨2465178,10686806,1450⟩ (.fork true (.fork true (.pay 20687712929170731770970) (.fork true (.pay 23197429513439686304874) (.fork false (.fork true (.pay 26148970173065336333419) (.pay 27108472470633167856750)) (.pay 31313942211666713650285)))) (.fork true (.fork true (.pay 19214038673808921273454) (.pay 20543544050067250152558)) (.pay 28955192022087584910446))) Kq Kq ?_
 refine Series.entry ⟨2614501,10452212,1386⟩ (.fork true (.fork true (.pay 20761442255986314585178) (.fork true (.pay 23197390353218661655658) (.fork false (.fork true (.pay 26148927424038610281579) (.pay 27108413431237450277998)) (.pay 31314460530089303286893)))) (.fork true (.pay 23420395025354137480302) (.pay 28660297374078908696686))) Kq Kq ?_
 refine Series.entry ⟨3574227,8192993,1151⟩ (.fork true (.fork true (.pay 21425743713232651363418) (.pay 31535634964173196436587)) (.fork true (.fork true (.pay 19730734248529128399982) (.pay 20986511072277831091310)) (.pay 29767224336725333641326))) Kq Kq ?_
 refine Series.entry ⟨420477,3237118,280⟩ (.fork true (.fork true (.fork false (.pay 33966985555246814078058) (.fork true (.pay 19358464558018934154328) (.pay 30205352594005651104873))) (.fork false (.pay 35443905376114785657963) (.fork false (.pay 36845916437008946308154) (.pay 27992542113497433449545)))) (.fork true (.fork false (.fork true (.pay 25926441844801407558699) (.pay 19877018377815915439131)) (.pay 20688857899573469193274)) (.fork false (.fork false (.fork true (.pay 25115998139627267826700) (.pay 29764439952107601536011)) (.fork true (.pay 27108546973835661288475) (.pay 31830910325251873580043))) (.fork false (.fork true (.pay 29543402015503701910570) (.pay 33232772028802998346781)) (.fork true (.pay 31166685745575494034493) (.pay 35077450218479470126125)))))) Kq Kq ?_
 refine Series.entry ⟨192622,3156130,0⟩ (.fork true (.fork true (.fork false (.pay 21275611137088134063206) (.fork true (.pay 22677745695765147755605) (.pay 35295358681732586415189))) (.fork false (.fork true (.pay 35590298717592078525542) (.pay 26146843190879904605286)) (.fork true (.fork false (.pay 21719355329533628130406) (.pay 19654892628982602605636)) (.pay 22901331015268314850338)))) (.fork true (.fork false (.fork true (.fork false (.fork false .skip (.pay 20466144607387688379426)) (.pay 25041277792564561781794)) (.pay 35149897356851853861905)) (.pay 20098311189986777965602)) (.fork false (.fork false (.pay 26296863653082187572224) (.pay 27551206854607676777472)) (.pay 31609400162150331589666)))) Kq Kq ?_
 refine Series.entry ⟨2801619,7483516,1102⟩ (.fork true (.fork true (.fork true (.pay 34779961953681145144410) (.fork false (.pay 25262625350209674552427) .skip)) (.fork true (.pay 24747427309652981130347) (.fork false (.fork false (.pay 29321696947726164699243) (.pay 30428622239288006091885)) .skip))) (.fork true (.fork true (.pay 20689897368879656871022) (.pay 21871866369463052141678)) (.fork false (.fork true (.pay 24970588517571572729966) (.fork false .skip (.pay 30135906946191501428846))) (.pay 31463998315640162224238)))) Kq Kq ?_
 refine Series.entry ⟨45903,2335762,0⟩ (.fork true (.fork true (.fork false (.pay 21275661327606885131366) (.fork true (.fork false (.pay 19578606823901387891797) (.pay 24227177446420124345463)) (.fork false (.pay 32122308122537386058854) (.pay 31754793493215791490116)))) (.fork false (.fork false (.pay 19653630671357774144614) (.fork true (.pay 36401945605208765113446) (.pay 29393215412938129024034))) (.fork false (.fork true (.fork false (.pay 22900009508079528322082) (.pay 31680782110942268171315)) (.pay 19285564280581532361762)) (.pay 25040902093749823677508)))) (.fork true (.fork false (.fork true (.fork false (.fork false .skip (.pay 37583524692881588102178)) (.pay 23048973999612488000546)) (.pay 32345967223961292317713)) (.fork true (.pay 29689491645465256993843) (.pay 20172401472958643971106))) (.fork false (.fork false (.fork true (.pay 21869633499730718106624) (.pay 26813142680364966618112)) (.fork true (.pay 23345330540488055727121) (.pay 28141291875342942086144))) (.fork false (.fork true (.pay 25706423146958768448546) (.pay 29764598123439194514449)) (.fork true (.pay 28067474746034034713651) (.pay 32199512679478940017698)))))) Kq Kq ?_
 refine Series.entry ⟨467053,6052062,444⟩ (.fork true (.fork false (.fork true (.pay 22015033163344487457882) (.pay 20835313851142648636522)) (.fork true (.fork false (.pay 30426208592197001487448) (.pay 35296230655487733408888)) (.fork false (.pay 27106958927227713430633) (.fork true (.pay 26959526468497404601432) (.pay 37363340398980664599609))))) (.fork false (.fork true (.fork false (.fork true (.pay 27328277318406164194411) (.pay 37363830218310836233227)) (.fork true (.pay 30870323451769097036906) (.pay 21574304341957776188442))) (.pay 34044523554692973143051)) (.fork true (.fork false (.fork true (.pay 36035172028548216464426) (.pay 23640157018466727437357)) (.pay 26370265043563263173693)) (.fork false (.pay 35224960698523990762525) (.pay 37069541691319370785837))))) Kq Kq ?_
 refine Series.entry ⟨1157075,10742109,1180⟩ (.fork true (.fork true (.pay 25631562377928063263833) (.fork true (.fork false (.pay 22017239979658013254763) (.pay 24673510151509329192042)) (.pay 31092654712579218091117))) (.fork true (.fork true (.fork false (.fork true (.fork false (.pay 31683331305876250504302) (.pay 29470688355755532616814)) (.pay 32938812422745385993326)) (.pay 35152311936312503829614)) (.fork false (.pay 19658053187418071567470) (.pay 21355253284362563946606))) (.fork false (.fork true (.fork false .skip (.fork true (.fork false (.pay 21871707529935865515118) (.pay 22240644223397912644718)) (.pay 25487443091268369123358))) (.fork false .skip (.pay 31611452729846922480670))) (.fork true (.fork false (.fork true (.pay 23716489689363492702254) (.pay 27258319245730309736494)) (.pay 28217727090794033382462)) (.pay 33899031267669970257966))))) Kq Kq ?_
 refine Series.entry ⟨2072531,10735316,1395⟩ (.fork true (.fork true (.pay 23344189703906326422618) (.fork true (.pay 23640123698692266271850) (.fork false (.fork false (.pay 28584305973921012196460) (.pay 29617036854321504199789)) (.pay 32273326588888895333485)))) (.fork true (.fork true (.pay 19288193097705360534638) (.pay 20691072139793213491310)) (.fork true (.pay 24896882307296998460526) (.fork false (.fork false .skip (.fork true (.fork false .skip (.pay 27036778155202504296494)) (.pay 30283653847878292671534))) (.pay 31242832748303126563886))))) Kq Kq ?_
 refine Series.entry ⟨2262789,10739415,1387⟩ (.fork true (.fork true (.pay 23344038815809905501274) (.pay 31756752452679571481706)) (.fork true (.fork true (.pay 19435779188927155742830) (.pay 20986337314545958454382)) (.fork true (.pay 25044482964849467590766) (.fork false (.fork false .skip (.fork true (.pay 26372570763065499584622) (.fork false .skip (.pay 29472072086549869824046)))) (.fork false (.fork true (.pay 26815240495174851495982) (.pay 30799977700336677946414)) (.pay 30947464589176862934094)))))) Kq Kq ?_
 exact Series.nil
end Aster71.Layers.MinorJoint19
end
end
section
noncomputable section
namespace Aster71.Layers.MinorJoint19
open Tests Finset
def grid03:List Extent19:=
 [⟨24,47,26,48⟩,
 ⟨24,49,26,50⟩,
 ⟨24,51,26,51⟩,
 ⟨24,52,28,53⟩,
 ⟨24,54,28,55⟩,
 ⟨24,56,28,59⟩,
 ⟨25,19,25,19⟩,
 ⟨25,22,27,23⟩,
 ⟨25,24,27,25⟩,
 ⟨25,26,27,27⟩,
 ⟨25,28,27,29⟩,
 ⟨25,30,27,31⟩,
 ⟨25,32,27,33⟩,
 ⟨25,60,28,66⟩,
 ⟨25,75,38,81⟩,
 ⟨26,19,27,19⟩,
 ⟨26,20,27,20⟩,
 ⟨27,18,27,18⟩,
 ⟨27,47,28,48⟩,
 ⟨27,49,28,51⟩]
theorem ne76:Series grid03:=by
 unfold grid03
 refine Series.entry ⟨2284167,10664048,1389⟩ (.fork true (.fork true (.pay 22310991751144554243162) (.fork true (.pay 23566861197945228108906) (.fork false (.pay 30576196878327734477931) (.pay 31904249087510202164333)))) (.fork true (.fork true (.pay 19509199861097377899630) (.pay 20764922342445661095022)) (.fork true (.pay 24970880389808016131182) (.fork false (.fork false .skip (.pay 28365205112997280942190)) (.pay 29840874657161275443310))))) Kq Kq ?_
 refine Series.entry ⟨2208855,10558378,1396⟩ (.fork true (.fork true (.pay 22384721025044349068378) (.fork true (.pay 23566788929231137416298) (.fork false (.pay 30649940173204407854187) (.pay 31978562017235488285805)))) (.fork true (.fork true (.pay 19509162618415182324846) (.pay 20838660500406463169646)) (.pay 29029284205290874669166))) Kq Kq ?_
 refine Series.entry ⟨2336754,10333327,1335⟩ (.fork true (.fork true (.pay 22384669233627134305370) (.fork true (.pay 23566723222403703776362) (.fork false (.pay 30649900397253881111659) (.pay 31978490329052388598893)))) (.fork true (.pay 23789290148478389005422) (.pay 29102975655992716626030))) Kq Kq ?_
 refine Series.entry ⟨2150717,10040647,1314⟩ (.fork true (.fork true (.pay 23491421101457948419162) (.pay 31904740999973492368490)) (.fork true (.fork true (.pay 19878575971859271328878) (.pay 21133743437619936953454)) (.pay 29471867506969583749230))) Kq Kq ?_
 refine Series.entry ⟨2160675,9740895,1263⟩ (.fork true (.fork true (.pay 23491378422799303844954) (.pay 31978465998981909849194)) (.fork true (.fork true (.pay 19878516510252426667118) (.pay 21207491447209533441134)) (.pay 29619362540993849264238))) Kq Kq ?_
 refine Series.entry ⟨1977527,9287692,1222⟩ (.fork true (.fork true (.pay 23565691352520412439642) (.pay 31535420656100358563946)) (.fork true (.fork true (.pay 20026035874272764044398) (.pay 21281242711488134906990)) (.pay 30209835627578712525934))) Kq Kq ?_
 refine Series.entry ⟨91356,2472611,0⟩ (.fork true (.fork true (.fork false (.pay 21275647588106308691046) (.fork true (.pay 22677836946455915996245) (.fork false (.pay 32122301331951953912934) (.pay 27179658865479318512691)))) (.fork false (.fork false (.pay 19653597492486983918694) (.pay 21867113314025391793254)) (.fork false (.fork true (.fork false (.pay 19579582363076939752550) (.pay 29541098213744758432819)) (.pay 37436037117671105831970)) (.pay 24229252039538894119987)))) (.fork true (.fork false (.fork true (.fork false (.fork false .skip (.pay 36181607978571178452002)) (.pay 22384928086189684499490)) (.pay 32050808974574079124497)) (.fork true (.pay 29541967197298912338995) (.pay 20024819814989642998818))) (.fork false (.fork false (.pay 24452133460875985429504) (.fork true (.pay 23197738133690818896913) (.pay 28141266454628047135744))) (.fork false (.fork true (.pay 25411271459458514297890) (.pay 29617008619353347073041)) (.pay 30576227753117256918050))))) Kq Kq ?_
 refine Series.entry ⟨786099,6606393,485⟩ (.fork true (.fork true (.fork false (.pay 21203220627671601390698) (.pay 34484828527578377167960)) (.pay 28435149164756524803178)) (.fork true (.fork false (.fork true (.pay 35814219942027968652395) (.pay 24452144227015674242075)) (.fork true (.pay 20909985309826198479914) (.pay 29248016211220815553581))) (.fork false (.pay 35667710739007732589581) (.pay 20099783004578351817773)))) Kq Kq ?_
 refine Series.entry ⟨1348217,8218691,744⟩ (.fork true (.fork true (.pay 31385516355144377771097) (.pay 30427894433303418578026)) (.fork true (.fork false (.fork true (.pay 19877272021648585270379) (.fork false (.fork false .skip (.pay 23714103731922430010396)) (.pay 26075186433967460394029))) (.fork true (.pay 20541591704392760304685) (.pay 30428579332489901188141))) (.fork false (.fork true (.pay 33601586825989841167389) (.pay 20173322406285846914062)) (.pay 21575494893157689467949)))) Kq Kq ?_
 refine Series.entry ⟨1672741,9692941,1006⟩ (.fork true (.fork true (.pay 34927653668812247082073) (.pay 33305481395472403211370)) (.fork true (.fork false (.fork true (.pay 21943212958218800604267) (.fork false (.fork true (.pay 24821061463569985905772) (.pay 26592027865895004480542)) (.fork true (.pay 26148934021398429901869) (.pay 28953169976757860115502)))) (.fork true (.pay 23714385681577160418413) (.pay 31240253417687747077181))) (.fork false (.fork true (.pay 34560570383058676950046) (.pay 19731839601108877378574)) (.pay 19289080430348324897838)))) Kq Kq ?_
 refine Series.entry ⟨1849191,11022718,1275⟩ (.fork true (.fork true (.pay 35001310797161679103065) (.pay 36256902832846464820330)) (.fork true (.fork false (.fork true (.pay 24009169129749079336043) (.fork false (.fork true (.pay 26960795903126377276524) (.fork false .skip (.pay 27108459751752968119342))) (.pay 28805590535113039883373))) (.fork true (.pay 25927988039091312075885) (.pay 33158674585602183603245))) (.fork false (.fork true (.fork false (.fork true (.pay 31830941868031775024158) .skip) (.pay 31905422433837083132974)) (.pay 20764840591862151840782)) (.pay 20469651802470529434670)))) Kq Kq ?_
 refine Series.entry ⟨2094614,11184188,1320⟩ (.fork true (.fork true (.pay 19433368672439834780762) (.pay 20467609384504199160938)) (.fork true (.fork false (.fork true (.pay 27993594249450588939371) (.fork false (.fork true (.pay 27550876314739932540014) .skip) (.fork true (.pay 28879127157284881770606) (.pay 29397136727734530475054)))) (.fork true (.pay 29691166403208360174701) (.pay 28806815619862830122046))) (.pay 20395892991202994553886))) Kq Kq ?_
 refine Series.entry ⟨2289307,10816374,1237⟩ (.fork true (.fork true (.pay 19433274272747789755482) (.pay 22459849722426866213994)) (.fork true (.fork false (.fork true (.pay 28878968088806573941869) (.fork false (.fork true (.pay 29543086270906998598766) .skip) (.pay 28806788263992538563694))) (.fork true (.pay 31757147027746533614701) (.pay 28659186691716607771710))) (.fork false (.fork true (.pay 34635905717466977142814) (.pay 24675519267667201819662)) (.pay 23494882927662983349294)))) Kq Kq ?_
 refine Series.entry ⟨2734725,8297330,1206⟩ (.fork true (.fork true (.fork true (.pay 33156853300940038874202) (.fork false (.pay 24820052621425617806443) .skip)) (.fork true (.fork false (.pay 21722041373514781828203) .skip) (.fork false (.fork false (.pay 28953132628090195092587) (.fork true (.pay 26665540649868231779437) (.pay 28214903210705908212846))) .skip))) (.fork true (.fork true (.pay 20247285690878978761838) (.pay 21429288679701027751022)) (.fork true (.pay 25856030439001048745070) (.fork false (.fork false .skip (.pay 29545864445780043106414)) (.pay 31242872295271905233006))))) Kq Kq ?_
 refine Series.entry ⟨1615990,7052486,901⟩ (.fork true (.fork true (.pay 29246751490459416405082) (.pay 34339403072785752466538)) (.fork true (.pay 27330767491234427710574) (.pay 32865872562403335604334))) Kq Kq ?_
 refine Series.entry ⟨159376,2566016,0⟩ (.fork true (.fork false (.fork true (.pay 22234860846078678803558) (.pay 21350580308292136346726)) (.fork true (.fork false (.fork true (.pay 20759241387155171910741) (.pay 34262136434024565449830)) (.fork true (.pay 25924336148943283496055) (.pay 28507839022712114127923))) (.fork false (.fork true (.fork false (.pay 21055303628280236090470) (.pay 31311983005992339579955)) (.pay 19506984319225249080354)) (.pay 25336062542160816710707)))) (.fork false (.fork true (.fork false (.fork true (.fork false (.fork true (.pay 24671078912771474596881) (.pay 36624723602059442988049)) (.fork true (.pay 28950532908898663801890) (.pay 20245017302514665989137))) (.pay 29394483351907638649873)) (.fork true (.pay 21942246303430019064866) (.pay 33378853161768519672849))) (.fork false (.pay 24673460067397344306176) (.pay 25632683071443106669585))) (.fork true (.fork false (.pay 34707022552580889191458) (.pay 20319921012903912023091)) (.fork false (.pay 27920020209231698732066) (.pay 30502394280663617774626))))) Kq Kq ?_
 refine Series.entry ⟨288845,3519343,0⟩ (.fork true (.fork true (.fork false (.pay 22308587340423476290662) (.fork false (.pay 27030846405654401852501) (.fork true (.pay 25924251495323854775415) (.pay 19653584421489636549717)))) (.fork false (.pay 24892384637363020112998) (.fork false (.fork true (.pay 23047499176485771027558) (.pay 19212048769374267843618)) (.pay 25409945202378363315251)))) (.fork false (.fork true (.fork false (.fork true (.fork false (.fork true (.pay 28729300490963843032081) (.pay 20687850501255716086801)) (.pay 20244759524425975997457)) (.pay 32345943193029426226193)) (.fork true (.pay 24598533293646695310370) (.pay 36551675708586035979281))) (.pay 27698713517069690086400)) (.fork true (.pay 19803690927094377096226) (.pay 31609320205645696607266)))) Kq Kq ?_
 refine Series.entry ⟨331221,1164086,0⟩ (.fork true (.fork false (.fork true (.pay 22234916067963838145638) (.fork false (.fork true (.fork false (.fork true (.pay 26588473699810162517094) (.fork false .skip (.fork false (.pay 20317374526874178823295) (.pay 21203352253072055673983)))) (.fork true (.pay 28654460235329910088806) (.fork false (.fork false (.pay 22088747273427533374591) (.pay 22974146814975902426239)) (.pay 23785771272550034646143)))) (.fork false (.fork false .skip (.fork false (.pay 27548836096691360179327) (.pay 28508031868026633004159))) (.fork false (.fork false (.pay 29541017729474416288895) (.pay 30500219288640277652607)) (.pay 31311859069012107797631)))) (.fork true (.fork false (.fork true (.pay 29613570473436242256998) (.fork false (.fork false (.pay 24523613767603546694783) (.pay 20391273108023891469346)) (.pay 22088296913632300114978))) (.fork true (.pay 32196053897922685183078) (.pay 24228480006545145799714))) (.pay 31976089735616798336034)))) (.fork true (.fork false (.fork true (.pay 20759334273919632352341) (.fork false (.pay 31236907507865412445286) (.fork true (.pay 31974564616693066834995) (.pay 23711566024614958605363)))) (.fork true (.pay 25924432131933225952375) (.pay 33082961036848185943091))) (.fork false (.fork true (.fork false (.fork true (.pay 23564500908260868957218) (.pay 31311790283548274402338)) (.pay 35517650078601261294643)) (.pay 21794265953653637981218)) (.pay 27402573852440507327539)))) (.fork false (.fork true (.fork false (.fork true (.fork false (.fork true (.fork false .skip (.fork false .skip (.pay 23713064684884571071615))) (.fork false .skip (.fork false .skip (.pay 22605989437666623956095)))) (.fork true (.fork false (.fork false (.pay 19580745646106719233151) (.pay 19802108527724350350463)) (.pay 36329375251464510186513)) (.fork false (.fork false (.pay 23196268289153939481727) (.pay 23786548248949240046719)) (.pay 23712778829660260082705)))) (.fork false (.fork false .skip (.fork false .skip (.pay 36404176944742561883263))) (.fork false (.fork false (.pay 36773112952116928193663) (.pay 37142049223374148084863)) (.pay 37510985740922031318143)))) (.fork true (.fork false (.fork true (.pay 19728435320123785946146) (.pay 25114719486941584630801)) (.fork true (.pay 22163290608074617201698) (.pay 27180711212157452624930))) (.fork false (.fork false (.fork false (.pay 18991609459602223408255) (.pay 35740195260406319948927)) (.pay 31165653876234199114769)) (.pay 32641380595016469455889)))) (.fork false (.fork true (.fork false .skip (.fork true (.fork false (.fork false (.pay 1) (.pay 1)) (.pay 1)) (.fork false (.fork false (.pay 1) (.pay 1)) (.pay 1)))) (.fork false .skip (.fork false (.fork false (.pay 1) (.pay 1)) (.pay 1)))) (.fork true (.fork false (.fork true (.fork false (.fork false (.pay 1) (.pay 1)) (.pay 24747377471915734410367)) (.fork false (.fork false (.pay 1) (.pay 1)) (.pay 1))) (.fork true (.fork false (.fork false (.pay 23713880117811638314111) (.pay 22754709556084977575039)) (.pay 22976072807138603705471)) (.fork false (.fork false (.pay 27551290610750525351039) (.pay 27772654811782424372351)) (.pay 27994019206328416019583)))) (.fork false (.fork false (.fork false (.pay 1) (.pay 1)) (.pay 1)) (.fork false (.fork false (.pay 1) (.pay 30060087052951446955135)) (.pay 30429015548460581332095)))))) (.fork true (.fork false (.fork true (.fork false (.pay 28140448488425585517602) (.pay 29911143531309251830818)) (.pay 35961642215101101909026)) (.fork true (.pay 36920800866914971034675) (.pay 20910085655892197778466))) (.fork false (.fork true (.fork false (.fork true (.fork false (.fork false (.pay 24673099884894396753023) (.pay 25780413752580741866623)) (.fork false (.pay 26001778991551864972415) (.pay 21057788999041079976994))) (.fork false (.fork false (.pay 28215383794388500292735) (.pay 28436748558370486953087)) (.fork false (.pay 28658113463089995523199) (.pay 28879478526139216241791)))) (.fork true (.pay 21721815842529664705570) (.fork false (.fork false (.pay 29100843729925958870143) (.pay 29248422098155385201791)) (.pay 28805171454607038489727)))) (.fork false (.fork false (.fork false (.pay 30797944307852569289855) (.pay 31166873331127410828415)) (.fork false (.pay 31535802600692915709055) (.pay 31904732098956893693055))) (.fork false (.fork false (.pay 32273661825919344780415) (.pay 32495023018686712980607)) (.pay 32790172929375753020543)))) (.fork true (.fork false (.fork true (.pay 22385816280140701115426) (.fork false (.fork false (.pay 29322192854450823308415) (.pay 29764857238534342648959)) (.pay 30281316937610873349247))) (.fork true (.pay 23861493476907449459763) (.fork false (.fork false (.pay 30281303303663438341247) (.pay 30207506563703017645183)) .skip))) (.fork false (.fork false (.fork false (.pay 33011535969323096286335) (.pay 33159101108225463100543)) (.pay 33085290875055129306239)) (.fork false (.fork false (.pay 33085272368070998172799) (.pay 33085257696184339080319)) (.pay 33085246173299732718719)))))))) Kq Kq ?_
 refine Series.entry ⟨2217171,10744762,1421⟩ (.fork true (.fork true (.pay 23417744164328165483610) (.fork true (.pay 23640455821242146366570) (.fork false (.pay 30502706699544862992491) (.pay 32347512872416318923885)))) (.fork true (.fork true (.pay 19730523899143581410414) (.pay 20986234804839923385454)) (.pay 29176888029419576428654))) Kq Kq ?_
 refine Series.entry ⟨2110206,10316414,1370⟩ (.fork true (.fork true (.pay 23417690420179021210714) (.fork true (.pay 23714182157260071249002) (.fork false (.fork false (.pay 28657795589531220976748) (.pay 29691171469436275532909)) (.pay 32421226102241795318893)))) (.fork true (.fork true (.pay 19804821048537312994414) (.pay 21059977290480551789678)) (.pay 29398149861496476338286))) Kq Kq ?_
 exact Series.nil
end Aster71.Layers.MinorJoint19
end
end
section
noncomputable section
namespace Aster71.Layers.MinorJoint19
open Tests Finset
def grid04:List Extent19:=
 [⟨28,18,28,18⟩,
 ⟨28,19,30,19⟩,
 ⟨28,20,30,20⟩,
 ⟨28,22,33,23⟩,
 ⟨28,24,33,25⟩,
 ⟨28,26,33,27⟩,
 ⟨28,28,33,29⟩,
 ⟨28,30,33,31⟩,
 ⟨28,32,33,33⟩,
 ⟨28,34,33,36⟩,
 ⟨28,82,43,89⟩,
 ⟨29,18,29,18⟩,
 ⟨29,41,33,42⟩,
 ⟨29,43,33,44⟩,
 ⟨29,45,33,46⟩,
 ⟨29,47,33,48⟩,
 ⟨29,49,31,51⟩,
 ⟨29,52,33,55⟩,
 ⟨29,56,38,59⟩,
 ⟨29,60,33,66⟩]
theorem ne77:Series grid04:=by
 unfold grid04
 refine Series.entry ⟨375006,1294014,0⟩ (.fork true (.fork false (.fork true (.fork false (.pay 36548713290402488656998) (.fork true (.pay 31973704306088700617813) (.pay 27178591125359847548006))) (.fork false (.fork true (.fork false (.fork true (.pay 26588440608900323484774) (.pay 33229219533962517947494)) (.pay 34483567098351186355302)) (.fork false (.fork false .skip (.fork false (.pay 27032329496835653051519) (.pay 27991524951511501579391))) (.fork false (.fork false (.pay 28950723590373783315583) (.pay 29983711985096960975999)) (.pay 25039751213214162494498)))) (.fork true (.fork false (.pay 36549538311073236001894) (.fork true (.pay 33671779684318872872038) (.pay 24597378120341737907234))) (.pay 31164450694116958217250)))) (.fork true (.fork false (.fork true (.pay 21349656015166749877333) (.fork false (.pay 32417502048886403376230) (.pay 35959309386221817963622))) (.fork true (.pay 26440961531267482461303) (.pay 33451602885484448588868))) (.fork false (.fork true (.fork false (.pay 28803328655911976117282) (.pay 36550667306924240217139)) (.pay 22310769703574526436386)) (.pay 27919085677176715355187)))) (.fork false (.fork true (.fork false (.fork true (.fork false (.fork true (.fork false .skip (.fork false .skip (.pay 32492539776580887979025))) (.pay 21277882833381216429056)) (.fork true (.pay 35075054779048809407505) (.pay 23122508440016449381393))) (.pay 28804533350957577544704)) (.fork true (.fork false (.fork true (.pay 19654673658990701257762) (.pay 25188501695752868144145)) (.pay 26073970233871353455650)) (.pay 32346270038056993432593))) (.fork false (.fork true (.fork false .skip (.fork true (.pay 35740315397473460167680) (.fork false (.pay 21279102710486993871872) (.pay 1)))) (.fork false .skip (.fork false (.fork false (.pay 1) (.pay 1)) (.pay 1)))) (.fork true (.fork false (.fork true (.pay 37216059567708447319040) (.fork false (.fork false (.pay 1) (.pay 1)) (.fork false (.pay 1) (.pay 27625045129454373119103)))) (.fork true (.pay 19582101475658661504017) (.fork false (.fork false (.pay 27846409805475408585855) (.pay 28067774657418346439807)) (.pay 28215352691396158235775)))) (.fork false (.fork false (.fork false (.pay 1) (.pay 1)) (.fork false (.pay 1) (.pay 1))) (.fork false (.fork false (.pay 30724094879282383627391) (.pay 30355205244921486582911)) (.pay 30724134602447942657151)))))) (.fork true (.fork false (.fork true (.pay 29025797681125491352610) (.pay 35887823590456024245282)) (.fork true (.pay 37658665264245330289715) (.pay 21574174160007569220659))) (.fork false (.fork true (.fork false (.fork true (.pay 20836465611890534786082) (.fork false (.fork false (.pay 28436717859998520386687) (.pay 28658083169338404447359)) (.fork false (.pay 28879448601823620179071) (.pay 24230561777552410944529)))) (.fork true (.pay 21721783842335620473890) (.pay 25042188293412801094690))) (.fork false (.fork false (.fork false (.pay 31019277194785843389567) (.pay 31388206992117055431807)) (.fork false (.pay 31757137000554550338687) (.pay 32126067220098328110207))) (.fork false (.fork false (.pay 32494997615564008268927) (.pay 32790146312391921837183)) (.pay 33011509704183069877375)))) (.fork true (.fork false (.fork true (.pay 22385797562050287117346) (.pay 25706196823431347315746)) (.fork true (.pay 24377991843618124866611) (.fork false (.pay 26444022183691566851123) .skip))) (.fork false (.fork false (.fork false (.pay 33159075793063709582463) (.pay 33085267319112399660159)) (.pay 33085250289872248579199)) (.fork false (.fork false (.pay 33085236919807667151999) (.pay 33011439528936207623295)) (.pay 33011431594858409960575)))))))) Kq Kq ?_
 refine Series.entry ⟨179947,2908748,0⟩ (.fork true (.fork false (.fork true (.fork false (.pay 36400928372267469513830) (.pay 21939581122892745221205)) (.pay 21350460874912605676646)) (.fork true (.fork false (.fork true (.pay 21939879504031384151125) (.pay 36549541248969005868134)) (.fork true (.pay 27547707013154282742903) (.fork false (.pay 24523575821524079748147) .skip))) (.fork false (.fork true (.fork false (.pay 22531028024893394920550) (.pay 30574321024402867037235)) (.pay 19949743806689198941218)) (.pay 26074018717947651367987)))) (.fork false (.fork true (.fork false (.fork true (.fork false (.fork true (.pay 24006907795730742125670) (.pay 34632522318799890228241)) (.fork true (.pay 27179699521030960194577) (.pay 19728539694588472271889))) (.pay 29541999760443044209664)) (.fork true (.pay 21278281331674503914530) (.pay 33526416576636243092497))) (.pay 26222926492259281413120)) (.fork true (.fork false (.pay 34042922032999584703522) (.pay 21131605635768660665395)) (.pay 28952924548469915788322)))) Kq Kq ?_
 refine Series.entry ⟨265924,3854810,0⟩ (.fork true (.fork false (.fork true (.pay 19357146551918595220565) (.pay 25039820508851512812646)) (.fork true (.fork false (.pay 28506604227429014250581) (.fork true (.pay 27547616835587119064183) (.pay 20981784387528640963669))) (.fork false (.fork true (.pay 24523231841428342056038) (.pay 19507258880538304783394)) (.pay 25852791876737136272435)))) (.fork false (.fork true (.fork false (.fork true (.fork false (.pay 31606907086010163143782) (.pay 19433164780061156975633)) (.pay 32419675352059480581120)) (.fork true (.pay 23860766057983024505890) (.pay 36625451707354165224465))) (.pay 28067587177721850373120)) (.fork true (.pay 20172616766182785426466) (.pay 31387890878325533844514)))) Kq Kq ?_
 refine Series.entry ⟨677780,7226503,544⟩ (.fork true (.fork true (.fork false (.pay 23933222290323240723546) (.pay 19285946575829543232600)) (.pay 32124457974858004243562)) (.fork true (.fork false (.fork true (.pay 37216079059514134373483) (.pay 24083119150429311018011)) (.fork true (.fork false (.pay 19581799734264257258538) (.pay 24673648408825269986365)) (.pay 28362498344607657894957))) (.fork false (.pay 36331705863772657034253) (.pay 20099697735242825999405)))) Kq Kq ?_
 refine Series.entry ⟨932542,8845537,764⟩ (.fork true (.fork true (.fork false (.pay 23933107131850212058202) (.pay 19285790128629029020760)) (.pay 34338494225748699063402)) (.fork true (.fork false (.fork true (.pay 20615062179941656831083) (.fork false (.pay 23271540678840487978092) (.pay 25042113913439802303517))) (.fork true (.pay 22533736464025891841133) (.pay 29321685267107596870701))) (.fork false (.fork true (.pay 34339380924929885545485) (.pay 20542198125221085848590)) (.pay 21796794214209658692653)))) Kq Kq ?_
 refine Series.entry ⟨1014367,10282323,982⟩ (.fork true (.fork true (.fork false (.pay 26589312986909523911770) (.pay 21572992052856196965464)) (.pay 37584990032950719882346)) (.fork true (.fork false (.fork true (.pay 22754801193603774751851) (.fork false (.fork true (.pay 25337486576397067953260) (.pay 25706494518185705284638)) (.fork true (.pay 26591603859058729624685) (.pay 28731731079309578150942)))) (.fork true (.pay 23788044270061667951725) (.pay 32051812766547925476397))) (.fork false (.fork true (.pay 35225145715447593116686) (.pay 20100710605337371411470)) (.pay 19436601536012960990254)))) Kq Kq ?_
 refine Series.entry ⟨1066473,11366538,1180⟩ (.fork true (.fork true (.pay 19728561437743982847065) (.pay 19950827818755884000361)) (.fork true (.fork false (.fork true (.pay 24894553313309254689899) (.fork false (.pay 28731383334680625818732) (.pay 29322059646135545769069))) (.fork true (.pay 26001604124849802257517) (.pay 31904727788482689706029))) (.fork false (.fork true (.fork false (.fork true (.pay 30502422973296946850846) (.pay 33823855142320674767886)) (.pay 31610226607547085095966)) (.pay 21133715466370816476174)) (.pay 20543387849391491843118)))) Kq Kq ?_
 refine Series.entry ⟨1259072,11063434,1115⟩ (.fork true (.fork true (.pay 21646841023673738470489) (.pay 21574214533500814959722)) (.fork true (.fork false (.fork true (.pay 27477561318910702593133) (.fork false (.fork true (.pay 27772205489710458874990) (.pay 26740770555127391454318)) (.fork true (.pay 29395595124813034039406) (.pay 27995104503160882201646)))) (.fork true (.pay 30207496113591405716589) (.pay 29839756990657343128622))) (.pay 19953522343518437509150))) Kq Kq ?_
 refine Series.entry ⟨1856624,10580170,1127⟩ (.fork true (.fork true (.pay 21720546987925216699481) (.pay 22754762332211554690154)) (.fork true (.fork false (.fork true (.pay 29026819100390792308845) (.fork false (.fork true (.pay 29764418401369519959150) (.pay 28364037643000350114926)) (.pay 29323221715522705294446))) (.fork true (.pay 32568661833319489873005) (.pay 29396984995168929580078))) (.fork false (.fork true (.fork false (.fork true (.pay 29692055547450657998878) .skip) (.pay 36333133381376157287454)) (.pay 25044400932762661749774)) (.pay 23568622580978012193838)))) Kq Kq ?_
 refine Series.entry ⟨1453787,10355150,1021⟩ (.fork true (.fork true (.pay 23639466120059360322649) (.pay 27403356088323607569514)) (.fork true (.fork false (.fork true (.pay 30355220708060848073838) (.pay 33602722383839465113710)) (.fork true (.pay 33675150434288428001390) (.pay 37218424467079187268718))) (.fork false (.fork true (.fork false .skip (.pay 20912619000512973703198)) (.pay 28217247457728548635662)) (.pay 26520514046121085241390)))) Kq Kq ?_
 refine Series.entry ⟨1507570,6443444,807⟩ (.fork true (.fork true (.fork false (.pay 20539967733974552618074) .skip) (.pay 35741675993287516955754)) (.fork true (.pay 28584962760032199519342) (.pay 34194395714294337570926))) Kq Kq ?_
 refine Series.entry ⟨188136,1830876,0⟩ (.fork true (.fork false (.fork true (.fork false (.pay 36548679003223713391718) (.fork true (.pay 31973699556197336163413) (.pay 27178582575555391530086))) (.fork false (.fork true (.pay 33967073692638158267494) (.fork false (.fork false .skip (.fork false (.pay 20022428456893434831957) (.pay 20760269087174781576209))) (.pay 23268976759183758599185))) (.fork true (.fork false (.pay 36549519575390631765094) (.fork true (.pay 33671769322518822265958) (.pay 23490653625937892418594))) (.pay 29983931166195145188386)))) (.fork true (.fork false (.fork true (.pay 21349652496728702133333) (.pay 35369010303715727909990)) (.fork true (.fork false (.pay 25407894605007079154807) .skip) (.pay 32861200202570042713139))) (.fork false (.fork true (.fork false (.fork true (.pay 23047507673513656329250) (.pay 31164255086553693889570)) (.pay 34927405549477101511714)) (.pay 21794284231939296011298)) (.pay 27771019460194657051699)))) (.fork false (.fork true (.fork false (.fork true (.fork false (.fork true (.pay 30795566583703796130833) (.pay 21277857940432028640256)) (.pay 20909095603159698973713)) (.pay 28804495211089139999744)) (.fork true (.pay 24081858530044496258065) (.pay 32051108446153634882577))) (.fork false (.fork true (.pay 20319953646416804848640) (.pay 25042136255714074960896)) (.fork true (.pay 21648132941632278766592) (.pay 26591673629879244825600)))) (.fork true (.fork false (.pay 32346252709749608293410) (.fork true (.pay 18917962393996353741875) (.pay 21721768114917547058227))) (.fork false (.fork true (.pay 23492740832931941327889) (.pay 27993640780999068886016)) (.fork true (.fork false (.pay 24894559734664623694882) (.pay 26370233043557329282099)) (.fork false (.pay 29026590508088101839906) (.fork false (.pay 29764413810062063445026) (.pay 30502812605080426325060)))))))) Kq Kq ?_
 refine Series.entry ⟨1566562,10560301,1109⟩ (.fork true (.fork true (.pay 25852858690778323887194) (.pay 32494561311437467559018)) (.fork true (.fork true (.pay 19657052139384472874094) (.pay 21355292303896318641262)) (.fork false (.fork true (.pay 23863933459842538408046) (.fork false .skip (.pay 29766753605448681916446))) (.fork true (.fork false (.pay 25044666363454789256302) (.pay 26963103399509117633598)) (.pay 32792261930773206271022))))) Kq Kq ?_
 refine Series.entry ⟨2044132,10592159,1285⟩ (.fork true (.fork true (.pay 25926572553922128782426) (.pay 32568307016443708712042)) (.fork true (.fork true (.pay 19878488890492318984302) (.pay 21429023741638729860206)) (.fork false (.fork true (.pay 23937667641965943195758) (.fork false .skip (.fork true (.pay 26593918462622954686574) (.pay 30062158814002466259998)))) (.fork true (.pay 25930049315556732175470) (.pay 31242903363354744784942))))) Kq Kq ?_
 refine Series.entry ⟨2056481,10711276,1379⟩ (.fork true (.fork true (.pay 25926508043354009642074) (.fork true (.pay 23935454333540310066282) (.fork false (.fork false (.pay 29100584086525535724652) (.pay 30059589228894356907117)) (.pay 33011535423388461114477)))) (.fork true (.fork true (.pay 20247045469958189687918) (.pay 21428973340007165396078)) (.fork false (.fork true (.pay 24011611153486201554030) (.fork false .skip (.pay 28734118954211946465390))) (.pay 29988418720619736270958)))) Kq Kq ?_
 refine Series.entry ⟨2026490,10598694,1389⟩ (.fork true (.fork true (.fork true (.fork false (.pay 24007086460586083951706) (.pay 19654608777861901263961)) (.pay 32493436818669293610090)) (.fork true (.pay 24009186088079618024554) (.fork false (.fork false (.pay 29026599444409662973035) (.pay 30133336939414534104173)) (.pay 33011462239871451866221)))) (.fork true (.fork true (.pay 20247566215959960429678) (.pay 21502714347903494980718)) (.pay 29988188386072940711022))) Kq Kq ?_
 refine Series.entry ⟨2045222,10193034,1344⟩ (.fork true (.fork true (.pay 25040966779122407056474) (.fork true (.pay 23861614176059665032298) (.fork false (.fork false (.pay 29100348931739535942763) (.pay 29986271735100546032749)) (.pay 33011479374676517790829)))) (.fork true (.fork true (.pay 20173714641138023212142) (.pay 21355098138868373062766)) (.pay 29767042205054670145646))) Kq Kq ?_
 refine Series.entry ⟨1905517,9630308,1273⟩ (.fork true (.fork true (.pay 26147694229114179626074) (.fork true (.pay 24082857712352295724138) (.fork false (.fork false (.pay 29174645307077199012971) (.pay 30281324906323287286893)) (.pay 33232669465780816258157)))) (.fork true (.fork true (.pay 20468776784384677454958) (.pay 21723976883795167282286)) (.pay 30578875745534911581294))) Kq Kq ?_
 refine Series.entry ⟨1605875,9054860,1142⟩ (.fork true (.fork true (.fork false (.pay 19875948050877475333210) (.pay 31091652872204012823641)) (.fork false (.fork true (.pay 22754985189652485776490) (.pay 30133487792137776212077)) (.fork true (.pay 27403464684399368610922) (.pay 33748970800036449625197)))) (.fork true (.fork false (.fork true (.pay 19288083498395489346670) (.pay 20543881784619949098094)) (.pay 21871892810491992736878)) (.pay 31537922317504769821806))) Kq Kq ?_
 refine Series.entry ⟨1729731,8406309,1111⟩ (.fork true (.fork true (.pay 26369372995691023246426) (.fork true (.pay 24304580019585593713770) (.fork false (.fork false (.pay 29322004406368994665579) (.pay 30502485372179903226989)) (.pay 33527635379860928734317)))) (.fork true (.fork true (.pay 20837527616493641278574) (.pay 22019513734266155697262)) (.pay 31095421347276377950318))) Kq Kq ?_
 exact Series.nil
end Aster71.Layers.MinorJoint19
end
end
section
noncomputable section
namespace Aster71.Layers.MinorJoint19
open Tests Finset
def grid05:List Extent19:=
 [⟨30,18,30,18⟩,
 ⟨30,90,43,96⟩,
 ⟨31,18,32,18⟩,
 ⟨31,19,32,19⟩,
 ⟨31,20,33,20⟩,
 ⟨31,67,38,74⟩,
 ⟨32,49,33,51⟩,
 ⟨33,17,33,17⟩,
 ⟨33,18,36,18⟩,
 ⟨33,19,35,19⟩,
 ⟨33,97,59,111⟩]
theorem ne78:Series grid05:=by
 unfold grid05
 refine Series.entry ⟨255587,1942520,0⟩ (.fork true (.fork false (.fork true (.fork false (.pay 36400940229403690411110) (.fork true (.pay 33670811006097514112085) (.pay 28432961225344211756134))) (.fork false (.fork true (.pay 34483555839349433574502) (.pay 21498162388473703048294)) (.fork true (.pay 19358225181328945980518) (.pay 29983881204374867223586)))) (.fork true (.fork false (.fork true (.pay 21939974308344580613205) (.pay 36549607817816869184614)) (.fork true (.pay 27547807095124550820983) (.pay 33525289586294926091315))) (.fork false (.fork true (.fork false (.pay 28360140341493645190178) (.pay 35812850566837237654562)) (.pay 22384577297916324422690)) (.pay 28287531003455821259827)))) (.fork false (.fork true (.fork false (.fork true (.pay 19950031438999602013201) (.pay 29099609233710093050880)) (.fork true (.pay 24303198330708534174737) (.pay 32420015338453156111377))) (.fork false (.pay 23050040560780334998528) (.fork true (.pay 21869473709866779812864) (.pay 26813017934143983854592)))) (.fork true (.fork false (.pay 32346225740921972335650) (.pay 20762621073949235487795)) (.fork false (.fork true (.pay 23492705718920224842769) (.pay 28141193834066741699584)) (.fork true (.pay 25927549044181693768738) (.pay 29247914071160549418018)))))) Kq Kq ?_
 refine Series.entry ⟨1604367,5979909,729⟩ (.fork true (.fork true (.fork false (.pay 20614203873767422436442) .skip) (.pay 36036640394449050018922)) (.fork true (.pay 28732633627997901039726) (.pay 34710656920688404793454))) Kq Kq ?_
 refine Series.entry ⟨336052,2006439,0⟩ (.fork true (.fork false (.fork true (.fork false (.pay 36400916673460960765030) (.fork true (.pay 34777648090518887408725) (.pay 29465981004534775293030))) (.fork false (.pay 20243769629748311368806) (.fork true (.pay 20022297078416732071014) (.pay 27917445610881964057634)))) (.fork true (.fork false (.fork true (.pay 22973051174192468796501) (.fork false (.pay 34704900917670543107174) (.fork true (.pay 33598371485472064545877) (.pay 22309883022551870350370)))) (.fork true (.pay 28580867635419897472119) (.pay 34927258813293198320691))) (.fork false (.fork true (.fork false (.fork true (.pay 23121385091258511795234) (.pay 31828398126458805363746)) (.pay 36772161162398198604834)) (.pay 23048697837410120573986)) (.pay 29394347786489659073587)))) (.fork false (.fork true (.fork false (.fork true (.fork false (.pay 37067428764839935681536) (.pay 20245057166417746928657)) (.pay 29099579977897726059520)) (.fork true (.pay 23786686963369272353809) (.pay 32272448704214619005969))) (.pay 24525779488542631011328)) (.fork true (.fork false (.pay 32862753680104439030818) (.pay 21500494935877943174195)) (.fork false (.pay 26149024480632472216593) (.fork true (.pay 26812987341325158720546) (.pay 29911986654343754818594)))))) Kq Kq ?_
 refine Series.entry ⟨334596,3226690,0⟩ (.fork true (.fork false (.fork true (.pay 19947509142231447053397) (.pay 21424193983920932922470)) (.fork true (.fork false (.fork true (.pay 22972944354413339288661) (.pay 36475931162147017991253)) (.fork true (.pay 28580758880499841705079) (.pay 29319774492617476678707))) (.fork false (.fork true (.pay 25851443541458235696230) (.pay 20466291519493493957666)) (.pay 27033248688500748264499)))) (.fork false (.fork true (.fork false (.fork true (.pay 28876767008047731582054) (.pay 29541932786974805402624)) (.fork true (.pay 19875822408743624647714) (.pay 33305032074216808588305))) (.pay 26370429513137915307008)) (.fork true (.fork false (.pay 33526399213144477475874) (.pay 21943236883928225031219)) (.pay 28731526042667051263010)))) Kq Kq ?_
 refine Series.entry ⟨377827,4143112,0⟩ (.fork true (.fork false (.fork true (.pay 19947440796572369626197) (.pay 25039737491305776292966)) (.fork true (.fork false (.pay 29908575512713544410197) (.fork true (.pay 29097192455173867906167) (.pay 22162422170153238668373))) (.fork false (.pay 30943210746724715275366) (.fork true (.pay 21204490942494759396403) (.pay 31017637462742706627635))))) (.fork false (.fork true (.fork false (.fork true (.pay 33230155068772344931430) (.pay 32419611439632343311360)) (.fork true (.pay 22311332600885594760209) (.pay 36108932722596530037777))) (.pay 28288868730644007887872)) (.fork true (.pay 20688606120735971681314) (.pay 30945134803746490295330)))) Kq Kq ?_
 refine Series.entry ⟨1603413,7574073,979⟩ (.fork true (.fork true (.pay 29099300665631253472346) (.pay 34118153062529516184682)) (.fork true (.fork false (.fork true (.pay 19583006663440923370606) (.pay 20912522295960258479214)) (.pay 22240564020318714397806)) (.pay 32349502513128261421166))) Kq Kq ?_
 refine Series.entry ⟨2011782,10051034,1299⟩ (.fork true (.fork true (.pay 26073961489561057305690) (.pay 31904312102436168084586)) (.fork true (.fork true (.pay 20395017463014463186030) (.pay 21576420927880683652206)) (.pay 30062130631038825859182))) Kq Kq ?_
 refine Series.entry ⟨501597,734048,0⟩ (.fork true (.fork false (.fork true (.fork false (.pay 28948489312669338707046) (.fork true (.pay 34777741205981820953685) (.pay 25407924757746270348390))) (.fork false (.fork true (.fork false (.fork true (.pay 20390318538464226190438) (.fork false .skip (.fork false (.pay 26219392134653761037397) (.pay 26883473373194563888213)))) (.pay 28137868647603159704678)) (.fork false (.fork false .skip (.fork false (.pay 20391601976153336128639) (.pay 21277002450087787832447))) (.fork false (.fork false (.pay 22162407673913603990655) (.pay 23121603797092681589887)) (.fork false (.pay 24007016339269637055615) (.pay 24966218707676249400447))))) (.fork true (.fork false (.fork true (.pay 26071777895948437955686) (.fork false (.pay 29687313328517961753702) (.pay 30794093502203912791142))) (.fork true (.pay 31089339167184422184038) (.fork false (.fork false (.pay 32417407385310728823893) (.pay 34630990778451843621922)) (.pay 20760115665683709699106)))) (.fork false (.fork false (.fork false (.pay 25851636597879037437055) (.pay 26737056616736844358783)) (.fork false (.pay 21350388711748246447121) (.pay 22236302894954981041186))) (.pay 27106113887078526166050))))) (.fork true (.fork false (.fork true (.pay 22972564803183816877141) (.fork false (.pay 29982800499086068294758) (.pay 33597882880255252309077))) (.fork true (.pay 29096901902834763179127) (.pay 33008931235826360656947))) (.fork false (.fork true (.fork false (.fork true (.fork false (.pay 33745698690001452672102) (.pay 20391306075788398830626)) (.pay 27327582550536062706722)) (.pay 31754871321065407587362)) (.fork false (.pay 35517618940424538760226) (.pay 21941863356632902607906))) (.pay 26590596601358205789235)))) (.fork false (.fork true (.fork false (.fork true (.fork false (.fork true (.fork false .skip (.fork false (.pay 1) (.pay 20982800282913722475647))) (.fork false .skip (.fork false .skip (.pay 1)))) (.fork true (.fork false (.fork false (.pay 21277955312930121983103) (.pay 21573110571644994593919)) (.fork false (.pay 21794479047579121624191) (.pay 22089634675729989248127))) (.fork false (.fork false (.pay 1) (.pay 1)) (.fork false (.pay 19949615841097402492031) (.pay 20023416310602153796625))))) (.fork false (.fork false .skip (.fork false .skip (.pay 1))) (.fork false (.fork false (.pay 1) (.pay 1)) (.fork false (.pay 1) (.pay 1))))) (.fork true (.fork false (.fork true (.pay 32271093472797144851473) (.pay 21720507898919552230417)) (.fork true (.pay 34632144174670708941858) (.pay 22975337964035020039185))) (.fork false (.fork false (.pay 26885955841244018385920) (.pay 27623833608638959068177)) (.pay 29173309955496190813201)))) (.fork false (.fork true (.fork false (.fork true (.fork false .skip (.fork false .skip (.pay 1))) .skip) (.fork true (.fork false (.fork false (.pay 1) (.pay 1)) (.fork false (.pay 1) (.pay 1))) (.fork false (.fork false (.pay 1) (.pay 1)) (.fork false (.pay 1) (.pay 1))))) (.fork false .skip (.fork false (.fork false (.pay 1) (.pay 1)) (.fork false (.pay 1) (.pay 1))))) (.fork true (.fork false (.fork true (.fork false (.fork false (.pay 1) (.pay 1)) (.fork false (.pay 1) (.pay 23123928375234743575679))) (.fork false (.fork false (.pay 1) (.pay 1)) (.fork false (.pay 1) (.pay 1)))) (.fork true (.fork false (.fork false (.pay 34633432133552710231040) (.pay 34928584964545329898496)) (.pay 35814031283727543706641)) (.fork false (.fork false (.pay 1) (.pay 1)) (.fork false (.pay 26370575950254584439935) (.pay 26591944039160526218367))))) (.fork false (.fork false (.fork false (.pay 1) (.pay 1)) (.fork false (.pay 1) (.pay 1))) (.fork false (.fork false (.pay 28657956100948310172799) (.pay 28953108773611217691775)) (.fork false (.pay 29174474505163667481727) (.pay 29395840271900497749119))))))) (.fork true (.fork false (.fork true (.fork false (.fork true (.pay 21721025003484551193634) (.pay 25705353330960849314850)) (.pay 28951984861903192466466)) (.fork false (.pay 30058660221319701210129) (.pay 34559606982205054002210))) (.fork true (.fork false (.pay 33600477955639546881058) (.pay 19950998938544214778948)) (.fork false (.pay 19803315509754682811426) (.pay 22680963446448063915059)))) (.fork false (.fork true (.fork false (.fork true (.fork false (.pay 36478074611098382115857) (.pay 36846973287845061862417)) (.fork false (.fork false (.pay 26739525204548200506495) (.pay 26960893434191664194687)) (.fork false (.pay 26960884075146457195647) (.pay 26887084274144934962303)))) (.fork true (.fork false (.pay 37363459691866374939682) (.pay 19655707709790987101218)) (.fork false (.fork false (.pay 26887075812301430137983) (.pay 26813283839824564135039)) (.fork false (.pay 26739494629321565611135) (.pay 26739494664505946088575))))) (.fork false (.fork false (.fork false (.pay 29690993067708736939135) (.pay 29248316316315479778431)) (.fork false (.pay 29617249596900359087231) (.pay 29986182349719531234431))) (.fork false (.fork false (.pay 29986159638201933046911) (.pay 30059928512133015610495)) (.fork false (.pay 30133701045239667827839) (.pay 30207476481057709433983))))) (.fork true (.fork false (.fork true (.fork false (.pay 20983850729910188778530) (.pay 22311998517512945148962)) (.fork false (.fork false (.pay 26665709588167653663871) (.pay 26518182202105539142783)) (.fork false (.pay 27551170702381858235519) (.pay 28584162246107088626815)))) (.fork true (.fork false (.pay 23713935673948412191795) (.pay 25632370862842940105796)) (.fork false (.fork false (.pay 29617156375884284109951) (.pay 30133671138516262003839)) (.fork false (.pay 30650187238154698040447) .skip)))) (.fork false (.fork false (.fork false (.pay 30281258830606514857087) (.pay 30207470464528647791743)) (.fork false (.pay 30207470640450550178943) (.pay 30576407914462613677183))) (.fork false (.fork false (.pay 31092920706769284834431) (.pay 31683221302203735417983)) (.fork false (.pay 32199735677807528060031) (.pay 32716250651545788818559))))))))) Kq Kq ?_
 refine Series.entry ⟨542143,1990496,0⟩ (.fork true (.fork false (.fork true (.fork false (.pay 36327024777343538832486) (.fork true (.pay 37507809349478366389333) (.pay 31679598614485904401510))) (.fork false (.pay 20612656766018194515046) (.fork false (.pay 22088322035279961007206) (.fork true (.pay 21793172124590920967270) (.pay 30721692807542320079906))))) (.fork true (.fork false (.fork true (.pay 26367161659897199273079) (.fork false (.pay 36254595513239876412501) (.pay 20244027619218162197589))) (.fork true (.pay 30572609674828146418807) (.pay 35370179392443164140595))) (.fork false (.fork false (.fork true (.fork false (.pay 24080584732875637138534) (.pay 30795118704407386530850)) (.pay 20687587163760032687138)) (.pay 21573252505710718559266)) (.pay 30501245950995541206067)))) (.fork false (.fork true (.fork false (.fork false (.fork true (.pay 37510087343500676244480) (.pay 28214070379607223575552)) (.fork true (.pay 19876155323076824212480) (.pay 29542250871091633726464))) (.fork false (.fork true (.pay 22237231533626234446865) (.pay 31091798554280283481088)) (.pay 28287615903365913322513))) (.pay 24894681718911738979328)) (.fork true (.fork false (.fork false (.pay 30354082635035539022882) (.pay 35961698510109865813026)) (.pay 22533573860012089287731)) (.fork false (.pay 25853844100269938713617) (.fork true (.pay 28436309897381762442274) (.pay 31682873012296267211810)))))) Kq Kq ?_
 refine Series.entry ⟨489103,3289642,0⟩ (.fork true (.fork false (.fork true (.pay 20611601182377056478293) (.pay 22162042917716072342630)) (.fork true (.fork false (.fork true (.pay 25850533445230371873911) (.pay 19210955485669448229973)) (.pay 21424168264413681886327)) (.fork false (.pay 29762125524608463938662) (.pay 27476088220430284301363)))) (.fork false (.fork true (.fork false (.fork true (.pay 29245658964577740137574) (.pay 29837044663348549329920)) (.fork true (.pay 19138495047929804825617) (.pay 33009880791336929928209))) (.pay 26591754624323103892480)) (.fork true (.fork false (.pay 32936152625734059762722) (.pay 22607372992510382449715)) (.pay 29248041192327214408738)))) Kq Kq ?_
 refine Series.entry ⟨930228,5304656,618⟩ (.fork true (.fork true (.fork false (.pay 25557569678114483807322) (.pay 21500651663273130861656)) (.fork false (.pay 34191757045010560918634) (.pay 21944200705605566014557))) (.fork true (.fork false (.pay 28511296712178184301678) (.pay 25856551395411132154990)) (.pay 19290167063302431115374))) Kq Kq ?_
 exact Series.nil
end Aster71.Layers.MinorJoint19
end
end
section
noncomputable section
namespace Aster71.Layers.MinorJoint19
open Tests Finset
def grid06:List Extent19:=
 [⟨34,17,34,17⟩,
 ⟨34,20,38,20⟩,
 ⟨34,22,40,23⟩,
 ⟨34,24,40,25⟩,
 ⟨34,26,40,27⟩,
 ⟨34,28,40,29⟩,
 ⟨34,30,40,33⟩,
 ⟨34,34,40,36⟩,
 ⟨34,37,46,40⟩,
 ⟨34,41,37,42⟩,
 ⟨34,43,37,44⟩,
 ⟨34,45,37,46⟩,
 ⟨34,47,37,48⟩,
 ⟨34,49,40,51⟩,
 ⟨34,52,38,55⟩,
 ⟨34,60,38,66⟩,
 ⟨35,17,35,17⟩,
 ⟨36,17,36,17⟩]
theorem ne79:Series grid06:=by
 unfold grid06
 refine Series.entry ⟨545026,875400,0⟩ (.fork true (.fork false (.fork true (.fork false (.pay 30940729457077128799334) (.fork true (.pay 36401067350845233374293) (.pay 26440958839387497964646))) (.fork false (.fork false (.fork true (.pay 26145608272176595084390) (.fork false (.fork false .skip (.pay 19801323986683342300287)) (.fork false (.pay 20760509079559140222079) (.pay 21645912227506508211327)))) (.fork true (.pay 28432961489227065336934) (.fork false (.fork false (.pay 22605106749796274087039) (.pay 23490517884598010455167)) (.fork false (.pay 24449719127104447521919) (.pay 25335136049736772428927))))) (.fork true (.fork false (.pay 31089243483261713785958) (.fork true (.pay 32343723833502304052326) (.fork false (.pay 35221312220631727088742) (.pay 21497986396202554893346)))) (.fork false (.fork false (.pay 20317428781188875035665) (.pay 21646045857783561528337)) (.pay 28065339054963687892002))))) (.fork true (.fork false (.fork true (.pay 25260416494669823288439) (.pay 33450350797078344049749)) (.fork true (.pay 29539634843683642811511) (.pay 33599237566314829063219))) (.fork false (.fork true (.fork false (.fork true (.pay 36992362608166025307238) (.pay 28139247769214978040866)) (.pay 32492751217115367154722)) (.pay 20982771467180989424674)) (.pay 27107112595443500393523)))) (.fork false (.fork true (.fork false (.fork false (.fork true (.fork false (.fork true (.fork false .skip (.pay 1)) .skip) (.fork true (.fork false (.pay 25705448873871157830783) (.pay 21277930472757504910463)) (.pay 19064166795125701682176))) (.pay 25262586595514521101312)) (.fork true (.fork true (.fork false (.pay 27401259593234099151889) (.pay 29467231667973470495761)) (.pay 20097199064771334710272)) (.pay 26590775689579957986304))) (.fork true (.fork false (.fork true (.pay 32197259173510564488209) (.pay 21941855932728621868049)) (.pay 21204037662121068536849)) (.pay 28509227274395788387345))) (.fork false (.fork false (.fork true (.fork false .skip (.fork true (.pay 31829466306108154323968) (.fork false .skip (.pay 19286731803329159373824)))) (.fork false .skip (.fork false .skip (.pay 1)))) (.fork true (.fork true (.pay 33157651178047933916160) (.pay 20024617821461322015744)) (.fork false (.fork false (.pay 1) (.pay 1)) (.fork false (.pay 1) (.pay 1))))) (.fork true (.fork false (.fork true (.pay 34559624011445205083136) (.pay 20836291607536883606528)) (.fork true (.pay 35740229266110051394560) (.pay 21574178980267694629888))) (.fork false (.fork false (.fork false (.pay 1) (.pay 1)) (.fork false (.pay 1) (.pay 24451779118980197131264))) (.fork false (.pay 24820721512319620097024) (.pay 25263450987507022701568)))))) (.fork true (.fork false (.fork true (.fork false (.pay 24967621050979182847010) (.pay 29616067296712931550242)) (.pay 34116952889552824312866)) (.fork true (.pay 19065662429813471061043) (.pay 22016941159336751014946))) (.fork false (.fork true (.fork false (.fork true (.pay 36551814968089087714321) (.pay 21721731945374416249873)) (.fork true (.pay 19803297548128449078306) (.pay 22164419093752104494097))) (.fork false (.fork false (.pay 25632393556768348054528) (.pay 25853748979297317954560)) (.fork false (.fork false (.pay 25779955652221803570176) (.pay 30059901244238145594495)) (.fork false (.pay 30133677612442269852799) (.pay 30207456250038934905983))))) (.fork true (.fork false (.fork true (.pay 22459588514180119274530) (.fork false (.pay 23640138283076952663074) (.pay 25042075404328039228450))) (.fork true (.pay 25337252899571373581363) (.fork false (.pay 26370228557548818408482) (.pay 28141095229840453674035)))) (.fork false (.fork false (.fork false (.pay 30207454191752676975743) (.pay 30207454983401237718143)) (.fork false (.pay 30576392802771198616703) (.pay 31092906070067006219391))) (.fork false (.fork false (.pay 31683207122898403009663) (.pay 32199721885530380903551)) (.fork false (.pay 32716237246296826913919) (.pay 33232753099644599608447))))))))) Kq Kq ?_
 refine Series.entry ⟨642902,4061394,0⟩ (.fork true (.fork false (.fork true (.pay 21865950277286275654741) (.pay 25704293366864341836902)) (.fork true (.fork false (.pay 32564955811907246826581) (.pay 22457713680381510165623)) (.fork false (.pay 34042250697702762816614) (.fork true (.fork false (.pay 37731206274491145004083) (.pay 30132755940553228952644)) (.pay 32714824910904715846707))))) (.fork false (.fork true (.fork false (.fork true (.pay 34041754158408152917094) (.pay 33084198857988006880256)) (.fork true (.pay 21277750892229304001553) (.pay 36108929133789721338897))) (.pay 28879116743021834937344)) (.fork true (.fork false (.pay 35666274179120169952290) (.pay 24525852724830594802739)) (.pay 31756783327436869084194)))) Kq Kq ?_
 refine Series.entry ⟨1237797,7252244,637⟩ (.fork true (.fork false (.fork true (.pay 27327352162642183136346) (.pay 24819538930183846700138)) (.fork true (.fork false (.pay 37436333299147965277272) (.pay 21721006865559540278360)) (.fork false (.pay 32715155291391214953577) (.fork true (.pay 32936132534896990626904) (.pay 19803607627524109444153))))) (.fork false (.fork true (.fork false (.fork true (.pay 34412013730781082362987) (.pay 23640396958345278727180)) (.fork true (.pay 19655612166428272567402) (.pay 25189644571604271178781))) (.pay 37217030093141645337613)) (.fork true (.fork false (.fork true (.pay 20689067563021734716525) (.pay 27550790816738045207597)) (.pay 29026543343277891265597)) (.pay 19656862390259981624365)))) Kq Kq ?_
 refine Series.entry ⟨1399725,8752761,835⟩ (.fork true (.fork false (.fork true (.pay 27327244480847443207258) (.pay 28066690521041512899690)) (.fork true (.pay 21499476506312462378072) (.fork false (.pay 35076180273488320734313) (.pay 20836470097406563132505)))) (.fork false (.fork true (.pay 25042133264836549092459) (.fork false (.pay 36774278152778973324301) (.fork true (.pay 35446068651777909466125) (.pay 37291828602503075005454)))) (.fork true (.fork false (.fork true (.pay 21943363230442882278509) (.pay 28436740958152769872941)) (.pay 28953239131356768183357)) (.pay 21427731402332686394413)))) Kq Kq ?_
 refine Series.entry ⟨1499534,10068991,1050⟩ (.fork true (.fork true (.fork false (.pay 30279130105501007225946) (.pay 24008019709090749490264)) (.pay 21205354981785171600490)) (.fork true (.fork false (.fork true (.pay 23787705005064737727595) (.fork false (.pay 28067464489544220877932) (.fork false (.pay 28141629820695890830445) (.pay 29174654156257652843629)))) (.fork true (.pay 26518098410168445772909) (.pay 30871666192777706087469))) (.fork false (.fork false (.fork true (.pay 34191955784731171628046) (.pay 19510876607149046563854)) (.pay 35152556714091009606670)) (.pay 19437073305371095139374)))) Kq Kq ?_
 refine Series.entry ⟨779080,11137084,992⟩ (.fork true (.fork true (.fork false (.pay 30205096697831724950617) (.pay 24081709893145708733528)) (.pay 22311971636086702548073)) (.fork true (.fork false (.fork true (.pay 26001831187227570807915) (.fork false (.pay 30281014000124310266988) (.pay 30428856884262784608365))) (.fork true (.pay 27993771156215204029549) (.fork false (.fork false (.pay 31609463405538098686061) (.pay 29986965571096525800493)) (.pay 31979711860076071683133)))) (.fork false (.fork true (.fork false (.fork false .skip (.pay 29692191077653756118030)) (.pay 31463074163454584947742)) (.pay 21503114921987670344718)) (.pay 20691450213561007408174)))) Kq Kq ?_
 refine Series.entry ⟨934471,10448755,994⟩ (.fork true (.fork true (.fork false (.pay 33304023478266416866393) (.pay 26590875419046669984856)) (.fork false (.pay 22017267370696847598699) (.pay 26887268235077225948266))) (.fork true (.fork false (.fork true (.fork false (.pay 29617296620563641804908) (.pay 30133618819094273206381)) (.fork false (.fork false .skip (.pay 28363947412654384350318)) (.pay 30061040267605277279342))) (.fork true (.fork false (.fork true (.pay 28879213288353347085421) (.pay 27109454765483474945134)) (.fork true (.pay 30281115190097717109869) (.pay 25486054909358070170686))) (.pay 32643525943881870214254))) (.fork false (.fork true (.fork false (.pay 34488242836489836497006) (.pay 35521275000551109888030)) (.pay 25560862619753816327182)) (.fork true (.pay 21207887412131393831982) (.pay 27701242903383988569118))))) Kq Kq ?_
 refine Series.entry ⟨1651670,10113011,1033⟩ (.fork true (.fork true (.pay 26517146021728703947865) (.pay 28805693044538341729386)) (.fork true (.fork false (.fork true (.pay 31240678251079883171950) (.pay 34709606738356245759086)) (.pay 37144527416570368296046)) (.fork false (.fork true (.fork false (.pay 20174654099010253817966) (.fork true (.pay 19363093677069210813470) (.pay 23716585531665649304590))) (.pay 28734227322273568982030)) (.pay 26741779695690285582382)))) Kq Kq ?_
 refine Series.entry ⟨1400979,10368956,1177⟩ (.fork true (.fork true (.fork false (.pay 21278152977933258925145) (.pay 34633514710458353198169)) (.fork false (.fork true (.pay 23418888114036316513386) (.pay 30945202867459415483501)) (.fork true (.pay 30502435146540290221161) (.pay 35077090651514831447149)))) (.fork true (.fork false (.fork true (.fork false (.fork true (.pay 32568747841504998140014) (.pay 32422092605552747480174)) (.pay 33676430036952472159342)) (.pay 20395902754548056655982)) (.pay 22166899538663845463150)) (.fork false (.fork true (.fork false (.fork true (.pay 21797899161578826369134) (.pay 24675636748030299080718)) (.fork true (.pay 23052277301164090067054) (.pay 25856225729894767921166))) (.pay 32644919631869715352590)) (.fork true (.fork false (.fork true (.pay 23568793541517822396462) (.pay 27848608969199707227182)) (.pay 28955401756461820544062)) (.pay 35743740190918245090334))))) Kq Kq ?_
 refine Series.entry ⟨1347561,10525092,1048⟩ (.fork true (.fork true (.pay 27476009406321615316057) (.pay 32863843339300223919210)) (.fork true (.fork false (.fork true (.pay 37143473767685299710062) (.pay 20100821629348196189294)) (.pay 21207567093605321737326)) (.fork false (.fork true (.pay 24159019194211634514030) (.fork false .skip (.pay 29766959486851045655582))) (.fork true (.pay 26372751593210639549550) (.pay 33087281113896582382638))))) Kq Kq ?_
 refine Series.entry ⟨1288627,10610655,1108⟩ (.fork true (.fork true (.pay 27549736516386033116249) (.pay 32937564872636800246890)) (.fork true (.fork false (.fork true (.pay 37438798773475029099630) (.pay 20174561335422091592814)) (.pay 21281305533171908215918)) (.fork false (.fork true (.pay 24232937302742302721134) (.fork false .skip (.fork true (.pay 26889276981503845467246) (.pay 30135817085833517990942)))) (.fork true (.pay 26446484227221559182446) (.pay 31390356686295954294830))))) Kq Kq ?_
 refine Series.entry ⟨1211629,10669311,1162⟩ (.fork true (.fork true (.pay 27623470645735941612633) (.fork false (.pay 29691143937700469810282) (.fork true (.pay 26665364041852461065322) (.pay 33232736052203295679597)))) (.fork true (.fork false (.fork true (.pay 37586306755346356839534) (.pay 20174518234551204250734)) (.pay 21355048669715002295406)) (.fork false (.fork true (.pay 24306675830134121170030) (.pay 28955455641058312128622)) (.fork true (.pay 26594009027224867701870) (.fork false (.pay 30283460245824715556974) (.pay 32054609307954062754878)))))) Kq Kq ?_
 refine Series.entry ⟨1608303,10368150,1226⟩ (.fork true (.fork true (.fork false (.pay 19728627689596504187994) (.pay 30354090884641976558681)) (.fork false (.pay 29691080623407578358890) (.pay 34265471172214835717226))) (.fork true (.fork false (.fork true (.pay 37660033390424691647598) (.pay 20248265733967166375022)) (.pay 21428795922832596141166)) (.fork false (.pay 28365071940117173831790) (.pay 30726103308173665568878)))) Kq Kq ?_
 refine Series.entry ⟨1438871,9923025,1172⟩ (.fork true (.fork true (.fork false (.fork true (.pay 27253469836140269216857) (.pay 24967264456554405241962)) (.pay 31977322313135200478297)) (.fork false (.fork true (.pay 22828874200645662811242) (.pay 30650357002134105760877)) (.fork true (.pay 28215281635731797451882) (.pay 33601517283585719280749)))) (.fork true (.fork false (.fork true (.pay 19214387280214245057646) (.pay 20543377751209978102894)) (.pay 21872034216515797779566)) (.fork false (.pay 29176983994542450674798) (.pay 31390104642986404153454)))) Kq Kq ?_
 refine Series.entry ⟨1859708,9378368,1208⟩ (.fork true (.fork true (.pay 28656987597486419158106) (.fork false (.fork true (.pay 22681217705503450604650) (.fork false (.pay 29838631846996795008107) (.pay 30945321121792874849389))) (.pay 34634819610591192425578))) (.fork true (.fork false (.fork true (.pay 19140525273224507106414) (.pay 20470114968976575693934)) (.pay 21724367570677007647854)) (.pay 31021221623289036867694))) Kq Kq ?_
 refine Series.entry ⟨1637197,8235986,1055⟩ (.fork true (.fork true (.pay 28951877407637893358682) (.fork false (.fork true (.pay 22754829217301328700522) (.fork false (.pay 29986016877029061108843) (.pay 31166502944574941766765))) (.pay 35003527711130400334954))) (.fork true (.fork false (.fork true (.pay 19435511928503928104046) (.pay 20691264967487721309294)) (.pay 22019311617674883302510)) (.pay 31833189269035468064878))) Kq Kq ?_
 refine Series.entry ⟨535571,1165771,0⟩ (.fork true (.fork false (.fork true (.fork false (.pay 30940718145298805302374) (.pay 21128075412602724361301)) (.fork false (.fork false (.fork true (.pay 26145582763500748940390) (.pay 33893159225740660057190)) (.pay 34557256649096482530406)) (.fork true (.fork false (.pay 31089232628880336495718) (.pay 36623286109560412578918)) (.fork false (.pay 20169850817579824194577) (.pay 26811039042265234744354))))) (.fork true (.fork false (.fork false (.fork true (.pay 23637018679223378322551) (.pay 31827507064980779836518)) (.pay 31531972536511428633719)) (.fork true (.pay 30056154725642980172919) (.pay 34189543808842346275891))) (.fork false (.fork false (.fork true (.fork false (.fork true (.pay 35959322967392682255462) (.pay 25556787865486884283426)) (.pay 26663131084626563965986)) (.pay 36698261525717071635490)) (.pay 19212167604619330397218)) (.pay 27549841736379288462387)))) (.fork false (.fork true (.fork false (.fork false (.fork true (.fork false (.fork true (.pay 24523578002680791376896) .skip) (.fork true (.pay 25482816874882149065728) (.pay 19064149097382321529856))) (.pay 25262559503541553472512)) (.fork true (.fork true (.pay 28139146508567963968529) (.pay 20097182580889081029632)) (.pay 26590750233680682558464))) (.fork true (.fork false (.pay 19728443201425012892689) (.pay 20908897092885045257233)) (.pay 28287861103038582629393))) (.fork false (.fork false (.fork true (.pay 36478013249538829460480) (.pay 22755205655574831506432)) (.fork true (.pay 19065460137217916019712) (.pay 23566303790276279673856))) (.fork true (.pay 20467455435842122032128) (.pay 25189648354162872034304)))) (.fork true (.fork false (.fork false (.fork true (.pay 25189023427063899890722) (.pay 31017873760767115142161)) (.pay 33084030184067998032930)) (.pay 20762692568610365645858)) (.fork false (.fork false (.fork true (.pay 20836337364823694517265) (.pay 25779942123827509994496)) (.fork true (.pay 21795534350020093813794) (.pay 25706142305233797522449))) (.fork true (.fork false (.pay 24525610585924149060642) (.pay 27477060399497500566579)) (.fork false (.pay 27550811364578920113186) (.fork false (.pay 29248463527763397387298) (.pay 30871752447552264676403)))))))) Kq Kq ?_
 refine Series.entry ⟨596603,1283458,0⟩ (.fork true (.fork false (.fork true (.fork false (.pay 30940707044626764670054) (.pay 21718395922396525175893)) (.fork false (.pay 33819374905866547897446) (.fork false (.pay 36180506725329302725734) (.fork true (.pay 18989353614147424101478) (.pay 27696481086545220543522))))) (.fork true (.fork false (.fork false (.pay 26071883818800743261269) (.pay 32196070153381343732855)) (.fork true (.pay 30572674554825746818167) (.pay 34853637027664701695027))) (.fork false (.fork false (.fork true (.fork false (.pay 21055421707061118379110) (.pay 27401005755796022633506)) (.pay 37657497442430469219362)) (.pay 19654896622409786795042)) (.pay 27992571018052598441011)))) (.fork false (.fork true (.fork false (.fork false (.fork true (.fork false (.fork true (.pay 24523550066282692289536) .skip) (.fork true (.pay 25482790205121747166208) (.pay 19064707262119337665536))) (.pay 25262533590245331837952)) (.fork true (.pay 34853736986214760129536) (.pay 26590725762944060498944))) (.fork false (.fork true (.pay 19580862458249904333841) (.pay 28066499540835219416064)) (.pay 24967172855023348950033))) (.fork false (.pay 21426615389478068823040) (.pay 23123765647749913388032))) (.fork true (.fork false (.fork false (.pay 28435625367942261515298) (.pay 33748112478140215206946)) (.pay 21205454026399622243379)) (.fork false (.fork false (.pay 23492696746903203095552) (.pay 24082920552427261666321)) (.fork true (.pay 27034374764048172852258) (.fork false (.pay 27993528437272204420130) (.pay 30871776302562228380706))))))) Kq Kq ?_
 exact Series.nil
end Aster71.Layers.MinorJoint19
end
end
end
