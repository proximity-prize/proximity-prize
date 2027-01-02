import ProximityPrize.SubmissionLower.FixedShiftToll19
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
section
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP.dGw
open aaq Finset
structure Bounds{α:Type*} (I:Finset α) (b u:α→ℕ) (m:α→ℚ):Prop where
 card:2≤I.card
 hB: ∑i∈I,b i≤335
 hU: ∑i∈I,u i≤145
 hD: ∑i∈I,(u i-b i)≤81
 aKP:∀i∈I,Frugal19 (b i) (u i) (m i) ∧
  m i≤((giF*dLT (b i) (u i):ℕ):ℚ)
 mass:((giF*gjk (∑i∈I,b i) (∑i∈I,u i)
  (∑i∈I,(u i-b i)):ℕ):ℚ)≤ ∑i∈I,m i
def ncq(f:ℕ→Bool):ℕ→Bool
 | 0=>f 0
 | n+1=>f (n+1) && ncq f n
theorem ncq.a1o{f:ℕ→Bool}{i n:ℕ}(h:ncq f n=true)(hi:i≤n):f i=true:=by
 induction n with
 | zero=>simpa[show i=0 by omega] using (show f 0=true from h)
 | succ n ih=>
  rw[ncq,Bool.and_eq_true] at h
  rcases hi.eq_or_lt with h'|h'
  · exact h' ▸ h.1
  exact ih h.2 (by omega)
def axB(a:ℕ):ℕ:=[114,800,1500,2600,6200].getD a 114
def axU(a:ℕ):ℕ:=[10900,8391,6723,5821,4488].getD a 10900
def abe(i b u:ℕ):=axB i*b+axU i*u
def good(b u n:ℕ):Prop:=
 n≤122000∧(19≤u→n≤84000) ∧
 n≤114*b+10900*u∧n≤800*b+8391*u∧n≤1500*b+6723*u ∧
 n≤2600*b+5821*u∧n≤6200*b+4488*u
instance (b u n:ℕ):Decidable (good b u n):=by unfold good;infer_instance
variable{a b u n B U:ℕ}{m:ℚ}
theorem good.ncv(h:good b u n)(ha:a≤4):n≤abe a b u:=by
 unfold good at h
 interval_cases a<;>norm_num[abe,axB,axU,List.getD]<;>omega
theorem ncr(ha:a≤4):114≤axB a∧979≤axU a:=by
 interval_cases a<;>decide
private def ncw(b u:ℕ):Bool:=
 if 3≤u∧u≤3*b then decide (good b u (dLT b u)) else true
private theorem ncu:
 ncq (fun b=>ncq (ncw b) 24) 61=true:=by decide+kernel
theorem nct(h:Frugal19 b u m):good b u (dLT b u):=by
 obtain⟨hb,hu⟩:=dLY.small h.small h.us h.ux
 have hu₀:=h.us
 by_cases hl:u≤24
 · by_cases hk:b≤61
   · have hn:ncq (ncw b) 24=true:=ncq.a1o (f:=fun j=>ncq (ncw j) 24) ncu hk
     have hh:=ncq.a1o hn hl
     rw[ncw,if_pos ⟨hu₀,h.ux⟩,decide_eq_true_eq] at hh
     exact hh
   rw[dLT]
   try dsimp only
   rw[if_pos hl,if_neg hk]
   unfold good
   omega
 have h₁:¬(30≤b∧36≤u):=fun h'=>h.small
  ((dLY.checked (b:=30) (u:=36) (by decide) (by decide) (by decide+kernel)).mono h'.1 h'.2)
 have h₂:¬(22≤b∧37≤u):=fun h'=>h.small
  ((dLY.checked (b:=22) (u:=37) (by decide) (by decide) (by decide+kernel)).mono h'.1 h'.2)
 unfold dLT
 try dsimp only
 rw[if_neg hl]
 unfold gja good
 split_ifs<;>omega
theorem ncs(B U d:ℕ)(hx:B≤335)(hy:U≤145):
  84164+114*B+979*U≤gjk B U d:=by
 unfold gjk
 try dsimp only
 split_ifs<;>omega
section
variable{α:Type*}{I:Finset α}{p q:α→ℕ}{w:α→ℚ}
theorem whole(h:Bounds I p q w):
  ((giF*(84164+114*(∑i∈I,p i)+979*(∑i∈I,q i)):ℕ):ℚ)≤ ∑i∈I,w i:=
 (Nat.cast_le.mpr (Nat.mul_le_mul_left _ (ncs _ _ _ h.hB h.hU))).trans h.mass
theorem parts(h:Bounds I p q w){D:Finset α}(hd:D⊆I)(ha:a≤4):
  ∑i∈D,w i≤((giF*abe a (∑i∈D,p i) (∑i∈D,q i):ℕ):ℚ):=by
 unfold abe
 rw[mul_sum,mul_sum,←sum_add_distrib,mul_sum,Nat.cast_sum]
 refine sum_le_sum fun i hi=> ?_
 obtain⟨hl,hu⟩:=h.aKP i (hd hi)
 exact hu.trans (Nat.cast_le.mpr (Nat.mul_le_mul_left _ ((nct hl).ncv ha)))
theorem Bounds.minimum(h:Bounds I p q w):9≤ ∑i∈I,q i:=by
 have hm:=Nat.cast_le (α:=ℚ) |>.mp ((whole h).trans (parts h (Subset.refl _) (a:=0) (by decide)))
 norm_num[abe,axB,axU,List.getD,giF] at hm
 omega
end
end aaa.aeP.dGw
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP.dGw
open aaq Finset
private def dQK(z:ℕ):ℕ:=
 [0,
 0,
 0,
 0x1fd60fb907c383d541e460ef1075f83a341cb60e2906fb837141b260d610697833f419960c990633830d418060bd105cf82db416760b09056b82a9414e60a410507827741356097904a38245411c608b1043f82134103607e903db81e1416b20a8204d56234e0ff887254327017d40b86059102af814b409f604c9024b80000,
 0x22c41130087f0433021341068081b040101fa40fa007b703cf01e140ed80753039d01c840e1006ef036b01af40d48068b0339019640c8006270307017d40bb805c302d5016440af0055f02a3014b40a2804fb0271013240ce406720339019c80ce406720339019c80ce406720339021a00d73450b41ae70ce40640000000000,
 0x25b212a7093a8490c242211df08d6845ec229211170872842cc2102104f080e83fac1f720f8707aa83c8c1de20ebf07468396c1c520df706e28364c1ac20d2f067e8332c19320c67061a8300c17a20b9f088b8445c222e1117088b86590416e20b70b798445c222e1117088b8238c1162087f1171255bf2adf156f800000000,
 0x30ac18240bf905f002f1c175c0b9505be02d8c16940b31058c02bfc15cc0acd055a02a6c15040a690528028dc143c0a0504f60274c137409a104c4025bc16b20aed8541028599355893f2567b5208290414820a410520830d41d8a8f6a87436290414820a41052082904148202968145009f604e20264812c0092e000000000,
 0x3eba1f2b0f7c87b1c3d2a1e630f18877fc3b9a1d9b0eb4874dc3a0a1cd30e50871bc387a1c0b0dec86e9c36ea1b430d8886b7c355a1a7b0d248685c33ca19b30cc08653c323a4c8ea5d8b2b4c93e849146419b1d5e8cec4590a254f0f0685afc1ec207f458bc2bfa15cb0acc8559c24148ead85a862c2415ae0000000000000,
 0x63a6b1a158b7ac4f56216b0d95853ac1d56086b01157efabeb55ef6af49578babb955d66ae815727ab8755bd6adb956c3ab5555a46acf1565fab23558b6ac295fbd0fde87ef43f7a1fbd0fde87ef44ca92654932a47ef43f7a1fbd0fde87ef43f7a1fbd11578875241e820112f9637915bab69c6eadbf66a2f8000000000000,
 0x94ea4a4325089277c935a497b24a49245c91ca48b324409213c903a47eb23dc91e1c8eaa4723237891afc8d1a465b2314917dc8b8a459322b0919b8b53bd9e06c90f618baf45d6e22b1035576a93353d46986b4a21a393d1002819b3d8e9d19cd24a5c39276f9047c665a25110b608214bf389eb06ee0673370000000000000,
 0xaecb5733ab80d5b3ead3b566bab1cd581eabab55a3aab8d54feaa1b54dbaa54d51dea88b5413abf3d5c42ac72d5622a4574ecfa5b95283b041b7f4fbe475e72aee037435b8b25ba3ed76968d3b2f6d8ca2c0b15e04adebd62feab2351d9a5ded15da7df1385198c3caa7e47431c858aa8c37f60d30ff1a00000000000000000].getD z 0
def adu(r z:ℕ):ℕ:=(dQK z >>> (17*r))%131072
def edge(B U:ℕ):Prop:=
 (U≤10∨(U=11∧B≠21)∨(U=12∧47≤B))
instance (B U:ℕ):Decidable (edge B U):=by unfold edge;infer_instance
def eligible(r z:ℕ):Prop:=(z=0∧r=0)∨(3≤z∧z≤3*r)
instance (r z:ℕ):Decidable (eligible r z):=by unfold eligible;infer_instance
private def valid(b u r z:ℕ):Bool:=
 if eligible r z then
  let v:=dLT b u+adu r z
  decide ((u+z≤10→v≤adu (b+r) (u+z)) ∧
      (3≤z→edge (b+r) (u+z)→v<gjk (b+r) (u+z) 0))
 else true
private def row(u:ℕ):Bool:=ncq (fun b=>
 if u≤3*b then ncq (fun z=>ncq (fun r=>valid b u r z) (59-b)) (12-u)
 else true) 59
private theorem ok3:row 3=true :=Kq
private theorem ok4:row 4=true :=Kq
private theorem ok5:row 5=true :=Kq
private theorem ok6:row 6=true :=Kq
private theorem ok7:row 7=true :=Kq
private theorem ok8:row 8=true :=Kq
private theorem ok9:row 9=true :=Kq
private theorem g6J:row 10=true :=Kq
private theorem rows{u:ℕ}(hu:3≤u)(hz:u≤10):row u=true:=by
 interval_cases u
 · exact ok3
 · exact ok4
 · exact ok5
 · exact ok6
 · exact ok7
 · exact ok8
 · exact ok9
 · exact g6J
theorem transition{b u r z:ℕ}(hu:3≤u)(hw:u≤3*b)(hz:u≤10)
  (hb:b+r≤59)(h₀:u+z≤12)(h:eligible r z):
  (u+z≤10→dLT b u+adu r z≤adu (b+r) (u+z)) ∧
  (3≤z→edge (b+r) (u+z)→dLT b u+adu r z<gjk (b+r) (u+z) 0):=by
 have t:=rows hu hz
 unfold row at t
 have t₁:=ncq.a1o t (by omega:b≤59)
 rw[if_pos hw] at t₁
 have t₂:=ncq.a1o t₁ (by omega:z≤12-u)
 have t₃:=ncq.a1o t₂ (by omega:r≤59-b)
 change valid b u r z=true at t₃
 rw[valid,if_pos h] at t₃
 exact of_decide_eq_true t₃
end aaa.aeP.dGw
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP.dGw
open aaq Finset
structure Point(b u B U:ℕ) (m:ℚ):Prop where
 nice:Frugal19 b u m
 aKV:m≤((giF*dLT b u:ℕ):ℚ)
 x:b<B
 y:u+3≤U
 fit:U-u≤3*(B-b)
 aBV:∀i≤4,((giF*(84164+114*B+979*U):ℕ):ℚ) ≤
  m+((giF*abe i (B-b) (U-u):ℕ):ℚ)
 small:B≤59→U-u≤10→((giF*gjk B U 0:ℕ):ℚ) ≤
  m+((giF*adu (B-b) (U-u):ℕ):ℚ)
variable{α:Type*}{I D:Finset α}{b u:α→ℕ}{m:α→ℚ}{i:α}
namespace Bounds
variable(h:Bounds I b u m)
include h
theorem narrow(hd:D⊆I):(∑i∈D,u i)≤3*(∑i∈D,b i):=by
 rw[mul_sum]
 exact sum_le_sum fun i hi=>(h.aKP i (hd hi)).1.ux
theorem entry(hd:D⊆I)(hn:D.Nonempty):3≤ ∑i∈D,u i:=by
 obtain⟨i,hi⟩:=hn
 exact(h.aKP i (hd hi)).1.us.trans (single_le_sum (fun _ _=>Nat.zero_le _) hi)
theorem aN9(hd:D⊆I):eligible (∑i∈D,b i) (∑i∈D,u i):=by
 rcases D.eq_empty_or_nonempty with rfl|hn
 · exact .inl (by simp)
 exact .inr ⟨h.entry hd hn,h.narrow hd⟩
theorem bounded(hd:D⊆I)(hb:(∑i∈D,b i)≤59)(hu:(∑i∈D,u i)≤10):
  ∑i∈D,m i≤((giF*adu (∑i∈D,b i) (∑i∈D,u i):ℕ):ℚ):=by
 classical
 induction D using Finset.induction_on with
 | empty=>simpa only[sum_empty] using (Nat.cast_nonneg (α:=ℚ) (giF*adu 0 0))
 | @insert i D hi ih=>
  rw[sum_insert hi] at hb hu
  rw[sum_insert hi,sum_insert hi,sum_insert hi]
  obtain⟨h₁,h₂⟩:=Finset.insert_subset_iff.mp hd
  obtain⟨hf,hq⟩:=h.aKP i h₁
  have he:=(transition hf.us hf.ux (by omega) hb (by omega) (h.aN9 h₂)).1 hu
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
 obtain⟨hf,hq⟩:=h.aKP i hi
 refine⟨hf,hq,by omega,by omega,by omega,?_,?_⟩
 · intro a ha
   rw[hb',hu']
   exact(whole h).trans (hm.ge.trans (add_le_add le_rfl (parts h hd ha)))
 intro h₁ h₂
 rw[hb',hu']
 refine le_trans ?_ (h.mass.trans (hm.ge.trans
  (add_le_add le_rfl (h.bounded hd (by omega) (by omega)))))
 exact Nat.cast_le.mpr (Nat.mul_le_mul_left _ (gjk.mono le_rfl le_rfl (Nat.zero_le _)))
theorem ncA(hb:(∑j∈I,b j)≤59):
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
 have hc':=(p.small hb (by omega)).trans (add_le_add p.aKV le_rfl)
 rw[←Nat.cast_add,←mul_add] at hc'
 have hd:=Nat.cast_le (α:=ℚ) |>.mp hc'
 exact hd.not_gt (Nat.mul_lt_mul_of_pos_left hc (by decide))
theorem defect: ∑j∈I,u j≤(∑j∈I,b j)+81:=by
 refine le_trans ?_ (Nat.add_le_add_left h.hD _)
 rw[←sum_add_distrib]
 exact sum_le_sum fun _ _=>by omega
end Bounds
end aaa.aeP.dGw
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP.dGw
open aaq Finset
variable{b u B U i:ℕ}{V E:giA}{m:ℚ}
def lower(V:giA)(i:ℕ):gwX:=
 ⟨((84164:ℤ)+114*V.b1+979*V.u1)-axB i*V.b1-axU i*V.u1,axB i,axU i,0,0⟩
def upper(i:ℕ):gwX:=
 if i≤12 then ⟨0,axB (i-8),axU (i-8),0,0⟩
 else ⟨if i=13 then 122000 else 84000,0,0,0,0⟩
def ncF(b u B U:ℕ):ℕ:=
 let n:=84164+114*B+979*U
 let q:=fun i=>n-abe i (B-b) (U-u)
 let d:=if B≤59∧U-u≤10 then gjk B U 0-adu (B-b) (U-u) else 0
 max (gw5 b u) (max (q 0) (max (q 1) (max (q 2) (max (q 3) (max (q 4) d)))))
def bgs(E V:giA)(i:ℕ):gwX:=
 if i=15 then ⟨ncF E.b0 E.u0 V.b0 V.u0,0,0,0,0⟩
 else if i<5 then lower V i else gXe.flat E (i-5)
def agE(E V:giA):Prop:=E.b0=E.b1∧E.u0=E.u1∧V.b0=V.b1∧V.u0=V.u1
instance:Decidable (agE E V):=by unfold agE;infer_instance
def allow(E V:giA)(i:ℕ):Prop:=
 (i=15→agE E V)∧(5≤ i→i≠15→ gXe.gXA E (i-5))
instance:Decidable (allow E V i):=by unfold allow;infer_instance
theorem Point.low(h:Point b u B U m)(hv:V.has B U)(hi:i≤4):
  ((lower V i).eval b u B U:ℚ)≤ m:=by
 have hx:=h.x
 have hy:=h.y
 have hs:=h.aBV i hi
 have hb:=mul_le_mul_of_nonneg_right (ncr hi).1 (Nat.zero_le (V.b1-B))
 have hu:=mul_le_mul_of_nonneg_right (ncr hi).2 (Nat.zero_le (V.u1-U))
 have hb':114*(V.b1-B)≤axB i*(V.b1-B):=hb
 have hu':979*(V.u1-U)≤axU i*(V.u1-U):=hu
 have aux:
   (lower V i).eval b u B U+(giF:ℤ)*abe i (B-b) (U-u)
    ≤ (giF:ℤ)*(84164+114*B+979*U):=by
  unfold lower gwX.eval abe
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
 have hg:=nct h.nice
 apply h.aKV.trans
 rw[←Int.cast_natCast,Int.cast_le,Int.natCast_mul]
 unfold gwX.eval
 apply mul_le_mul_of_nonneg_left _ (by positivity)
 unfold upper
 split_ifs with a j
 · have t:=hg.ncv (a:=i-8) (by omega)
   unfold abe at t
   dsimp only
   simp only[zero_mul,add_zero,zero_add]
   exact_mod_cast t
 · simpa using (Int.ofNat_le.mpr hg.1:(dLT b u:ℤ)≤122000)
 · simpa using (Int.ofNat_le.mpr (hg.2.1 (he (by omega))):(dLT b u:ℤ)≤84000)
theorem Point.aoH(h:Point b u B U m):((giF*ncF b u B U:ℕ):ℚ)≤ m:=by
 have hm:=(Nat.cast_nonneg _).trans h.nice.low
 have divide (a c:ℕ) (ha:((giF*a:ℕ):ℚ)≤ m+((giF*c:ℕ):ℚ)):
   ((giF*(a-c):ℕ):ℚ)≤ m:=by
  by_cases hc:c≤a
  · rw[Nat.mul_sub,Nat.cast_sub (Nat.mul_le_mul_left _ hc)]
    exact sub_le_iff_le_add.mpr ha
  rw[Nat.sub_eq_zero_of_le (by omega:a≤c),mul_zero,Nat.cast_zero]
  exact hm
 unfold ncF
 dsimp only
 simp only[mul_max_of_nonneg _ _ (Nat.zero_le giF),Nat.cast_max,max_le_iff]
 refine⟨h.nice.low,divide _ _ (h.aBV 0 (by decide)),divide _ _ (h.aBV 1 (by decide)),
  divide _ _ (h.aBV 2 (by decide)),divide _ _ (h.aBV 3 (by decide)),
  divide _ _ (h.aBV 4 (by decide)),?_⟩
 split_ifs with h₁
 · exact divide _ _ (h.small h₁.1 h₁.2)
 simpa using hm
theorem Point.limit(h:Point b u B U m)(he:E.has b u)(hv:V.has B U)
  (hi:allow E V i):((bgs E V i).eval b u B U:ℚ)≤ m:=by
 unfold bgs
 split_ifs with h₁ h₂
 · obtain⟨a,c,d,t⟩:=hi.1 h₁
   obtain⟨ha,hc,hd,ht⟩:=he
   obtain⟨h₀,h₁,h₂,h₃⟩:=hv
   have h₄:E.b0=b:=by omega
   have h₅:E.u0=u:=by omega
   have h₆:V.b0=B:=by omega
   have h₇:V.u0=U:=by omega
   simpa[gwX.eval,h₄,h₅,h₆,h₇] using h.aoH
 · exact h.low hv (by omega)
 exact gXe.g6Y h.nice.low he (hi.2 (by omega) h₁)
end aaa.aeP.dGw
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP.dGw
open aaq Finset
structure bGG where
 a:ℕ
 c:ℕ
 t:ℕ
def bGG.aav(P:bGG):gUy:=⟨⟨0,P.a,P.c,0,0⟩,P.t,0,0⟩
def aCv(E V:giA):Prop:=
 V.b1≤E.b0∨V.u1<E.u0+3∨3*(V.b1-E.b0)<V.u0-E.u1∨E.gT1
def stop(E V:giA):Prop:=
 agE E V∧dLT E.b0 E.u0<ncF E.b0 E.u0 V.b0 V.u0
def ku7(E V:giA):Prop:=
 19≤E.u0∧84000+2600*(V.b1-E.b0)+5821*(V.u1-E.u0)<84164+114*V.b1+979*V.u1
variable{b u B U i n:ℕ}{V E:giA}{m:ℚ}{P:bGG}
instance:Decidable (aCv E V):=by unfold aCv;infer_instance
instance:Decidable (stop E V):=by unfold stop;infer_instance
instance:Decidable (ku7 E V):=by unfold ku7;infer_instance
theorem Point.inside(h:Point b u B U m)(he:E.has b u)(hv:V.has B U):
  ¬aCv E V:=by
 have hh:=h.nice.gT0 he
 have ht:=h.fit
 have hx:=h.x
 have hy:=h.y
 obtain⟨a,c,e,f⟩:=he
 obtain⟨h₀,h₁,h₂,h₃⟩:=hv
 rintro (h₀|h₀|h₀|h₀)<;>first | exact hh h₀ | omega
theorem Point.run(h:Point b u B U m)(he:E.has b u)(hv:V.has B U):
  ¬stop E V:=by
 rintro ⟨⟨x,y,w,t⟩,hk⟩
 have hq:=Nat.cast_le (α:=ℚ) |>.mp (h.aoH.trans h.aKV)
 obtain⟨a,c,e,f⟩:=he
 obtain⟨h₀,h₁,h₂,h₃⟩:=hv
 rw[show E.b0=b by omega,show E.u0=u by omega,show V.b0=B by omega,show V.u0=U by omega] at hk
 exact hq.not_gt (Nat.mul_lt_mul_of_pos_left hk (by decide))
theorem Point.hLr(h:Point b u B U m)(he:E.has b u)(hv:V.has B U):
  ¬ku7 E V:=by
 rintro ⟨hn,hq⟩
 have hp:=h.aBV 3 (by decide)
 have hw:=hp.trans (add_le_add h.aKV le_rfl)
 rw[←Nat.cast_add] at hw
 have hh:=Nat.cast_le (α:=ℚ) |>.mp hw
 have hc:=(nct h.nice).2.1 (hn.trans he.2.2.1)
 have hx:=h.x
 have hy:=h.y
 obtain⟨a,c,e,f⟩:=he
 obtain⟨h₀,h₁,h₂,h₃⟩:=hv
 norm_num[abe,axB,axU,List.getD,giF] at hh
 omega
def bGG.test(P:bGG)(E V:giA)(n:ℕ):Prop:=
 let i:=if n%128=127 then 15 else n%128/16
 let j:=n%16
 let q:=gUx.aha E V (n >>> 7) false
 let R:=bgs E V i
 let S:=if i=j then R else upper j
 allow E V i∧((i=j∧P.t=0)∨(i≠j∧8≤j∧j≤14∧(j=14→19≤E.u0))) ∧
  q.gw2 E∧P.aav.gUB E V q R S
instance:Decidable (P.test E V n):=by unfold bGG.test;dsimp only;infer_instance
def bGG.ncG(P:bGG)(b u B U:ℕ)(m:ℚ):Prop:=
 ∀wide see, ∃μ,μ+P.t*m≤((giF*(P.a*b+P.c*u):ℕ):ℚ) ∧
  gjr wide see b u B U 0 0 m μ
theorem bGG.test.sound(ht:P.test E V n)(h:Point b u B U m)(he:E.has b u)
  (hv:V.has B U)(hb:0<V.b0):P.ncG b u B U m:=by
 let i:=if n%128=127 then 15 else n%128/16
 let j:=n%16
 let q:=gUx.aha E V (n >>> 7) false
 let R:=bgs E V i
 let S:=if i=j then R else upper j
 obtain⟨hl,hop,hq,hg⟩:=ht
 change P.aav.gUB E V q R S at hg
 intro wide see
 have hT:gWB b u q.s q.v q.f q.rate wide see:= .inl (hq.ticket he hg.2.1 wide)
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
 obtain⟨μ,ad3,l,s,v,f,r,ε,h₁,h₂,h₃⟩:=hg.sound he hv hb
  (le_refl 0) (le_refl 0) hl' hu' hT
 refine⟨μ,?_,l,s,v,f,r,ε,h₁.trans hm',h₂,h₃⟩
 have hc:P.t*(m':ℚ)=P.t*m:=by
  unfold m'
  rcases hop with ⟨h₁,h₂⟩|⟨h₁,_⟩
  · simp[h₂]
  change i≠j at h₁
  rw[if_neg h₁]
 simpa[bGG.aav,gwX.eval,hc] using ad3
def dLS(P:bGG)(V E:giA):gwS→Bool
| .skip=>decide (aCv E V)
| .pay x=>if x=1 then decide (stop E V) else if x=2 then decide (ku7 E V) else decide (P.test E V x)
| .fork j l r=>dLS P V (E.giS j false) l && dLS P V (E.giS j true) r
theorem ncE{s:gwS}(ha:dLS P V E s=true)
  (h:Point b u B U m)(he:E.has b u)(hv:V.has B U)(hb:0<V.b0):
  P.ncG b u B U m:=by
 induction s generalizing E with
 | skip=>exact(h.inside he hv (of_decide_eq_true ha)).elim
 | pay n=>
  rw[dLS] at ha
  split_ifs at ha
  · exact(h.run he hv (of_decide_eq_true ha)).elim
  · exact(h.hLr he hv (of_decide_eq_true ha)).elim
  exact bGG.test.sound (of_decide_eq_true ha:P.test E V n) h he hv hb
 | fork j l r hl hr=>
  rw[dLS,Bool.and_eq_true] at ha
  rcases he.giS j with h₁|h₂
  · exact hl ha.1 h₁
  exact hr ha.2 h₂
end aaa.aeP.dGw
end
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP.dGw
open aaq Finset
def ncx(V:giA):giA:=⟨1,3,min 130 (V.b1-1),min 37 (V.u1-3)⟩
def a4T(V:giA)(P:bGG):Prop:=
 0<V.b0∧0<V.u0∧114*P.t≤P.a∧979*P.t≤P.c ∧
 dLX 144500 63000 V.b0 V.u0 0 0 0+giF*(P.a*V.b1+P.c*V.u1)
  ≤ gjs+giF*P.t*(84164+114*V.b1+979*V.u1)
instance (V:giA) (P:bGG):Decidable (a4T V P):=by unfold a4T;infer_instance
def kSb(V:giA):= ∃(P:bGG)(s:gwS),a4T V P∧dLS P V (ncx V) s=true
def Series(M:List giA):Prop:= ∀V∈M,kSb V
theorem Series.nil:Series []:=by intro V h;cases h
theorem Series.entry{M:List giA}{V:giA}(P:bGG)(s:gwS)
  (ht:a4T V P)(hg:dLS P V (ncx V) s=true)(h:Series M):Series (V::M):=by
 intro W hw
 rcases List.mem_cons.mp hw with rfl|hh
 · exact⟨_,_,ht,hg⟩
 exact h W hh
theorem Series.append{M R:List giA}(hm:Series M)(hr:Series R):Series (M++R):=by
 intro V h
 rcases List.mem_append.mp h with hh|hh
 · exact hm V hh
 exact hr V hh
end aaa.aeP.dGw
end
end
section
noncomputable section
namespace aaa.aeP.dGw
open aaq
/- Postfix words use two bits for a branch and preserve the payload
   of each pay leaf. Every decoded tree is audited by MinorBoard19. -/
private def put(x:ℕ)(f:ℕ→ gwS):gwS:=Nat.casesOn (Nat.add x 1) (f 0) f
private def word20:ℕ→ℕ→ List gwS→ gwS
 | 0,_,ds=>ds.headD .skip
 | n+1,x,ds=>
  if x%4=0 then
   put (x >>> 3) fun y=>word20 n y ((if x%8=0 then .skip else .pay 1)::ds)
  else if x%4=1 then
   put (x >>> 78) fun y=>word20 n y (.pay ((x >>> 2)%(1 <<< 76))::ds)
  else match ds with
  | b::a::ss=>put (x >>> 2) fun y=>word20 n y (.fork (x%4==3) a b :: ss)
  | _=> .skip
private def m7y(x:ℕ):bGG:=
 ⟨x%8388608,(x >>> 23)%33554432,(x >>> 48)%2048⟩
private def tree20(x:ℕ):=word20 ((x >>> 59)%512) (x >>> 68) []
theorem put20{vs:List giA}{v:giA}(x:ℕ)
  (h:a4T v (m7y x)∧dLS (m7y x) v (ncx v) (tree20 x)=true)
  (ht:Series vs):Series (v::vs):=
 Series.entry (m7y x) (tree20 x) h.1 h.2 ht
end aaa.aeP.dGw
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP.dGw
open aaq Finset
def ndc:List giA:=
 [⟨78,32,94,35⟩,
 ⟨78,36,94,43⟩,
 ⟨78,44,94,52⟩,
 ⟨78,53,94,60⟩,
 ⟨78,61,94,77⟩,
 ⟨95,9,128,17⟩,
 ⟨95,18,111,22⟩,
 ⟨95,23,111,26⟩,
 ⟨95,27,111,31⟩,
 ⟨95,32,111,35⟩,
 ⟨95,36,128,43⟩,
 ⟨95,44,128,60⟩]
theorem ndb:Series ndc:=by
 unfold ndc
 refine put20 0xeec41896b15fd3c57f4c10b95f9ab53e4ed4f93046e6d6e6be6d13f9b44c11b9545accdd4eb8a14045d53f6ad1f938a4f5011b5d526ba6d93fc194c1039565992c74ea6f54246a6e429ac94f4e33e95045d776d9a4714e40ed5045d5c8622dbd4d9e554917592466ed5d491105c11e145d8fe665239e57247876958a1db4e97615246a66dd7c42d5259d5724585115f306d3a8c65c916910bda42570a9accc3 Kq ?_
 refine put20 0x770c58619a94434e510d3046e5946a743139d0c4c11b9b8320d4b6b272dac982372b9b5777a9dddea608dcab6d531ca74c72982373dd86b9aa2104e88413046e7765a94624e51893040e59a6a9cfd3a73f4c11b9611abe444ef9113046e7b709a99b24e66c93040e5856ab6213ad884c11b9631aa0bd4e82f53046e55d6b38b13ce2c4c11b99356b73c53ea044c11b9d206b2b0d3883e5011b943d99de852ecc14246e6ed476a99f938e3a501175419aa34f4f98214045d7445a8b8f4e71314046d501679b4d3f20650917593f66385d4a41b5811e1d7463d73138c2a5891616717807f5731c5724787b7bd8c9d94ee7394246d5ac62255138b885491a5dac62e65939cc35491b55058974f4fc8015246a6d2562a639399d85891655157c80153a705724585285e994d3d18058916922bfa420a8395b5aa Kq ?_
 refine put20 0x1dc30d23569b895a6e2408dcdc1996aef992bbe64811b95edae1b14b86c52046e5626b53e92d4fa4811b9edd46b64312d90c4811b9625a8a314e28c53046e59d6be53d2f94f4811b99396a806d3a70d4c11b9d236a8d593d1dc4c11b94499f5ba4e40254246e6ed4c6baaf92a7bb4c1175425ae3a84a14b94045d7451ac81c4af3293046d505668c1938ea950917594267051d3b81d5411e1d7662a75d3a0fe5491616797aea5522c1d7247879d962571d3f1d34c91b5daf624d153f0fc5091b55098fbd94b0ef95246a67917d1f74f1de15245852b5fd2dd2840d58916518b4a4132ff0db00e Kq ?_
 refine put20 0xee186b1af21647c8591046e5b46b77951dde54411b9dcc6afd152bf454811b993d6bcb652f2d94811b95519a1734e85cd3246e6e4f5aa8ad4b40512045d7459a91974ba6192046d50867a96d2ace14c9175944661b793d6995011e1d7963bf992bf235091616817f38b4ea8d56247877358e0284ab5d93246d67a1794264fb1c14245852b5f10812b3455491690faa73c8bff8aff10 Kq ?_
 refine put20 0x3b861bc6ac1c51b0714411b9b8362d544b23512c882372c8b580648e0192208dcaecd6446a3911a882373dd871dafa4947e9251046e5d46bd0211f4084411b9665a9a2f4a68bd2046e5ae6a63f5298fd4811b99456ae4212b9084811b9d2a6b7bb1280b84c11b946d9aa544ec1b93246e6ed596a0a8928a94481175445af992475b712045d7471ae3cc4688fd2046d50e66d7812eb9648917594967360528ebe5011e1d7f62e025280805091616917b95a4f88895247879eb62ca052e6c54891b56658c4a24a4f114246d67bd7e3504a7b8d4245852f5e25852840654916519a4c33a1c486e6c2 Kq ?_
 refine put20 0x2bb5b5ad38b56eeb96042d51f6b875d591435c10b5d546aedad5aff25810359016b1f415ab4a5c10617619bc1456ffc5704086d7e66a40169c3e6010a16458c4855e1869a04787b5ad98c015a64498042864919b2ce5baf998042874899a65b5bab11804285e0635f456a69b6411e1d4466124d6bea66010614259a9f35a20a59047857262dc817f96e6411e1ed386a86a559c4b5810356f19aff656e021704085e167fcb948f565c1021bb4ad9f94e5736b9804085fa627ff56fffb6011e1431980bd5b4d618047854f629e817e3386411e1e7f18ef04570f798047877f58c56f568b698047866b9880625b2ea1804785d25f0df96a64e6491e153d7d98d5e94e1a24786ed1966f84d5c51458903560d8d24257f695724087789890b7566b996240d546628ca15d2005c9021bb431891b35bf9cd824785c25ee7d169e0a6491e1749791175beb95824785245eeb5178d476891e1daa5ffb75583896491617b9698a55f92119247874b18c72a5229d17240964917822c5abb4d9245856b5a39fd5862664916526d9d70978990af18 Kq ?_
 refine put20 0x2ed826b7a4d4e9a45410759316b95c14b5775810b5b491acc54528e996042d5dc674c71486935c10b5d0f6afc1d4b14c5810756f19c57b5248dd7047d7539aacad52fab55040d6b7f59b1ac52ce196040d5a966de6d488955c11f56e99a4bf53a3b56047d5a3665d554e13c581175ba719981e75684997044876bd9ecba52aaed7042d5596650ed5f7c75c11e16199ec14532ab1704785dd623c7d6d7406011e1e5959d09052cb2970478650d9b40752677d704785576225555f5355c91e19c75eec856981d6491e165d7a4695a17f9924787b4bd9d43153eb195240d6b6499f86d4e2f1d6040d5816363c14a0355c91756218c18d53a3356246d56262aa594e99a5891b56618d5674e50496246a6e94263e31d4ddef5c91e14b98e24f53bc5d72458512631f814e10b5c91619645e2ed96e3d56091e14c57e57a563e3d92458765178ba95220dd7246a5bc5a2a655993464916521c2e489ef99bc263 Kq ?_
 refine put20 0x2ed8e6bb6894f541501079b5bdaac055330215042d64f9aae285225256044d51d6a97f548a7c5810b5499a9a75535ae95047d7545ac2da53e13d4040e50b6a1cbd4d839541175b9d466d6854ed435811f56d19a27753b98d6047d50b670391594b46011e1e64198dd153ad0d6047d76099f17a4efac56045d576636c314ae365c91e19fe5e01516d4036091e17217e1b956eca9824787b42da8f2f5206295040e5dc62a1714dafa5491b5d1066e28548a155490396258af4f4fda6d5246a6e5ad8a96853bcbd6245d54063f8ad3f3ae58916598f5f009559fae6091e155979e4d5723898245877697ca0a4f167d6246a5f75abb9d4cc7460916918c5d48222b1c5909 Kq ?_
 refine put20 0x2ee18621a98f95263e54041e6e0b4b57f62a634ea8085cd84d9a8c2452b42d5044d5496a136548a995411f5ed616ad4294c4e95010b951dab497536b154045e5436aaa214c8b75011794f1afaa74e2d795045d75f9afb794fede53040e6d316a80354ca985011b9485adcbf4e358d5045d51d6b07d93d78a5011b5b41da8e5d53e1215047d52766357d5de5e5c11e1e7059e01f4ff4b95047d76b59c06d4fd67d5045d59162a2614ce625891f591c62fbad581256091e17e97a8285609bd824787b4d9a82035222954040e51d6646a94dcdc5091b5d1b6b5319392365010399e96373293fef35091b576989bc04fd2554246b6e66588a175203256245d57062fff9385d45891a59bb5e3de15f22d5c91e15e97ed5c535c757245874698a13b4e49e96246a5145ff3a53e8785c916921c6644b0df1bdc7e Kq ?_
 refine put20 0x1dc2c31ad5362274d88982372ba352a949caa526081cdc17c6b64613d9184c11b99786b60f9397ec5011f5575ac3f74e6abd4045d7551ae09f4f827d3046e5396ab9dd39ea2501175d5b6a9ac53a6b14c10394ed9f8814fef453246d6e495ad86b4ff5c54047d5f266b2e538305541175944672305488045c11e14d58896e5612e97247879e7627b71389c6549165565882134eb4a15246a6d1f6221994eb3a5891614d979cbf57b8a17247852c5ee3fd395ec5c916914c2e4b7d1f15d6c4 Kq ?_
 refine put20 0x3b84310c326d7973a5e5ce90237362188616f6b44b93d12e4c1179e861906a425d390974c11b9635a83b04e0ec13046e6d876a8ff13a3fc4c11b959dac3854f0e153045e5546abfb13afec4c11b9eb0cfb5d498975262408dcf61b96bc93d2f24f4811b9c356d79e5a5e796902372c7b5161a9c586a608dccd9b5b7ae96deba408dcb2ad706625c198902373292d49c8a72722982373a5ed56e2a77bd89823728fb3fae09c148a848dcddc1716ad1393fc164c11f54edac8144f39b94047d7535aa05f4e05f94045d50b6a7dfd3d62250117598566a07949b475811e1d8766ce753839e5811e17c979a2a57d2b5724787b401af3e14a3c654046d67ad8cb4b4f88e14245d59962a3c53f4195091b57118e4324b31e14246a6d6862d1713860958916560d7eda652f44d724785625e68513af6b5891692dbbf3c9133154267 Kq ?_
 refine put20 0x1dc218861a26a7f6129fd84811b9b10c4310639aee684be9992045d7a188326d5c4d25713490237370655aabf04aafc12046e5856af3d12bcf44811b9609ab1e74ac79d2046e6e831cd662aa598aa902372c0b59ff4967fd2408dcdaf4d756c25d5b0902372b43501969c065a608bcac0d7a50a5e942902372b035b62696d89a408dcf589af6a7f3529fcd4811b9699ab5004ad4012046e7b0e335618e95863a408dce1b66ad1112b4444811b9665accc64b33192046e6ee0e3b546d6951b5a408dcb4ed5c1b25706c902372dd354ea0953a82408dcaf8d6b6ea5adba902372cfb56498959262408dccaab586d2961b4a408dce9a350f9a9cb50a608dca4ccdea7a79ddc992373770b0afb5f82c95b8e2608faad6d789a252f4a9823eb61266a311539e0f5011f54b5afbc34bcdbd3047d795a6b906529ae14c11754cdaca824a8e853045d5116b803d2fad84c1175b7519967c4e44ed5047850a6683214e95b5811e1d8b67df8d296df5411e19c16226d94c8155811e171d7bb46523421724787b415ab2654ac7fd3046d67d9891fe4e22254245d76c18f7c14a56514246d57b63bd992c3c35091b5dc562004d39c515091b5b54d8d5874aff554246d53262c4992ee0f5091a94c58e7ec4a52955246b6e59d89aee4e72d15245853263923d2a8315491656197a2e452062d7247879d05f2ab92b8925491a55497e3f44abf255246a64317a4c14e13f1724595475a44fd380305c91654ab3f3710c08dddec Kq ?_
 exact Series.nil
end aaa.aeP.dGw
end
end
