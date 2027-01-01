import ProximityPrize.SubmissionLower.LinearSmallFast19
import ProximityPrize.SubmissionLower.LinearSmallR1q0
set_option autoImplicit false
set_option autoImplicit false
section
set_option Elab.async false
set_option maxHeartbeats 68000000
set_option maxRecDepth 36000
section
namespace Aster71.Contact.Mix.Quota
theorem qr3_0:Fast.run naE6 0 22=126403921032836462280482:=Fast.Sea19.exactRow (by decide+kernel)
end Aster71.Contact.Mix.Quota
end
section
namespace Aster71.Contact.Mix.Quota
theorem qr3_1:Fast.run naE6 22 26=104013241027499873871612:=Fast.Sea19.exactRow (by decide+kernel)
end Aster71.Contact.Mix.Quota
end
section
namespace Aster71.Contact.Mix.Quota
theorem qr3_2:Fast.run naE6 48 28=92113184024210469349396:=Fast.Sea19.exactRow (by decide+kernel)
end Aster71.Contact.Mix.Quota
end
section
namespace Aster71.Contact.Mix.Quota
theorem qr3_3:Fast.run naE6 76 29=82473496021558426031280:=Fast.Sea19.exactRow (by decide+kernel)
end Aster71.Contact.Mix.Quota
end
section
namespace Aster71.Contact.Mix.Quota
theorem qr3_4:Fast.run naE6 105 29=70476074018342661110366:=Fast.Sea19.exactRow (by decide+kernel)
end Aster71.Contact.Mix.Quota
end
section
namespace Aster71.Contact.Mix.Quota
theorem qr3_5:Fast.run naE6 134 31=70126033018300185838424:=Fast.Sea19.exactRow (by decide+kernel)
end Aster71.Contact.Mix.Quota
end
section
namespace Aster71.Contact.Mix.Quota
theorem qr3_6:Fast.run naE6 165 31=60626488015853987764292:=Fast.Sea19.exactRow (by decide+kernel)
end Aster71.Contact.Mix.Quota
end
section
namespace Aster71.Contact.Mix.Quota
theorem qr3_7:Fast.run naE6 196 32=56428323014856453696956:=Fast.Sea19.exactRow (by decide+kernel)
end Aster71.Contact.Mix.Quota
end
end
section
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 20000
open Finset
noncomputable section
namespace Aster71.Contact.Mix.Quota.Fast
open Raw Census JointSeed
theorem low_eq(x y:ℕ):low x y=min x y:=by change x-(x-y)=min x y;omega
theorem high_eq(x y:ℕ):high x y=max x y:=by change y+(x-y)=max x y;omega
theorem step_eq(m s n:ℕ):step m s n=ramp m s n:=by
 simp only[step,ramp,low_eq];rfl
theorem worth_eq(L:Line)(x y:ℕ):
  worth x L.b L.c L.s L.e (L.f-y) L.t₀=L.gain x y:=by
 simp only[worth,allowance,low_eq,Line.gain,Line.t₀,Tickets.Fourth.capGain,
  Tickets.pairedGain,Tickets.gain,Tickets.limit]
 rfl
theorem test_eq(L:Line)(B u a g z:ℕ):
  test L.b L.c L.s L.e L.f L.t₀ B u a g z=L.test B u a g z:=by
 apply Bool.eq_iff_iff.mpr
 simp only[test,Line.test,Bool.and_eq_true,Nat.ble_eq,decide_eq_true_eq,low_eq]
 rw[and_assoc]
 exact and_congr_right fun _=>and_congr_right fun _=>
  iff_of_eq (congrArg (u≤ ·) (worth_eq L _ _))
theorem cut_eq(L:Line)(B u a g d:ℕ):
  cut L.b L.c L.s L.e L.f L.t₀ B u a g d=L.trim B u a g d:=by
 induction d with
 | zero=>rfl
 | succ d ih=>rw[cut,Line.trim,test_eq,ih]
theorem front_eq(L:Line)(m B g:ℕ):
  front L.b L.c L.s L.e L.f L.t₀ m B (worth m L.b L.c L.s L.e L.f L.t₀) g =
   L.front m B g:=by
 have he:worth m L.b L.c L.s L.e L.f L.t₀=L.gain m 0:=worth_eq L m 0
 rw[front,Line.front,he]
 simp only[Nat.ble_eq,cut_eq]
 rfl
theorem bonus_eq(L:Line)(m B n i:ℕ):
  bonus L.b L.c L.s L.e L.f L.t₀ m B n i=L.bonus m B n i:=by
 simp only[bonus,Line.bonus,low_eq,high_eq,front_eq,Line.back]
 rfl
theorem rate_eq(L:Line)(m B n i:ℕ):
  rate L.b L.c L.s L.e L.f L.r m B n i=L.sum m B n i:=by
 have h:low (Nat.mul 2 L.r) (Nat.add L.r (low L.e L.c))=L.t₀:=by
  simp only[low_eq,Line.t₀];rfl
 rw[rate]
 rw[h,bonus_eq]
 simp only[west,east,allowance,step_eq,low_eq,high_eq,
  Line.sum,Line.left,Line.right,Line.small,Line.middle,Line.last,
  clippedRamp,reverseRamp,reduceR,reduceF,reduceU,Tickets.limit]
 rfl
end Aster71.Contact.Mix.Quota.Fast
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 20000
open Finset
noncomputable section
namespace Aster71.Contact.Mix.Quota.Fast
open Raw Census JointSeed
structure Regular(T:Quota):Prop where
 lowD:T.W≤T.D
 lowK:2*T.W≤T.K
 tall:T.N≤T.H
 width:4*T.N≤T.W
 pure:T.W≠103
theorem choice(T:Quota){i c d:ℕ}(ok:Regular T)(hp:i+d+c≤T.P)(hr:2*(i+d)+c≤T.R):
  T.choices i c d=[(T.P,T.R)]:=by
 have e:i+c+d≤T.P∧2*i+c+2*d≤T.R:=by omega
 simp[choices,supports,ok.pure,e.1,e.2]
theorem allowed(T:Quota){i d c b:ℕ}(h:Regular T)(hi:i≤T.N)(hd:d≤T.H-i)
  (hw:4*i+b+2*c+3*d≤T.W):
  T.Ok i 0 b c d↔i+d+c≤T.P∧2*(i+d)+c≤T.R:=by
 constructor
 · intro he;unfold Ok at he;omega
 intro e
 have h0:=h.lowD
 have h1:=h.lowK
 have h2:=h.tall
 unfold Ok
 rw[choice _ h e.1 e.2]
 refine⟨hi,?_,hw,?_,?_,?_,?_,by simp⟩<;>omega
def point(T:Quota)(i d c b:ℕ):=
 let w:=T.W-4*i-3*d
 let s:=i+d
 let g:=s+c+b
 let n:=low (T.D+1-g) (T.K+1-2*g)
 step (T.M*178286-(T.depth-1)*46108-g*132178) 132178 n +
 radix*rate b c (w-2*c-b) (low T.H (T.R/2)-s) (T.P-(s+c))
  (T.R-(2*s+c)) T.M (T.K-2*g) n i
theorem point_eq(T:Quota){i d c b:ℕ}(h:Regular T)
  (hp:i+d+c≤T.P)(hr:2*(i+d)+c≤T.R):
  point T i d c b=T.area i b c d+radix*T.cost i b c d:=by
 let L:=T.slab i b c d (T.P,T.R)
 have he:T.pick i b c d=(T.P,T.R):=by rw[pick,choice _ h hp hr];simp[bestRow]
 have hg:i+d+c+b=i+b+c+d:=by omega
 have hw:T.W-4*i-3*d-2*c-b=L.s:=by unfold L slab lane;dsimp only;omega
 have hd:min T.H (T.R/2)-(i+d)=L.e:=by unfold L slab lane;dsimp only;omega
 have hp':T.P-(i+d+c)=L.f:=by simp only[L,slab,lane,min_self];omega
 have hr':T.R-(2*(i+d)+c)=L.r:=by simp only[L,slab,lane,min_self];omega
 have hn:low (T.D+1-(i+d+c+b)) (T.K+1-2*(i+d+c+b))=T.count i b c d:=by
  rw[low_eq,hg,count]
 have hj:T.M*178286-(T.depth-1)*46108-(i+d+c+b)*132178 =
   T.ceiling i-(b+c+d)*132178:=by unfold ceiling;omega
 have hb:T.K-2*(i+d+c+b)= T.K-2*i-2*(b+c+d):=by omega
 rw[point]
 rw[hn,hj,step_eq,low_eq,hw,hd,hp',hr',hb,cost,he,rowcost,area]
 congr 1
 exact congrArg (radix * ·) (rate_eq L _ _ _ _)
theorem piece_eq(T:Quota){i d:ℕ}(h:Regular T)(hi:i≤T.N)(hd:d<(T.W-4*i)/3+1):
  piece T i d=T.subrow i (T.area i) d+radix*T.subrow i (T.cost i) d:=by
 have hh:=h.width
 let w:=T.W-4*i-3*d
 let s:=i+d
 change (if Nat.ble d (T.H-i) then
  loop (fun c=>
   if Nat.ble (s+c) T.P && Nat.ble (2*s+c) T.R then
    loop (point T i d c) (w-2*c+1)
   else 0) (w/2+1)
  else 0)=_
 simp only[subrow,Nat.ble_eq]
 by_cases he:d≤T.H-i
 · rw[if_pos he,if_pos he,if_pos he,loop_eq,loop_eq,loop_eq,mul_sum,←sum_add_distrib]
   refine sum_congr rfl fun c hc=> ?_
   simp only[Bool.and_eq_true,Nat.ble_eq]
   by_cases ht:s+c≤T.P∧2*s+c≤T.R
   · rw[if_pos ht,loop_eq,loop_eq,loop_eq,mul_sum,←sum_add_distrib]
     refine sum_congr rfl fun b hb=> ?_
     have hw:4*i+b+2*c+3*d≤T.W:=by
      have:=mem_range.mp hc;have:=mem_range.mp hb;unfold w at *;omega
     have ha:=(allowed T (b:=b) (c:=c) h hi he hw).mpr ht
     rw[clipped,clipped,if_pos ha,if_pos ha,point_eq T h ht.1 ht.2]
   · rw[if_neg ht,loop_eq,loop_eq,mul_sum,←sum_add_distrib]
     exact(sum_eq_zero fun b _=>by
      have ha:¬ T.Ok i 0 b c d:=by intro hq;unfold Ok at hq;unfold s at ht;omega
      simp only[clipped,if_neg ha,mul_zero,zero_add]).symm
 · simp[he]
theorem layer_eq(T:Quota)(h:Regular T){i:ℕ}(hi:i≤T.N):
  layer T i=T.size i+radix*T.bill i:=by
 rw[←area_eq,←cost_eq,layer]
 unfold rows
 rw[loop_eq,loop_eq,loop_eq,mul_sum,←sum_add_distrib]
 exact sum_congr rfl fun d hd=>piece_eq T h hi (mem_range.mp hd)
theorem win(T:Quota)(h:Regular T)(A B:ℕ)
  (check:total T=A+radix*B)(ha:A<radix)(hb:262144*B<A):
  262144*(∑i∈range (T.N+1),T.bill i) < ∑i∈range (T.N+1),T.size i:=by
 have hh:total T=(∑i∈range (T.N+1),T.size i)+radix*∑i∈range (T.N+1),T.bill i:=by
  rw[total,loop_eq,mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun i hi=>layer_eq T h (Nat.le_of_lt_succ (mem_range.mp hi))
 unfold radix at *
 omega
end Aster71.Contact.Mix.Quota.Fast
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 24000
open Finset
noncomputable section
namespace Aster71.Contact.Mix.Quota.Fast
open Raw Census
theorem row_match(T:Quota)(i:ℕ):run T (i*rowSpan T) (rowSpan T)=layer T i:=by
 have hp:0<rowSpan T:=Nat.succ_pos _
 rw[run,layer,loop_eq,loop_eq]
 change _= ∑d∈range ((T.W-4*i)/3+1),piece T i d
 have he (d:ℕ) (hd:d<rowSpan T):
   entry T (i*rowSpan T+d)=if d≤(T.W-4*i)/3 then piece T i d else 0:=by
  change (if Nat.ble ((i*rowSpan T+d)%rowSpan T) ((T.W-4*((i*rowSpan T+d)/rowSpan T))/3)
    then piece T ((i*rowSpan T+d)/rowSpan T) ((i*rowSpan T+d)%rowSpan T) else 0)=_
  rw[mul_comm i,add_comm,Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt hd,zero_add,
   Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hd]
  simp only[Nat.ble_eq]
 have hk:(T.W-4*i)/3+1≤rowSpan T:=by change _≤T.W/3+1;omega
 symm
 refine Eq.trans ?_ (sum_subset (range_mono hk) ?_)
 · refine sum_congr rfl fun d hd=> ?_
   have hd':=mem_range.mp hd
   exact((he d (by omega)).trans (if_pos (by omega))).symm
 intro d hd h
 have hd':=mem_range.mp hd
 have h':=mt mem_range.mpr h
 exact(he d hd').trans (if_neg (by omega))
theorem append_run(T:Quota)(s n:ℕ):
  loop (entry T) (s+n)=loop (entry T) s+run T s n:=by
 rw[run,loop_eq,loop_eq,loop_eq,sum_range_add]
 rfl
theorem all_rows(T:Quota)(k:ℕ):
  loop (entry T) (k*rowSpan T)=loop (layer T) k:=by
 induction k with
 | zero=>simp[loop]
 | succ k ih=>rw[Nat.succ_mul,append_run,ih,row_match,loop]
theorem next{T:Quota}{s n a v:ℕ}
  (h:loop (entry T) s=a)(h':run T s n=v):loop (entry T) (s+n)=a+v:=by
 rw[append_run,h,h']
end Aster71.Contact.Mix.Quota.Fast
end
end
section
set_option Elab.async false
set_option maxHeartbeats 68000000
set_option maxRecDepth 36000
namespace Aster71.Contact.Mix.Quota
theorem qr3_10:Fast.run naE6 297 59=48443796012825570375614:=Fast.Sea19.exactRow (by decide+kernel)
end Aster71.Contact.Mix.Quota
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 68000000
set_option maxRecDepth 36000
open Finset
noncomputable section
namespace Aster71.Contact.Mix.Quota
open Raw Census
theorem surplus3:
  262144*(∑i∈range (naE6.N+1),naE6.bill i) < ∑i∈range (naE6.N+1),naE6.size i:=by
 have h0:loop (Fast.entry naE6) 0=0:=rfl
 have h1:=Fast.next h0 qr3_0
 have h2:=Fast.next h1 qr3_1
 have h3:=Fast.next h2 qr3_2
 have h4:=Fast.next h3 qr3_3
 have h5:=Fast.next h4 qr3_4
 have h6:=Fast.next h5 qr3_5
 have h7:=Fast.next h6 qr3_6
 have h8:=Fast.next h7 qr3_7
 have h9:=Fast.next h8 qr3_8
 have h10:=Fast.next h9 qr3_9
 have h11:=Fast.next h10 qr3_10
 have h12:=Fast.next h11 qr3_11
 have h13:=Fast.next h12 qr3_12
 have hT:Fast.Regular naE6:=by constructor<;>decide
 apply Fast.win naE6 hT 234730702234982 895421012 _ (by decide) (by decide)
 exact(Fast.all_rows naE6 (naE6.N+1)).symm.trans h13
end Aster71.Contact.Mix.Quota
end
end
section
set_option Elab.async false
set_option maxHeartbeats 68000000
set_option maxRecDepth 36000
namespace Aster71.Contact.Mix.Quota
theorem qr2_4:Fast.run na0d 202 273=26612083007007226753236:=Fast.Sea19.exactRow (by decide+kernel)
end Aster71.Contact.Mix.Quota
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 68000000
set_option maxRecDepth 36000
open Finset
noncomputable section
namespace Aster71.Contact.Mix.Quota
open Raw Census
theorem surplus2:
  262144*(∑i∈range (na0d.N+1),na0d.bill i) < ∑i∈range (na0d.N+1),na0d.size i:=by
 have h0:loop (Fast.entry na0d) 0=0:=rfl
 have h1:=Fast.next h0 qr2_0
 have h2:=Fast.next h1 qr2_1
 have h3:=Fast.next h2 qr2_2
 have h4:=Fast.next h3 qr2_3
 have h5:=Fast.next h4 qr2_4
 have hT:Fast.Regular na0d:=by constructor<;>decide
 apply Fast.win na0d hT 55167479054824 210400273 _ (by decide) (by decide)
 exact(Fast.all_rows na0d (na0d.N+1)).symm.trans h5
end Aster71.Contact.Mix.Quota
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 68000000
set_option maxRecDepth 36000
open Finset
noncomputable section
namespace Aster71.Contact.Mix.Quota
open Raw Census
theorem surplus1:
  262144*(∑i∈range (na11.N+1),na11.bill i) < ∑i∈range (na11.N+1),na11.size i:=by
 have h0:loop (Fast.entry na11) 0=0:=rfl
 have h1:=Fast.next h0 qr1_0
 have hT:Fast.Regular na11:=by constructor<;>decide
 apply Fast.win na11 hT 6206123024220 23673542 _ (by decide) (by decide)
 exact(Fast.all_rows na11 (na11.N+1)).symm.trans h1
end Aster71.Contact.Mix.Quota
end
end
section

end
end
