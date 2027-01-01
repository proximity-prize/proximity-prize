import ProximityPrize.SubmissionLower.Bonus18T0
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Contact.Vector18
variable{k l x c v i j n:Nat}
def testBox(x k l c v:Nat):Bool:=
 let z:=delta (clean x) (pos c v)
 let m:=marks (303-k+c) (132-l+v)
 (z &&& m) == m
theorem local_safe(hk:k≤303)(hl:l≤132)
  (h:testBox x k l c v)(h₁_:c+i≤k)(h₂_:v+j≤l):
  grid x c v+grid x i j≤grid x (c+i) (v+j):=by
 have hb:=h₁_.trans hk
 have hv:=h₂_.trans hl
 have hq:303-k+c+i≤303:=by omega
 have ht':132-l+v+j≤132:=by omega
 let z:=delta (clean x) (pos c v)
 have he:(z &&& marks (303-k+c) (132-l+v))=marks (303-k+c) (132-l+v):=eq_of_beq h
 have hz:z.testBit (pos i j+19)=true:=by
  have hl:=congrArg (fun y:Nat=>y.testBit (pos i j+19)) he
  simp only[Nat.testBit_and,bit_marks hq ht',Bool.and_true] at hl
  exact hl
 have hpos:0<z:=Nat.pos_of_ne_zero (by intro e;rw[e] at hz;simp at hz)
 have hs:top≤pick z (pos i j):=by
  have hl:(pick z (pos i j)).testBit 19=true:=by
   unfold pick
   change ((z >>> pos i j)%(2^20)).testBit 19=true
   rw[Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,hz]
   decide
  rw[Nat.testBit_eq_decide_div_mod_eq] at hl
  have ht:=of_decide_eq_true hl
  exact Nat.le_of_not_gt (by
   intro hh
   rw[Nat.div_eq_of_lt hh] at ht
   exact(by decide:(0:Nat)%2≠1) ht)
 have ht:z+(clean x+each*grid x c v)=(clean x >>> pos c v) ||| (each*top):=
  Nat.sub_add_cancel (Nat.le_of_lt (Nat.lt_of_sub_pos hpos))
 have h₁:=grid_lt x (show i≤303 by omega) (show j≤132 by omega)
 have h₂:=grid_lt x (show c≤303 by omega) (show v≤132 by omega)
 have h₃:=grid_lt x hb hv
 obtain⟨r,hr,ha⟩:=carry z (clean x) (each*grid x c v) (pos i j)
 rw[ht,pick_flag x hb hv,each_cost (by unfold block;omega) (by omega) (by omega)] at ha
 change (pick z (pos i j)+(grid x i j+grid x c v)+r)%block =
  grid x (c+i) (v+j)+top at ha
 have hl:pick z (pos i j)<block:=Nat.mod_lt _ (by decide)
 unfold block at *
 unfold top at *
 omega
def scan(x k l v:Nat):Nat→Bool
 | 0=>true
 | c+1=>testBox x k l c v && scan x k l v c
theorem stepped(hr:scan x k l v n)(hc:c<n):testBox x k l c v:=by
 induction n with
 | zero=>omega
 | succ n ih=>
  rw[scan,Bool.and_eq_true] at hr
  rcases eq_or_lt_of_le (Nat.le_of_lt_succ hc) with rfl|h
  · exact hr.1
  exact ih hr.2 h
structure LocalChecked(x k l:Nat):Prop where
 narrow:k≤303
 short:l≤132
 rows:∀v:Nat,v≤l→scan x k l v (k+1)=true
theorem LocalChecked.add(h:LocalChecked x k l)(hb:c+i≤k)(hv:v+j≤l):
  grid x c v+grid x i j≤grid x (c+i) (v+j):=
 local_safe h.narrow h.short (stepped (h.rows v (by omega)) (by omega)) hb hv
theorem LocalChecked.mono(h:LocalChecked x k l)
  (hc:c≤ i)(hv:v≤j)(hi:i≤k)(hj:j≤l):grid x c v≤grid x i j:=by
 have H:grid x c v≤grid x i v:=by
  have he:=h.add (c:=i-c) (v:=0) (i:=c) (j:=v) (by omega) (by omega)
  rw[Nat.sub_add_cancel hc,Nat.zero_add] at he
  exact le_trans (Nat.le_add_left ..) he
 apply H.trans
 induction j,hv using Nat.le_induction with
 | base=>exact le_rfl
 | succ j hv ih=>
  have he:=h.add (c:=0) (v:=1) (i:=i) (j:=j) (by omega) (by omega)
  rw[Nat.zero_add,Nat.add_comm 1] at he
  exact le_trans (ih (by omega)) (le_trans (Nat.le_add_left ..) he)
end Aster71.Contact.Vector18
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
namespace Aster71.Contact.Vector18
variable{x c v i j:Nat}
def WideScan(x:Nat):= ∀v,v≤60→scan x 277 121 v 278=true
theorem WideScan.side(h:WideScan x)(hb:c+i≤277)(hv:v+j≤121)(ht:v≤60):
  grid x c v+grid x i j≤grid x (c+i) (v+j):=
 local_safe (by decide:277≤303) (by decide:121≤132)
  (stepped (h v ht) (by omega)) hb hv
theorem WideScan.add(h:WideScan x)(hb:c+i≤277)(hv:v+j≤121):
  grid x c v+grid x i j≤grid x (c+i) (v+j):=by
 rcases le_or_gt v 60 with ht|ht
 · exact h.side hb hv ht
 rw[add_comm,add_comm c,add_comm v]
 exact h.side (by omega) (by omega) (by omega)
theorem WideScan.mono(h:WideScan x)(hc:c≤ i)(hv:v≤j)
  (hi:i≤277)(hj:j≤121):grid x c v≤grid x i j:=by
 have he:=h.add (c:=i-c) (v:=j-v) (i:=c) (j:=v) (by omega) (by omega)
 rw[Nat.sub_add_cancel hc,Nat.sub_add_cancel hv] at he
 exact le_trans (Nat.le_add_left ..) he
end Aster71.Contact.Vector18
end
