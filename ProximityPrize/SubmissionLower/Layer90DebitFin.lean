import ProximityPrize.SubmissionLower.Layer90Debit
/- Modified from gunjoh001 8991a39f (Apache-2.0) for the 69.90 directional estimate. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Layer89.Ninety
open Finset Polynomial
open K1_14 (Shape Jet Seeds FX Equation)
open K1_14_2 (Ambient toJet UsesSeed)
open K1_14_2_2 (RowCaps Active dual orderOn FixedPart fixedOn mass sectionDegree)
open K1_14_2_2R (chainCompatible)
open K1_14_3 (NoMovingCommon)
open P1_7_4_1 (factorDegree own_J_le_B own_caps irreducible_cut caps_iff factorDegree_add ownShape)
open K1_14_2_2_4 (pairCap)
open K1_14_2_2_2_1 (divisor_caps jetDegree seedDegree)
open scoped Classical
variable {I:Ideal Ambient} {P Q f:Jet} {s t b:Shape} {S:Finset (Ideal Ambient)} {k:Fin 4} {q:ℕ}
open K1_14 (L)
open K1_14_1 (PoleData CRTLift)
open Research6969.PhysicalWindow (Request Cover covered)
open Lower6960.HelperSource (cutoffCount WidthGuard)
open Research6966
open Oct86
variable {h:ℕ} {D:PoleData h} {Crt:CRTLift D} {word:K1.I→L}


open HelperBankRank (cells)
open HelperAvoidance (power debitAt)
open PadeNativeQuotient (axis)
open KoalaRect (rectComplete rectEvaluated)
open K1_14_1 (centerEval)
open K1_14_2_2_2_1 (jetDegree_mul seedDegree_mul)
open Module


open K1_14 (shapeSum)
open Research6969.PhysicalWindow.Fast
open HelperWindowPrefix (volume volume_eq_shapeSum)
open HelperWindowIntervals (bound cutoff debit_le volume_mono)
namespace Tile

def width (w:Tile):=area3 w.b.U w.x w.y
def limit (w:Tile):=w.box.J/w.j
def check (w:Tile) (lo hi:ℕ):Prop :=
  w.width*w.input.base.nodeRows + hi*(w.x+w.y+2)*w.input.base.poleMoment +
    bound w.box 179526 (w.q-1) lo hi w.a w.j w.wt w.limit w.count <
  w.width*volume (w.top hi) w.b.B w.b.J (131071-lo)

def countF (w:Tile) (k:ℕ):ℕ:=
  let z:=Nat.mul w.gap w.base.u
  let d:=Nat.add (Nat.mul k w.sz) z
  let e:=Nat.mul k w.xseed
  cond (Nat.ble d w.b.U && Nat.ble d (Nat.add w.x w.y) && Nat.ble e w.x)
    (let s:=Nat.sub (Nat.add w.x w.y) d
     let c:=mn (Nat.sub w.x e) (Nat.div s 2)
     areaF (Nat.sub w.b.U d) c (Nat.sub s c)) 0

def bound6990 (sl : ℕ → ℕ) (m B J reserve lo hi a b wt limit : ℕ) : ℕ :=
  let w := Nat.sub 131071 hi
  let c := Nat.sub (Nat.mul m 179526) (Nat.mul (Nat.mul 2 lo) reserve)
  Nat.rec (motive := fun _ => ℕ) 0 (fun k acc => Nat.add acc (termG sl B J reserve lo hi a b wt c w k)) limit

theorem bound6990_eq (s : K1_14.Shape) (sl : ℕ → ℕ) (slots : ℕ → ℕ)
    (hs : ∀ j, sl (j+1) = slots (j+1)) (reserve lo hi a b wt limit : ℕ) :
    bound6990 sl s.m s.B s.J reserve lo hi a b wt limit =
      bound s 179526 reserve lo hi a b wt limit slots := by
  unfold bound6990 Research6966.HelperWindowIntervals.bound
  apply rec_eq
  intro k
  unfold termG Research6966.HelperWindowIntervals.layerBound
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq, Research6966.HelperWindowIntervals.cutoff, volF_eq,
    hs]
  by_cases h1 : (k+1)*a ≤ s.B <;> by_cases h2 : (k+1)*b ≤ s.J <;>
    simp [h1, h2, Nat.ble_eq]

def evalF (w:Tile) (lo hi:ℕ):Bool:=
  let s:=areaF w.b.U w.x w.y
  let r:=Nat.sub w.q 1
  Nat.blt
    (Nat.add (Nat.add (Nat.mul s w.input.base.nodeRows)
      (Nat.mul (Nat.mul hi (Nat.add (Nat.add w.x w.y) 2)) w.input.base.poleMoment))
       (bound6990 w.countF w.box.m w.box.B w.box.J r lo hi w.a w.j w.wt w.limit))
    (Nat.mul s (volF (Nat.sub (Nat.mul w.b.m 179526) (Nat.mul (Nat.mul 2 hi) r))
      w.b.B w.b.J (Nat.sub 131071 lo)))

def validate (w:Tile) (last:ℕ):ℕ→List ℕ→Bool
  | lo,[]=>Nat.beq lo (Nat.add last 1)
  | lo,hi::ends=>Nat.ble lo hi && Nat.ble hi last && w.evalF lo hi && w.validate last (Nat.add hi 1) ends

theorem count_eq (w:Tile) (k:ℕ):w.countF k=w.count k:=by
  simp only [countF,count,Nat.add_eq,Nat.sub_eq,Nat.mul_eq,nat_div_eq,mn_eq,Bool.and_eq_true,Nat.ble_eq]
  generalize he:(k*w.xseed)=e
  generalize hd:k*w.sz+w.gap*w.base.u=d
  by_cases a:d≤w.b.U <;> by_cases b:d≤w.x+w.y <;> by_cases c:e≤w.x <;>
    simp [a,b,c,Nat.ble_eq] <;> rfl

theorem ok (w:Tile) (lo hi:ℕ) (h:w.evalF lo hi=true) :w.check lo hi:=by
  unfold evalF at h
  dsimp only at h
  rw [Nat.blt_eq,Nat.add_eq,Nat.mul_eq,bound6990_eq w.box _ _ (fun j=>count_eq w (j+1)),volF_eq] at h
  exact h

theorem cover {w:Tile} {last first:ℕ} {ends:List ℕ}
    (h:w.validate last first ends=true) :Cover w.check last first ends:=by
  induction ends generalizing first with
  | nil=>simpa [validate,Nat.beq_eq,Cover] using h
  | cons hi ends ih=>
    simp only [validate,Bool.and_eq_true,Nat.ble_eq] at h
    exact ⟨h.1.1.1,h.1.1.2,ok w first hi h.1.2,ih h.2⟩

def margin (w:Tile) (h:ℕ):Prop :=
  w.width*w.input.base.nodeRows + h*(w.x+w.y+2)*w.input.base.poleMoment +
    (∑ W∈range (w.top h),debitAt w.box h (w.top h) W w.a w.j w.wt w.count) <
  w.width*shapeSum w.b (fun q j=> w.top h+j-q*(131071-h))

theorem gt (w:Tile) {lo hi h:ℕ} (hh:0<h) (hl:lo≤h) (high:h≤hi) (narrow:w.b.J<131071-hi)
    (pos:0<w.j) (cert:w.check lo hi):w.margin h:=by
  have n':w.box.J<131071-hi:=(Nat.sub_le ..).trans_lt narrow
  have tail (k:ℕ) (gt:w.limit<k): w.count k=0 ∨ w.box.B<k*w.a ∨ w.box.J<k*w.j:=by
    exact Or.inr (Or.inr ((Nat.div_lt_iff_lt_mul pos).mp gt))
  have pay:=debit_le w.box 179526 (w.q-1) lo hi h w.a w.j w.wt w.limit w.count hh hl high n' tail
  have pole:=Nat.mul_le_mul_right w.input.base.poleMoment (Nat.mul_le_mul_right (w.x+w.y+2) high)
  have cut:cutoff w.b 179526 hi (w.q-1)≤cutoff w.b 179526 h (w.q-1):=
    Nat.sub_le_sub_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 high)) _
  have n:=narrow.trans_le (Nat.sub_le_sub_left high 131071)
  have src:=volume_mono w.b cut (Nat.sub_le_sub_left hl _) n
  rw [volume_eq_shapeSum w.b _ _ n] at src
  have agree: shapeSum w.b (fun q j=> w.top h+j-(131071-h)*q)=
      shapeSum w.b (fun q j=>w.top h+j-q*(131071-h)):=by
    simp only [Nat.mul_comm (131071-h)]
  exact ((Nat.add_le_add (Nat.add_le_add_left pole _) pay).trans_lt cert).trans_le
    (Nat.mul_le_mul_left _ (src.trans_eq agree))

variable {w:Tile} {E G:Jet} {i:Fin 2}

def Valid (w:Tile) (ends:List ℕ):Prop :=
  w.x≤w.y∧w.y≤w.b.U∧w.xseed≤w.test.u∧0<w.j∧w.validate 2619 2390 ends=true

instance (w:Tile) (ends:List ℕ):Decidable (w.Valid ends):=by unfold Valid;infer_instance
private theorem as_width {h N:ℕ} {s:Shape} (nz:0<N) (wide:s.B*(131071-h)≤N) :
    K1_14_1.rawWidthCond h s (N-1) := by
  intro q hq j _
  rw [Nat.sub_add_cancel nz]
  exact (Nat.mul_le_mul_right _ hq).trans (wide.trans (Nat.le_add_right N j))


theorem reject {ends:List ℕ} (ok:w.Valid ends) (good:P3_7_1.BankOK w.input.base)
    (lo:2390≤h) (hi:h≤2619) (fit:w.input.Fit w.q)
    (en:E≠0) (gn:G≠0) (ep:Above w.base (grade E)) (gp:Above w.test (grade G))
    (axisCost:w.xseed≤axis G i)
    (force:∀ W,W<w.top h→∀P∈rectComplete Crt word w.b W (byAxis i w.x w.y),
      E^(power (w.top h) h W+w.gap)*G^(power (w.top h) h W)∣centerEval P):False:=by
  obtain ⟨xy,yu,au,jp,v⟩:=ok
  obtain ⟨l,r,lh,hr,rl,ck⟩:=covered (cover v) lo hi
  have narrow:w.b.J<131071-r:=fit.1.trans_le (by omega)
  have mar:w.margin h:=w.gt (by omega) lh hr narrow jp ck
  have hw:=Lower6960.HelperSource.width_at_height w.input.base 179526 2390 h (w.q-1)
    lo (by omega) fit.2.2.2.1 fit.2.2.2.2
  have cap:∀ z,byAxis i w.x w.y z≤w.b.U:=by
    intro z; unfold byAxis;split <;>omega
  have hn:0<w.top h:=(Nat.zero_le _).trans_lt hw
  have floor:=rectRankFloor (by omega:0<h) (show h≤131070 by omega) (by change h<2130706433;omega)
    Crt word w.b (w.top h-1) (byAxis i w.x w.y) cap good.moment.2 (as_width hn hw.le) good.nodes.le good.moment.1
  rw [Nat.sub_add_cancel hn,area_axis,debit_axis] at floor
  have cost (W:ℕ) (hw:W∈range (w.top h)):
      finrank FX (rectEvaluated Crt word w.b W (byAxis i w.x w.y))≤
      debitAt w.box h (w.top h) W w.a w.j w.wt w.count:=
    compressed (by omega) hi en gn ep gp axisCost au (force W (mem_range.mp hw))
  exact (Nat.not_lt_of_ge (floor.trans (Nat.add_le_add_left (sum_le_sum cost) _))) mar

end Tile

end Layer89.Ninety
end
