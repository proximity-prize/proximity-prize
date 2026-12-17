/- Adapted for Koala6993 (A = 179506, window 2412..2669) from the 69.92
   middle-window suffix proof (Codex GPT-6 math/integration lanes) and
   gunjoh001's Apache-2.0 sources (8991a39f, d4cc60c3, e02d44a6, c11d6c77). -/
import ProximityPrize.SubmissionLower.Layer89Ledger
import ProximityPrize.SubmissionLower.Layer89Data
/- Directional debit at 179506 over 2412..2669. Adapted by Codex GPT-6 from
   the private H4 pipeline and gunjoh001 8991a39f, Apache-2.0. -/
/- Modified from gunjoh001 8991a39f (Apache-2.0) for the 69.90 directional estimate. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Layer89.SuffixTier93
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

structure Point where
  b:ℕ
  j:ℕ
  u:ℕ

structure Probe where
  dir:Point
  x:ℕ
  y:ℕ
  ends:List ℕ

abbrev charge (b:P1_7.Bank) (q:ℕ) (g:Point):Request :=
  ⟨b,q-1,g.b,g.j,128401*g.b,g.u⟩

abbrev ceiling (t:Shape) (q h:ℕ):ℕ:=cutoffCount t 179506 h (q-1)

structure Bank where
  base:P1_7.Bank
  side:ℕ

abbrev Bank.shape (u:Bank):Shape:=u.base.shape

abbrev Bank.value (u:Bank) (q:ℕ) (Crt:CRTLift D) (word:K1.I→L) : Jet→Prop :=
  band Crt word u.shape (ceiling u.shape q h) u.side

abbrev Bank.push (u:Bank) (q:ℕ) (Crt:CRTLift D) (word:K1.I→L):Jet→Prop:=
  Force Crt word u.shape (ceiling u.shape q h) u.side

def Bank.Fit (u:Bank) (q:ℕ):Prop :=
  u.shape.J<128402 ∧ u.shape.U<K1.p ∧ q≤u.shape.J ∧
  2*(q-1)≤u.shape.B ∧ WidthGuard u.base 179506 2412 (q-1)

instance (u:Bank) (q:ℕ):Decidable (u.Fit q):=by unfold Bank.Fit WidthGuard;infer_instance

def Above (x y:Point):Prop:=x.b≤y.b∧x.j≤y.j∧x.u≤y.u
instance (x y:Point):Decidable (Above x y):=by unfold Above;infer_instance

def grade (P:Jet):Point:=⟨jetDegree P,P.natDegree,seedDegree P⟩

theorem grade_mul (p:P≠0) (q:Q≠0):grade (P*Q)=
    ⟨jetDegree P+jetDegree Q,P.natDegree+Q.natDegree,seedDegree P+seedDegree Q⟩:=by
  simp only [grade,K1_14_2_2_2_1.jetDegree_mul p q,natDegree_mul p q,K1_14_2_2_2_1.seedDegree_mul p q]

end Layer89.SuffixTier93
end
/- Modified from gunjoh001 8991a39f (Apache-2.0) for the 69.90 directional estimate. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Layer89.SuffixTier93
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
variable {I:Ideal Ambient} {P Q f:Jet} {s t:Shape} {S:Finset (Ideal Ambient)} {k:Fin 4} {q:ℕ}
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

structure Tile where
  input:Bank
  q:ℕ
  old:ℕ
  base:Point
  test:Point
  xseed:ℕ
  x:ℕ
  y:ℕ

namespace Tile

abbrev b (w:Tile):=w.input.shape
abbrev gap (w:Tile):=w.q-w.old
abbrev a (w:Tile):=w.test.b+w.base.b
abbrev j (w:Tile):=w.test.j+w.base.j
abbrev sz (w:Tile):=w.test.u+w.base.u
abbrev wt (w:Tile):=128401*w.a
abbrev top (w:Tile) (h:ℕ):=ceiling w.b w.q h
abbrev box (w:Tile) : Shape:=
  ⟨w.b.m,w.b.B-w.gap*w.base.b,w.b.J-w.gap*w.base.j,w.b.U-w.gap*w.base.u⟩
def count (w:Tile) (k:ℕ):ℕ:=
  let d:=k*w.sz+w.gap*w.base.u
  let e:=k*w.xseed
  if d≤w.b.U ∧ d≤w.x+w.y ∧ e≤w.x then
    let s:=w.x+w.y-d
    let c:=min (w.x-e) (s/2)
    area3 (w.b.U-d) c (s-c)
  else 0
variable {w:Tile} {E G:Jet} {i:Fin 2}

private theorem area_balance (u x a b : ℕ) (h:a≤x) :
    area3 u a b ≤ area3 u (min x ((a+b)/2)) (a+b-min x ((a+b)/2)) := by
  let c:=min x ((a+b)/2)
  let d:=a+b-c
  have hc : c≤d := by dsimp [c,d]; omega
  change _ ≤ area3 u c d
  by_cases hab:a≤b
  · have t:=area3_shift u (c-a) a d (by dsimp [c,d];omega)
    rwa [show a+(c-a)=c by dsimp [c];omega, show d+(c-a)=b by dsimp [d,c];omega] at t
  · rw [area3_comm]
    have t:=area3_shift u (c-b) b d (by dsimp [c,d];omega)
    rwa [show b+(c-b)=c by dsimp [c];omega, show d+(c-b)=a by dsimp [d,c];omega] at t


private theorem slots_one (i:Fin 2) (k x' y':ℕ) (g:x'+y'=k*w.sz+w.gap*w.base.u)
    (e:k*w.xseed≤x'):
    slots w.b.U (byAxis i w.x w.y) (x'+y') (byAxis i x' y') 1 ≤ w.count k := by
  unfold slots
  simp only [one_mul]
  split
  · rename_i room
    have ax:x'≤w.x∧y'≤w.y:=by fin_cases i <;>simp [byAxis] at room <;>omega
    unfold count
    simp only [←g]
    rw [ite_eq_left (And.intro room.1 ⟨by omega,by omega⟩)]
    have t:=area_balance (w.b.U-(x'+y')) (w.x-k*w.xseed) (w.x-x') (w.y-y') (by omega)
    rw [show w.x-x'+(w.y-y')=w.x+w.y-(x'+y') by omega] at t
    fin_cases i
    · simpa [area,byAxis] using t
    · rw [area,area3_comm];simpa [byAxis] using t
  · exact Nat.zero_le _

private theorem orient_axis (i:Fin 2) {u v:ℕ} (a:Fin 2→ℕ)
    (b:u≤a 0+a 1) (f:v≤a i) (n:v≤u):
    ∃ r s:ℕ,r+s=u ∧ v≤r ∧ ∀ z,byAxis i r s z≤a z:=by
  refine ⟨min u (a i),u-a i,by omega,by omega,?_⟩
  intro z;fin_cases i <;>fin_cases z <;>simp [byAxis] <;>omega

private theorem cells_one {W k:ℕ} {a b d:ℕ}
    (ae:k*w.a+w.gap*w.base.b≤a) (be:k*w.j+w.gap*w.base.j≤b)
    (le:k*w.wt≤d):
    cells w.b h W 1 a b d⊆cells w.box h W k w.a w.j w.wt:=by
  intro p hp
  unfold cells at hp ⊢
  simp only [one_mul] at hp
  split at hp
  · rename_i room
    dsimp only [box]
    rw [ite_eq_left (by omega)]
    obtain ⟨pos,weight⟩:=mem_filter.mp hp
    apply mem_filter.mpr
    constructor
    · simp [PadeRank.positions] at pos ⊢;omega
    · exact weight.trans (Nat.sub_le_sub_left le W)
  · simp at hp

private theorem power_jet {N:Jet} (nz:N≠0) (t:ℕ) : jetDegree (N^t)=t*jetDegree N := by
  induction t with
  | zero=>simp [jetDegree]
  | succ t ih=>rw [pow_succ,jetDegree_mul (pow_ne_zero _ nz) nz,ih,Nat.succ_mul]

private theorem power_seed {N:Jet} (nz:N≠0) (t:ℕ) : seedDegree (N^t)=t*seedDegree N := by
  induction t with
  | zero=>simp [seedDegree]
  | succ t ih=>rw [pow_succ,seedDegree_mul (pow_ne_zero _ nz) nz,ih,Nat.succ_mul]


theorem compressed {W k:ℕ} (hp:0<h) (hl:h≤2669)
    (en:E≠0) (gn:G≠0) (ep:Above w.base (grade E)) (gp:Above w.test (grade G))
    (axisCost:w.xseed≤axis G i) (axisLow:w.xseed≤w.test.u)
    (force:∀P∈rectComplete Crt word w.b W (byAxis i w.x w.y), E^(k+w.gap)*G^k∣centerEval P):
    finrank FX (rectEvaluated Crt word w.b W (byAxis i w.x w.y))≤
      (cells w.box h W k w.a w.j w.wt).card*w.count k:=by
  let L:=E^(k+w.gap)*G^k
  have ln:L≠0:=mul_ne_zero (pow_ne_zero _ en) (pow_ne_zero _ gn)
  simp only [Above,grade] at ep gp
  have add (y z t u:ℕ) (f:y≤t) (d:z≤u):
      k*(z+y)+w.gap*y≤(k+w.gap)*t+k*u:=by
    rw [add_mul,mul_add]
    have:=Nat.mul_le_mul_left k f
    have:=Nat.mul_le_mul_left k d
    have:=Nat.mul_le_mul_left w.gap f
    omega
  have jb:k*w.a+w.gap*w.base.b≤jetDegree L:=by
    unfold L
    rw [jetDegree_mul (pow_ne_zero _ en) (pow_ne_zero _ gn),power_jet en,power_jet gn]
    exact add _ _ _ _ ep.1 gp.1
  have sj:k*w.j+w.gap*w.base.j≤L.natDegree:=by
    unfold L
    rw [natDegree_mul (pow_ne_zero _ en) (pow_ne_zero _ gn),natDegree_pow,natDegree_pow]
    exact add _ _ _ _ ep.2.1 gp.2.1
  have ua:k*w.sz+w.gap*w.base.u≤seedDegree L:=by
    unfold L
    rw [seedDegree_mul (pow_ne_zero _ en) (pow_ne_zero _ gn),power_seed en,power_seed gn]
    exact add _ _ _ _ ep.2.2 gp.2.2
  have wtC:k*w.wt≤(131071-h-1)*jetDegree L:=by
    unfold wt
    rw [mul_left_comm]
    exact Nat.mul_le_mul (by omega:128401≤131071-h-1) (le_trans (Nat.le_add_right ..) jb)

  have ax:k*w.xseed≤axis L i:=by
    unfold L
    rw [PadeNativeQuotient.axis_mul (pow_ne_zero _ en) (pow_ne_zero _ gn),PadeNativeQuotient.axis_pow gn]
    exact (Nat.mul_le_mul_left k axisCost).trans (Nat.le_add_left ..)
  have tail:k*w.xseed≤k*w.sz+w.gap*w.base.u:=
    le_trans (Nat.mul_le_mul_left k (le_trans axisLow (Nat.le_add_right ..))) (Nat.le_add_right ..)
  obtain ⟨r,s,rs,dr,ori⟩:=orient_axis i (axis L) (ua.trans (Oct86.seedDegree_le_axis_sum L)) ax tail
  have rank:=Layer89.bank_rank hp (hl.trans (by decide)) Crt word w.b (byAxis i w.x w.y)
    (t:=1) ln (rs.trans_le ua) ori (by rw [pow_one];exact force)
  exact rank.trans (Nat.mul_le_mul (card_le_card (cells_one jb sj wtC)) (slots_one i k r s rs dr))

end Tile

end Layer89.SuffixTier93
end
/- Modified from gunjoh001 8991a39f (Apache-2.0) for the 69.90 directional estimate. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Layer89.SuffixTier93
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
    bound w.box 179506 (w.q-1) lo hi w.a w.j w.wt w.limit w.count <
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
  let c := Nat.sub (Nat.mul m 179506) (Nat.mul (Nat.mul 2 lo) reserve)
  Nat.rec (motive := fun _ => ℕ) 0 (fun k acc => Nat.add acc (termG sl B J reserve lo hi a b wt c w k)) limit

theorem bound6990_eq (s : K1_14.Shape) (sl : ℕ → ℕ) (slots : ℕ → ℕ)
    (hs : ∀ j, sl (j+1) = slots (j+1)) (reserve lo hi a b wt limit : ℕ) :
    bound6990 sl s.m s.B s.J reserve lo hi a b wt limit =
      bound s 179506 reserve lo hi a b wt limit slots := by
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
    (Nat.mul s (volF (Nat.sub (Nat.mul w.b.m 179506) (Nat.mul (Nat.mul 2 hi) r))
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
  have pay:=debit_le w.box 179506 (w.q-1) lo hi h w.a w.j w.wt w.limit w.count hh hl high n' tail
  have pole:=Nat.mul_le_mul_right w.input.base.poleMoment (Nat.mul_le_mul_right (w.x+w.y+2) high)
  have cut:cutoff w.b 179506 hi (w.q-1)≤cutoff w.b 179506 h (w.q-1):=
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
  w.x≤w.y∧w.y≤w.b.U∧w.xseed≤w.test.u∧0<w.j∧w.validate 2669 2412 ends=true

instance (w:Tile) (ends:List ℕ):Decidable (w.Valid ends):=by unfold Valid;infer_instance
private theorem as_width {h N:ℕ} {s:Shape} (nz:0<N) (wide:s.B*(131071-h)≤N) :
    K1_14_1.rawWidthCond h s (N-1) := by
  intro q hq j _
  rw [Nat.sub_add_cancel nz]
  exact (Nat.mul_le_mul_right _ hq).trans (wide.trans (Nat.le_add_right N j))


theorem reject {ends:List ℕ} (ok:w.Valid ends) (good:P3_7_1.BankOK w.input.base)
    (lo:2412≤h) (hi:h≤2669) (fit:w.input.Fit w.q)
    (en:E≠0) (gn:G≠0) (ep:Above w.base (grade E)) (gp:Above w.test (grade G))
    (axisCost:w.xseed≤axis G i)
    (force:∀ W,W<w.top h→∀P∈rectComplete Crt word w.b W (byAxis i w.x w.y),
      E^(power (w.top h) h W+w.gap)*G^(power (w.top h) h W)∣centerEval P):False:=by
  obtain ⟨xy,yu,au,jp,v⟩:=ok
  obtain ⟨l,r,lh,hr,rl,ck⟩:=covered (cover v) lo hi
  have narrow:w.b.J<131071-r:=fit.1.trans_le (by omega)
  have mar:w.margin h:=w.gt (by omega) lh hr narrow jp ck
  have hw:=Lower6960.HelperSource.width_at_height w.input.base 179506 2412 h (w.q-1)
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

end Layer89.SuffixTier93
end
/- Modified from gunjoh001 8991a39f (Apache-2.0) for the 69.90 directional estimate. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Layer89.SuffixTier93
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


namespace Dir
open K1_14_2_2_2_1 (seedDegree_mul seedDegree_le)
variable {top W:ℕ} {x:Fin 2→ℕ}

def band (Crt:CRTLift D) (word:K1.I→L) (s:Shape) (top:ℕ) (x:Fin 2→ℕ) (Q:Jet):Prop:=
  Q∈rectEvaluated Crt word s (top-1) x

def Force (Crt:CRTLift D) (word:K1.I→L) (s:Shape) (top:ℕ) (x:Fin 2→ℕ) (G:Jet):Prop:=
  ∀ (U:Fin 2→ℕ), (∀i,U i≤x i)→ ∀ W, W<top→∀P∈rectComplete Crt word s W U,
    G^power top h W ∣ centerEval P

theorem forced (hp:0<h) (small:s.U<K1.p) (ir:Irreducible f) (us:UsesSeed f)
    (all:∀Q:Jet,band Crt word s top x Q→f∣Q):Force Crt word s top x f:=by
  intro U lim W lt
  apply power_prime hp lt Crt word s U ir us small
  intro Q mem
  apply all
  unfold band
  have sl:rectEvaluated Crt word s (top-1) U≤rectEvaluated Crt word s (top-1) x:=by
    apply Submodule.span_mono
    apply Set.image_mono
    intro R hr
    exact ⟨hr.1,fun j u a e nz i=>(hr.2 j u a e nz i).trans (lim i)⟩
  exact sl mem

theorem Force.mul {A B:Jet} (left:Force Crt word s top x A)
    (right:Force Crt word s top x B) (rel:IsRelPrime A B):Force Crt word s top x (A*B):=by
  intro U lim W lt P mem
  rw [mul_pow]
  let :UniqueFactorizationMonoid Seeds:=MvPolynomial.uniqueFactorizationMonoid (Fin 2)
  let :UniqueFactorizationMonoid Equation:=Polynomial.uniqueFactorizationMonoid (D:=Seeds)
  let :UniqueFactorizationMonoid Jet:=Polynomial.uniqueFactorizationMonoid (D:=Equation)
  exact rel.pow_left.pow_right.mul_dvd (left U lim W lt P mem) (right U lim W lt P mem)

def moving (P:Jet) (Crt:CRTLift D) (word:K1.I→L) (s:Shape) (top:ℕ) (x:Fin 2→ℕ):Stock P where
  forced G:=Force Crt word s top x G ∧ (G=1∨(G≠0 ∧ 0<G.natDegree ∧ 0<seedDegree G))
  unit:=⟨fun _ _ _ _ _ _=>by simp,Or.inl rfl⟩
  join:=by
    let :UniqueFactorizationMonoid Seeds:=MvPolynomial.uniqueFactorizationMonoid (Fin 2)
    let :UniqueFactorizationMonoid Equation:=Polynomial.uniqueFactorizationMonoid (D:=Seeds)
    let :UniqueFactorizationMonoid Jet:=Polynomial.uniqueFactorizationMonoid (D:=Equation)
    intro G f gd fd ir nf gf ff
    have cp:IsRelPrime G f:=(ir.isRelPrime_iff_not_dvd.mpr nf).symm
    refine ⟨gf.1.mul ff.1 cp,Or.inr ?_⟩
    obtain ⟨fn,sl,sd⟩:=ff.2.resolve_left (fun e=>ir.not_isUnit (e ▸ isUnit_one))
    have gn:G≠0:=fun e=>nf (e ▸ dvd_zero _)
    rw [natDegree_mul gn fn,seedDegree_mul gn fn]
    exact ⟨mul_ne_zero gn fn,by omega,by omega⟩

theorem moving_test (hp:0<h) (small:s.U<K1.p):
    Stage.Test P (moving P Crt word s top x) (band Crt word s top x):=by
  intro f ir fd us sl all
  refine ⟨forced hp small ir us all,Or.inr ⟨ir.ne_zero,sl,?_⟩⟩
  obtain ⟨j,i,ne⟩:=us
  exact ne.trans_le ((seedDegree_le ..).mp le_rfl j i)


theorem power_add {top n h z W:ℕ} (pos:0<h)
    (room:2*h*z≤n) (wt:W<top) (eq:top=n-2*h*z):
    power n h W=power top h W+z:=by
  unfold power
  have hn:n-1-W=top-1-W+2*h*z:=by omega
  rw [hn,Nat.add_mul_div_left _ _ (by omega:0<2*h),add_assoc]

theorem same {s:Shape} {q r:ℕ} (pos:0<h) (rh:1≤r) (low:r≤q)
    (lt:W<ceiling s q h):
    power (ceiling s r h) h W=power (ceiling s q h) h W + (q-r):=by
  have key:2*h*(q-1)=2*h*(r-1)+2*h*(q-r):=by
    rw [←Nat.mul_add,show r-1+(q-r)=q-1 by omega]
  have eq:ceiling s q h=ceiling s r h-2*h*(q-r):=by
    unfold ceiling cutoffCount
    rw [key,Nat.sub_sub]
  exact power_add pos (by omega) lt eq

variable {G E:Jet} {q0:ℕ} {u:Bank} {e g:Point} {v:ℕ}
structure Given (P:Jet) (Crt:CRTLift D) (word:K1.I→L)
    (u:Bank) (x:Fin 2→ℕ) (q0:ℕ) (e:Point) (E:Jet) :Prop where
  good:P3_7_1.BankOK u.base
  lo:2412≤h
  hi:h≤2669
  old:0<q0
  en:E≠0
  rel:IsRelPrime E P
  bound:Above e (grade E)
  base:Force Crt word u.shape (ceiling u.shape q0 h) x E

theorem Given.block (a:Given P Crt word u x q0 e E) (low:q0≤q)
    (fit:u.Fit q) (dv:G∣P) (gn:G≠0)
    (force:Force Crt word u.shape (ceiling u.shape q h) x G)
    {i:Fin 2} {l s:ℕ} {ends:List ℕ}
    (bud:∀ z,byAxis i l s z≤x z)
    (test:Tile.Valid ⟨u,q,q0,e,g,v,l,s⟩ ends)
    (gp:Above g (grade G)) (ax:v≤axis G i):False:=by
  apply Tile.reject test a.good a.lo a.hi fit a.en gn a.bound gp ax
    (Crt:=Crt) (word:=word)
  intro W iw R mem
  change W<ceiling u.shape q h at iw
  have above:W<ceiling u.shape q0 h:=iw.trans_le
    (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right low 1)) _)
  have oldproof:=a.base _ bud W above R mem
  rw [same (by have:=a.lo;omega) a.old low iw] at oldproof
  have cp:IsRelPrime E G:=fun f d h=>a.rel d (h.trans dv)
  let :UniqueFactorizationMonoid Seeds:=MvPolynomial.uniqueFactorizationMonoid (Fin 2)
  let :UniqueFactorizationMonoid Equation:=Polynomial.uniqueFactorizationMonoid (D:=Seeds)
  let :UniqueFactorizationMonoid Jet:=Polynomial.uniqueFactorizationMonoid (D:=Equation)
  exact cp.pow_left.pow_right.mul_dvd oldproof (force _ bud W iw R mem)

end Dir
end Layer89.SuffixTier93
end
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Layer89.SuffixTier93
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
open Research6969.PhysicalWindow (Request agreement Cover covered)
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


namespace Dir
structure Entry where
  cut:Point
  seen:Point
  xs:ℕ
  l:ℕ
  s:ℕ
  ends:List ℕ

abbrev Entry.tile (u:Bank) (q r:ℕ) (p:Entry) : Tile:=
  ⟨u,q,r,p.cut,p.seen,p.xs,p.l,p.s⟩

def Entry.Valid (u:Bank) (sideX q r:ℕ) (p:Entry):Prop:=
  p.l≤sideX ∧ p.s≤u.side ∧ (p.tile u q r).Valid p.ends
instance (u:Bank) (sideX q r:ℕ) (p:Entry):Decidable (Entry.Valid u sideX q r p):=by
  unfold Entry.Valid
  infer_instance

variable {G E:Jet} {q0:ℕ} {u:Bank} {e g:Point} {v:ℕ} {i:Fin 2} {sideX:ℕ}

theorem hit (a:Given P Crt word u (byAxis i sideX u.side) q0 e E) (low:q0≤q)
    (fit:u.Fit q) (dv:G∣P) (gn:G≠0)
    (force:Force Crt word u.shape (ceiling u.shape q h) (byAxis i sideX u.side) G)
    {p:Entry}
    (valid:Entry.Valid u sideX q q0 p)
    (ec:Above p.cut e) (gc:Above p.seen (grade G)) (ax:p.xs≤axis G i):False:=by
  have sm:Given P Crt word u (byAxis i sideX u.side) q0 p.cut E:=
    {a with bound:=⟨ec.1.trans a.bound.1,ec.2.1.trans a.bound.2.1,ec.2.2.trans a.bound.2.2⟩}
  apply sm.block low fit dv gn force _ valid.2.2 gc ax
  intro z; unfold byAxis;split
  · exact valid.1
  · exact valid.2.1

def Entries (u:Bank) (sideX q r:ℕ) (ps:List Entry):Prop:=∀p∈ps,Entry.Valid u sideX q r p
instance (u:Bank) (sideX q r:ℕ) (ps:List Entry):Decidable (Entries u sideX q r ps):=by
  unfold Entries;infer_instance

def Guard (u:Bank) (sideX L D:ℕ) (ps:List Entry) (e:Point):Prop:=
  0<D∧L<sideX*D∧∀ d∈List.range D,∃p∈ps,Above p.cut e∧p.seen.b≤d+1∧p.seen.j≤d+1∧
    (p.seen.u=0 ∨ (p.seen.u-1)*u.shape.J+sideX*(d+1)≤L)

instance (u:Bank) (sideX L D:ℕ) (ps:List Entry) (e:Point):Decidable (Guard u sideX L D ps e):=by
  unfold Guard
  infer_instance

theorem upper_seed (G:Jet) (i:Fin 2):axis G i≤seedDegree G:=by
  apply (PadeNativeQuotient.axis_le ..).mpr
  exact fun j p=>(MvPolynomial.degreeOf_le_totalDegree _ _).trans
    ((K1_14_2_2_2_1.seedDegree_le ..).mp le_rfl j p)

theorem Given.axis_fee (a:Given P Crt word u (byAxis i sideX u.side) q0 e E) (low:q0≤q)
    (fit:u.Fit q) (dv:G∣P)
    (fg:(moving P Crt word u.shape (ceiling u.shape q h) (byAxis i sideX u.side)).forced G)
    {ps:List Entry} {L D:ℕ}
    (valid:Entries u sideX q q0 ps) (guard:Guard u sideX L D ps e):
    Ax.fee {u.shape with U:=sideX} i G≤L:=by
  obtain ⟨force,gc⟩:=fg
  rcases gc with rfl | ⟨gn,jn,_⟩
  · simp [Ax.fee,Ax.wid]
  obtain ⟨dp,gt,all⟩:=guard
  let d:=min D G.natDegree
  obtain ⟨p,hp,ec,b,j,fu⟩:=all (d-1) (List.mem_range.mpr (by unfold d;omega))

  rw [show d-1+1=d by unfold d;omega] at b j fu
  have bx:p.seen.b≤jetDegree G:=b.trans ((min_le_right ..).trans (own_J_le_B gn))
  have jx:p.seen.j≤G.natDegree:=j.trans (min_le_right ..)
  have lowx:axis G i < p.seen.u:=by
    by_contra! h
    apply hit a low fit dv gn force (valid p hp) ec ⟨bx,jx,h.trans (upper_seed _ _)⟩
    exact (valid p hp).2.2.2.2.1.trans h
  have bill:=fu.resolve_left (by omega)
  have dsmall:G.natDegree < D:=by
    by_contra! h
    rw [show d=D from min_eq_left h] at bill
    omega
  rw [show d=G.natDegree from min_eq_right dsmall.le] at bill
  have ax:Ax.wid G i≤p.seen.u-1:=(Ax.upper G i).trans (by omega)
  exact (Nat.add_le_add_right (Nat.mul_le_mul_right u.shape.J ax) (sideX*G.natDegree)).trans bill

end Dir
end Layer89.SuffixTier93
end
/- Modified from gunjoh001 8991a39f (Apache-2.0) for the 69.90 directional estimate. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Layer89.SuffixTier93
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


namespace Dir

open Koala6978.ShaveS2Core Koala6978.ShaveS2Weighted
open K1_14_1 (evaluated evaluated_shape)
variable {u:Bank} {x:Fin 2→ℕ} {es:List Point} {H E:Jet} {q0 qm m N sideX:ℕ}

def Reserve (Crt:CRTLift D) (word:K1.I→L) (s:Shape) (I:Ideal Ambient):Prop:=
  ∀ r : ℕ, 0 < r → r ≤ s.J → ∀Q∈evaluated Crt word s (ceiling s r h-1),orderOn I Q r

theorem reserve_caps (hq:band Crt word s (ceiling s q h) x Q):RowCaps Q s:=by
  intro j i nz
  exact evaluated_shape Crt word (KoalaRect.rectEvaluated_le Crt word _ _ _ hq) j i nz

theorem reserve_order (sv:∀I∈S,Reserve Crt word s I) (pos:0<q) (sm:q≤s.J)
    (hq:band Crt word s (ceiling s q h) x Q):∀I∈S,orderOn I Q q:=by
  intro I hi
  exact sv I hi q pos sm Q (KoalaRect.rectEvaluated_le Crt word _ _ _ hq)

theorem reserve_ordinary (ord:Stage.Ordinary P u.shape qm (u.value qm Crt word))
    (le:q≤qm) (V:Jet→Prop) (incl:∀Q,u.value q Crt word Q→V Q) :
    Stage.Ordinary P u.shape q V:=by
  intro f ir dv us jd sl all
  have inc : rectEvaluated Crt word u.shape (ceiling u.shape qm h-1) (fun _=>u.side) ≤
      rectEvaluated Crt word u.shape (ceiling u.shape q h-1) (fun _=>u.side):=by
    apply Submodule.span_mono
    apply Set.image_mono
    intro R mem
    exact ⟨K1_14_1.complete_mono Crt word rfl rfl rfl le_rfl (Nat.sub_le_sub_right
      (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right le 1)) _) 1) mem.1,mem.2⟩
  have ch:=ord f ir dv us jd sl (fun Q hQ=>all Q (incl Q (inc hQ)))
  exact ⟨(Nat.mul_le_mul_left _ le).trans ch.1,(Nat.mul_le_mul_left _ le).trans ch.2⟩

def Basis (P:Jet) (Crt:CRTLift D) (word:K1.I→L)
    (u:Bank) (x:Fin 2→ℕ) (q0:ℕ) (es:List Point):Prop:=
  ∃ e∈es,∃ E, Given P Crt word u x q0 e E

def AxQuote (u:Bank) (sideX q0:ℕ) (es:List Point) (q L:ℕ):Prop :=
  ∃ ps:List Entry,∃ J:ℕ, Entries u sideX q q0 ps ∧ (∀e∈es,Guard u sideX L J ps e) ∧ u.Fit q ∧ q0≤q

def AxLedger (u:Bank) (sideX q0:ℕ) (es:List Point) (m:ℕ) (s:Shape) (N:ℕ):Prop :=
  ∃T:Scale,Costed m q0 (s.U*u.shape.J+sideX*s.J) N T ∧
  ∀v∈T.2.2,T.1≤v.2.1*v.1∧AxQuote u sideX q0 es v.1 v.2.2

abbrev sideBank (u:Bank) (sideX:ℕ) :Shape:={u.shape with U:=sideX}

structure AxHolds (S:Finset (Ideal Ambient)) (P:Jet) (Crt:CRTLift D) (word:K1.I→L)
    (u:Bank) (i:Fin 2) (sideX q0:ℕ) (es:List Point) (H:Jet) :Prop where
  use:Basis P Crt word u (byAxis i sideX u.side) q0 es
  st:Stage S P (sideBank u sideX)
  nz:P≠0
  hp:Ax.Fit H (sideBank u sideX) i
  avoid:NoMovingCommon P H
  pass:∀I∈S,orderOn I H q0
  all:∀I∈S,Reserve Crt word u.shape I

theorem AxHolds.limit {i:Fin 2} (b:AxHolds S P Crt word u i sideX q0 es H)
    (sx:Ax.wid P i≤s.U) (sj:P.natDegree≤s.J) (sm:m<K1.p) (on:∀I∈S,orderOn I P m)
    (ini:q0≤u.shape.J) (price:AxLedger u sideX q0 es m s N):
    (∑ I∈S,axisLength i I)≤N:=by
  obtain ⟨e,he,E,ge⟩:=b.use
  obtain ⟨T,cheap,book⟩:=price
  have pos:=ge.old
  refine Ax.priced (s:=s) b.st.live b.nz sx sj m q0 N T sm on
    (Ax.primary b.st b.nz pos ini b.avoid b.hp b.pass) ?_ cheap
  intro v hv
  obtain ⟨de,ps,J,valid,guard,fit,lo⟩:=book v hv
  refine ⟨de,?_⟩
  have pq:=pos.trans_le lo
  have sq:=fit.2.2.1
  let V:=band Crt word u.shape (ceiling u.shape v.1 h) (byAxis i sideX u.side)
  have test:Ax.Pass S (sideBank u sideX) i v.1 V:=by
    intro Q mem
    refine ⟨axisRowMap_caps i Q (fun j t=>?_) ((caps_iff ..).mp (reserve_caps mem) 1),
      reserve_order b.all pq sq mem⟩
    simpa [byAxis,sideBank] using KoalaRect.rectEvaluated_axis Crt word mem j t i
  have dm:0<h:=by have:=ge.lo;omega
  refine Ax.stage_step b.st b.nz pq sq test (moving_test dm fit.2.1) ?_
  intro G dv fg
  exact ge.axis_fee lo fit dv fg valid (guard _ he)

end Dir

end Layer89.SuffixTier93
end
#print axioms Layer89.SuffixTier93.Dir.AxHolds.limit
