import ProximityPrize.SubmissionLower.Layer90Data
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
abbrev wt (w:Tile):=128451*w.a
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


theorem compressed {W k:ℕ} (hp:0<h) (hl:h≤2619)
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
    exact Nat.mul_le_mul (by omega:128451≤131071-h-1) (le_trans (Nat.le_add_right ..) jb)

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

end Layer89.Ninety
end
