import ProximityPrize.SubmissionBinaryLower.Strong53
import ProximityPrize.SubmissionBinaryLower.RatioLocal269
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5400
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
def WitnessSp73 (m:Mode53) (P:ℤ) (db dt back δ R z K U y low b v a boost sp:ℚ):Prop:=
 ∃j c x S:ℚ,Band53 P z y j c x∧Fee53 m z y (8*z+2*K-4*U-4*R) S ∧
  (m=.f → 4*S+48*P≤24*(8*z+(y-4*z))) ∧
  (∀ d:Line53,EligibleB72 m P d → 0≤d.total P db dt (back+boost) δ R z K U y low b v a j c x S) ∧
  (∀ d:Line53,Eligible53 m P d → 0≤d.total P db dt back δ R z K U y low b v a j c x S) ∧
  ∀ (d:Line53) (u73:ℤ),0≤d.n → 0≤d.p → 0≤d.l → RulesSp73 m P d u73 →
    0≤d.total P db dt back δ R z K U y low b v a j c x S+u73*sp
theorem WitnessSp73.plainB {m:Mode53} {P:ℤ} {db dt back δ R z K U y low b v a boost sp:ℚ}
 (w:WitnessSp73 m P db dt back δ R z K U y low b v a boost sp):
 WitnessB72 m P db dt back δ R z K U y low b v a boost:=by
 obtain ⟨j,c,x,S,band,fee,extra,pb,p,_⟩:=w
 exact ⟨j,c,x,S,band,fee,extra,pb,p⟩
theorem lineSumSp73 {P H db dt back δ R z K U y low b v a j c x S k i p L:ℤ}
  (hk:2*k=K) (hi:i≤low) (hp:p≤back) (hl:L≤ -P)
  (lev:Level53 P H)
  (d:Line53) (u73 sp:ℤ) (hn:0≤d.n) (hb:0≤d.p) (hd:0≤d.l)
  (sum:0≤d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
   c b v i p (2*δ) z L x S j+u73*sp):
  0≤d.total P db dt back δ R z K U y low b v a j c x S+(u73:ℚ)*(sp:ℚ):=by
 have ll:d.l*L≤d.l*(-P):=by
  exact mul_le_mul_of_nonneg_left hl hd
 have up:0≤d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
   c b v low back (2*δ) z (-P) x S j+u73*sp:=by
  unfold Line53.val at sum ⊢
  linarith only[sum,ll,mul_le_mul_of_nonneg_left hi hn,mul_le_mul_of_nonneg_left hp hb]
 have rat:=Int.cast_le (R:=ℚ) |>.mpr up
 unfold Line53.val at rat
 unfold Line53.total
 push_cast at rat
 rw[← hk,Int.cast_mul,Int.cast_ofNat,mul_div_cancel_left₀ _ (by norm_num:(2:ℚ)≠0)]
 exact rat
theorem aggregateSp73 {m:Mode53} {H db dt back δ R z K U y low b v a j c x S k i p L lift paid sp:ℤ} (inc:paid≤back+lift)
  (caps:B6444Jet.Joint53 H z y j) (extra:H=32→y=2048→z=0→j≤1800∨c≤0) (zn:0≤z) (mn:4*z+2*H≤y)
  (cc:4*c≤4*z+y) (xx:4*x≤8*z+y) (dz:H∣z) (dy:2*H∣y) (dc:2*H∣c) (dx:H∣x)
  (hk:2*k=K) (hi:i≤low) (hp:p≤back) (hl:L≤ -H)
  (fee:Fee53 m z y (8*(z:ℚ)+2*K-4*U-4*R) S)
  (ffee:m=.f → 4*S+48*H≤24*(8*z+(y-4*z)))
  (sum:∀(P:ℤ) (d:Line53),Level53 P H → Eligible53 m P d →
   0≤d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
    c b v i p (2*δ) z L x S j)
  (sumSp:∀(P:ℤ) (d:Line53) (u73:ℤ),Level53 P H → 0≤d.n → 0≤d.p → 0≤d.l → RulesSp73 m P d u73 →
   0≤d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
    c b v i p (2*δ) z L x S j+u73*sp)
  (sumB:∀(P:ℤ) (d:Line53),Level53 P H → EligibleB72 m P d →
   0≤d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
    c b v i paid (2*δ) z L x S j):
  WitnessSp73 m (min H 2048) db dt back δ R z K U y low b v a lift sp:=by
 have lev:Level53 (min H 2048) H:=by unfold Level53;split<;>omega
 have ll:=le_trans hl (neg_le_neg (min_le_left H 2048))
 refine ⟨j,c,x,S,band53 caps extra zn mn cc xx dz dy dc dx,fee,?_,?_,?_,?_⟩
 ·intro hm
  have f:=ffee hm
  have fm:min H 2048≤H:=min_le_left _ _
  exact_mod_cast (show 4*S+48*min H 2048≤24*(8*z+(y-4*z)) by omega)
 ·intro d eligible
  have h:=lineSumB72 hk hi inc ll lev d eligible (sumB _ d lev eligible)
  rw[Int.cast_add] at h
  exact h
 ·intro d eligible
  exact lineSum53 hk hi hp (.inl ll) lev d eligible (sum _ d lev eligible)
 ·intro d u73 hn hb hd hv
  exact lineSumSp73 hk hi hp ll lev d u73 sp hn hb hd (sumSp _ d u73 lev hn hb hd hv)
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
def ExtraSp73 (db dt back δ degR zDen degK degU degY nLow nOne nThree a:ℚ) (boost:ℚ:=0):Prop:=
 (Early53 db dt back δ degR zDen degK degU degY nLow nOne nThree ∧
  MixWitness62 16 db dt back δ degR zDen degK degU degY nLow nOne nThree a boost) ∨
  (∃ (m:Mode53) (P:ℤ),m≠.even∧Levels53 P ∧ (m=.f → P≠128) ∧
  (m=.g → Guard53 P db dt back δ degR zDen degK degU degY nLow nOne nThree ∧
   MixWitness62 P db dt back δ degR zDen degK degU degY nLow nOne nThree a boost) ∧
  Witness53 m P db dt back δ degR zDen degK degU degY nLow nOne nThree a ∧
  (m≠.g → WitnessB72 m P db dt back δ degR zDen degK degU degY nLow nOne nThree a boost))
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R
def StrongSp73 (x:ℕ→ℚ) (z db dt back δ:ℚ) (boost:ℚ:=0):Prop:=
 ((wall1RowI x∧lossE x∧Point39.ExtraSp73 db dt back δ (x 14) ((x 18-x 19)/2) (x 10)
  (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost) ∨
 (wall1RowIII x∧lossEven72 x∧EvenProof53 x z db dt back δ)) ∨
 (wall1RowI x∧lossE x∧(Point39.Witness53 .f 16 db dt back δ (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) ∨
  Point39.Witness53 .p 16 db dt back δ (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)))
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
