import ProximityPrize.SubmissionBinaryLower.Band53
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option maxHeartbeats 1700000
set_option maxRecDepth 5200
def Eligible53 (m:Mode53) (P:ℤ) (d:Line53) : Prop :=
 0≤d.n ∧ 0≤d.p ∧ 0≤d.l ∧
 if m=.even then 0≤d.a ∧ d.z=0 ∧ d.l=0 ∧ EvenRules53 P d
 else d.a=0 ∧ Rules53 m P d
def Fee53 (m:Mode53) (z y Δ S:ℚ):Prop:=
 match m with
 | .g => 4*S≤21*(8*z+(y-4*z))+12*max 0 Δ
 | .f => 4*S≤24*(8*z+(y-4*z))+8*max 0 Δ
 | .p => 2*S≤28*z+5*(y-4*z)+2*max 0 Δ
 | .a => 2*S≤36*z+5*(y-4*z)
 | .even => S=0
def Line53.total (d:Line53) (P:ℤ) (db dt back δ R z K U y low b v a j c x S:ℚ):ℚ:=
 d.n*(low-b)+d.b*b+d.v*v+d.k*(K/2-2*db-dt)+d.r*(U-db-dt-δ)+d.e*y+
 d.w*(524288+z-R+db-δ)+d.a*a+d.c*c+d.j*j+d.p*back+d.t*(2*δ)+
 d.g*(524288+z)+d.z*z+d.l*(-(P:ℚ))+d.x*x+d.s*S
def Witness53 (m:Mode53) (P:ℤ) (db dt back δ R z K U y low b v a:ℚ):Prop:=
 ∃j c x S:ℚ, Band53 P z y j c x ∧ Fee53 m z y (8*z+2*K-4*U-4*R) S ∧
  ∀ d:Line53,Eligible53 m P d → 0≤d.total P db dt back δ R z K U y low b v a j c x S
theorem lineSum53 {m:Mode53} {P H db dt back δ R z K U y low b v a j c x S k i p L:ℤ}
  (hk:2*k=K) (hi:i≤low) (hp:p≤back) (hl:L≤ -P ∨ m=.even)
  (lev:Level53 P H)
  (d:Line53) (eligible:Eligible53 m P d)
  (sum:0≤d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) a (524288+z)
   c b v i p (2*δ) z L x S j):
  0≤d.total P db dt back δ R z K U y low b v a j c x S:=by
 obtain ⟨hn,hb,hd,ok⟩:=eligible
 have ll:d.l*L≤d.l*(-P):=by
  rcases hl with h|h
  ·exact mul_le_mul_of_nonneg_left h hd
  rw [if_pos h] at ok
  rw [ok.2.2.1,zero_mul,zero_mul]
 have up:0≤d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) a (524288+z)
   c b v low back (2*δ) z (-P) x S j:=by
  unfold Line53.val at sum ⊢
  linarith only [sum,ll,mul_le_mul_of_nonneg_left hi hn,mul_le_mul_of_nonneg_left hp hb]
 have rat:=Int.cast_le (R:=ℚ) |>.mpr up
 unfold Line53.val at rat
 unfold Line53.total
 push_cast at rat
 rw [← hk,Int.cast_mul,Int.cast_ofNat,mul_div_cancel_left₀ _ (by norm_num : (2:ℚ)≠0)]
 exact rat
theorem aggregate53 {m:Mode53} {H db dt back δ R z K U y low b v a j c x S k i p L:ℤ}
  (caps:B6444Jet.Joint53 H z y j) (zn:0≤z) (mn:4*z+2*H≤y)
  (cc:4*c≤4*z+y) (xx:4*x≤8*z+y) (dz:H∣z) (dy:2*H∣y) (dc:2*H∣c) (dx:H∣x)
  (hk:2*k=K) (hi:i≤low) (hp:p≤back) (hl:L≤ -H ∨ m=.even)
  (fee:Fee53 m z y (8*(z:ℚ)+2*K-4*U-4*R) S)
  (sum:∀(P:ℤ) (d:Line53),Level53 P H → Eligible53 m P d →
   0≤d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) a (524288+z)
    c b v i p (2*δ) z L x S j):
  Witness53 m (min H 2048) db dt back δ R z K U y low b v a:=by
 refine ⟨j,c,x,S,band53 caps zn mn cc xx dz dy dc dx,fee,?_⟩
 have lev:Level53 (min H 2048) H:=by unfold Level53;split <;> omega
 intro d eligible
 refine lineSum53 hk hi hp ?_ lev d eligible (sum _ d lev eligible)
 exact hl.imp_left (fun h=>le_trans h (neg_le_neg (min_le_left _ _)))
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
