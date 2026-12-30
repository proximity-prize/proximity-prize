import ProximityPrize.SubmissionBinaryLower.Strong53
import ProximityPrize.SubmissionBinaryLower.SpLocalF73
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5400
namespace ProximityPrize.SubmissionBinaryLower.ube.MY
def uiR (m:ALz) (P:ℤ) (db dt back δ R z K U y low b v a Ov sp:ℚ):Prop:=
 ∃j c x S:ℚ,ACL P z y j c x/\CXC m z y (8*z+2*K-4*U-4*R) S/\
  (m=.f ->4*S+48*P<=24*(8*z+(y-4*z)))/\
  (∀ d:Ka,u9U m P d ->0<=d.total P db dt (back+Ov) δ R z K U y low b v a j c x S)/\
  (∀ d:Ka,TE m P d ->0<=d.total P db dt back δ R z K U y low b v a j c x S)/\
  ∀ (d:Ka) (u73:ℤ),0<=d.n ->0<=d.p ->0<=d.l ->Aub m P d u73 ->
    0<=d.total P db dt back δ R z K U y low b v a j c x S+u73*sp
theorem uiR.plainB {m:ALz} {P:ℤ} {db dt back δ R z K U y low b v a Ov sp:ℚ}
 (w:uiR m P db dt back δ R z K U y low b v a Ov sp):
 Jh4 m P db dt back δ R z K U y low b v a Ov:=by
 obtain ⟨j,c,x,S,LN,MO,extra,pb,p,_⟩:=w
 exact ⟨j,c,x,S,LN,MO,extra,pb,p⟩
theorem SOY {P H db dt back δ R z K U y low b v a j c x S k i p L:ℤ}
  (hk:2*k=K) (hi:i<=low) (hp:p<=back) (hl:L<= -P)
  (OA:ubJ P H)
  (d:Ka) (u73 sp:ℤ) (hn:0<=d.n) (hb:0<=d.p) (hd:0<=d.l)
  (sum:0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
   c b v i p (2*δ) z L x S j+u73*sp):
  0<=d.total P db dt back δ R z K U y low b v a j c x S+(u73:ℚ)*(sp:ℚ):=by
 have ll:d.l*L<=d.l*(-P):=by
  exact mul_le_mul_of_nonneg_left hl hd
 have up:0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
   c b v low back (2*δ) z (-P) x S j+u73*sp:=by
  unfold Ka.val at sum ⊢
  linarith only[sum,ll,mul_le_mul_of_nonneg_left hi hn,mul_le_mul_of_nonneg_left hp hb]
 have rat:=Int.cast_le (R:=ℚ) |>.mpr up
 unfold Ka.val at rat
 unfold Ka.total
 push_cast at rat
 rw[<-hk,Int.cast_mul,Int.cast_ofNat,mul_div_cancel_left₀ _ (by norm_num:(2:ℚ)≠0)]
 exact rat
theorem Msw {m:ALz} {H db dt back δ R z K U y low b v a j c x S k i p L lift RA sp:ℤ} (inc:RA<=back+lift)
  (Aa9:ucG.FGJ H z y j) (extra:H=32->y=2048->z=0->j<=1800\/c<=0) (zn:0<=z) (mn:4*z+2*H<=y)
  (cc:4*c<=4*z+y) (xx:4*x<=8*z+y) (dz:H∣z) (dy:2*H∣y) (dc:2*H∣c) (dx:H∣x)
  (hk:2*k=K) (hi:i<=low) (hp:p<=back) (hl:L<= -H)
  (MO:CXC m z y (8*(z:ℚ)+2*K-4*U-4*R) S)
  (K2:m=.f ->4*S+48*H<=24*(8*z+(y-4*z)))
  (sum:∀(P:ℤ) (d:Ka),ubJ P H ->TE m P d ->
   0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
    c b v i p (2*δ) z L x S j)
  (Iyj:∀(P:ℤ) (d:Ka) (u73:ℤ),ubJ P H ->0<=d.n ->0<=d.p ->0<=d.l ->Aub m P d u73 ->
   0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
    c b v i p (2*δ) z L x S j+u73*sp)
  (JgV:∀(P:ℤ) (d:Ka),ubJ P H ->u9U m P d ->
   0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
    c b v i RA (2*δ) z L x S j):
  uiR m (min H 2048) db dt back δ R z K U y low b v a lift sp:=by
 have OA:ubJ (min H 2048) H:=by unfold ubJ;split<;>omega
 have ll:=le_trans hl (neg_le_neg (min_le_left H 2048))
 refine ⟨j,c,x,S,Ikn Aa9 extra zn mn cc xx dz dy dc dx,MO,?_,?_,?_,?_⟩
 .intro hm
  have f:=K2 hm
  have fm:min H 2048<=H:=min_le_left _ _
  exact_mod_cast (show 4*S+48*min H 2048<=24*(8*z+(y-4*z)) by omega)
 .intro d eligible
  have h:=SOT hk hi inc ll OA d eligible (JgV _ d OA eligible)
  rw[Int.cast_add] at h
  exact h
 .intro d eligible
  exact Jog hk hi hp (.inl ll) OA d eligible (sum _ d OA eligible)
 .intro d u73 hn hb hd hv
  exact SOY hk hi hp ll OA d u73 sp hn hb hd (Iyj _ d u73 OA hn hb hd hv)
end ProximityPrize.SubmissionBinaryLower.ube.MY
namespace ProximityPrize.SubmissionBinaryLower.ube.MY
def G1I (db dt back δ AEy lU AE7 AEq mY AHD AJi ADw a:ℚ) (Ov:ℚ:=0) (sp:ℚ:=0):Prop:=
 (MsQ db dt back δ AEy lU AE7 AEq mY AHD AJi ADw/\
  Jhv 16 db dt back δ AEy lU AE7 AEq mY AHD AJi ADw a Ov sp) \/
  (∃ (m:ALz) (P:ℤ),m≠.even/\uwV P/\ (m=.f ->P≠128)/\
  (m=.g ->MsR P db dt back δ AEy lU AE7 AEq mY AHD AJi ADw/\
   Jhv P db dt back δ AEy lU AE7 AEq mY AHD AJi ADw a Ov sp)/\
  upH m P db dt back δ AEy lU AE7 AEq mY AHD AJi ADw a/\
  (m≠.g ->uiR m P db dt back δ AEy lU AE7 AEq mY AHD AJi ADw a Ov sp))
end ProximityPrize.SubmissionBinaryLower.ube.MY
namespace ProximityPrize.SubmissionBinaryLower.ucl
open ube
def RWB (x:ℕ->ℚ) (z db dt back δ:ℚ) (Ov:ℚ:=0):Prop:=
 ((ufj x/\AfX x/\MY.G1I db dt back δ (x 14) ((x 18-x 19)/2) (x 10)
  (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) Ov (x 23)) \/
 (upy x/\uo1 x/\u9V x z db dt back δ)) \/
 (ufj x/\AfX x/\(MY.uiR .f 16 db dt back δ (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) Ov (x 23) \/
  MY.uiR .p 16 db dt back δ (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) Ov (x 23)))
end ProximityPrize.SubmissionBinaryLower.ucl
