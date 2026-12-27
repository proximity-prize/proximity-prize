import ProximityPrize.SubmissionBinaryLower.G48Move
import ProximityPrize.SubmissionBinaryLower.FourthColorCount48
import ProximityPrize.SubmissionBinaryLower.BlockInfGain51

set_option linter.all false

section UnitInfLedger51
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2 B6430Wall1R BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
open Fourth47
open B6407Prefix.Sphere47
open B6430StrongFourthGates.Motion48 (Pressure51)
open B6407H16Total (nativeExceptional)
def Pulse51 (D:KerD45Data) (t:K[X]) (gain o d i β:ℕ):Prop:=
 Pressure51 (D.W_F-5242874) D.n0 D.n1 D.n3 0 (Tloss47 D t) t.natDegree gain o d i β
theorem Pulse51.upper52 {D:KerD45Data} {t:K[X]} {B o d i β:ℕ}
  (h:Pulse51 D t B o d i β) (tn:t≠0):
  31487657600000+120384304*D.n3 ≤
   100000000*(D.W_F-5242874)+138298658*D.n0+129266102*D.n1+411614873*t.natDegree+
   176824320*i+81673*B:=by
 have jt:=Tloss47_t D tn
 unfold Pulse51 Pressure51 at h
 split_ifs at h<;>omega
structure Bound51 (D:KerD45Data) (t:K[X]) (db ix:ℕ) (lite:Bool):Prop where
 marked:∀ B o d β:ℕ,Pulse51 D t B o d ix β →
  B≤6262*D.n0+10740*db →
  392*(D.n0+D.n1+D.n3+nativeExceptional D)≤392*319000+B+8800*t.natDegree
 toll:8800*t.natDegree≤57660000 ∨
  2200*(D.W_F-5242874+4*D.n0+2*D.n1)+8800*t.natDegree≤2200*(237120+2*D.n3)+231900000
 pass:31487657600000+120384304*D.n3+36555046127+(if lite then 660427630 else 555046128)*db+1+81673*(8800*t.natDegree) ≤
   100000000*(D.W_F-5242874)+138298658*D.n0+129266102*D.n1+148440476*t.natDegree+81673*57660000 ∨
   31487657600000+120384304*D.n3+36555046127+(if lite then 660427630 else 555046128)*db+1+81673*(8800*t.natDegree)+81673*(2200*(D.W_F-5242874+4*D.n0+2*D.n1)) ≤
   100000000*(D.W_F-5242874)+138298658*D.n0+129266102*D.n1+148440476*t.natDegree+81673*(2200*(237120+2*D.n3)+231900000)
 eff:9138*1477140+392*2097152+2200*D.n3+10384*Tloss47 D t+8800*t.natDegree+
  6262*D.n0+10740*db+2200*(D.W_F-1048574)≤24405000000+1+392*(D.n0+D.n1+D.n3+nativeExceptional D)
 mid:9138*1477140+392*2097152+2200*D.n3+10384*Tloss47 D t+8800*t.natDegree+
  6262*D.n0+10740*db+2200*(D.W_F-1048574)+5000*(D.n0+D.n1+D.n3)≤
  24580000000+1+392*(D.n0+D.n1+D.n3+nativeExceptional D)+5000*13000
 blend:9138*1477140+392*2097152+2200*D.n3+10384*Tloss47 D t+8800*t.natDegree+
  6262*D.n0+10740*db+2200*(D.W_F-1048574)+15200*(D.n0+D.n1+D.n3)≤
  25305000000+1+392*(D.n0+D.n1+D.n3+nativeExceptional D)
theorem Bound51.reduce {D:KerD45Data} {t:K[X]} {db B o d i β:ℕ} {lite:Bool}
  (h:Bound51 D t db i lite) (ps:Pulse51 D t B o (Pole48.Count.charged53 lite d) i β)
  (op:o≤6) (dd:d≤ db):
  ∃C:ℕ,C≤ B∧Pulse51 D t C o (Pole48.Count.charged53 lite d) i β ∧
   (8800*t.natDegree+C≤57660000 ∨
    2200*(D.W_F-5242874+4*D.n0+2*D.n1)+8800*t.natDegree+C≤2200*(237120+2*D.n3)+231900000):=by
 -- Use the better of the pointwise and the aggregate line-order bounds.
 let allowance68:=max 57660000 ((2200*(237120+2*D.n3)+231900000)-(2200*(D.W_F-5242874+4*D.n0+2*D.n1)))
 have hp:=h.pass
 have ht:=h.toll
 by_cases ok:8800*t.natDegree+B≤allowance68
 ·exact ⟨B,le_rfl,ps,by unfold allowance68 at *;omega⟩
 refine ⟨allowance68-8800*t.natDegree,by omega,?_,by unfold allowance68 at *;omega⟩
 unfold allowance68 at *
 unfold Pulse51 Pressure51 Pole48.Count.charged53
 split_ifs at hp ⊢<;>omega
def AlternativeCold71 (D:KerD45Data) (t:K[X]) (db ix:ℕ) (cut U:K[X]) (lite:Bool) (packet:ℕ→Prop) (loss gap:ℕ):Prop:=
 36<db ∧ gap<db ∧ Pulse51 D t (6262*loss+((5*Pole48.Count.factor53 lite+500)*db-(4*Pole48.Count.factor53 lite+500)*gap)) 6 (Pole48.Count.charged53 lite db) ix 0 ∧
 ∀l c:ℕ,l≤D.n0 → c≤db→ ¬Graph47.Ledger.shade49 D cut t U ix (1921+l+Tloss47 D t) c 507 →
 ¬Pulse51 D t (6262*l+(5*Pole48.Count.factor53 lite*db-4*Pole48.Count.factor53 lite*c)) 6 (Pole48.Count.charged53 lite db) ix 0 →
 packet c ∧ (Pulse51 D t (6262*l+(5*Pole48.Count.factor53 lite*db-4*Pole48.Count.factor53 lite*c)) 1 (Pole48.Count.charged53 lite db) ix 0 → c+735≤db)
structure Ledger52 (D:KerD45Data) (t:K[X]) (db du ix:ℕ) (cut U:K[X]) (eligible:ℕ→ℕ→Prop) (lite:Bool) (packet:ℕ→Prop):Prop where
 room:3*(db+t.natDegree+ix)+2*(D.n0+t.natDegree)≤26470
 small:100*db+150*t.natDegree≤870100∧t.natDegree≤5160
 few:D.n0+t.natDegree≤10530
 active:∀ (loss gap:ℕ),loss≤ D.n0 →
  ¬Graph47.Ledger.shade49 D cut t U ix (1921+loss+Tloss47 D t) gap 507→Bound51 D t db ix lite
 offer:∀ (loss gap:ℕ),loss≤ D.n0 → eligible loss gap →
  ((¬Pulse51 D t (6262*loss) 0 0 ix 0)∧db≤36 ∨
   (¬Pulse51 D t (6262*loss) 0 0 ix 1)∧gap=db ∨
   (36≤ db∧¬Pulse51 D t (6262*loss+(5*Pole48.Count.factor53 lite*db-4*Pole48.Count.factor53 lite*gap)) 1 (Pole48.Count.charged53 lite db) ix 0)) →
  Graph47.Ledger.shade49 D cut t U ix (1921+loss+Tloss47 D t) gap 507 ∨
  AlternativeCold71 D t db ix cut U lite packet loss gap

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end UnitInfLedger51

section UnitFlexActive60
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47.AbForce48
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
theorem toll50 (t n m v e b u z i a J:ℤ) (cold:t≤295000)
  (pn:0≤ n) (pm:0≤ m) (pv:0≤ v)
  (hn:0≤ e) (hb:0≤ b) (hu:0≤ u) (hz:0≤ z) (hi:0≤ i) (ha:0≤ a)
  (jp:0≤ J) (jn:J≤ m) (jt:J≤ z)
  (width65:1000*t+1280*(2*n+m)≤314511000+1210*v)
  (big:2097163+11*v≤ 7*t+8*(n+m))
  (small:1000*t+1302*(2*n+m)≤ 315373000+1197*v)
  (cap:12*b+7*u+18*z+18*i+2*a+11*v+5*J≤7*t-2097166+8*(n+m))
  (τ c:ℤ) (de:τ+4*z+4*i+a≤t) (ec:e≤c) (tags:c+4*i+a≤t)
  (mp:1000000*t+2350477*n+1175133*m-1103560*v-85519*τ<287864040764)
  (low71:1000000*t+2446384*n+1223102*m-1143624*v-74742*τ<292510424962)
  (bonus:1000000*t+2434298*n+1217079*m-1122903*v-74742*τ<292299319637)
  (tail:1000000*t+2416768*n+1208279*m-1107703*v-74453*τ+33295*(c-v)<292183789608):
  z≤5160 ∧ (∀B:ℤ,0≤ B → B≤6262*n+10740*b →
   31487657600000+120384304*v≤100000000*t+138298658*n+129266102*m+411614873*z+
    176824320*i+81673*B → 392*(n+m+v+e)≤392*319000+B+8800*z) ∧
  (8800*z≤57660000 ∨
   2200*(t+4*n+2*m)+8800*z≤2200*(237120+2*v)+231900000) ∧
  (31487657600000+120384304*v+36555046127+(if b+n≤3300 then 660427630 else 555046128)*b+1+81673*(8800*z) ≤
   100000000*t+138298658*n+129266102*m+148440476*z+81673*57660000 ∨
  31487657600000+120384304*v+36555046127+(if b+n≤3300 then 660427630 else 555046128)*b+1+81673*(8800*z)+81673*(2200*(t+4*n+2*m)) ≤
   100000000*t+138298658*n+129266102*m+148440476*z+81673*(2200*(237120+2*v)+231900000)) ∧
  9138*1477140+392*(2097152-n-m-v-e)+2200*v+10384*J-1+8800*z+6262*n+10740*b+
   2200*(4194300+t)≤24405000000 ∧
  9138*1477140+392*(2097152-n-m-v-e)+2200*v+10384*J-1+8800*z+6262*n+10740*b+
   2200*(4194300+t)+5000*(n+m+v)≤24580000000+5000*13000 ∧
  (820250000*n+5070000000000+2580250000*J≤
    330408028000000-1100000000*t-3050000000*n-1420000000*m+1329750000*v+
    7000000*(n+m+v)+8000000000*b+9500000000*z+8400000000*i+1100000000*u+8100000000*(1921+n+J) →
  9138*1477140+392*(2097152-n-m-v-e)+2200*v+10384*J-1+8800*z+6262*n+10740*b+
   2200*(4194300+t)+15200*(n+m+v)≤25305000000):=by
 refine ⟨by linarith,?_,?_,?_,?_,?_,?_⟩
 ·intro B bp capB hp
  linarith
 ·exact .inl (by linarith)
 ·apply or_iff_not_imp_left.mpr
  intro neg
  split_ifs at neg ⊢<;>linarith
 all_goals first | linarith | intro h;linarith
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47.AbForce48
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
open Family47 B6430Wall1R
namespace AbForce48
noncomputable section
set_option maxHeartbeats 2000000
variable {s:KerD45Syzygy D} {t:K[X]}
section
open Family47.LinearJet.Pencil.Reduced.Roof47 B6407Prefix.Sphere47
private theorem area_num49 (W e L l R O G d P Q R0 A B C x y z C0 E:ℕ)
  (mm:5242874≤ W)
  (k:G+O+l=2097152)
  (a:A+4*e+5242874+L≤ W) (b:B+2*e+3145724+L≤ W) (c:C+1048574≤ W)
  (m0:x≤ W)
  (m1:y+2*(1048575+e)+A+4*(1048575+e)+1048575≤2*W+1)
  (m2:z+4*(1048575+e)+A+4*(1048575+e)+1048575+L≤2*W+1)
  (pb:P≤ max (A+x) (C+z))
  (qb:Q≤ max (A+y) (B+z))
  (rb:R0≤ max (B+x) (C+y))
  (h:d+2*G+4*O+C0+5*e+6*1048575≤2*W+1)
  (hr:R=0∨2*(d+2*G+4*O+C0)+2*R≤2*d+max (2*P) (Q+R0))
  (he:4*G+E≤2*A+2097152+max (B+2*R) (C+2*d)):
  E+2*C0+18*e+2*L+2097166≤7*(W-5242874)+8*l:=by
 have hp:A+P+8*e+L+10485750≤3*W+2:=by
  clear * - a c m0 m2 pb
  omega
 have hq:A+Q+10*e+L+12582900≤3*W+2:=by
  clear * - a b m1 m2 qb
  omega
 have hr0:A+R0+6*e+8388600≤3*W+2:=by
  clear * - a b c m0 m1 rb
  omega
 have hu:2*A+max (2*P) (Q+R0)+16*e+L+20971500≤6*W+4:=by
  clear * - hp hq hr0
  omega
 clear * - a b c h hr he k mm hu
 omega
private def flip49 (D:KerD45Data) (i j:Fin 3):=D.gj i*Mi D j+D.gj j*Mi D i
private theorem flipdeg49 (D:KerD45Data) (i j:Fin 3):
  (flip49 D i j).natDegree≤ max ((D.gj i).natDegree+(Mi D j).natDegree)
   ((D.gj j).natDegree+(Mi D i).natDegree):=
 (natDegree_add_le _ _).trans (max_le_max natDegree_mul_le natDegree_mul_le)
private theorem flip_id49 (s:KerD45Syzygy D) (i j:Fin 3) (z:K[X])
  (h:z^2=(D.gj i*D.gj j).derivative):z^2*s.R=delta s*flip49 D i j:=by
 have g:(D.gj i*s.R).derivative=delta s*Mi D i:=syzygy_derivative s i
 have t:(D.gj j*s.R).derivative=delta s*Mi D j:=syzygy_derivative s j
 rw[h,derivative_mul]
 rw[derivative_mul] at g t
 unfold flip49
 linear_combination D.gj j*g+D.gj i*t-D.gj i*D.gj j*s.R.derivative*CharTwo.two_eq_zero (R:=K[X])
private theorem roof_det49 (f:Twin s):
  s.R.natDegree=0∨2*((delta s).natDegree+2*(highPlaneSites s).card+4*(off s).card+f.C0.natDegree)+
   2*s.R.natDegree≤2*(delta s).natDegree+
    max (2*(flip49 D 2 0).natDegree) ((flip49 D 2 1).natDegree+(flip49 D 1 0).natDegree):=by
 by_cases z:s.R=0
 ·exact .inl (by rw[z,natDegree_zero])
 right
 have id:(f.p^2+f.q*f.r)^2*s.R^2=(delta s)^2*((flip49 D 2 0)^2+flip49 D 2 1*flip49 D 1 0):=by
  rw[add_pow_char _ _ 2,mul_pow,add_mul,mul_add,
   show (f.p^2)^2*s.R^2=(f.p^2*s.R)^2 from (mul_pow _ _ _).symm,
   show f.q^2*f.r^2*s.R^2=(f.q^2*s.R)*(f.r^2*s.R) by ring,
   flip_id49 s 2 0 _ f.p2,flip_id49 s 2 1 _ f.q2,flip_id49 s 1 0 _ f.r2]
  ring
 rw[f.ck] at id
 have m:=(congrArg natDegree id).le.trans
  ((natDegree_mul_le).trans (Nat.add_le_add (le_refl _)
   ((natDegree_add_le _ _).trans (max_le_max le_rfl natDegree_mul_le))))
 have t:=mul_ne_zero (delta_nonzero s) (pow_ne_zero 2 (loc_nonzero (highPlaneSites s)))
 have o:=mul_ne_zero t (pow_ne_zero 4 (loc_nonzero (off s)))
 rw[natDegree_mul (pow_ne_zero _ (mul_ne_zero o f.cn)) (pow_ne_zero _ z),
  natDegree_pow,natDegree_mul o f.cn,natDegree_mul t (pow_ne_zero _ (loc_nonzero _)),
  natDegree_mul (delta_nonzero s) (pow_ne_zero _ (loc_nonzero _))] at m
 simp only[natDegree_pow,loc_deg] at m
 exact m
theorem roof_sum49 (f:Twin s) {ix:ℕ} (H:JetRoof48 D ix) (M:Mirror49 D ix):
  (f.E.natDegree:ℤ)+2*f.C0.natDegree +18*ix+2*HeightSlack47 D ix ≤
   7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1):=by
 have n:f.p^2+f.q*f.r≠0:=by
  rw[f.ck]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (delta_nonzero s)
   (pow_ne_zero _ (loc_nonzero _))) (pow_ne_zero _ (loc_nonzero _))) f.cn
 have h:=native_wronskian_sum_cap48 s H n f.p2 f.q2 f.r2
 rw[f.ck,natDegree_mul (mul_ne_zero (mul_ne_zero (delta_nonzero s)
  (pow_ne_zero _ (loc_nonzero _))) (pow_ne_zero _ (loc_nonzero _))) f.cn,
  natDegree_mul (mul_ne_zero (delta_nonzero s) (pow_ne_zero _ (loc_nonzero _)))
  (pow_ne_zero _ (loc_nonzero _)),natDegree_mul (delta_nonzero s)
  (pow_ne_zero _ (loc_nonzero _)),natDegree_pow,natDegree_pow,loc_deg,loc_deg] at h
 have ls:=loc_sum s
 rw[low_card] at ls
 let J:=Ndom*(D.gj 1*s.R^2+D.gj 0*(delta s)^2)
 have dj:J.natDegree≤2097152+max ((D.gj 1).natDegree+2*s.R.natDegree)
   ((D.gj 0).natDegree+2*(delta s).natDegree):=by
  refine natDegree_mul_le.trans ?_
  rw[locator_degree]
  apply Nat.add_le_add_left
  apply (natDegree_add_le _ _).trans
  apply max_le_max
  ·exact natDegree_mul_le.trans (by rw[natDegree_pow])
  exact natDegree_mul_le.trans (by rw[natDegree_pow])
 have od:=op_degree (D.gj 2) f.κ J (D.gj 2).natDegree J.natDegree le_rfl f.kd le_rfl
 change (OpSite s f.κ).natDegree≤_ at od
 rw[f.oe,natDegree_mul (pow_ne_zero _ (loc_nonzero _)) f.en,natDegree_pow,loc_deg] at od
 have wh:=D.hWF_lo
 have ha:=H.1
 have hb:=H.2.1
 let L:=HeightSlack47 D ix
 have ea:(D.gj 2).natDegree+4*ix+5242874+L≤ D.W_F:=by clear * - ha;unfold L HeightSlack47;omega
 have eb:(D.gj 1).natDegree+2*ix+3145724+L≤ D.W_F:=by clear * - hb;unfold L HeightSlack47;omega
 have ec:=(roofheight48 H 0).1
 have h0:=mf_cap48 D 0
 simp only[wY,Fin.val_zero,Nat.mul_zero,Nat.zero_mul,add_zero] at ec wh h h0
 have v:=area_num49 D.W_F ix L (D.n0+D.n1) s.R.natDegree
  (off s).card (highPlaneSites s).card (delta s).natDegree
  (flip49 D 2 0).natDegree (flip49 D 2 1).natDegree (flip49 D 1 0).natDegree
  (D.gj 2).natDegree (D.gj 1).natDegree (D.gj 0).natDegree
  (Mi D 0).natDegree (Mi D 1).natDegree (Mi D 2).natDegree
  f.C0.natDegree f.E.natDegree
  (by clear * - wh;omega) (by clear * - ls;omega) ea eb (by clear * - ec;omega) h0 M.1 M.2
  (flipdeg49 D 2 0) (flipdeg49 D 2 1) (flipdeg49 D 1 0) (by clear * - h;omega) (roof_det49 f) (by clear * - od dj;omega)
 clear * - v
 unfold cost wY
 unfold L at v
 omega
end
section
open B6407Prefix.Sphere47 Family47.LinearJet.Pencil.Reduced.Roof47
open AlphaTerminalLog6430
open B6407H16Total (nativeExceptional)
open B6430StrongFourthGates.Motion48 (Pressure)
theorem tagsCost60 {i:ℕ} (H:JetRoof48 D i):
  ((tags47 D).card:ℤ)+4*i+HeightSlack47 D i≤(D.W_F:ℤ)-5242874:=by
 have st:(tags47 D).image BinaryIRSProfile.domain⊆(D.gj 2).roots.toFinset:=by
  intro a ha
  obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp ha
  exact Multiset.mem_toFinset.mpr ((mem_roots D.g2_ne_zero).mpr (Finset.mem_filter.mp hj).2.2)
 have b:=Finset.card_le_card st
 rw[Finset.card_image_of_injective _ BinaryIRSProfile.domain.injective] at b
 have z:=b.trans ((Multiset.toFinset_card_le _).trans (card_roots' _))
 have rt:=H.1
 clear * - rt z
 unfold HeightSlack47
 lia
theorem limits49 (t n m v e b u z i a J τ c:ℤ)
  (width:1000*t+1280*(2*n+m)≤314511000+1210*v) (ct:n+m+v≤92088)
  (pn:0≤ n) (pm:0≤ m) (pv:0≤ v)
  (hn:0≤ e) (hb:0≤ b) (hu:0≤ u) (hz:0≤ z) (hi:0≤ i) (ha:0≤ a)
  (jp:0≤ J) (jn:J≤ m) (jt:J≤ z)
  (big:2097163+11*v≤ 7*t+8*(n+m))
  (small:1000*t+1302*(2*n+m)≤ 315373000+1197*v)
  (cap:12*b+7*u+18*z+18*i+2*a+11*v+5*J≤7*t-2097166+8*(n+m))
  (de:τ+4*z+4*i+a≤t) (ec:e≤c) (tags:c+4*i+a≤t)
  (mp:1000000*t+2350477*n+1175133*m-1103560*v-85519*τ<287864040764)
  (bonus:1000000*t+2434298*n+1217079*m-1122903*v-74742*τ<292299319637)
  (tail:1000000*t+2416768*n+1208279*m-1107703*v-74453*τ+33295*(c-v)<292183789608):
  n+m+v≤92088∧3*(b+z+i)+2*(n+z)≤26470∧100*b+150*z≤870100∧n+z≤10530:=by
 refine ⟨?_,?_,?_,?_⟩<;>linarith
theorem active60 (cold:cost D≤295000) (unpaid:AbInput47 s) (tp:TInput47 D t)
  (r U:K[X]) (i:ℕ) (jG:Tloss47 D t≤(EuclideanDomain.gcd t (D.gj 0)).natDegree)
  (H:JetRoof48 D i)
  (cap:12*(r.natDegree:ℤ)+7*U.natDegree+18*t.natDegree+18*i+2*HeightSlack47 D i+11*D.n3+
   5*(Tloss47 D t:ℤ)+5*((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ)≤7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1)):
  D.n0+D.n1+D.n3≤92088 ∧
  3*(r.natDegree+t.natDegree+i)+2*(D.n0+t.natDegree)≤26470 ∧
  (100*r.natDegree+150*t.natDegree≤870100∧t.natDegree≤5160)∧D.n0+t.natDegree≤10530 ∧
  (∀loss gap:ℕ,loss≤D.n0→
   ¬Graph47.Ledger.shade49 D r t U i (1921+loss+Tloss47 D t) gap 507→
   Bound51 D t r.natDegree i (decide (r.natDegree+D.n0≤3300))):=by
 have l71:=unpaid.low65.2
 unfold cost wY at l71
 have mp:=unpaid.mu63
 have ct:=unpaid.all60.2.1
 obtain ⟨fr,_,bad,high,short,_,wd,tail,_⟩:=unpaid
 unfold cost wY at wd mp
 have bonus:1000000*((D.W_F:ℤ)-5242874)+2434298*(D.n0:ℤ)+
   1217079*(D.n1:ℤ)-1122903*(D.n3:ℤ)-74742*((denominator (D.gj 2)).natDegree:ℤ)<292299319637:=by
  by_contra! paid
  apply bad
  unfold CrossObjective6430
  iterate 9 right
  left
  right
  left
  omega
 have en:=err_le D
 rw[err_eq] at en
 have lo:=D.hWF_lo
 have jn:=Tloss47_n D t
 have jt:=Tloss47_t D tp.tn
 unfold cost at high short cap cold
 rw[show wY=1048575 from rfl] at high short lo cap cold
 have hi:2097163+11*(D.n3:ℤ)≤7*((D.W_F:ℤ)-5242874)+8*((D.n0:ℤ)+D.n1):=by clear * - high lo;lia
 have sh:1000*((D.W_F:ℤ)-5242874)+1302*(2*(D.n0:ℤ)+D.n1)≤315373000+1197*(D.n3:ℤ):=by clear * - short lo;lia
 have cp:12*(r.natDegree:ℤ)+7*U.natDegree+18*t.natDegree+18*i+2*HeightSlack47 D i+11*D.n3+
   5*(Tloss47 D t:ℤ)≤7*((D.W_F:ℤ)-5242874)-2097166+8*((D.n0:ℤ)+D.n1):=by clear * - cap lo jG;lia
 obtain ⟨_,_,a0,_,e0,_⟩:=tp.charges
 have ht:=Family47.LinearJet.Pencil.move_core47 (D:=D) (T₀:=t) ⟨a0,e0⟩
 have rt:=H.1
 obtain ⟨_,rm,sm,few⟩:=limits49 ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 (nativeExceptional D) r.natDegree U.natDegree t.natDegree i (HeightSlack47 D i) (Tloss47 D t) (denominator (D.gj 2)).natDegree (tags47 D).card
  (by clear * - wd lo;omega) (by clear * - ct;omega)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast jn) (by exact_mod_cast jt)
  hi sh cp
  (by clear * - ht rt;unfold HeightSlack47;lia) (by exact_mod_cast en) (tagsCost60 H) (by clear * - mp lo;lia) bonus (by clear * - tail;omega)
 obtain ⟨zt,ma,tl,ps,eff,mid,blend⟩:=toll50 ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 (nativeExceptional D) r.natDegree U.natDegree t.natDegree i (HeightSlack47 D i) (Tloss47 D t) (by clear * - cold lo;lia)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast jn) (by exact_mod_cast jt)
  (by clear * - wd lo;lia) hi sh cp (denominator (D.gj 2)).natDegree (tags47 D).card
  (by clear * - ht rt;unfold HeightSlack47;lia) (by exact_mod_cast en) (tagsCost60 H) (by clear * - mp lo;lia) (by clear * - l71 lo;lia) bonus (by clear * - tail;omega)
 refine ⟨by clear * - ct;omega,by clear * - rm;lia,by clear * - sm zt;lia,by clear * - few;lia,?_⟩
 -- The larger interpolation budget is only needed where the cheaper Gram bound failed.
 intro loss gap hl unpaid65
 have pass65 : 820250000*(D.n0:ℤ)+5070000000000+2580250000*Tloss47 D t ≤
    330408028000000-1100000000*((D.W_F:ℤ)-5242874)-3050000000*D.n0-1420000000*D.n1+1329750000*D.n3+
    7000000*((D.n0:ℤ)+D.n1+D.n3)+8000000000*r.natDegree+9500000000*t.natDegree+
    8400000000*i+1100000000*U.natDegree+8100000000*(1921+(D.n0:ℤ)+Tloss47 D t):=by
  unfold Graph47.Ledger.shade49 at unpaid65
  clear * - unpaid65 hl
  lia
 specialize blend pass65
 refine ⟨?_,by clear * - lo tl;lia,by clear * - lo ps;simp only[decide_eq_true_eq];split_ifs at ps ⊢<;>lia,by clear * - lo eff;lia,
  by clear * - lo mid;lia,by clear * - lo blend;lia⟩
 intro B o d β pass capB
 have h:=pass.upper52 tp.tn
 specialize ma B (Int.natCast_nonneg _) (by exact_mod_cast capB) (by clear * - lo h;lia)
 exact_mod_cast ma
end
end
end AbForce48
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitFlexActive60
