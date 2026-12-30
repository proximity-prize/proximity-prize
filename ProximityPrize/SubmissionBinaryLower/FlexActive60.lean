import ProximityPrize.SubmissionBinaryLower.ColdBase73
import ProximityPrize.SubmissionBinaryLower.G48Move
import ProximityPrize.SubmissionBinaryLower.FourthColorCount48
import ProximityPrize.SubmissionBinaryLower.BlockInfGain51
local notation "OB" a:arg => (by clear * - a;omega)
set_option Elab.async false
set_option linter.all false
section UnitInfLedger51
namespace ProximityPrize.SubmissionBinaryLower.ucl
open Polynomial ubl ubY ucB ubQ
open ufC ube BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] LY
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
open ub2
open ucD.uc3
open ueX.udl (ugR)
open ucu (sK)
def ukC (D:Mt) (t:K[X]) (APy o d i β:ℕ):Prop:=
 ugR (D.Mg-5242874) D.n0 D.n1 D.n3 0 (YX D t) t.natDegree APy o d i β
def DUR (D:Mt) (t:K[X]) (APy o d i β:ℕ):Prop:=
 ueX.udl.Exc73.ugR (D.Mg-5242874) D.n0 D.n1 D.n3 0 (YX D t) t.natDegree APy o d i β (sK D)
def GXK (D:Mt) (t:K[X]) (APy o d i β:ℕ):Prop:=
 ukC D t APy o d i β \/o<=1/\ DUR D t APy o d i β
def GXk (D:Mt) (t:K[X]) (db ix:ℕ):Prop:=
 681732*D.n0+878625*D.n3+227505235041<=723240*(D.Mg-5242874)+758268*D.n1+2297025*db+675900*t.natDegree+399870*ix+1575585*YX D t+3617460*D.n0
def DPW (D:Mt) (t:K[X]) (db l c:ℕ):Prop:=
 100000000*((D.Mg:ℤ)-5242874)+134113685*(D.n0:ℤ)+118760653*(D.n1:ℤ)-108538470*(D.n3:ℤ)+3383363*((sK D:ℤ))-7659408*((uby.Px (D.gj 2)).natDegree:ℤ)+
   86729*(5800*(l:ℤ)-2800*(D.n0:ℤ)+8210*(db:ℤ)-6568*(c:ℤ))+107377547*(YX D t:ℤ)-561286423*(db:ℤ)<=29502144536363
def JsO (D:Mt) (t:K[X]) (db ix:ℕ) (ABI:Bool) (XC O1:ℕ):Prop:=
 ¬ukC D t (6262*XC+(5*ub7.Count.ufI ABI*db-4*ub7.Count.ufI ABI*O1)) 1 (ub7.Count.ue2 ABI db) ix 0/\
 (¬DUR D t (6262*XC+(5*ub7.Count.ufI ABI*db-4*ub7.Count.ufI ABI*O1)) 1 (ub7.Count.ue2 ABI db) ix 0 \/
  GXk D t db ix/\ ¬ukC D t (6262*XC+((5*ub7.Count.ufI ABI+1390)*db-(4*ub7.Count.ufI ABI+1390)*O1)) 4 (ub7.Count.ue2 ABI db) ix 0)
theorem ukC.uAnG {D:Mt} {t:K[X]} {B o d i β:ℕ}
  (h:ukC D t B o d i β) (tn:t≠0):
  31845568202041+120384304*D.n3<=
   100000000*(D.Mg-5242874)+138298658*D.n0+129266102*D.n1+411614873*t.natDegree+
   176824320*i+81673*B:=by
 have jt:=ulf D tn
 unfold ukC ugR at h
 split_ifs at h<;>omega
structure EXP (D:Mt) (t:K[X]) (db ix:ℕ) (ABI:Bool):Prop where
 Au9:∀ B o d β:ℕ,ukC D t B o d ix β ->
  B<=6262*D.n0+11630*db ->
  392*(D.n0+D.n1+D.n3+sK D)<=392*293000+B+8800*t.natDegree
 B3F:8800*t.natDegree<=56216000 \/
  2200*(D.Mg-5242874+4*D.n0+2*D.n1)+8800*t.natDegree<=2200*(236160+2*D.n3)+234200000
 pass:31845568202041+120384304*D.n3+6788141128+(if ABI then 668842062 else 562117906)*db+1+81673*(8800*t.natDegree)<=
   100000000*(D.Mg-5242874)+138298658*D.n0+129266102*D.n1+148440476*t.natDegree+81673*56216000 \/
   31845568202041+120384304*D.n3+6788141128+(if ABI then 668842062 else 562117906)*db+1+81673*(8800*t.natDegree)+81673*(2200*(D.Mg-5242874+4*D.n0+2*D.n1))<=
   100000000*(D.Mg-5242874)+138298658*D.n0+129266102*D.n1+148440476*t.natDegree+81673*(2200*(236160+2*D.n3)+234200000)
 GUQ:D.n0+D.n1+D.n3<=112051/\ sK D<=300000
 eff:9138*1476660+392*2097152+2200*D.n3+10384*YX D t+8800*t.natDegree+
  6262*D.n0+11630*db+2200*(D.Mg-1048574)<=24405000000+1+392*(D.n0+D.n1+D.n3)
 mid:9138*1476660+392*2097152+2200*D.n3+10384*YX D t+8800*t.natDegree+
  6262*D.n0+11630*db+2200*(D.Mg-1048574)+7000*(D.n0+D.n1+D.n3)<=
  24754500000+1+392*(D.n0+D.n1+D.n3)
 Bme:9138*1476660+392*2097152+2200*D.n3+10384*YX D t+8800*t.natDegree+
  6262*D.n0+11630*db+2200*(D.Mg-1048574)+15130*(D.n0+D.n1+D.n3)<=
  25559700000+1+392*(D.n0+D.n1+D.n3)
theorem EXP.reduce {D:Mt} {t:K[X]} {db B o d i β:ℕ} {ABI:Bool}
  (h:EXP D t db i ABI) (ps:ukC D t B o (ub7.Count.ue2 ABI d) i β)
  (op:o<=4) (dd:d<=db):
  ∃C:ℕ,C<=B/\ukC D t C o (ub7.Count.ue2 ABI d) i β/\
   (8800*t.natDegree+C<=56216000 \/
    2200*(D.Mg-5242874+4*D.n0+2*D.n1)+8800*t.natDegree+C<=2200*(236160+2*D.n3)+234200000):=by
 let DzM:=max 56216000 ((2200*(236160+2*D.n3)+234200000)-(2200*(D.Mg-5242874+4*D.n0+2*D.n1)))
 have hp:=h.pass
 have ht:=h.B3F
 by_cases ok:8800*t.natDegree+B<=DzM
 .exact ⟨B,le_rfl,ps,by unfold DzM at*;omega⟩
 refine ⟨DzM-8800*t.natDegree,by omega,?_,by unfold DzM at*;omega⟩
 unfold DzM at*
 unfold ukC ugR ub7.Count.ue2
 split_ifs at hp ⊢<;>omega
theorem EXP.refused {D:Mt} {t:K[X]} {db B o d i β:ℕ} {ABI:Bool}
  (h:EXP D t db i ABI) (ps:¬ukC D t B o (ub7.Count.ue2 ABI d) i β)
  (op:o<=4) (dd:d<=db):
   (8800*t.natDegree+B<=56216000 \/
    2200*(D.Mg-5242874+4*D.n0+2*D.n1)+8800*t.natDegree+B<=2200*(236160+2*D.n3)+234200000):=by
 have hp:=h.pass
 unfold ukC ugR ub7.Count.ue2 at ps
 split_ifs at hp ps<;>omega
def JiG (D:Mt) (t:K[X]) (db ix:ℕ) (MG U:K[X]) (ABI:Bool) (AK2:ℕ->ℕ->Prop) (XC O1:ℕ):Prop:=
 (36<db/\ GXk D t db ix)/\ O1<db/\ ukC D t (6262*XC+((5*ub7.Count.ufI ABI+1390)*db-(4*ub7.Count.ufI ABI+1390)*O1)) 4 (ub7.Count.ue2 ABI db) ix 0/\
 ∀l c:ℕ,l<=D.n0 ->c<=db->¬udI.AOj.uij D MG t U ix (2401+l+YX D t) c 504 ->
 ¬ukC D t (6262*l+(5*ub7.Count.ufI ABI*db-4*ub7.Count.ufI ABI*c)) 4 (ub7.Count.ue2 ABI db) ix 0 ->
 ∀AF5 l₀:ℕ,AF5<=c->¬ukC D t (6262*l₀+(5*ub7.Count.ufI ABI*db-4*ub7.Count.ufI ABI*AF5)) 4 (ub7.Count.ue2 ABI db) ix 0 ->
 AK2 AF5 ((5*(D.n0-l)+8*(c-AF5))/8)/\ (ukC D t (6262*l+(5*ub7.Count.ufI ABI*db-4*ub7.Count.ufI ABI*c)) 1 (ub7.Count.ue2 ABI db) ix 0 ->1361000000+8416000*db+113525470*c<=113525470*db)
structure Flj (D:Mt) (t:K[X]) (db du ix:ℕ) (MG U:K[X]) (eligible:ℕ->ℕ->Prop) (ABI:Bool) (AK2:ℕ->ℕ->Prop):Prop where
 vK:3*(db+t.natDegree+ix)+2*(D.n0+t.natDegree)<=32706
 small:100*db+150*t.natDegree<=1066384/\t.natDegree<=6388
 few:D.n0+t.natDegree<=12937
 active:∀ (XC O1:ℕ),XC<=D.n0 ->
  ¬udI.AOj.uij D MG t U ix (2401+XC+YX D t) O1 504->EXP D t db ix ABI
 CdF:∀ (XC O1:ℕ),XC<=D.n0 ->eligible XC O1 ->
  ((¬ukC D t (6262*XC) 0 0 ix 0/\¬DUR D t (6262*XC) 0 0 ix 0)/\db<=36 \/
   (¬ukC D t (6262*XC) 0 0 ix 1/\¬DUR D t (6262*XC) 0 0 ix 1)/\O1=db \/
   (36<=db/\JsO D t db ix ABI XC O1/\DPW D t db XC O1)) ->
  udI.AOj.uij D MG t U ix (2401+XC+YX D t) O1 504 \/
  JiG D t db ix MG U ABI AK2 XC O1
end ProximityPrize.SubmissionBinaryLower.ucl
end UnitInfLedger51
section UnitFlexActive60
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2.uhr
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
theorem O4q (t n m v e b u z i a J:ℤ) (Ex9:t<=264000)
  (pn:0<=n) (pm:0<=m) (pv:0<=v)
  (hn:0<=e) (hb:0<=b) (hu:0<=u) (hz:0<=z) (hi:0<=i) (ha:0<=a)
  (jp:0<=J) (jn:J<=m) (jt:J<=z)
  (upz:1000*t+1278*(2*n+m)<=317876000+1210*v)
  (Qm:2097163+11*v<=7*t+8*(n+m))
  (small:1000*t+1300*(2*n+m)<=318958000+1197*v)
  (Kw:12*b+7*u+18*z+18*i+2*a+11*v+5*J<=7*t-2097166+8*(n+m))
  (τ c:ℤ) (de:τ+4*z+4*i+a<=t) (ec:e<=c)
  (mp:1000000*t+2350477*n+1175133*m-1103560*v-85519*τ<291180000000)
  (Lpy:1000000*t+2446384*n+1223102*m-1143624*v-74742*τ<296003000000)
  (AB3:1000000*t+2434298*n+1217079*m-1122903*v-74742*τ<295767000000)
  (ra:1000000*t+2475327*n+1237537*m-1099190*v-63112*τ+48622*(c-v)<301950604977)
  (rb:1000000*t+2449384*n+1224559*m-1102810*v-68473*τ+40456*(c-v)<298882831443)
  (Ead:1000000*t+2703115*n+1351504*m+190079*v-13118*τ+514859*(c-v)<443540660125)
  (tail:1000000*t+2416768*n+1208279*m-1107703*v-74453*τ+33295*(c-v)<295936000000):
  e<=300000/\ z<=6388/\ (∀B:ℤ,0<=B ->B<=6262*n+11630*b ->
   31845568202041+120384304*v<=100000000*t+138298658*n+129266102*m+411614873*z+
    176824320*i+81673*B ->392*(n+m+v+e)<=392*293000+B+8800*z)/\
  (8800*z<=56216000 \/
   2200*(t+4*n+2*m)+8800*z<=2200*(236160+2*v)+234200000)/\
  (31845568202041+120384304*v+6788141128+(if b+n<=32 then 668842062 else 562117906)*b+1+81673*(8800*z)<=
   100000000*t+138298658*n+129266102*m+148440476*z+81673*56216000 \/
  31845568202041+120384304*v+6788141128+(if b+n<=32 then 668842062 else 562117906)*b+1+81673*(8800*z)+81673*(2200*(t+4*n+2*m))<=
   100000000*t+138298658*n+129266102*m+148440476*z+81673*(2200*(236160+2*v)+234200000))/\
  9138*1476660+392*(2097152-n-m-v)+2200*v+10384*J-1+8800*z+6262*n+11630*b+
   2200*(4194300+t)<=24405000000/\
  (820250000*n+5040000000000+2580250000*J<=
    330408028000000-1100000000*t-3050000000*n-1420000000*m+1329750000*v+
    7000000*(n+m+v)+8000000000*b+9500000000*z+8400000000*i+1100000000*u+8100000000*(2401+n+J) ->
  9138*1476660+392*(2097152-n-m-v)+2200*v+10384*J-1+8800*z+6262*n+11630*b+
   2200*(4194300+t)+7000*(n+m+v)<=24754500000)/\
  (820250000*n+5040000000000+2580250000*J<=
    330408028000000-1100000000*t-3050000000*n-1420000000*m+1329750000*v+
    7000000*(n+m+v)+8000000000*b+9500000000*z+8400000000*i+1100000000*u+8100000000*(2401+n+J) ->
  9138*1476660+392*(2097152-n-m-v)+2200*v+10384*J-1+8800*z+6262*n+11630*b+
   2200*(4194300+t)+15130*(n+m+v)<=25559700000):=by
 refine ⟨by linarith,by linarith,?_,?_,?_,?_,?_,?_⟩
 .intro B bp Ex5 hp
  linarith
 .exact .inl (by linarith)
 .apply or_iff_not_imp_left.mpr
  intro neg
  split_ifs at neg ⊢<;>linarith
 all_goals first | linarith | intro h;linarith
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2.uhr
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.Mt
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.Ra uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
attribute [local irreducible] LY
open Wz ube
namespace uhr
noncomputable section
set_option maxHeartbeats 2000000
variable {s:Ra D} {t:K[X]}
section
open Wz.vP.AAA.Reduced.uez ucD.uc3
private theorem K5 (W e L l R O G d P Q R0 A B C x y z C0 E:ℕ)
  (mm:5242874<=W)
  (k:G+O+l=2097152)
  (a:A+4*e+5242874+L<=W) (b:B+2*e+3145724+L<=W) (c:C+1048574<=W)
  (m0:x<=W)
  (m1:y+2*(1048575+e)+A+4*(1048575+e)+1048575<=2*W+1)
  (m2:z+4*(1048575+e)+A+4*(1048575+e)+1048575+L<=2*W+1)
  (pb:P<=max (A+x) (C+z))
  (qb:Q<=max (A+y) (B+z))
  (rb:R0<=max (B+x) (C+y))
  (h:d+2*G+4*O+C0+5*e+6*1048575<=2*W+1)
  (hr:R=0\/2*(d+2*G+4*O+C0)+2*R<=2*d+max (2*P) (Q+R0))
  (he:4*G+E<=2*A+2097152+max (B+2*R) (C+2*d)):
  E+2*C0+18*e+2*L+2097166<=7*(W-5242874)+8*l:=by
 have hp:A+P+8*e+L+10485750<=3*W+2:=by
  clear * - a c m0 m2 pb
  omega
 have hq:A+Q+10*e+L+12582900<=3*W+2:=by
  clear * - a b m1 m2 qb
  omega
 have hr0:A+R0+6*e+8388600<=3*W+2:=by
  clear * - a b c m0 m1 rb
  omega
 have hu:2*A+max (2*P) (Q+R0)+16*e+L+20971500<=6*W+4:=by
  clear * - hp hq hr0
  omega
 clear * - a b c h hr he k mm hu
 omega
private def K2 (D:Mt) (i j:Fin 3):=D.gj i*Mi D j+D.gj j*Mi D i
private theorem K4 (D:Mt) (i j:Fin 3):
  (K2 D i j).natDegree<=max ((D.gj i).natDegree+(Mi D j).natDegree)
   ((D.gj j).natDegree+(Mi D i).natDegree):=
 (natDegree_add_le _ _).trans (max_le_max natDegree_mul_le natDegree_mul_le)
private theorem K3 (s:Ra D) (i j:Fin 3) (z:K[X])
  (h:z^2=(D.gj i*D.gj j).derivative):z^2*s.R=delta s*K2 D i j:=by
 have g:(D.gj i*s.R).derivative=delta s*Mi D i:=uk2 s i
 have t:(D.gj j*s.R).derivative=delta s*Mi D j:=uk2 s j
 rw[h,derivative_mul]
 rw[derivative_mul] at g t
 unfold K2
 linear_combination D.gj j*g+D.gj i*t-D.gj i*D.gj j*s.R.derivative*CharTwo.two_eq_zero (R:=K[X])
private theorem K6 (f:Yx s):
  s.R.natDegree=0\/2*((delta s).natDegree+2*(ueL s).card+4*(off s).card+f.C0.natDegree)+
   2*s.R.natDegree<=2*(delta s).natDegree+
    max (2*(K2 D 2 0).natDegree) ((K2 D 2 1).natDegree+(K2 D 1 0).natDegree):=by
 by_cases z:s.R=0
 .exact .inl (by rw[z,natDegree_zero])
 right
 have id:(f.p^2+f.q*f.r)^2*s.R^2=(delta s)^2*((K2 D 2 0)^2+K2 D 2 1*K2 D 1 0):=by
  rw[add_pow_char _ _ 2,mul_pow,add_mul,mul_add,
   show (f.p^2)^2*s.R^2=(f.p^2*s.R)^2 from (mul_pow _ _ _).symm,
   show f.q^2*f.r^2*s.R^2=(f.q^2*s.R)*(f.r^2*s.R) by ring,
   K3 s 2 0 _ f.p2,K3 s 2 1 _ f.q2,K3 s 1 0 _ f.r2]
  ring
 rw[f.ck] at id
 have m:=(congrArg natDegree id).le.trans
  ((natDegree_mul_le).trans (Nat.add_le_add (le_refl _)
   ((natDegree_add_le _ _).trans (max_le_max le_rfl natDegree_mul_le))))
 have t:=mul_ne_zero (uiH s) (pow_ne_zero 2 (udS (ueL s)))
 have o:=mul_ne_zero t (pow_ne_zero 4 (udS (off s)))
 rw[natDegree_mul (pow_ne_zero _ (mul_ne_zero o f.cn)) (pow_ne_zero _ z),
  natDegree_pow,natDegree_mul o f.cn,natDegree_mul t (pow_ne_zero _ (udS _)),
  natDegree_mul (uiH s) (pow_ne_zero _ (udS _))] at m
 simp only[natDegree_pow,AXZ] at m
 exact m
theorem M3g (f:Yx s) {ix:ℕ} (H:uj3 D ix) (M:uro D ix):
  (f.E.natDegree:ℤ)+2*f.C0.natDegree+18*ix+2*uhK D ix<=
   7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1):=by
 have n:f.p^2+f.q*f.r≠0:=by
  rw[f.ck]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (uiH s)
   (pow_ne_zero _ (udS _))) (pow_ne_zero _ (udS _))) f.cn
 have h:=IEW s H n f.p2 f.q2 f.r2
 rw[f.ck,natDegree_mul (mul_ne_zero (mul_ne_zero (uiH s)
  (pow_ne_zero _ (udS _))) (pow_ne_zero _ (udS _))) f.cn,
  natDegree_mul (mul_ne_zero (uiH s) (pow_ne_zero _ (udS _)))
  (pow_ne_zero _ (udS _)),natDegree_mul (uiH s)
  (pow_ne_zero _ (udS _)),natDegree_pow,natDegree_pow,AXZ,AXZ] at h
 have ls:=EHS s
 rw[Bjm] at ls
 let J:=LY*(D.gj 1*s.R^2+D.gj 0*(delta s)^2)
 have dj:J.natDegree<=2097152+max ((D.gj 1).natDegree+2*s.R.natDegree)
   ((D.gj 0).natDegree+2*(delta s).natDegree):=by
  refine natDegree_mul_le.trans ?_
  rw[udu]
  apply Nat.add_le_add_left
  apply (natDegree_add_le _ _).trans
  apply max_le_max
  .exact natDegree_mul_le.trans (by rw[natDegree_pow])
  exact natDegree_mul_le.trans (by rw[natDegree_pow])
 have od:=EqB (D.gj 2) f.κ J (D.gj 2).natDegree J.natDegree le_rfl f.kd le_rfl
 change (BMH s f.κ).natDegree<=_ at od
 rw[f.oe,natDegree_mul (pow_ne_zero _ (udS _)) f.en,natDegree_pow,AXZ] at od
 have wh:=D.ARc
 have ha:=H.1
 have hb:=H.2.1
 let L:=uhK D ix
 have ea:(D.gj 2).natDegree+4*ix+5242874+L<= D.Mg:=by clear * - ha;unfold L uhK;omega
 have eb:(D.gj 1).natDegree+2*ix+3145724+L<= D.Mg:=by clear * - hb;unfold L uhK;omega
 have ec:=(u07 H 0).1
 have h0:=uvy D 0
 simp only[wY,Fin.val_zero,Nat.mul_zero,Nat.zero_mul,add_zero] at ec wh h h0
 have v:=K5 D.Mg ix L (D.n0+D.n1) s.R.natDegree
  (off s).card (ueL s).card (delta s).natDegree
  (K2 D 2 0).natDegree (K2 D 2 1).natDegree (K2 D 1 0).natDegree
  (D.gj 2).natDegree (D.gj 1).natDegree (D.gj 0).natDegree
  (Mi D 0).natDegree (Mi D 1).natDegree (Mi D 2).natDegree
  f.C0.natDegree f.E.natDegree
  (OB wh) (OB ls) ea eb (OB ec) h0 M.1 M.2
  (K4 D 2 0) (K4 D 2 1) (K4 D 1 0) (OB h) (K6 f) (by clear * - od dj;omega)
 clear * - v
 unfold cost wY
 unfold L at v
 omega
end
section
open ucD.uc3 Wz.vP.AAA.Reduced.uez
open ucl
open ucu (sK)
open ueX.udl (Idq)
theorem SOH (t n m v e b u z i a J τ c:ℤ)
  (width:1000*t+1278*(2*n+m)<=317876000+1210*v) (ct:n+m+v<=112051)
  (pn:0<=n) (pm:0<=m) (pv:0<=v)
  (hn:0<=e) (hb:0<=b) (hu:0<=u) (hz:0<=z) (hi:0<=i) (ha:0<=a)
  (jp:0<=J) (jn:J<=m) (jt:J<=z)
  (Qm:2097163+11*v<=7*t+8*(n+m))
  (small:1000*t+1300*(2*n+m)<=318958000+1197*v)
  (Kw:12*b+7*u+18*z+18*i+2*a+11*v+5*J<=7*t-2097166+8*(n+m))
  (de:τ+4*z+4*i+a<=t) (ec:e<=c)
  (mp:1000000*t+2350477*n+1175133*m-1103560*v-85519*τ<291180000000)
  (AB3:1000000*t+2434298*n+1217079*m-1122903*v-74742*τ<295767000000)
  (tail:1000000*t+2416768*n+1208279*m-1107703*v-74453*τ+33295*(c-v)<295936000000):
  n+m+v<=112051/\3*(b+z+i)+2*(n+z)<=32706/\100*b+150*z<=1066384/\n+z<=12937:=by
 refine ⟨?_,?_,?_,?_⟩<;>linarith
theorem uks (Ex9:cost D<=264000) (A9E:ui1 s) (tp:uh7 D t)
  (r U:K[X]) (i:ℕ) (jG:YX D t<=(EuclideanDomain.gcd t (D.gj 0)).natDegree)
  (H:uj3 D i)
  (Kw:12*(r.natDegree:ℤ)+7*U.natDegree+18*t.natDegree+18*i+2*uhK D i+11*D.n3+
   5*(YX D t:ℤ)+5*((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ)<=7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1)):
  D.n0+D.n1+D.n3<=112051/\
  3*(r.natDegree+t.natDegree+i)+2*(D.n0+t.natDegree)<=32706/\
  (100*r.natDegree+150*t.natDegree<=1066384/\t.natDegree<=6388)/\D.n0+t.natDegree<=12937/\
  (∀XC O1:ℕ,XC<=D.n0->
   ¬udI.AOj.uij D r t U i (2401+XC+YX D t) O1 504->
   EXP D t r.natDegree i (decide (r.natDegree+D.n0<=32))):=by
 have l71:=A9E.Et7.2
 unfold cost wY at l71
 have mp:=A9E.C2Y
 have ct:=A9E.all60.2.1
 obtain ⟨fr,_,KG,high,short,_,wd,tail,ra,rb,_,_,_,Ead,_⟩:=A9E
 unfold cost wY at wd mp
 have AB3:1000000*((D.Mg:ℤ)-5242874)+2434298*(D.n0:ℤ)+
   1217079*(D.n1:ℤ)-1122903*(D.n3:ℤ)-74742*((Px (D.gj 2)).natDegree:ℤ)<295767000000:=by
  by_contra! RA
  apply KG
  unfold ujH
  iterate 9 right
  left
  right
  left
  omega
 have en:=LWj D
 rw[Ik6] at en
 have lo:=D.ARc
 have jn:=unK D t
 have jt:=ulf D tp.tn
 unfold cost at high short Kw Ex9
 rw[show wY=1048575 from rfl] at high short lo Kw Ex9
 have hi:2097163+11*(D.n3:ℤ)<=7*((D.Mg:ℤ)-5242874)+8*((D.n0:ℤ)+D.n1):=by clear * - high lo;lia
 have sh:1000*((D.Mg:ℤ)-5242874)+1300*(2*(D.n0:ℤ)+D.n1)<=318958000+1197*(D.n3:ℤ):=by clear * - short lo;lia
 have cp:12*(r.natDegree:ℤ)+7*U.natDegree+18*t.natDegree+18*i+2*uhK D i+11*D.n3+
   5*(YX D t:ℤ)<=7*((D.Mg:ℤ)-5242874)-2097166+8*((D.n0:ℤ)+D.n1):=by clear * - Kw lo jG;lia
 obtain ⟨_,_,a0,_,e0,_⟩:=tp.Au5
 have ht:=Wz.vP.AAA.u7o (D:=D) (tP:=t) ⟨a0,e0⟩
 have rt:=H.1
 obtain ⟨_,rm,sm,few⟩:=SOH ((D.Mg:ℤ)-5242874) D.n0 D.n1 D.n3 (sK D) r.natDegree U.natDegree t.natDegree i (uhK D i) (YX D t) (Px (D.gj 2)).natDegree (AYU D).card
  (by clear * - wd lo;omega) (OB ct)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast jn) (by exact_mod_cast jt)
  hi sh cp
  (by clear * - ht rt;unfold uhK;lia) (by exact_mod_cast en) (by clear * - mp lo;lia) AB3 (OB tail)
 obtain ⟨ne73,zt,ma,tl,ps,eff,mid,Bme⟩:=O4q ((D.Mg:ℤ)-5242874) D.n0 D.n1 D.n3 (sK D) r.natDegree U.natDegree t.natDegree i (uhK D i) (YX D t) (by clear * - Ex9 lo;lia)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast jn) (by exact_mod_cast jt)
  (by clear * - wd lo;lia) hi sh cp (Px (D.gj 2)).natDegree (AYU D).card
  (by clear * - ht rt;unfold uhK;lia) (by exact_mod_cast en) (by clear * - mp lo;lia) (by clear * - l71 lo;lia) AB3 ra rb Ead (OB tail)
 refine ⟨OB ct,by clear * - rm;lia,by clear * - sm zt;lia,by clear * - few;lia,?_⟩
 intro XC O1 hl unpaid65
 have Hab:820250000*(D.n0:ℤ)+5040000000000+2580250000*YX D t<=
    330408028000000-1100000000*((D.Mg:ℤ)-5242874)-3050000000*D.n0-1420000000*D.n1+1329750000*D.n3+
    7000000*((D.n0:ℤ)+D.n1+D.n3)+8000000000*r.natDegree+9500000000*t.natDegree+
    8400000000*i+1100000000*U.natDegree+8100000000*(2401+(D.n0:ℤ)+YX D t):=by
  unfold udI.AOj.uij at unpaid65
  have nb:(0:ℤ)<=udI.AOj.BNY D r t U i D.n0 11:=by unfold udI.AOj.BNY;split;exact le_rfl;exact le_max_left _ _
  clear * - unpaid65 hl nb
  lia
 specialize mid Hab
 specialize Bme Hab
 refine ⟨?_,by clear * - lo tl;lia,by clear * - lo ps;split_ifs at ps ⊢ <;> simp_all only [decide_eq_true_eq] <;> omega,by clear * - ct ne73;omega,by clear * - lo eff;lia,
  by clear * - lo mid;lia,by clear * - lo Bme;lia⟩
 intro B o d β pass Ex5
 have h:=pass.uAnG tp.tn
 specialize ma B (Int.natCast_nonneg _) (by exact_mod_cast Ex5) (by clear * - lo h;lia)
 exact_mod_cast ma
end
end
end uhr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitFlexActive60
