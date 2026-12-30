import ProximityPrize.SubmissionBinaryLower.ColdBase73
import ProximityPrize.SubmissionBinaryLower.G48Move
import ProximityPrize.SubmissionBinaryLower.FourthColorCount48
import ProximityPrize.SubmissionBinaryLower.BlockInfGain51
set_option Elab.async false
set_option linter.all false
section UnitInfLedger51
namespace ProximityPrize.SubmissionBinaryLower.ucl
open Polynomial ubl ubY ucB ubQ
open ufC ube BetaKernel.Table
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
open ub2
open ucD.uc3
open ueX.udl (ugR)
open ucu (nativeExceptional)
def ukC (D:ubN) (t:K[X]) (gain o d i β:ℕ):Prop:=
 ugR (D.W_F-5242874) D.n0 D.n1 D.n3 0 (ucL D t) t.natDegree gain o d i β
def uADZ (D:ubN) (t:K[X]) (gain o d i β:ℕ):Prop:=
 ueX.udl.Exc73.ugR (D.W_F-5242874) D.n0 D.n1 D.n3 0 (ucL D t) t.natDegree gain o d i β (nativeExceptional D)
def Dual51 (D:ubN) (t:K[X]) (gain o d i β:ℕ):Prop:=
 ukC D t gain o d i β ∨ o≤1 ∧ uADZ D t gain o d i β
def Weak51 (D:ubN) (t:K[X]) (db ix:ℕ):Prop:=
 797967*D.n0+878625*D.n3+224603415081 ≤712170*(D.W_F-5242874)+720783*D.n1+2554875*db+901350*t.natDegree+524160*ix+1748205*ucL D t+3868830*D.n0
def Guard77 (D:ubN) (t:K[X]) (db l c:ℕ):Prop:=
 100000000*((D.W_F:ℤ)-5242874)+134113685*(D.n0:ℤ)+118760653*(D.n1:ℤ)-108538470*(D.n3:ℤ)+3383363*((nativeExceptional D:ℤ))-7659408*((uby.denominator (D.gj 2)).natDegree:ℤ)+
   86729*(5800*(l:ℤ)-2800*(D.n0:ℤ)+8210*(db:ℤ)-6568*(c:ℤ))+107377547*(ucL D t:ℤ)-561286423*(db:ℤ)≤29502144536363
def uAn0 (D:ubN) (t:K[X]) (db ix:ℕ) (lite:Bool) (loss gap:ℕ):Prop:=
 ¬ukC D t (6262*loss+(5*ub7.Count.ufI lite*db-4*ub7.Count.ufI lite*gap)) 1 (ub7.Count.ue2 lite db) ix 0 ∧
 (¬uADZ D t (6262*loss+(5*ub7.Count.ufI lite*db-4*ub7.Count.ufI lite*gap)) 1 (ub7.Count.ue2 lite db) ix 0 ∨
  Weak51 D t db ix ∧ ¬ukC D t (6262*loss+((5*ub7.Count.ufI lite+1390)*db-(4*ub7.Count.ufI lite+1390)*gap)) 4 (ub7.Count.ue2 lite db) ix 0)
theorem ukC.uAnG {D:ubN} {t:K[X]} {B o d i β:ℕ}
  (h:ukC D t B o d i β) (tn:t≠0):
  31845568202041+120384304*D.n3 ≤
   100000000*(D.W_F-5242874)+138298658*D.n0+129266102*D.n1+411614873*t.natDegree+
   176824320*i+81673*B:=by
 have jt:=ulf D tn
 unfold ukC ugR at h
 split_ifs at h<;>omega
structure Bound51 (D:ubN) (t:K[X]) (db ix:ℕ) (lite:Bool):Prop where
 marked:∀ B o d β:ℕ,ukC D t B o d ix β →
  B≤6262*D.n0+11630*db →
  392*(D.n0+D.n1+D.n3+nativeExceptional D)≤392*293000+B+8800*t.natDegree
 toll:8800*t.natDegree≤56314000 ∨
  2200*(D.W_F-5242874+4*D.n0+2*D.n1)+8800*t.natDegree≤2200*(236160+2*D.n3)+235000000
 pass:31845568202041+120384304*D.n3+6788141128+(if lite then 668842062 else 562117906)*db+1+81673*(8800*t.natDegree) ≤
   100000000*(D.W_F-5242874)+138298658*D.n0+129266102*D.n1+148440476*t.natDegree+81673*56314000 ∨
   31845568202041+120384304*D.n3+6788141128+(if lite then 668842062 else 562117906)*db+1+81673*(8800*t.natDegree)+81673*(2200*(D.W_F-5242874+4*D.n0+2*D.n1)) ≤
   100000000*(D.W_F-5242874)+138298658*D.n0+129266102*D.n1+148440476*t.natDegree+81673*(2200*(236160+2*D.n3)+235000000)
 counts73:D.n0+D.n1+D.n3≤111987 ∧ nativeExceptional D≤300000
 eff:9138*1476660+392*2097152+2200*D.n3+10384*ucL D t+8800*t.natDegree+
  6262*D.n0+11630*db+2200*(D.W_F-1048574)≤24405000000+1+392*(D.n0+D.n1+D.n3)
 mid:9138*1476660+392*2097152+2200*D.n3+10384*ucL D t+8800*t.natDegree+
  6262*D.n0+11630*db+2200*(D.W_F-1048574)+7000*(D.n0+D.n1+D.n3)≤
  24758000000+1+392*(D.n0+D.n1+D.n3)
 blend:9138*1476660+392*2097152+2200*D.n3+10384*ucL D t+8800*t.natDegree+
  6262*D.n0+11630*db+2200*(D.W_F-1048574)+15130*(D.n0+D.n1+D.n3)≤
  25579000000+1+392*(D.n0+D.n1+D.n3)
theorem Bound51.reduce {D:ubN} {t:K[X]} {db B o d i β:ℕ} {lite:Bool}
  (h:Bound51 D t db i lite) (ps:ukC D t B o (ub7.Count.ue2 lite d) i β)
  (op:o≤4) (dd:d≤ db):
  ∃C:ℕ,C≤ B∧ukC D t C o (ub7.Count.ue2 lite d) i β ∧
   (8800*t.natDegree+C≤56314000 ∨
    2200*(D.W_F-5242874+4*D.n0+2*D.n1)+8800*t.natDegree+C≤2200*(236160+2*D.n3)+235000000):=by
 -- Use the better of the pointwise and the aggregate line-order bounds.
 let allowance68:=max 56314000 ((2200*(236160+2*D.n3)+235000000)-(2200*(D.W_F-5242874+4*D.n0+2*D.n1)))
 have hp:=h.pass
 have ht:=h.toll
 by_cases ok:8800*t.natDegree+B≤allowance68
 ·exact ⟨B,le_rfl,ps,by unfold allowance68 at *;omega⟩
 refine ⟨allowance68-8800*t.natDegree,by omega,?_,by unfold allowance68 at *;omega⟩
 unfold allowance68 at *
 unfold ukC ugR ub7.Count.ue2
 split_ifs at hp ⊢<;>omega
theorem Bound51.refused {D:ubN} {t:K[X]} {db B o d i β:ℕ} {lite:Bool}
  (h:Bound51 D t db i lite) (ps:¬ukC D t B o (ub7.Count.ue2 lite d) i β)
  (op:o≤4) (dd:d≤ db):
   (8800*t.natDegree+B≤56314000 ∨
    2200*(D.W_F-5242874+4*D.n0+2*D.n1)+8800*t.natDegree+B≤2200*(236160+2*D.n3)+235000000):=by
 have hp:=h.pass
 unfold ukC ugR ub7.Count.ue2 at ps
 split_ifs at hp ps <;> omega
def uAYF (D:ubN) (t:K[X]) (db ix:ℕ) (cut U:K[X]) (lite:Bool) (packet:ℕ→ℕ→Prop) (loss gap:ℕ):Prop:=
 (36<db ∧ Weak51 D t db ix) ∧ gap<db ∧ ukC D t (6262*loss+((5*ub7.Count.ufI lite+1390)*db-(4*ub7.Count.ufI lite+1390)*gap)) 4 (ub7.Count.ue2 lite db) ix 0 ∧
 ∀l c:ℕ,l≤D.n0 → c≤db→ ¬udI.Ledger.uij D cut t U ix (2401+l+ucL D t) c (udI.Ledger.gramBand78 D) →
 ¬ukC D t (6262*l+(5*ub7.Count.ufI lite*db-4*ub7.Count.ufI lite*c)) 4 (ub7.Count.ue2 lite db) ix 0 →
 ∀c₀ l₀:ℕ,c₀≤c→ ¬ukC D t (6262*l₀+(5*ub7.Count.ufI lite*db-4*ub7.Count.ufI lite*c₀)) 4 (ub7.Count.ue2 lite db) ix 0 →
 packet c₀ ((5*(D.n0-l)+8*(c-c₀))/8) ∧ (ukC D t (6262*l+(5*ub7.Count.ufI lite*db-4*ub7.Count.ufI lite*c)) 1 (ub7.Count.ue2 lite db) ix 0 → 1361000000+8416000*db+113525470*c≤113525470*db)
structure Ledger52 (D:ubN) (t:K[X]) (db du ix:ℕ) (cut U:K[X]) (eligible:ℕ→ℕ→Prop) (lite:Bool) (packet:ℕ→ℕ→Prop):Prop where
 room:3*(db+t.natDegree+ix)+2*(D.n0+t.natDegree)≤31724
 small:100*db+150*t.natDegree≤1065859∧t.natDegree≤6198
 few:D.n0+t.natDegree≤12930
 active:∀ (loss gap:ℕ),loss≤ D.n0 →
  ¬udI.Ledger.uij D cut t U ix (2401+loss+ucL D t) gap (udI.Ledger.gramBand78 D)→Bound51 D t db ix lite
 offer:∀ (loss gap:ℕ),loss≤ D.n0 → eligible loss gap →
  ((¬ukC D t (6262*loss) 0 0 ix 0∧¬uADZ D t (6262*loss) 0 0 ix 0)∧db≤36 ∨
   (¬ukC D t (6262*loss) 0 0 ix 1∧¬uADZ D t (6262*loss) 0 0 ix 1)∧gap=db ∨
   (36≤ db∧uAn0 D t db ix lite loss gap∧Guard77 D t db loss gap)) →
  udI.Ledger.uij D cut t U ix (2401+loss+ucL D t) gap (udI.Ledger.gramBand78 D) ∨
  uAYF D t db ix cut U lite packet loss gap

end ProximityPrize.SubmissionBinaryLower.ucl
end UnitInfLedger51

section UnitFlexActive60
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2.uhr
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
theorem toll50 (t n m v e b u z i a J:ℤ) (cold:t≤276900)
  (pn:0≤ n) (pm:0≤ m) (pv:0≤ v)
  (hn:0≤ e) (hb:0≤ b) (hu:0≤ u) (hz:0≤ z) (hi:0≤ i) (ha:0≤ a)
  (jp:0≤ J) (jn:J≤ m) (jt:J≤ z)
  (upz:1000*t+1278*(2*n+m)≤317867000+1210*v)
  (big:2097163+11*v≤ 7*t+8*(n+m))
  (small:1000*t+1300*(2*n+m)≤ 318949000+1197*v)
  (cap:12*b+7*u+18*z+18*i+2*a+11*v+5*J≤7*t-2097166+8*(n+m))
  (τ c:ℤ) (de:τ+4*z+4*i+a≤t) (ec:e≤c)
  (mp:1000000*t+2350477*n+1175133*m-1103560*v-85519*τ<290929000000)
  (low71:1000000*t+2446384*n+1223102*m-1143624*v-74742*τ<295948000000)
  (bonus:1000000*t+2434298*n+1217079*m-1122903*v-74742*τ<295738000000)
  (ra:1000000*t+2475327*n+1237537*m-1099190*v-63112*τ+48622*(c-v)<301744535034)
  (rb:1000000*t+2449384*n+1224559*m-1102810*v-68473*τ+40456*(c-v)<298642813751)
  (tag76:1000000*t+2703115*n+1351504*m+190079*v-13118*τ+514859*(c-v)<443453499778)
  (tail:1000000*t+2416768*n+1208279*m-1107703*v-74453*τ+33295*(c-v)<295752000000):
  e≤300000 ∧ z≤6198 ∧ (∀B:ℤ,0≤ B → B≤6262*n+11630*b →
   31845568202041+120384304*v≤100000000*t+138298658*n+129266102*m+411614873*z+
    176824320*i+81673*B → 392*(n+m+v+e)≤392*293000+B+8800*z) ∧
  (8800*z≤56314000 ∨
   2200*(t+4*n+2*m)+8800*z≤2200*(236160+2*v)+235000000) ∧
  (31845568202041+120384304*v+6788141128+(if b+n≤32 then 668842062 else 562117906)*b+1+81673*(8800*z) ≤
   100000000*t+138298658*n+129266102*m+148440476*z+81673*56314000 ∨
  31845568202041+120384304*v+6788141128+(if b+n≤32 then 668842062 else 562117906)*b+1+81673*(8800*z)+81673*(2200*(t+4*n+2*m)) ≤
   100000000*t+138298658*n+129266102*m+148440476*z+81673*(2200*(236160+2*v)+235000000)) ∧
  9138*1476660+392*(2097152-n-m-v)+2200*v+10384*J-1+8800*z+6262*n+11630*b+
   2200*(4194300+t)≤24405000000 ∧
  (820250000*n+5020000000000+2580250000*J≤
    330408028000000-1100000000*t-3050000000*n-1420000000*m+1329750000*v+
    7000000*(n+m+v)+8000000000*b+9500000000*z+8400000000*i+1100000000*u+8100000000*(2401+n+J) →
  9138*1476660+392*(2097152-n-m-v)+2200*v+10384*J-1+8800*z+6262*n+11630*b+
   2200*(4194300+t)+7000*(n+m+v)≤24758000000) ∧
  (820250000*n+5020000000000+2580250000*J≤
    330408028000000-1100000000*t-3050000000*n-1420000000*m+1329750000*v+
    7000000*(n+m+v)+8000000000*b+9500000000*z+8400000000*i+1100000000*u+8100000000*(2401+n+J) →
  9138*1476660+392*(2097152-n-m-v)+2200*v+10384*J-1+8800*z+6262*n+11630*b+
   2200*(4194300+t)+15130*(n+m+v)≤25579000000):=by
 refine ⟨by linarith,by linarith,?_,?_,?_,?_,?_,?_⟩
 ·intro B bp capB hp
  linarith
 ·exact .inl (by linarith)
 ·apply or_iff_not_imp_left.mpr
  intro neg
  split_ifs at neg ⊢ <;> linarith
 all_goals first | linarith | intro h;linarith
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2.uhr
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ubr ube
namespace uhr
noncomputable section
set_option maxHeartbeats 2000000
variable {s:ubh D} {t:K[X]}
section
open ubr.LinearJet.Pencil.Reduced.uez ucD.uc3
private theorem uBTy (W e L l R O G d P Q R0 A B C x y z C0 E:ℕ)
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
private def flip49 (D:ubN) (i j:Fin 3):=D.gj i*Mi D j+D.gj j*Mi D i
private theorem uAej (D:ubN) (i j:Fin 3):
  (flip49 D i j).natDegree≤ max ((D.gj i).natDegree+(Mi D j).natDegree)
   ((D.gj j).natDegree+(Mi D i).natDegree):=
 (natDegree_add_le _ _).trans (max_le_max natDegree_mul_le natDegree_mul_le)
private theorem uAeh (s:ubh D) (i j:Fin 3) (z:K[X])
  (h:z^2=(D.gj i*D.gj j).derivative):z^2*s.R=delta s*flip49 D i j:=by
 have g:(D.gj i*s.R).derivative=delta s*Mi D i:=uk2 s i
 have t:(D.gj j*s.R).derivative=delta s*Mi D j:=uk2 s j
 rw[h,derivative_mul]
 rw[derivative_mul] at g t
 unfold flip49
 linear_combination D.gj j*g+D.gj i*t-D.gj i*D.gj j*s.R.derivative*CharTwo.two_eq_zero (R:=K[X])
private theorem uDH0 (f:Twin s):
  s.R.natDegree=0∨2*((delta s).natDegree+2*(ueL s).card+4*(off s).card+f.C0.natDegree)+
   2*s.R.natDegree≤2*(delta s).natDegree+
    max (2*(flip49 D 2 0).natDegree) ((flip49 D 2 1).natDegree+(flip49 D 1 0).natDegree):=by
 by_cases z:s.R=0
 ·exact .inl (by rw[z,natDegree_zero])
 right
 have id:(f.p^2+f.q*f.r)^2*s.R^2=(delta s)^2*((flip49 D 2 0)^2+flip49 D 2 1*flip49 D 1 0):=by
  rw[add_pow_char _ _ 2,mul_pow,add_mul,mul_add,
   show (f.p^2)^2*s.R^2=(f.p^2*s.R)^2 from (mul_pow _ _ _).symm,
   show f.q^2*f.r^2*s.R^2=(f.q^2*s.R)*(f.r^2*s.R) by ring,
   uAeh s 2 0 _ f.p2,uAeh s 2 1 _ f.q2,uAeh s 1 0 _ f.r2]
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
 simp only[natDegree_pow,loc_deg] at m
 exact m
theorem uBE1 (f:Twin s) {ix:ℕ} (H:uj3 D ix) (M:uro D ix):
  (f.E.natDegree:ℤ)+2*f.C0.natDegree +18*ix+2*uhK D ix ≤
   7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1):=by
 have n:f.p^2+f.q*f.r≠0:=by
  rw[f.ck]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (uiH s)
   (pow_ne_zero _ (udS _))) (pow_ne_zero _ (udS _))) f.cn
 have h:=uAi1 s H n f.p2 f.q2 f.r2
 rw[f.ck,natDegree_mul (mul_ne_zero (mul_ne_zero (uiH s)
  (pow_ne_zero _ (udS _))) (pow_ne_zero _ (udS _))) f.cn,
  natDegree_mul (mul_ne_zero (uiH s) (pow_ne_zero _ (udS _)))
  (pow_ne_zero _ (udS _)),natDegree_mul (uiH s)
  (pow_ne_zero _ (udS _)),natDegree_pow,natDegree_pow,loc_deg,loc_deg] at h
 have ls:=loc_sum s
 rw[low_card] at ls
 let J:=Ndom*(D.gj 1*s.R^2+D.gj 0*(delta s)^2)
 have dj:J.natDegree≤2097152+max ((D.gj 1).natDegree+2*s.R.natDegree)
   ((D.gj 0).natDegree+2*(delta s).natDegree):=by
  refine natDegree_mul_le.trans ?_
  rw[udu]
  apply Nat.add_le_add_left
  apply (natDegree_add_le _ _).trans
  apply max_le_max
  ·exact natDegree_mul_le.trans (by rw[natDegree_pow])
  exact natDegree_mul_le.trans (by rw[natDegree_pow])
 have od:=op_degree (D.gj 2) f.κ J (D.gj 2).natDegree J.natDegree le_rfl f.kd le_rfl
 change (OpSite s f.κ).natDegree≤_ at od
 rw[f.oe,natDegree_mul (pow_ne_zero _ (udS _)) f.en,natDegree_pow,loc_deg] at od
 have wh:=D.hWF_lo
 have ha:=H.1
 have hb:=H.2.1
 let L:=uhK D ix
 have ea:(D.gj 2).natDegree+4*ix+5242874+L≤ D.W_F:=by clear * - ha;unfold L uhK;omega
 have eb:(D.gj 1).natDegree+2*ix+3145724+L≤ D.W_F:=by clear * - hb;unfold L uhK;omega
 have ec:=(u07 H 0).1
 have h0:=uvy D 0
 simp only[wY,Fin.val_zero,Nat.mul_zero,Nat.zero_mul,add_zero] at ec wh h h0
 have v:=uBTy D.W_F ix L (D.n0+D.n1) s.R.natDegree
  (off s).card (ueL s).card (delta s).natDegree
  (flip49 D 2 0).natDegree (flip49 D 2 1).natDegree (flip49 D 1 0).natDegree
  (D.gj 2).natDegree (D.gj 1).natDegree (D.gj 0).natDegree
  (Mi D 0).natDegree (Mi D 1).natDegree (Mi D 2).natDegree
  f.C0.natDegree f.E.natDegree
  (by clear * - wh;omega) (by clear * - ls;omega) ea eb (by clear * - ec;omega) h0 M.1 M.2
  (uAej D 2 0) (uAej D 2 1) (uAej D 1 0) (by clear * - h;omega) (uDH0 f) (by clear * - od dj;omega)
 clear * - v
 unfold cost wY
 unfold L at v
 omega
end
section
open ucD.uc3 ubr.LinearJet.Pencil.Reduced.uez
open ucl
open ucu (nativeExceptional)
open ueX.udl (Pressure)
theorem uCSh (t n m v e b u z i a J τ c:ℤ) (cold78:t≤276900)
  (width:1000*t+1278*(2*n+m)≤317867000+1210*v) (ct:n+m+v≤111987)
  (pn:0≤ n) (pm:0≤ m) (pv:0≤ v)
  (hn:0≤ e) (hb:0≤ b) (hu:0≤ u) (hz:0≤ z) (hi:0≤ i) (ha:0≤ a)
  (jp:0≤ J) (jn:J≤ m) (jt:J≤ z)
  (big:2097163+11*v≤ 7*t+8*(n+m))
  (small:1000*t+1300*(2*n+m)≤ 318949000+1197*v)
  (cap:12*b+7*u+18*z+18*i+2*a+11*v+5*J≤7*t-2097166+8*(n+m))
  (de:τ+4*z+4*i+a≤t) (ec:e≤c)
  (mp:1000000*t+2350477*n+1175133*m-1103560*v-85519*τ<290929000000)
  (bonus:1000000*t+2434298*n+1217079*m-1122903*v-74742*τ<295738000000)
  (tail:1000000*t+2416768*n+1208279*m-1107703*v-74453*τ+33295*(c-v)<295752000000):
  n+m+v≤111987∧3*(b+z+i)+2*(n+z)≤31724∧100*b+150*z≤1065859∧n+z≤12930:=by
 refine ⟨?_,?_,?_,?_⟩<;>linarith
theorem uks (cold:cost D≤276900) (unpaid:ui1 s) (tp:uh7 D t)
  (r U:K[X]) (i:ℕ) (jG:ucL D t≤(EuclideanDomain.gcd t (D.gj 0)).natDegree)
  (H:uj3 D i)
  (cap:12*(r.natDegree:ℤ)+7*U.natDegree+18*t.natDegree+18*i+2*uhK D i+11*D.n3+
   5*(ucL D t:ℤ)+5*((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ)≤7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1)):
  D.n0+D.n1+D.n3≤111987 ∧
  3*(r.natDegree+t.natDegree+i)+2*(D.n0+t.natDegree)≤31724 ∧
  (100*r.natDegree+150*t.natDegree≤1065859∧t.natDegree≤6198)∧D.n0+t.natDegree≤12930 ∧
  (∀loss gap:ℕ,loss≤D.n0→
   ¬udI.Ledger.uij D r t U i (2401+loss+ucL D t) gap (udI.Ledger.gramBand78 D)→
   Bound51 D t r.natDegree i (decide (r.natDegree+D.n0≤32))):=by
 have l71:=unpaid.low65.2
 unfold cost wY at l71
 have mp:=unpaid.mu63
 have ct:=unpaid.all60.2.1
 obtain ⟨fr,_,bad,high,short,_,wd,tail,ra,rb,_,_,_,tag76,_⟩:=unpaid
 unfold cost wY at wd mp
 have bonus:1000000*((D.W_F:ℤ)-5242874)+2434298*(D.n0:ℤ)+
   1217079*(D.n1:ℤ)-1122903*(D.n3:ℤ)-74742*((denominator (D.gj 2)).natDegree:ℤ)<295738000000:=by
  by_contra! paid
  apply bad
  unfold ujH
  iterate 9 right
  left
  right
  left
  omega
 have en:=err_le D
 rw[err_eq] at en
 have lo:=D.hWF_lo
 have jn:=unK D t
 have jt:=ulf D tp.tn
 unfold cost at high short cap cold
 rw[show wY=1048575 from rfl] at high short lo cap cold
 have hi:2097163+11*(D.n3:ℤ)≤7*((D.W_F:ℤ)-5242874)+8*((D.n0:ℤ)+D.n1):=by clear * - high lo;lia
 have sh:1000*((D.W_F:ℤ)-5242874)+1300*(2*(D.n0:ℤ)+D.n1)≤318949000+1197*(D.n3:ℤ):=by clear * - short lo;lia
 have cp:12*(r.natDegree:ℤ)+7*U.natDegree+18*t.natDegree+18*i+2*uhK D i+11*D.n3+
   5*(ucL D t:ℤ)≤7*((D.W_F:ℤ)-5242874)-2097166+8*((D.n0:ℤ)+D.n1):=by clear * - cap lo jG;lia
 obtain ⟨_,_,a0,_,e0,_⟩:=tp.charges
 have ht:=ubr.LinearJet.Pencil.u7o (D:=D) (T₀:=t) ⟨a0,e0⟩
 have rt:=H.1
 obtain ⟨_,rm,sm,few⟩:=uCSh ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 (nativeExceptional D) r.natDegree U.natDegree t.natDegree i (uhK D i) (ucL D t) (denominator (D.gj 2)).natDegree (tags47 D).card (by clear * - cold lo;lia)
  (by clear * - wd lo;omega) (by clear * - ct;omega)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast jn) (by exact_mod_cast jt)
  hi sh cp
  (by clear * - ht rt;unfold uhK;lia) (by exact_mod_cast en) (by clear * - mp lo;lia) bonus (by clear * - tail;omega)
 obtain ⟨ne73,zt,ma,tl,ps,eff,mid,blend⟩:=toll50 ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 (nativeExceptional D) r.natDegree U.natDegree t.natDegree i (uhK D i) (ucL D t) (by clear * - cold lo;lia)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast jn) (by exact_mod_cast jt)
  (by clear * - wd lo;lia) hi sh cp (denominator (D.gj 2)).natDegree (tags47 D).card
  (by clear * - ht rt;unfold uhK;lia) (by exact_mod_cast en) (by clear * - mp lo;lia) (by clear * - l71 lo;lia) bonus ra rb tag76 (by clear * - tail;omega)
 refine ⟨by clear * - ct;omega,by clear * - rm;lia,by clear * - sm zt;lia,by clear * - few;lia,?_⟩
 -- The larger interpolation budget is only needed where the cheaper Gram bound failed.
 intro loss gap hl unpaid65
 have pass65 : 820250000*(D.n0:ℤ)+5020000000000+2580250000*ucL D t ≤
    330408028000000-1100000000*((D.W_F:ℤ)-5242874)-3050000000*D.n0-1420000000*D.n1+1329750000*D.n3+
    7000000*((D.n0:ℤ)+D.n1+D.n3)+8000000000*r.natDegree+9500000000*t.natDegree+
    8400000000*i+1100000000*U.natDegree+8100000000*(2401+(D.n0:ℤ)+ucL D t):=by
  unfold udI.Ledger.uij at unpaid65
  have nb:(0:ℤ)≤udI.Ledger.boost76 D r t U i D.n0 11:=by unfold udI.Ledger.boost76;split;exact le_rfl;exact le_max_left _ _
  clear * - unpaid65 hl nb
  unfold udI.Ledger.gramBand78 at unpaid65
  split at unpaid65 <;> lia
 specialize mid pass65
 specialize blend pass65
 refine ⟨?_,by clear * - lo tl;lia,by clear * - lo ps;split_ifs at ps ⊢ <;> simp_all only [decide_eq_true_eq] <;> omega,by clear * - ct ne73;omega,by clear * - lo eff;lia,
  by clear * - lo mid;lia,by clear * - lo blend;lia⟩
 intro B o d β pass capB
 have h:=pass.uAnG tp.tn
 specialize ma B (Int.natCast_nonneg _) (by exact_mod_cast capB) (by clear * - lo h;lia)
 exact_mod_cast ma
end
end
end uhr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitFlexActive60
