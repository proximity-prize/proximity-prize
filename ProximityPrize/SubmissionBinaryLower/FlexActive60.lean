import ProximityPrize.SubmissionBinaryLower.ColdBase73
import ProximityPrize.SubmissionBinaryLower.G48Move
import ProximityPrize.SubmissionBinaryLower.FourthColorCount48
set_option Elab.async false
set_option linter.all false
section UnitInfLedger51
namespace ProximityPrize.SubmissionBinaryLower.ucl
open Polynomial ubl lY Fl ubQ
open ufC jZ BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] jF
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
open ub2
open Ew.Ns
open ueX.UG (ugR)
open Ef (HV)
def ukC(D:kA)(t:K[X])(axe o d i β:ℕ):Prop:=
 ugR (D.W_F-5242874) D.n0 D.n1 D.n3 0 (Df D t) t.natDegree axe o d i β
def blz(D:kA)(t:K[X])(axe o d i β:ℕ):Prop:=
 ueX.UG.aA3.ugR (D.W_F-5242874) D.n0 D.n1 D.n3 0 (Df D t) t.natDegree axe o d i β (HV D)
def cUb(D:kA)(t:K[X])(axe o d i β:ℕ):Prop:=
 ukC D t axe o d i β \/ o<=1/\blz D t axe o d i β
def cUS(D:kA)(t:K[X])(db ix:ℕ):Prop:=
 797967*D.n0+878625*D.n3+223678764711<=712170*(D.W_F-5242874)+720783*D.n1+2554875*db+901350*t.natDegree+524160*ix+1748205*Df D t+3868830*D.n0
def bh1(D:kA)(t:K[X])(db l c:ℕ):Prop:=
 100000000*((D.W_F:ℤ)-5242874)+188713985*(D.n0:ℤ)+121484758*(D.n1:ℤ)-107153680*(D.n3:ℤ)+4750906*((HV D:ℤ))-6613253*((sY.denominator (D.gj 2)).natDegree:ℤ)+
  92028*(2800*(l:ℤ)-1400*(D.n0:ℤ)+min (4105*(db:ℤ)) 43687500-3284*(c:ℤ))+59898830*(Df D t:ℤ)-279541590*(db:ℤ)<=30220384503303
def fwC(D:kA)(t:K[X])(db ix:ℕ)(lite:Bool)(Di gap:ℕ):Prop:=
 ¬ukC D t (6262*Di+(5*DC.adz.ufI lite*db-4*DC.adz.ufI lite*gap)) 1 (DC.adz.ue2 lite db) ix 0 /\
 (¬blz D t (6262*Di+(5*DC.adz.ufI lite*db-4*DC.adz.ufI lite*gap)) 1 (DC.adz.ue2 lite db) ix 0 \/
  cUS D t db ix /\ ¬ukC D t (6262*Di+((5*DC.adz.ufI lite+1764)*db-(4*DC.adz.ufI lite+1764)*gap)) 4 (DC.adz.ue2 lite db) ix 0)
theorem ukC.fwH{D:kA}{t:K[X]}{B o d i β:ℕ}
  (h:ukC D t B o d i β)(tn:t≠0):
  32023969065349+120384304*D.n3 <=
   100000000*(D.W_F-5242874)+138298658*D.n0+129266102*D.n1+411614873*t.natDegree+
   176824320*i+81673*B:=by
 have jt:=ulf D tn
 unfold ukC ugR at h
 split_ifs at h<;>omega
structure bO9 (D:kA)(t:K[X])(db ix:ℕ)(lite:Bool):Prop where
 aZL:∀ B o d β:ℕ,ukC D t B o d ix β ->
  B<=6262*D.n0+12004*db ->
  392*(D.n0+D.n1+D.n3+HV D)<=392*293000+B+8800*t.natDegree
 bbW:8800*t.natDegree<=61400000 \/
  2200*(D.W_F-5242874+4*D.n0+2*D.n1)+8800*t.natDegree<=2200*(236160+2*D.n3)+236000000
 pass:32023969065349+120384304*D.n3+7618741934+(if lite then 673977617 else 566434003)*db+1+81673*(8800*t.natDegree) <=
   100000000*(D.W_F-5242874)+138298658*D.n0+129266102*D.n1+148440476*t.natDegree+81673*61400000 \/
   32023969065349+120384304*D.n3+7618741934+(if lite then 673977617 else 566434003)*db+1+81673*(8800*t.natDegree)+81673*(2200*(D.W_F-5242874+4*D.n0+2*D.n1)) <=
   100000000*(D.W_F-5242874)+138298658*D.n0+129266102*D.n1+148440476*t.natDegree+81673*(2200*(236160+2*D.n3)+236000000)
 counts73:D.n0+D.n1+D.n3<=122083/\HV D<=300000
 eff:9138*1476421+392*2097152+2200*D.n3+10384*Df D t+8800*t.natDegree+
  6262*D.n0+12004*db+2200*(D.W_F-1048574)<=24405000000+1+392*(D.n0+D.n1+D.n3)
 mid:9138*1476421+392*2097152+2200*D.n3+10384*Df D t+8800*t.natDegree+
  6262*D.n0+12004*db+2200*(D.W_F-1048574)+5000*(D.n0+D.n1+D.n3)<=
  24629000000+1+392*(D.n0+D.n1+D.n3)
 blend:9138*1476421+392*2097152+2200*D.n3+10384*Df D t+8800*t.natDegree+
  6262*D.n0+12004*db+2200*(D.W_F-1048574)+15130*(D.n0+D.n1+D.n3)<=
  25687000000+1+392*(D.n0+D.n1+D.n3)
theorem bO9.reduce{D:kA}{t:K[X]}{db B o d i β:ℕ}{lite:Bool}
  (h:bO9 D t db i lite)(ps:ukC D t B o (DC.adz.ue2 lite d) i β)
  (op:o<=4)(dd:d<=db):
  ∃C:ℕ,C<=B/\ukC D t C o (DC.adz.ue2 lite d) i β /\
   (8800*t.natDegree+C<=61400000 \/
    2200*(D.W_F-5242874+4*D.n0+2*D.n1)+8800*t.natDegree+C<=2200*(236160+2*D.n3)+236000000):=by
 let allowance68:=max 61400000 ((2200*(236160+2*D.n3)+236000000)-(2200*(D.W_F-5242874+4*D.n0+2*D.n1)))
 have hp:=h.pass
 have ht:=h.bbW
 by_cases ok:8800*t.natDegree+B<=allowance68
 ·exact⟨B,le_rfl,ps,by unfold allowance68 at *;omega⟩
 refine⟨allowance68-8800*t.natDegree,by omega,?_,by unfold allowance68 at *;omega⟩
 unfold allowance68 at *
 unfold ukC ugR DC.adz.ue2
 split_ifs at hp ⊢<;>omega
theorem bO9.eyV{D:kA}{t:K[X]}{db B o d i β:ℕ}{lite:Bool}
  (h:bO9 D t db i lite)(ps:¬ukC D t B o (DC.adz.ue2 lite d) i β)
  (op:o<=4)(dd:d<=db):
   (8800*t.natDegree+B<=61400000 \/
    2200*(D.W_F-5242874+4*D.n0+2*D.n1)+8800*t.natDegree+B<=2200*(236160+2*D.n3)+236000000):=by
 have hp:=h.pass
 unfold ukC ugR DC.adz.ue2 at ps
 split_ifs at hp ps<;>omega
def flV(D:kA)(t:K[X])(db ix:ℕ)(jS U:K[X])(lite:Bool)(abu:ℕ→ℕ->Prop)(Di gap:ℕ):Prop:=
 (36<db/\cUS D t db ix)/\gap<db/\ukC D t (6262*Di+((5*DC.adz.ufI lite+1764)*db-(4*DC.adz.ufI lite+1764)*gap)) 4 (DC.adz.ue2 lite db) ix 0 /\
 ∀l c:ℕ,l<=D.n0->c<=db-> ¬ME.UM.uij D jS t U ix (2560+l+Df D t) c (ME.UM.aCC D) ->
 ¬ukC D t (6262*l+(5*DC.adz.ufI lite*db-4*DC.adz.ufI lite*c)) 4 (DC.adz.ue2 lite db) ix 0 ->
 ∀c₀ l₀:ℕ,c₀<=c-> ¬ukC D t (6262*l₀+(5*DC.adz.ufI lite*db-4*DC.adz.ufI lite*c₀)) 4 (DC.adz.ue2 lite db) ix 0 ->
 abu c₀ ((5*(D.n0-l)+8*(c-c₀))/8)/\(ukC D t (6262*l+(5*DC.adz.ufI lite*db-4*DC.adz.ufI lite*c)) 1 (DC.adz.ue2 lite db) ix 0->2192129485+13554987*db+144071172*c<=144071172*db)
structure cup (D:kA)(t:K[X])(db du ix:ℕ)(jS U:K[X])(eligible:ℕ→ℕ->Prop)(lite:Bool)(abu:ℕ→ℕ->Prop):Prop where
 room:3*(db+t.natDegree+ix)+2*(D.n0+t.natDegree)<=31724
 small:100*db+150*t.natDegree<=1164500/\t.natDegree<=6755
 few:D.n0+t.natDegree<=14125
 active:∀ (Di gap:ℕ),Di<=D.n0 ->
  ¬ME.UM.uij D jS t U ix (2560+Di+Df D t) gap (ME.UM.aCC D)->bO9 D t db ix lite
 bWO:∀ (Di gap:ℕ),Di<=D.n0->eligible Di gap ->
  ((¬ukC D t (6262*Di) 0 0 ix 0/\¬blz D t (6262*Di) 0 0 ix 0)/\db<=36 \/
   (¬ukC D t (6262*Di) 0 0 ix 1/\¬blz D t (6262*Di) 0 0 ix 1)/\gap=db \/
   (36<=db/\fwC D t db ix lite Di gap/\bh1 D t db Di gap)) ->
  ME.UM.uij D jS t U ix (2560+Di+Df D t) gap (ME.UM.aCC D) \/
  flV D t db ix jS U lite abu Di gap
end ProximityPrize.SubmissionBinaryLower.ucl
end UnitInfLedger51
section UnitFlexActive60
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2.uhr
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
theorem jc4(t n m v e b u z i a J:ℤ)(cold:t<=275000)(piece81:t<=272500\/10000<=v)
  (pn:0<=n)(pm:0<=m)(pv:0<=v)
  (hn:0<=e)(hb:0<=b)(hu:0<=u)(hz:0<=z)(hi:0<=i)(ha:0<=a)
  (jp:0<=J)(jn:J<=m)(jt:J<=z)
  (upz:1000*t+1278*(2*n+m)<=319555000+1210*v)
  (EV:2097163+11*v<=7*t+8*(n+m))
  (small:1000*t+1300*(2*n+m)<=320796000+1197*v)
  (cap:12*b+7*u+18*z+18*i+2*a+11*v+5*J<=7*t-2097166+8*(n+m))
  (τ c:ℤ)(de:τ+4*z+4*i+a<=t)(ec:e<=c)
  (mp:1000000*t+2350477*n+1175133*m-1103560*v-85519*τ<292512000000)
  (low71:1000000*t+2446384*n+1223102*m-1143624*v-74742*τ<297683000000)
  (bonus:1000000*t+2434298*n+1217079*m-1122903*v-74742*τ<297478000000)
  (ra:1000000*t+2475327*n+1237537*m-1099190*v-63112*τ+48622*(c-v)<303681920112)
  (rb:1000000*t+2449384*n+1224559*m-1102810*v-68473*τ+40456*(c-v)<300476489651)
  (bSO:1000000*t+2703115*n+1351504*m+190079*v-13118*τ+514859*(c-v)<450325118832)
  (tail:1000000*t+2416768*n+1208279*m-1107703*v-74453*τ+33295*(c-v)<297493000000):
  e<=300000/\z<=6755/\(∀B:ℤ,0<=B->B<=6262*n+12004*b ->
   32023969065349+120384304*v<=100000000*t+138298658*n+129266102*m+411614873*z+
    176824320*i+81673*B->392*(n+m+v+e)<=392*293000+B+8800*z) /\
  (8800*z<=61400000 \/
   2200*(t+4*n+2*m)+8800*z<=2200*(236160+2*v)+236000000) /\
  (32023969065349+120384304*v+7618741934+(if b+n<=32 then 673977617 else 566434003)*b+1+81673*(8800*z) <=
   100000000*t+138298658*n+129266102*m+148440476*z+81673*61400000 \/
  32023969065349+120384304*v+7618741934+(if b+n<=32 then 673977617 else 566434003)*b+1+81673*(8800*z)+81673*(2200*(t+4*n+2*m)) <=
   100000000*t+138298658*n+129266102*m+148440476*z+81673*(2200*(236160+2*v)+236000000)) /\
  9138*1476421+392*(2097152-n-m-v)+2200*v+10384*J-1+8800*z+6262*n+12004*b+
   2200*(4194300+t)<=24405000000 /\
  (820250000*n+5000000000000+2580250000*J<=
    331056028000000-1100000000*t-3050000000*n-1420000000*m+1329750000*v+
    7000000*(n+m+v)+8000000000*b+9500000000*z+8400000000*i+1100000000*u+8100000000*(2560+n+J) ->
  9138*1476421+392*(2097152-n-m-v)+2200*v+10384*J-1+8800*z+6262*n+12004*b+
   2200*(4194300+t)+5000*(n+m+v)<=24629000000) /\
  (820250000*n+5000000000000+2580250000*J<=
    331056028000000-1100000000*t-3050000000*n-1420000000*m+1329750000*v+
    7000000*(n+m+v)+8000000000*b+9500000000*z+8400000000*i+1100000000*u+8100000000*(2560+n+J) ->
  9138*1476421+392*(2097152-n-m-v)+2200*v+10384*J-1+8800*z+6262*n+12004*b+
   2200*(4194300+t)+15130*(n+m+v)<=25687000000):=by
 refine⟨by linarith,by linarith,?_,?_,?_,?_,?_,?_⟩
 ·intro B bp capB hp
  linarith
 ·exact .inl (by linarith)
 ·apply or_iff_not_imp_left.mpr
  intro neg
  rcases piece81 with hx81|hx81<;>split_ifs at neg ⊢<;>linarith
 all_goals first | linarith | intro h;linarith
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2.uhr
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
open ubr jZ
namespace uhr
noncomputable section
set_option maxHeartbeats 2000000
variable {s:pX D}{t:K[X]}
section
open ubr.HE.Iu.NO.uez Ew.Ns
private theorem lhU(W e L l R O G d P Q R0 A B C x y z C0 E:ℕ)
  (mm:5242874<=W)
  (k:G+O+l=2097152)
  (a:A+4*e+5242874+L<=W)(b:B+2*e+3145724+L<=W)(c:C+1048574<=W)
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
  clear*-a c m0 m2 pb
  omega
 have hq:A+Q+10*e+L+12582900<=3*W+2:=by
  clear*-a b m1 m2 qb
  omega
 have hr0:A+R0+6*e+8388600<=3*W+2:=by
  clear*-a b c m0 m1 rb
  omega
 have hu:2*A+max (2*P) (Q+R0)+16*e+L+20971500<=6*W+4:=by
  clear*-hp hq hr0
  omega
 clear*-a b c h hr he k mm hu
 omega
private def btA(D:kA)(i j:Fin 3):=D.gj i*Mi D j+D.gj j*Mi D i
private theorem frl(D:kA)(i j:Fin 3):
  (btA D i j).natDegree<=max ((D.gj i).natDegree+(Mi D j).natDegree)
   ((D.gj j).natDegree+(Mi D i).natDegree):=
 (natDegree_add_le _ _).trans (max_le_max natDegree_mul_le natDegree_mul_le)
private theorem frj(s:pX D)(i j:Fin 3)(z:K[X])
  (h:z^2=(D.gj i*D.gj j).derivative):z^2*s.R=delta s*btA D i j:=by
 have g:(D.gj i*s.R).derivative=delta s*Mi D i:=uk2 s i
 have t:(D.gj j*s.R).derivative=delta s*Mi D j:=uk2 s j
 rw[h,derivative_mul]
 rw[derivative_mul] at g t
 unfold btA
 linear_combination D.gj j*g+D.gj i*t-D.gj i*D.gj j*s.R.derivative*CharTwo.two_eq_zero (R:=K[X])
private theorem mj2(f:DF s):
  s.R.natDegree=0\/2*((delta s).natDegree+2*(ueL s).card+4*(off s).card+f.C0.natDegree)+
   2*s.R.natDegree<=2*(delta s).natDegree+
    max (2*(btA D 2 0).natDegree) ((btA D 2 1).natDegree+(btA D 1 0).natDegree):=by
 by_cases z:s.R=0
 ·exact .inl (by rw[z,natDegree_zero])
 right
 have id:(f.p^2+f.q*f.r)^2*s.R^2=(delta s)^2*((btA D 2 0)^2+btA D 2 1*btA D 1 0):=by
  rw[add_pow_char _ _ 2,mul_pow,add_mul,mul_add,
   show (f.p^2)^2*s.R^2=(f.p^2*s.R)^2 from (mul_pow _ _ _).symm,
   show f.q^2*f.r^2*s.R^2=(f.q^2*s.R)*(f.r^2*s.R) by ring,
   frj s 2 0 _ f.p2,frj s 2 1 _ f.q2,frj s 1 0 _ f.r2]
  ring
 rw[f.ck] at id
 have m:=(congrArg natDegree id).le.trans
  ((natDegree_mul_le).trans (Nat.add_le_add (le_refl _)
   ((natDegree_add_le _ _).trans (max_le_max le_rfl natDegree_mul_le))))
 have t:=mul_ne_zero (uiH s) (pow_ne_zero 2 (Ox (ueL s)))
 have o:=mul_ne_zero t (pow_ne_zero 4 (Ox (off s)))
 rw[natDegree_mul (pow_ne_zero _ (mul_ne_zero o f.cn)) (pow_ne_zero _ z),
  natDegree_pow,natDegree_mul o f.cn,natDegree_mul t (pow_ne_zero _ (Ox _)),
  natDegree_mul (uiH s) (pow_ne_zero _ (Ox _))] at m
 simp only[natDegree_pow,ada] at m
 exact m
theorem hQh(f:DF s){ix:ℕ}(H:uj3 D ix)(M:uro D ix):
  (f.E.natDegree:ℤ)+2*f.C0.natDegree+18*ix+2*uhK D ix <=
   7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1):=by
 have n:f.p^2+f.q*f.r≠0:=by
  rw[f.ck]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (uiH s)
   (pow_ne_zero _ (Ox _))) (pow_ne_zero _ (Ox _))) f.cn
 have h:=ftK s H n f.p2 f.q2 f.r2
 rw[f.ck,natDegree_mul (mul_ne_zero (mul_ne_zero (uiH s)
  (pow_ne_zero _ (Ox _))) (pow_ne_zero _ (Ox _))) f.cn,
  natDegree_mul (mul_ne_zero (uiH s) (pow_ne_zero _ (Ox _)))
  (pow_ne_zero _ (Ox _)),natDegree_mul (uiH s)
  (pow_ne_zero _ (Ox _)),natDegree_pow,natDegree_pow,ada,ada] at h
 have ls:=bPM s
 rw[awS] at ls
 let J:=jF*(D.gj 1*s.R^2+D.gj 0*(delta s)^2)
 have dj:J.natDegree<=2097152+max ((D.gj 1).natDegree+2*s.R.natDegree)
   ((D.gj 0).natDegree+2*(delta s).natDegree):=by
  refine natDegree_mul_le.trans ?_
  rw[UZ]
  apply Nat.add_le_add_left
  apply(natDegree_add_le _ _).trans
  apply max_le_max
  ·exact natDegree_mul_le.trans (by rw[natDegree_pow])
  exact natDegree_mul_le.trans (by rw[natDegree_pow])
 have od:=ccd (D.gj 2) f.κ J (D.gj 2).natDegree J.natDegree le_rfl f.kd le_rfl
 change (atw s f.κ).natDegree<=_ at od
 rw[f.oe,natDegree_mul (pow_ne_zero _ (Ox _)) f.en,natDegree_pow,ada] at od
 have wh:=D.hWF_lo
 have ha:=H.1
 have hb:=H.2.1
 let L:=uhK D ix
 have ea:(D.gj 2).natDegree+4*ix+5242874+L<=D.W_F:=by clear*-ha;unfold L uhK;omega
 have eb:(D.gj 1).natDegree+2*ix+3145724+L<=D.W_F:=by clear*-hb;unfold L uhK;omega
 have ec:=(u07 H 0).1
 have h0:=uvy D 0
 simp only[wY,Fin.val_zero,Nat.mul_zero,Nat.zero_mul,add_zero] at ec wh h h0
 have v:=lhU D.W_F ix L (D.n0+D.n1) s.R.natDegree
  (off s).card (ueL s).card (delta s).natDegree
  (btA D 2 0).natDegree (btA D 2 1).natDegree (btA D 1 0).natDegree
  (D.gj 2).natDegree (D.gj 1).natDegree (D.gj 0).natDegree
  (Mi D 0).natDegree (Mi D 1).natDegree (Mi D 2).natDegree
  f.C0.natDegree f.E.natDegree
  (by clear*-wh;omega) (by clear*-ls;omega) ea eb (by clear*-ec;omega) h0 M.1 M.2
  (frl D 2 0) (frl D 2 1) (frl D 1 0) (by clear*-h;omega) (mj2 f) (by clear*-od dj;omega)
 clear*-v
 unfold cost wY
 unfold L at v
 omega
end
section
open Ew.Ns ubr.HE.Iu.NO.uez
open ucl
open Ef (HV)
open ueX.UG (erF)
theorem l0k(t n m v e b u z i a J τ c:ℤ)(cold78:t<=275000)
  (width:1000*t+1278*(2*n+m)<=319555000+1210*v)(ct:n+m+v<=122083)
  (pn:0<=n)(pm:0<=m)(pv:0<=v)
  (hn:0<=e)(hb:0<=b)(hu:0<=u)(hz:0<=z)(hi:0<=i)(ha:0<=a)
  (jp:0<=J)(jn:J<=m)(jt:J<=z)
  (EV:2097163+11*v<=7*t+8*(n+m))
  (small:1000*t+1300*(2*n+m)<=320796000+1197*v)
  (cap:12*b+7*u+18*z+18*i+2*a+11*v+5*J<=7*t-2097166+8*(n+m))
  (de:τ+4*z+4*i+a<=t)(ec:e<=c)
  (mp:1000000*t+2350477*n+1175133*m-1103560*v-85519*τ<292512000000)
  (bonus:1000000*t+2434298*n+1217079*m-1122903*v-74742*τ<297478000000)
  (tail:1000000*t+2416768*n+1208279*m-1107703*v-74453*τ+33295*(c-v)<297493000000):
  n+m+v<=122083/\3*(b+z+i)+2*(n+z)<=31724/\100*b+150*z<=1164500/\n+z<=14125:=by
 refine⟨?_,?_,?_,?_⟩<;>linarith
theorem uks(cold:cost D<=275000)(piece81:cost D<=272500\/10000<=D.n3)(unpaid:ui1 s)(tp:uh7 D t)
  (r U:K[X])(i:ℕ)(jG:Df D t<=(EuclideanDomain.gcd t (D.gj 0)).natDegree)
  (H:uj3 D i)
  (cap:12*(r.natDegree:ℤ)+7*U.natDegree+18*t.natDegree+18*i+2*uhK D i+11*D.n3+
   5*(Df D t:ℤ)+5*((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ)<=7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1)):
  D.n0+D.n1+D.n3<=122083 /\
  3*(r.natDegree+t.natDegree+i)+2*(D.n0+t.natDegree)<=31724 /\
  (100*r.natDegree+150*t.natDegree<=1164500/\t.natDegree<=6755)/\D.n0+t.natDegree<=14125 /\
  (∀Di gap:ℕ,Di<=D.n0->
   ¬ME.UM.uij D r t U i (2560+Di+Df D t) gap (ME.UM.aCC D)->
   bO9 D t r.natDegree i (decide (r.natDegree+D.n0<=32))):=by
 have fresh81_l71:=unpaid.che.2
 unfold cost wY at fresh81_l71
 have mp:=unpaid.a4H
 have ct:=unpaid.bRU.2.1
 obtain⟨fr,_,jR,high,short,_,wd,tail,ra,rb,_,_,_,bSO,_⟩:=unpaid
 unfold cost wY at wd mp
 have bonus:1000000*((D.W_F:ℤ)-5242874)+2434298*(D.n0:ℤ)+
   1217079*(D.n1:ℤ)-1122903*(D.n3:ℤ)-74742*((denominator (D.gj 2)).natDegree:ℤ)<297478000000:=by
  by_contra! paid
  apply jR
  unfold ujH
  iterate 9 right
  left
  right
  left
  omega
 have en:=f9m D
 rw[eBz] at en
 have lo:=D.hWF_lo
 have jn:=unK D t
 have jt:=ulf D tp.tn
 unfold cost at high short cap cold piece81
 rw[show wY=1048575 from rfl] at high short lo cap cold piece81
 have hi:2097163+11*(D.n3:ℤ)<=7*((D.W_F:ℤ)-5242874)+8*((D.n0:ℤ)+D.n1):=by clear*-high lo;lia
 have sh:1000*((D.W_F:ℤ)-5242874)+1300*(2*(D.n0:ℤ)+D.n1)<=320796000+1197*(D.n3:ℤ):=by clear*-short lo;lia
 have cp:12*(r.natDegree:ℤ)+7*U.natDegree+18*t.natDegree+18*i+2*uhK D i+11*D.n3+
   5*(Df D t:ℤ)<=7*((D.W_F:ℤ)-5242874)-2097166+8*((D.n0:ℤ)+D.n1):=by clear*-cap lo jG;lia
 obtain⟨_,_,a0,_,e0,_⟩:=tp.att
 have ht:=ubr.HE.Iu.u7o (D:=D) (T₀:=t) ⟨a0,e0⟩
 have rt:=H.1
 obtain⟨_,rm,sm,few⟩:=l0k ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 (HV D) r.natDegree U.natDegree t.natDegree i (uhK D i) (Df D t) (denominator (D.gj 2)).natDegree (ac7 D).card (by clear*-cold lo;lia)
  (by clear*-wd lo;omega) (by clear*-ct;omega)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast jn) (by exact_mod_cast jt)
  hi sh cp
  (by clear*-ht rt;unfold uhK;lia) (by exact_mod_cast en) (by clear*-mp lo;lia) bonus (by clear*-tail;omega)
 obtain⟨ne73,zt,ma,tl,ps,eff,mid,blend⟩:=jc4 ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 (HV D) r.natDegree U.natDegree t.natDegree i (uhK D i) (Df D t) (by clear*-cold lo;lia) (by clear*-piece81 lo;omega)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast jn) (by exact_mod_cast jt)
  (by clear*-wd lo;lia) hi sh cp (denominator (D.gj 2)).natDegree (ac7 D).card
  (by clear*-ht rt;unfold uhK;lia) (by exact_mod_cast en) (by clear*-mp lo;lia) (by clear*-fresh81_l71 lo;lia) bonus ra rb bSO (by clear*-tail;omega)
 refine⟨by clear*-ct;omega,by clear*-rm;lia,by clear*-sm zt;lia,by clear*-few;lia,?_⟩
 intro Di gap hl unpaid65
 have pass65:820250000*(D.n0:ℤ)+5000000000000+2580250000*Df D t <=
    331056028000000-1100000000*((D.W_F:ℤ)-5242874)-3050000000*D.n0-1420000000*D.n1+1329750000*D.n3+
    7000000*((D.n0:ℤ)+D.n1+D.n3)+8000000000*r.natDegree+9500000000*t.natDegree+
    8400000000*i+1100000000*U.natDegree+8100000000*(2560+(D.n0:ℤ)+Df D t):=by
  unfold ME.UM.uij at unpaid65
  have nb:(0:ℤ)<=ME.UM.aOK D r t U i:=by unfold ME.UM.aOK;split;exact le_rfl;exact le_max_left _ _
  clear*-unpaid65 hl nb
  unfold ME.UM.aCC at unpaid65
  split at unpaid65<;>lia
 specialize mid pass65
 specialize blend pass65
 refine⟨?_,by clear*-lo tl;lia,by clear*-lo ps;split_ifs at ps ⊢<;>simp_all only [decide_eq_true_eq]<;>omega,by clear*-ct ne73;omega,by clear*-lo eff;lia,
  by clear*-lo mid;lia,by clear*-lo blend;lia⟩
 intro B o d β pass capB
 have h:=pass.fwH tp.tn
 specialize ma B (Int.natCast_nonneg _) (by exact_mod_cast capB) (by clear*-lo h;lia)
 exact_mod_cast ma
end
end
end uhr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitFlexActive60
