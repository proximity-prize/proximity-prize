import ProximityPrize.SubmissionBinaryLower.ZeroMiddleHybridDebt6407
import ProximityPrize.SubmissionBinaryLower.ZeroMiddleHybridReceipts6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
open B6407GradedShear B6401ContactKerD B6402LocalMoments B6402ExceptionalSystem
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 4500000

abbrev selectedPlan (tag : Bool) : Plan := if tag then plan16 else plan13

structure Profile where
  wf : ℤ
  tau : ℤ
  n0 : ℤ
  n1 : ℤ
  n3 : ℤ
  e2 : ℤ
  e1 : ℤ

def Profile.counts (a : Profile) : Fin 6→ℤ :=
  ![a.n0,a.n1-a.e1,a.e1,2097152-a.n0-a.n1-a.n3-a.e2,a.e2,a.n3]

def planWidth (tag : Bool) (n : Fin 6→ℤ) : ℤ :=
  let p := selectedPlan tag
  2*(p.base*1482269+∑ c,n c*classMiss p c+(p.b+p.boost)*n 5)-1

def momentFormula (M : Fin 8→ℕ) (W T q h tau a : ℤ) : ℤ :=
  (W+a)*((T+1)*M 0-q*M 1-h*M 2)-(T+1)*M 3+q*M 4+h*M 5-
    tau*((T+1)*M 2-q*M 6-h*M 7)

def sourceMoments (tag : Bool) : Fin 8→ℕ := if tag then ![4567739,15371584607,74762749,16118257583265855,68687089512385627935,497706198869708445,474650112539,28615552005] else ![2942825,9067580367,23638161,9508037317455983,37555050301281077481,146307876316181574,139530205803,6163701441]
def cofactorMoments (tag : Bool) : Fin 8→ℕ := if tag then ![4558714,15329816440,74470136,16074460533282994,68451355927581955570,495406839177747941,472457269952,28466319120] else ![2935100,9036439960,23502440,9475384268663940,37397229731343475780,145356936047420890,138623317560,6116560840]
def primaryCoeff (tag : Bool) (c : Fin 6) : ℤ×ℤ×ℤ :=
  (if tag then ![(2911875, 2675434995, -5777380975),(6016500, 2830772610, -12989900260),(6186466, 2930865159, -13514744388),(10300033, 3454611707, -24449444212),(11683948, 4113198857, -29562922257),(13527561, 3451384179, -32548699600)] else ![(2920581, 1737609315, -4960097609),(4814030, 1735715866, -8912547801),(5169372, 1888505658, -9864406240),(7721638, 2091227408, -15886237237),(8525563, 2381414633, -18423541222),(16414711, 4252469476, -45591881448)]) c
def regularUnits (tag : Bool) : Fin 6→ℤ := if tag then ![0,226380,0,616938,0,0] else ![0,0,0,375300,0,0]
def tailColumns (tag : Bool) : Fin 6→ℤ := if tag then ![0,0,319688,0,656257,0] else ![0,0,201924,0,312795,0]
def tailSpectral (tag : Bool) : Fin 6→ℤ := if tag then ![0,0,571269996,0,5450139702,0] else ![0,0,329992875,0,2269604610,0]

def debtFormula (tag : Bool) (q H : ℕ) (n : Fin 6→ℤ) : ℤ :=
  let p := selectedPlan tag
  let T : ℤ := q*p.seed
  ∑ c,(n c*((primaryCoeff tag c).1*(T+1)+(primaryCoeff tag c).2.1*H+(primaryCoeff tag c).2.2*q+
    regularUnits tag c*(T+(p.s:ℤ)*H+1)+tailColumns tag c*(T+1)+tailSpectral tag c*H))

def rawMargin (tag : Bool) (q H h : ℕ) (a : Profile) : ℤ :=
  let p := selectedPlan tag
  let W := planWidth tag a.counts
  let T : ℤ := q*p.seed
  momentFormula (sourceMoments tag) W T q h a.tau 1-
    momentFormula (cofactorMoments tag) (W-a.wf) (T-H) q h a.tau 2-2*debtFormula tag q H a.counts

def cornerHeight (q : ℕ) (c : Fin 3) : ℕ := ![5*q,106*q,106*q] c
def cornerSpectral (q : ℕ) (c : Fin 3) : ℕ := ![0,0,101*q] c

def cornerRows (tag : Bool) (q : ℕ) (c : Fin 3) : Fin 8→ℤ :=
  (if tag then if q=1 then ![![(-1641373879011161806578),298515138164224,(-19160141082546),742281037727394,371034738511084,(-341891577561824),44036789445482,5701985667722],![(-1641369115543283733222),298514677734110,(-19167662566282),742295264053306,371033251449906,(-341795590172028),43077729794978,5632662182784],![(-1641348165036342625880),298507156250374,(-19152590044897),742310572980240,371045309446410,(-341795590172028),43066203768908,5630652516700]] else ![![(-3282747732957091556047),597030271769734,(-38320281872479),1484562064119546,742069471356186,(-683783149902468),88073578217682,11403971248292],![(-3282738206021335409335),597029350909506,(-38335324839951),1484590516771370,742066497233830,(-683591175122876),86155458916674,11265324278416],![(-3282696305007453194651),597014307942034,(-38305179797181),1484621134625238,742090613226838,(-683591175122876),86132406864534,11261304946248]] else if q=1 then ![![(-1235817789730349855550),224657359491640,(-10387936702798),579564302202988,289705175172404,(-259849833813872),46126564215840,8109592665880],![(-1235806804455405988622),224657063046540,(-10390310449238),579568510144374,289709765590488,(-259738800487608),45729023764770,8058908892946],![(-1235800315026190158260),224654689300100,(-10385549248537),579573444959934,289714700406048,(-259762295692802),45725322653100,8056743057228]] else ![![(-2471635563315375460255),449314716048180,(-20775873269875),1159128596834262,579410346559992,(-519699664232848),92253127828770,16219185225742],![(-2471613592765487726399),449314123157980,(-20780620762755),1159137012717034,579419527396160,(-519477597580320),91458046926630,16117817679874],![(-2471600613907056065675),449309375665100,(-20771098361353),1159146882348154,579429397027280,(-519524587990708),91450644703290,16113486008438]]) c

def encodedMargin (tag : Bool) (q : ℕ) (c : Fin 3) (a : Profile) : ℤ :=
  let R := cornerRows tag q c
  R 0+R 1*a.wf+R 2*a.tau+R 3*a.n0+R 4*a.n1+R 5*a.n3+R 6*a.e2+R 7*a.e1

def EncodedPass (tag : Bool) (a : Profile) : Prop :=
  let p := selectedPlan tag
  let W := planWidth tag a.counts
  1048575*((p.J:ℤ)+p.s)+a.tau*p.s≤W ∧
  1048575*((p.J:ℤ)+p.s-5)+a.tau*(p.s-1)≤W-a.wf ∧
  ∀ q : ℕ,q=1 ∨ q=2 → ∀ c : Fin 3, 0<encodedMargin tag q c a

theorem corner_eq (tag : Bool) (q : ℕ) (hq : q=1 ∨ q=2) (c : Fin 3) (a : Profile) :
    rawMargin tag q (cornerHeight q c) (cornerSpectral q c) a=encodedMargin tag q c a := by
  rcases hq with rfl|rfl <;> cases tag <;> fin_cases c <;>
    norm_num [rawMargin,encodedMargin,cornerRows,cornerHeight,cornerSpectral,selectedPlan,plan13,plan16,
      planWidth,Profile.counts,Plan.base,momentFormula,sourceMoments,cofactorMoments,debtFormula,
      primaryCoeff,classMiss,regularUnits,tailColumns,tailSpectral,Fin.sum_univ_succ] <;> ring

private theorem moments_line (M : Fin 8→ℕ) (q H h W T tau a k : ℤ) :
    101*q*momentFormula M W (T-k*H) q h tau a =
      (106*q-H)*momentFormula M W (T-k*(5*q)) q 0 tau a+
      (H-5*q-h)*momentFormula M W (T-k*(106*q)) q 0 tau a+
      h*momentFormula M W (T-k*(106*q)) q (101*q) tau a := by
  unfold momentFormula
  ring

theorem raw_positive (tag : Bool) (q H h : ℕ) (hq : q=1 ∨ q=2) (hi : H≤106*q) (room : h+5*q≤H)
    (a : Profile) (pass : EncodedPass tag a) : 0<rawMargin tag q H h a := by
  have positive (c : Fin 3) : 0<rawMargin tag q (cornerHeight q c) (cornerSpectral q c) a :=
    (corner_eq tag q hq c a).symm ▸ pass.2.2 q hq c
  have p₀ : 0<rawMargin tag q (5*q) 0 a := positive 0
  have p₁ : 0<rawMargin tag q (106*q) 0 a := positive 1
  have p₂ : 0<rawMargin tag q (106*q) (101*q) a := positive 2
  have debtLine : 101*(q:ℤ)*debtFormula tag q H a.counts =
      (106*(q:ℤ)-H)*debtFormula tag q (5*q) a.counts+
      ((H:ℤ)-5*q-h)*debtFormula tag q (106*q) a.counts+
      h*debtFormula tag q (106*q) a.counts := by
    unfold debtFormula
    push_cast
    simp only [Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c _
    ring
  have eq : 101*(q:ℤ)*rawMargin tag q H h a =
      (106*(q:ℤ)-H)*rawMargin tag q (5*q) 0 a +
      ((H:ℤ)-5*q-h)*rawMargin tag q (106*q) 0 a +
      h*rawMargin tag q (106*q) (101*q) a := by
    unfold rawMargin
    push_cast
    have lhs := moments_line (sourceMoments tag) q H h (planWidth tag a.counts)
      (q*(selectedPlan tag).seed) a.tau 1 0
    have rhs := moments_line (cofactorMoments tag) q H h (planWidth tag a.counts-a.wf)
      (q*(selectedPlan tag).seed) a.tau 2 1
    simp only [zero_mul,sub_zero,one_mul] at lhs rhs
    linear_combination lhs-rhs-2*debtLine
  have qp : 0<q := by omega
  have z₀ : 0≤106*(q:ℤ)-H := by omega
  have z₁ : 0≤(H:ℤ)-5*q-h := by omega
  have z₂ : 0≤(h:ℤ) := by omega
  by_contra! bad
  have left := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0≤101*(q:ℤ)) bad
  rcases (show 0<106*(q:ℤ)-H ∨ 0<(H:ℤ)-5*q-h ∨ 0<(h:ℤ) by omega) with e|e|e
  · have a := mul_pos e p₀
    have b := mul_nonneg z₁ p₁.le
    have c := mul_nonneg z₂ p₂.le
    omega
  · have a := mul_nonneg z₀ p₀.le
    have b := mul_pos e p₁
    have c := mul_nonneg z₂ p₂.le
    omega
  · have a := mul_nonneg z₀ p₀.le
    have b := mul_nonneg z₁ p₁.le
    have c := mul_pos e p₂
    omega

def lowerRoomSource (tag : Bool) (a : Profile) : ℤ :=
  if tag then 91173820-765*a.tau-518*a.n0-408*a.n1+390*a.e2+68*a.e1
  else 70803396-521*a.tau-360*a.n0-360*a.n1+1714*a.n3+270*a.e2+158*a.e1

def lowerRoomCofactor (tag : Bool) (a : Profile) : ℤ :=
  if tag then 91173821-(a.wf-5242874)-764*a.tau-518*a.n0-408*a.n1+390*a.e2+68*a.e1
  else 70803397-(a.wf-5242874)-520*a.tau-360*a.n0-360*a.n1+1714*a.n3+270*a.e2+158*a.e1

def lowerMargin (tag : Bool) (a : Profile) : ℤ :=
  if tag then -219525939550+858703*(a.wf-5242874)-55139*a.tau+2135290*a.n0+
    1067336*a.n1-983507*a.n3+123886*a.e2+16197*a.e1
  else -167077688601+647513*(a.wf-5242874)-29948*a.tau+1670456*a.n0+
    835006*a.n1-748956*a.n3+131792*a.e2+23221*a.e1

/-- The exact two room tests and conservative margin used in the new
corrected zero-middle arithmetic. -/
def LowerPass (tag : Bool) (a : Profile) : Prop :=
  0≤lowerRoomSource tag a ∧ 0≤lowerRoomCofactor tag a ∧ 0<lowerMargin tag a

theorem encoded_of_lower (tag : Bool) (a : Profile)
    (wt : 5242874≤a.wf) (tau : 0≤a.tau) (n₀ : 0≤a.n0) (n₁ : 0≤a.n1)
    (n₃ : 0≤a.n3) (e₂ : 0≤a.e2) (e₁ : 0≤a.e1)
    (pass : LowerPass tag a) : EncodedPass tag a := by
  rcases pass with ⟨sr,cr,pos⟩
  refine ⟨?_,?_,?_⟩
  · cases tag <;> norm_num [lowerRoomSource] at sr <;>
      norm_num [selectedPlan,plan13,plan16,planWidth,Profile.counts,Plan.base,classMiss,Fin.sum_univ_succ] <;>
      linarith only [sr]
  · cases tag <;> norm_num [lowerRoomCofactor] at cr <;>
      norm_num [selectedPlan,plan13,plan16,planWidth,Profile.counts,Plan.base,classMiss,Fin.sum_univ_succ] <;>
      linarith only [cr]
  · intro q hq c
    rcases hq with rfl|rfl <;> cases tag <;> fin_cases c <;>
      norm_num [encodedMargin,cornerRows,lowerMargin] at pos ⊢ <;>
      linarith only [wt,tau,n₀,n₁,n₃,e₂,e₁,pos]

end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
