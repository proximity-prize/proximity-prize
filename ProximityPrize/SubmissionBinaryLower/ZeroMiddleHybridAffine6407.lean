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

def sourceMoments (_tag : Bool) : Fin 8→ℕ := ![68283728,938713476656,3505999940,984311389570088400,17227896805675565917280,96007587330639423970,91560064456640,4839155940740]
def cofactorMoments (_tag : Bool) : Fin 8→ℕ := ![68247954,938051062650,3502191140,983616798887230104,17212739593618325453310,95886762535691494570,91444836833000,4832147749660]
def primaryCoeff (_tag : Bool) (c : Fin 6) : ℤ×ℤ×ℤ :=
  (![(52891140, 171397789460, -415837269640),(96105600, 171354575000, -816420472780),(103117104, 186726433262, -902429740560),(167825461, 221192722879, -1610408553998),(158062621, 203850341539, -1471653392798),(216989403, 221143558937, -2118778522532)]) c
def regularUnits (_tag : Bool) : Fin 6→ℤ := ![0,0,0,10125000,0,0]
def tailColumns (_tag : Bool) : Fin 6→ℤ := ![0,0,4567848,0,2764440,0]
def tailSpectral (_tag : Bool) : Fin 6→ℤ := ![0,0,33277384464,0,82533810240,0]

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

def cornerRows (_tag : Bool) (q : ℕ) (c : Fin 3) : Fin 8→ℤ :=
  (if q=1 then ![![(-367459055216044244264172),66813808641945534,(-3728717487140860),169216101323962036,84602990156083996,(-76436951832501396),8310821359328040,1702921990580044],![(-367458613416050902347818),66813801748902180,(-3729071208446000),169216915816868034,84603813378310914,(-76431297011385112),8298334589475360,1697892401723776],![(-367457869110622240877278),66813448027597040,(-3728363381146920),169217746744676034,84604644306118914,(-76431297011385112),8298611565411360,1697624658318976]] else ![![(-734918110056745018997870),133627617215643114,(-7457434970472920),338432202475077270,169205980225750110,(-152873903586924908),16621642710166560,3405843979420088],![(-734917226456758335165162),133627603429556406,(-7458142413083200),338433831460889266,169207626670203946,(-152862593944692340),16596669170461200,3395784801707552],![(-734915737845901012224082),133626895986946126,(-7456726758485040),338435493316505266,169209288525819946,(-152862593944692340),16597223122333200,3395249314897952]]) c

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

def lowerRoomSource (_tag : Bool) (a : Profile) : ℤ :=
  957142454-2760*a.tau-2160*a.n0-2160*a.n1-720*a.e2+696*a.e1

def lowerRoomCofactor (_tag : Bool) (a : Profile) : ℤ :=
  957142455-(a.wf-5242874)-2759*a.tau-2160*a.n0-2160*a.n1-720*a.e2+696*a.e1

def lowerMargin (_tag : Bool) (a : Profile) : ℤ :=
  -256885104767+1000000*(a.wf-5242874)+(-55813)*a.tau+2532651*a.n0+
    1266250*a.n1+(-1144030)*a.n3+124200*a.e2+25408*a.e1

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
