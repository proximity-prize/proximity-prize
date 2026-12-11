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
  2*(p.base*1482028+∑ c,n c*classMiss p c+(p.b+p.boost)*n 5)-1

def momentFormula (M : Fin 8→ℕ) (W T q h tau a : ℤ) : ℤ :=
  (W+a)*((T+1)*M 0-q*M 1-h*M 2)-(T+1)*M 3+q*M 4+h*M 5-
    tau*((T+1)*M 2-q*M 6-h*M 7)

def sourceMoments (tag : Bool) : Fin 8→ℕ :=
  if tag then ![52972278,536993223006,4872056420,563077587249449250,7120725516102648634140,95713070066063814210,91279194449520,7504184307620]
  else ![108098283,1565452314006,14202174800,1641493922369639250,29654560045443135683100,398574384133951556300,380110560522000,31248338734800]

def cofactorMoments (tag : Bool) : Fin 8→ℕ :=
  if tag then ![52942764,536561675300,4867313220,562625077185545864,7113279823867221056780,95596921581148289610,91168426503000,7494444937980]
  else ![108056120,1564571579680,14192494800,1640570406520529920,29632851429563286935480,398235752994739258500,379787616353200,31219944065200]

def primaryCoeff (tag : Bool) (c : Fin 6) : ℤ×ℤ×ℤ :=
  (if tag then ![(20608770, 81285700405, -135631461420),(51650900, 81254658275, -343504239190),(51650900, 81254658275, -343504239190),(108925181, 122513643139, -836972208798),(82686871, 81223622304, -551305461698),(147284203, 122475284117, -1138552422412)]
   else ![(42056100, 236979985650, -395415502600),(105410000, 236916631750, -1001515258700),(105410000, 236916631750, -1001515258700),(222303401, 357247034199, -2440365727998),(168755101, 236853286649, -1607468968998),(300598003, 357168739597, -3319835508592)]) c

def regularUnits (tag : Bool) : Fin 6→ℤ :=
  if tag then ![0,0,0,8883350,0,0]
  else ![0,0,0,18128800,0,0]

def tailColumns (_tag : Bool) : Fin 6→ℤ := ![0,0,0,0,0,0]
def tailSpectral (_tag : Bool) : Fin 6→ℤ := ![0,0,0,0,0,0]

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

def cornerHeight (q : ℕ) (c : Fin 3) : ℕ := ![5*q,40*q,40*q] c
def cornerSpectral (q : ℕ) (c : Fin 3) : ℕ := ![0,0,35*q] c

def cornerRows (tag : Bool) (q : ℕ) (c : Fin 3) : Fin 8→ℤ :=
  (if tag then
    (if q=1 then ![![(-247398444844621519379742),45000812626553644,(-4031633573362780),105532452093917466,52761247087810046,(-50107765307753896),512238542830,0],![(-247398978893534978828402),45000810773556904,(-4031803929325480),105532843167927646,52761640334769326,(-50105847372362356),907658020080,0],![(-247398601219203144944702),45000640417594204,(-4031463051388080),105533238276487646,52762035443329326,(-50105847372362356),1302766580080,0]] else ![![(-494796889398184522565590),90001625200164524,(-8063267141982360),211064904063678730,105522494113548150,(-100215530556556448),1024477085660,0],![(-494797957496011441462910),90001621494171044,(-8063607853907760),211065686211699090,105523280607466710,(-100211694685773368),1815316040160,0],![(-494797202147347773695510),90001280782245644,(-8062926098032960),211066476428819090,105524070824586710,(-100211694685773368),2605533160160,0]])
   else
    (if q=1 then ![![(-891065466328585939320142),162082614996195840,(-14519748027985200),380096071233301096,190035583939644496,(-180494848730624396),1493353825900,0],![(-891067030973209333070502),162082611214231640,(-14520244765303200),380097214918819526,190036732059935926,(-180489259579602256),2645908274400,0],![(-891065929678206245329502),162082114476913640,(-14519250951867200),380098366838819526,190037883979935926,(-180489259579602256),3797828274400,0]] else ![![(-1782130932063125719292530),324165229884335560,(-29039496046290400),760192142213204190,380071167752598790,(-360989697340917188),2986707651800,0],![(-1782134061352372506793250),324165222320407160,(-29040489520926400),760194429584241050,380073463993181650,(-360978519038872908),5291816548800,0],![(-1782131858762366331311250),324164228845771160,(-29038501894054400),760196733424241050,380075767833181650,(-360978519038872908),7595656548800,0]])) c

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
    35*q*momentFormula M W (T-k*H) q h tau a =
      (40*q-H)*momentFormula M W (T-k*(5*q)) q 0 tau a+
      (H-5*q-h)*momentFormula M W (T-k*(40*q)) q 0 tau a+
      h*momentFormula M W (T-k*(40*q)) q (35*q) tau a := by
  unfold momentFormula
  ring

theorem raw_positive (tag : Bool) (q H h : ℕ) (hq : q=1 ∨ q=2) (hi : H≤40*q) (room : h+5*q≤H)
    (a : Profile) (pass : EncodedPass tag a) : 0<rawMargin tag q H h a := by
  have positive (c : Fin 3) : 0<rawMargin tag q (cornerHeight q c) (cornerSpectral q c) a :=
    (corner_eq tag q hq c a).symm ▸ pass.2.2 q hq c
  have p₀ : 0<rawMargin tag q (5*q) 0 a := positive 0
  have p₁ : 0<rawMargin tag q (40*q) 0 a := positive 1
  have p₂ : 0<rawMargin tag q (40*q) (35*q) a := positive 2
  have debtLine : 35*(q:ℤ)*debtFormula tag q H a.counts =
      (40*(q:ℤ)-H)*debtFormula tag q (5*q) a.counts+
      ((H:ℤ)-5*q-h)*debtFormula tag q (40*q) a.counts+
      h*debtFormula tag q (40*q) a.counts := by
    unfold debtFormula
    push_cast
    simp only [Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c _
    ring
  have eq : 35*(q:ℤ)*rawMargin tag q H h a =
      (40*(q:ℤ)-H)*rawMargin tag q (5*q) 0 a +
      ((H:ℤ)-5*q-h)*rawMargin tag q (40*q) 0 a +
      h*rawMargin tag q (40*q) (35*q) a := by
    unfold rawMargin
    push_cast
    have lhs := moments_line (sourceMoments tag) q H h (planWidth tag a.counts)
      (q*(selectedPlan tag).seed) a.tau 1 0
    have rhs := moments_line (cofactorMoments tag) q H h (planWidth tag a.counts-a.wf)
      (q*(selectedPlan tag).seed) a.tau 2 1
    simp only [zero_mul,sub_zero,one_mul] at lhs rhs
    linear_combination lhs-rhs-2*debtLine
  have qp : 0<q := by omega
  have z₀ : 0≤40*(q:ℤ)-H := by omega
  have z₁ : 0≤(H:ℤ)-5*q-h := by omega
  have z₂ : 0≤(h:ℤ) := by omega
  by_contra! bad
  have left := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0≤35*(q:ℤ)) bad
  rcases (show 0<40*(q:ℤ)-H ∨ 0<(H:ℤ)-5*q-h ∨ 0<(h:ℤ) by omega) with e|e|e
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
  if tag then 952528994+(-3080)*a.tau+(-2380)*a.n0+(-2380)*a.n1+(-2380)*a.e2
  else 1361055299+(-4400)*a.tau+(-3400)*a.n0+(-3400)*a.n1+(-3400)*a.e2

def lowerRoomCofactor (tag : Bool) (a : Profile) : ℤ :=
  if tag then 952528995+(-1)*(a.wf-5242874)+(-3079)*a.tau+(-2380)*a.n0+(-2380)*a.n1+(-2380)*a.e2
  else 1361055300+(-1)*(a.wf-5242874)+(-4399)*a.tau+(-3400)*a.n0+(-3400)*a.n1+(-3400)*a.e2

def lowerMargin (tag : Bool) (a : Profile) : ℤ :=
  if tag then (-254794453680)+(1000000)*(a.wf-5242874)+(-89595)*a.tau+(2345123)*a.n0+(1172450)*a.n1+(-1113486)*a.n3+(11)*a.e2+(0)*a.e1
  else (-254746342343)+(1000000)*(a.wf-5242874)+(-89586)*a.tau+(2345076)*a.n0+(1172461)*a.n1+(-1113598)*a.n3+(9)*a.e2+(0)*a.e1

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
