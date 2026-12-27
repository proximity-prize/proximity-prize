-- PrimeWindow
import ProximityPrize.SubmissionLower.Test963JointRows
set_option autoImplicit false

section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
open Layers Finset

structure SlopeBand where
  hi : ℕ
  cut : ℕ
  before : ℕ
  far : ℕ

variable {h k c z d f κ n m A L p : ℕ} {B : SlopeBand} {σ : ℚ}

def SlopeBand.test (B : SlopeBand) (L A h k z d f κ n p : ℕ) :=
  0 < B.before ∧ 0 < B.far ∧
  B.before*f*1000 + d*B.hi ≤ k*f*1000 ∧
  (p=0 ∨ (B.before+κ)*f*1000 ≤ k*f*1000+B.cut*p*d) ∧
  B.before*f+B.cut*d ≤ B.far*f ∧
  A*normI h*d*(1000+p) + (1000+p)*powerI z B.before n 4*f <
    L*normI h*d*(1000+p) + p*powerI z B.far n 4*f

instance openingSlopeDecision : Decidable (B.test L A h k z d f κ n p) := by
  unfold SlopeBand.test
  infer_instance

theorem SlopeBand.sound (ht : B.test L A h k z d f κ n p)
    (hh : 0 < h) (hd : 0 < d) (hf : 0 < f)
    {J : Type} {S : Finset J} {w : J → ℕ}
    (hs : S.Nonempty) (hw : ∀ x ∈ S, 1 ≤ w x ∧ w x ≤ m)
    (hb : ((d:ℚ)/f)*(∑ x ∈ S,((w x:ℚ)-1)*w x) ≤ S.card*κ)
    (hl : (p:ℚ)/1000 ≤ meanExtra S w) (hr : meanExtra S w ≤ (B.hi:ℚ)/1000) (c : ℕ) :
    (A:ℚ)+meanBill h k c z ((d:ℚ)/f) n S w < L := by
  obtain ⟨hu,hv,h₁,h₂,h₃,h₄⟩ := ht
  have hf' : (0:ℚ) < f := by positivity
  have hd' : (0:ℚ) < d := by positivity
  have hr' : 0 < (d:ℚ)/f := by positivity
  have h₁' : (B.before:ℚ)+d/(f:ℚ)*meanExtra S w ≤ k := by
    refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hr hr'.le)) ?_
    have hi : (B.before:ℚ)*f*1000 + d*B.hi ≤ (k:ℚ)*f*1000 := by exact_mod_cast h₁
    field_simp
    linarith only [hi]
  have h₂' : (p:ℚ)/1000 = 0 ∨ (B.before:ℚ)+κ ≤ k+B.cut*((p:ℚ)/1000)*((d:ℚ)/f) := by
    rcases h₂ with eq|ineq
    · left;simp [eq]
    right
    have hi : ((B.before:ℚ)+κ)*f*1000 ≤ (k:ℚ)*f*1000+B.cut*(p:ℚ)*d := by exact_mod_cast ineq
    field_simp
    linarith only [hi]
  have h₃' : (B.before:ℚ) + B.cut*((d:ℚ)/f) ≤ B.far := by
    have hi : (B.before:ℚ)*f+B.cut*(d:ℚ) ≤ B.far*(f:ℚ) := by exact_mod_cast h₃
    field_simp
    linarith only [hi]
  have he := mean_cost hs hw hr' (Nat.cast_nonneg c) (by positivity : 0 ≤ (p:ℚ)/1000)
    hb h₁' hl h₂' h₃' z n h
  refine lt_of_le_of_lt (add_le_add le_rfl he) ?_
  rw [gross_score hu,gross_score hv]
  have h₄' : (A:ℚ)*normI h*d*(1000+p) + (1000+(p:ℚ))*powerI z B.before n 4*f <
      (L:ℚ)*normI h*d*(1000+p) + (p:ℚ)*powerI z B.far n 4*f := by exact_mod_cast h₄
  have hn : (0:ℚ) < normI h := by unfold normI;positivity
  field_simp
  linarith only [h₄']

def scanSlope (L A h k z d f κ n : ℕ) : ℕ → List SlopeBand → Bool
  | p, [] => decide (6000*d+1000*κ*f ≤ 6*d*p)
  | p, B::bs => decide (B.test L A h k z d f κ n p) && scanSlope L A h k z d f κ n B.hi bs

theorem scanSlope.sound {bs : List SlopeBand} (ht : scanSlope L A h k z d f κ n p bs)
    (hh : 0 < h) (hd : 0 < d) (hf : 0 < f)
    {J : Type} {S : Finset J} {w : J → ℕ}
    (hs : S.Nonempty) (hw : ∀ x ∈ S, 1 ≤ w x ∧ w x ≤ m)
    (hb : ((d:ℚ)/f)*(∑ x ∈ S,((w x:ℚ)-1)*w x) ≤ S.card*κ)
    (hl : (p:ℚ)/1000 ≤ meanExtra S w) (c : ℕ) (hp : p = 0 ∨ (p:ℚ)/1000 < meanExtra S w) :
    (A:ℚ)+meanBill h k c z ((d:ℚ)/f) n S w < L := by
  induction bs generalizing p with
  | nil =>
    simp only [scanSlope,decide_eq_true_eq] at ht
    have hi : (6000:ℚ)*d+1000*κ*f ≤ 6*(d:ℚ)*p := by exact_mod_cast ht
    have hr := (mean_bounds hs hw (by positivity) hb).2
    have hf' : (0:ℚ) < f := by positivity
    field_simp at hr
    rcases hp with hp|hp
    · subst p
      rw [Nat.cast_zero,mul_zero] at hi
      exact False.elim ((not_le.mpr (by positivity)) hi)
    have hw' := mul_lt_mul_of_pos_left hp (show (0:ℚ) < d by positivity)
    linarith only [hr,hi,hw']
  | cons B bs ih =>
    simp only [scanSlope,Bool.and_eq_true,decide_eq_true_eq] at ht
    rcases le_or_gt (meanExtra S w) ((B.hi:ℚ)/1000) with he|he
    · exact SlopeBand.sound ht.1 hh hd hf hs hw hb hl he c
    exact ih ht.2 he.le (Or.inr he)

theorem scanSlope.valid {bs : List SlopeBand}
    (ht : scanSlope L A h k z d f κ n 0 bs)
    (hh : 0 < h) (hd : 0 < d) (hf : 0 < f) (hσ : (L:ℚ) < σ) (c m : ℕ) :
    Valid h k c z ((d:ℚ)/f) n m A κ σ := by
  intro J S w hs hw hb
  have hl := (mean_bounds hs hw (by positivity) hb).1
  exact lt_trans (scanSlope.sound ht hh hd hf hs hw hb (by simpa using hl) c (Or.inl rfl)) hσ
end Aster71.Tests
end
end

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset Contact
variable {a b u v i j m n l r t z s w d c A f κ h k p q ε L₀ : ℕ} {W V : Trial} {D : Window} {x : ℚ}

def startBudget := 1004801654997523780348

theorem startBudget_lt : (startBudget:ℚ) < freshSum := by norm_num [startBudget,freshSum]

def startPay (A a κ d f : ℕ) := (startBudget-A-a-2)*d/(κ*f)

theorem startPay_ok (hd : 0 < d) (hf : 0 < f) (ha : A+a+2 ≤ startBudget)
    (hx : Step a x) (κ : ℕ) :
    (A:ℚ)+x+κ*startPay A a κ d f/((d:ℚ)/f) < freshSum := by
  have hd' : (0:ℚ) < d := by exact_mod_cast hd
  have ht : startPay A a κ d f*(κ*f) ≤ (startBudget-A-a-2)*d := Nat.div_mul_le_self ..
  have he : (startPay A a κ d f:ℚ)*(κ*f) ≤ ((startBudget-A-a-2:ℕ):ℚ)*d := by exact_mod_cast ht
  have ht' : (κ:ℚ)*startPay A a κ d f/((d:ℚ)/f) ≤ ((startBudget-A-a-2:ℕ):ℚ) := by
    rw [div_div_eq_mul_div,div_le_iff₀ hd']
    linarith only [he]
  have ha' : (A:ℚ)+a+2+((startBudget-A-a-2:ℕ):ℚ) = (startBudget:ℚ) := by
    exact_mod_cast (show A+a+2+(startBudget-A-a-2)=startBudget by omega)
  linarith only [ha',hx.2,ht',startBudget_lt]
def startCenteredI (A h k c z d f κ n : ℕ) :=
  let g := k+c
  let q := c*f+d
  let b := centerI h z g f q n
  A+b+2 ≤ startBudget ∧ premiumOK b (premI h z g n) (startPay A b κ d f) q d

instance : Decidable (startCenteredI A h k c z d f κ n) := by
  unfold startCenteredI;dsimp only;infer_instance

theorem startCenteredI.sound (hg : startCenteredI A h k c z d f κ n) (hh : 0 < h)
    (hk : 0 < k) (hd : 0 < d) (hf : 0 < f) (m : ℕ) :
    Valid h k c z ((d:ℚ)/f) n m A κ freshSum := by
  obtain ⟨ha,hp⟩ := hg
  have hb := centerI_ok hh (show 0 < k+c by omega) hf (show 0 < c*f+d by omega) z n
  have ht := hp.sound hf (premI_ok hh (show 0 < k+c by omega) z n)
    (premium_pos (by positivity) z h n) hb
  rw [add_ratio hf,Nat.cast_add] at ht hb
  have hr : 0 < (d:ℚ)/f := by positivity
  intro J
  exact (centered_bound (Nat.cast_nonneg c) hr (by positivity : 0 < (h:ℚ)) (by positivity)
    (Nat.cast_nonneg _) ht m).valid hr (startPay_ok hd hf ha hb κ)
def openingSlopes : ℕ → List SlopeBand
  | 2 => [⟨215,0,178837616069,178837616069⟩,
    ⟨433,31,173152583911,981574588043⟩,
    ⟨832,15,162747410374,553919347858⟩,
    ⟨1608,7,142510782141,325057686300⟩,
    ⟨2179,4,127620170388,231932687051⟩]
  | 3 => [⟨215,0,183129851866,183129851866⟩,
    ⟨432,32,177401886203,1022078850395⟩,
    ⟨843,15,166553066444,562495393409⟩,
    ⟨1639,7,145541726960,330314812877⟩,
    ⟨2193,4,130918257017,236502877541⟩]
  | 4 => [⟨182,0,185049653226,185049653226⟩,
    ⟨350,38,180615099164,1183668994142⟩,
    ⟨654,19,172590668004,674117615493⟩,
    ⟨1232,10,157333690338,421295241648⟩,
    ⟨2178,5,132362927584,264343703239⟩,
    ⟨2199,3,131808608326,210997073719⟩]
  | 5 => [⟨148,0,186995850740,186995850740⟩,
    ⟨267,48,183854708280,1450870154568⟩,
    ⟨462,26,178707458029,865007491435⟩,
    ⟨858,14,168254580597,537800752431⟩,
    ⟨1629,7,147903144991,332676230908⟩,
    ⟨2206,4,132672563481,238257184005⟩]
  | 6 => [⟨213,0,187455803586,187455803586⟩,
    ⟨433,32,181578683745,1036432478831⟩,
    ⟨853,15,170358727684,571071444131⟩,
    ⟨1667,7,148613384272,335612651947⟩,
    ⟨2206,4,134214440661,241071165047⟩]
  | 7 => [⟨180,0,189425064042,189425064042⟩,
    ⟨347,39,184963795799,1226816858560⟩,
    ⟨641,20,177109826557,711393448486⟩,
    ⟨1236,10,161214888804,428356699769⟩,
    ⟨2206,5,135302133141,268873038624⟩,
    ⟨2212,3,135141848054,215284391344⟩]
  | 8 => [⟨146,0,191421038679,191421038679⟩,
    ⟨264,49,188268765310,1497263639035⟩,
    ⟨464,26,182925929091,877494637598⟩,
    ⟨871,14,172053257385,546051792735⟩,
    ⟨1661,7,150949054318,337948321993⟩,
    ⟨2219,4,136042541267,242899265653⟩]
  | 9 => [⟨112,0,193417013317,193417013317⟩,
    ⟨188,64,191386735553,1901094325724⟩,
    ⟨296,38,188501603995,1203640485659⟩,
    ⟨486,24,183425909587,824566255901⟩,
    ⟨871,14,173140949865,547139485215⟩,
    ⟨1650,7,152330602790,339329870465⟩,
    ⟨2226,4,136943234479,243799958865⟩]
  | 10 => [⟨78,0,195412987954,195412987954⟩,
    ⟨118,94,194344420710,2705477443773⟩,
    ⟨161,62,193195710923,1849474938901⟩,
    ⟨221,45,191592860057,1393731009396⟩,
    ⟨322,32,188894727766,1043748522852⟩,
    ⟨509,22,183899175901,771611160023⟩,
    ⟨909,13,173213503463,520497857717⟩,
    ⟨1671,7,152857297467,339856565142⟩,
    ⟨2233,4,137843927691,244700652077⟩]
  | 11 => [⟨213,0,217704069274,217704069274⟩,
    ⟨442,34,210938102269,1215492155365⟩,
    ⟨887,16,197790262457,670521581561⟩,
    ⟨1802,7,170755940145,377575892253⟩,
    ⟨2264,3,157105823306,245742945638⟩]
  | 12 => [⟨179,0,219961820767,219961820767⟩,
    ⟨354,41,214791321964,1426165327167⟩,
    ⟨687,20,204952601385,795866750265⟩,
    ⟨1360,10,185068340276,480525414716⟩,
    ⟨2271,4,158152200794,276335030570⟩]
  | 13 => [⟨206,0,222490178391,222490178391⟩,
    ⟨423,36,216005902847,1291738251149⟩,
    ⟨846,17,203366047754,711350767786⟩,
    ⟨1782,7,175397006699,384567185536⟩,
    ⟨2276,4,160635568364,280161384842⟩]
  | 14 => [⟨173,0,224773309657,224773309657⟩,
    ⟨339,43,219812988273,1504715515411⟩,
    ⟨657,21,210310685863,837821222372⟩,
    ⟨1343,10,189812008337,488626549532⟩,
    ⟨2283,5,161723441465,311130712063⟩]
  | 15 => [⟨139,0,227086322377,227086322377⟩,
    ⟨255,54,223620073699,1837218596151⟩,
    ⟨454,29,217673664329,1084235833794⟩,
    ⟨861,16,205511912503,683615178415⟩,
    ⟨1777,7,178140500529,387310679366⟩,
    ⟨2290,4,162811314566,282337131044⟩]
  | 16 => [⟨105,0,229399335097,229399335097⟩,
    ⟨176,73,227277751854,2408623902576⟩,
    ⟨280,43,224170080626,1509072607764⟩,
    ⟨469,27,218522485797,1025321747023⟩,
    ⟨886,15,206061919430,654283731223⟩,
    ⟨1790,7,179049084906,388219263743⟩,
    ⟨2297,4,163899187667,283425004145⟩]
  | 17 => [⟨226,0,232951770676,232951770676⟩,
    ⟨480,33,225070938161,1248958627024⟩,
    ⟨1024,14,208192304745,642568900021⟩,
    ⟨2096,6,174931468307,361092866283⟩,
    ⟨2290,3,168912249772,261992948760⟩]
  | 18 => [⟨217,0,237948849090,237948849090⟩,
    ⟨462,34,230262796557,1296898658289⟩,
    ⟨975,15,214169143702,684743788584⟩,
    ⟨2072,6,179754451340,367984309293⟩,
    ⟨2301,3,172570345095,266685274072⟩]
  | 19 => [⟨185,0,240340520786,240340520786⟩,
    ⟨373,41,234442651903,1520680014579⟩,
    ⟨738,20,222992002211,850424862053⟩,
    ⟨1539,9,197863316175,480208103104⟩,
    ⟨2308,4,173738522714,299225094683⟩]
  | 20 => [⟨151,0,242794935768,242794935768⟩,
    ⟨287,51,238528392321,1838482184918⟩,
    ⟨538,26,230654109930,1046316827725⟩,
    ⟨1091,13,213305591355,621136950253⟩,
    ⟨2155,6,179926163212,368156021165⟩,
    ⟨2316,3,174875328690,268990257667⟩]
  | 21 => [⟨207,0,242938082431,242938082431⟩,
    ⟨436,36,235675029963,1377464937544⟩,
    ⟨919,16,220356015370,727818196517⟩,
    ⟨1912,7,188861643752,410876348004⟩,
    ⟨2312,3,176175089224,271324248190⟩]
  | 22 => [⟨174,0,245419415340,245419415340⟩,
    ⟨346,44,239964196892,1635485195046⟩,
    ⟨690,21,229053759998,895097872754⟩,
    ⟨1429,10,205615350506,522779213723⟩,
    ⟨2319,4,177387766680,304253311967⟩]
  | 23 => [⟨141,0,247900748248,247900748248⟩,
    ⟨263,55,244031349117,1988432596810⟩,
    ⟨480,29,237148893285,1156924096614⟩,
    ⟨956,15,222051893396,697797688222⟩,
    ⟨1929,7,191191849505,413206553757⟩,
    ⟨2327,3,178568727749,273717886715⟩]
  | 24 => [⟨107,0,250413797543,250413797543⟩,
    ⟨183,74,248003352183,2595015939988⟩,
    ⟨297,43,244387684142,1608192295975⟩,
    ⟨517,26,237410079151,1062036123515⟩,
    ⟨1012,14,221710467922,665739876426⟩,
    ⟨2101,6,187171323218,377469641149⟩,
    ⟨2334,3,179781405205,274930564171⟩]
  | 25 => [⟨72,0,252958563224,252958563224⟩,
    ⟨110,111,251753340544,3772272222251⟩,
    ⟨153,72,250389535932,2533969351093⟩,
    ⟨215,52,248423119980,1897675208708⟩,
    ⟨327,36,244870884712,1386660792293⟩,
    ⟨562,23,237417533927,966894419326⟩,
    ⟨1083,13,220893296653,633206318835⟩,
    ⟨2155,6,186893330516,377191648447⟩,
    ⟨2342,3,180962366274,276111525240⟩]
  | 26 => [⟨226,0,245470370318,245470370318⟩,
    ⟨489,33,237038293220,1295055571712⟩,
    ⟨1023,15,219917649986,700834594755⟩,
    ⟨2141,6,184073307036,376440084944⟩,
    ⟨2314,3,178526731606,274710120560⟩]
  | 27 => [⟨194,0,247978977107,247978977107⟩,
    ⟨402,39,241310262140,1491694318540⟩,
    ⟨829,18,227620159779,804720493502⟩,
    ⟨1738,8,198476592926,454965630137⟩,
    ⟨2322,4,179752893209,307997411815⟩]
  | 28 => [⟨161,0,250519645026,250519645026⟩,
    ⟨314,48,245614292189,1784548515450⟩,
    ⟨606,24,236252442331,1005719553962⟩,
    ⟨1232,12,216182175169,600915730985⟩,
    ⟨2330,5,180979054812,341284703069⟩]
  | 29 => [⟨128,0,253060312944,253060312944⟩,
    ⟨233,61,249693894331,2205422803058⟩,
    ⟨413,33,243922890994,1301940169486⟩,
    ⟨797,18,231611417207,808711750930⟩,
    ⟨1689,8,203012889559,459501926770⟩,
    ⟨2337,4,182237277545,310481796151⟩]
  | 30 => [⟨94,0,255633041992,255633041992⟩,
    ⟨155,85,253677313084,2978873333442⟩,
    ⟨241,51,250920055934,1886037668149⟩,
    ⟨399,32,245854397449,1271810546290⟩,
    ⟨735,19,235081857886,844243321260⟩,
    ⟨1528,9,209657382072,498207548934⟩,
    ⟨2345,4,183463439147,311707957753⟩]
  | 31 => [⟨60,0,258205771040,258205771040⟩,
    ⟨87,134,257340120540,4553531493809⟩,
    ⟨114,92,256474470039,3206098397956⟩,
    ⟨147,70,255416452761,2499695528350⟩,
    ⟨196,54,253845457408,1985146458577⟩,
    ⟨281,40,251120261387,1533565447438⟩,
    ⟨446,28,245830174995,1143541805231⟩,
    ⟨815,17,233999618154,779038822226⟩,
    ⟨1686,8,206074374227,462563411438⟩,
    ⟨2353,4,184689600750,312934119356⟩]
  | _ => []

def startValidI (A h k c z d f κ n l j : ℕ) :=
  0 < h ∧ 0 < k ∧ 0 < d ∧ 0 < f ∧
    (if j = 1 then startCenteredI A h k c z d f κ n
     else scanSlope startBudget A h k z d f κ n 0 (openingSlopes j) = true)
instance : Decidable (startValidI A h k c z d f κ n l j) := by unfold startValidI;infer_instance
theorem startValidI.sound (hv : startValidI A h k c z d f κ n l j) :
    Valid h k c z ((d:ℚ)/f) n l A κ freshSum :=
  by
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hv
    split at h₅
    · exact startCenteredI.sound h₅ h₁ h₂ h₃ h₄ l
    exact scanSlope.valid h₅ h₁ h₃ h₄ startBudget_lt c l

theorem improvedMargin {y : ℕ} (hf : 0 < f) (hq : 0 < q)
    (hh : 117200*y*p*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f) ≤ ε^2*f*(q*6*f)) :
    117200*(y:ℚ)*(p/q)*min (density f n+κ/2) (2*density f n+κ/6) ≤ (ε:ℚ)^2*f := by
  have hf' : (0:ℚ) < f := by exact_mod_cast hf
  have hq' : (0:ℚ) < q := by exact_mod_cast hq
  rcases le_total (6*(720*n)+3*κ*f) (12*(720*n)+κ*f) with ha|ha
  · rw [min_eq_left ha] at hh
    have he : 117200*(y:ℚ)*p*(6*(720*n)+3*κ*f) ≤ (ε:ℚ)^2*f*(q*6*f) := by exact_mod_cast hh
    refine le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)) ?_
    rw [density_eq,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
    linarith only [he]
  rw [min_eq_right ha] at hh
  have he : 117200*(y:ℚ)*p*(12*(720*n)+κ*f) ≤ (ε:ℚ)^2*f*(q*6*f) := by exact_mod_cast hh
  refine le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)) ?_
  rw [density_eq,Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  linarith only [he]

def startGateI (b u r t z n m L₀ s f κ ε p q j : ℕ) :=
  let k := mv b u s b u
  let c := mv b u s r t
  let y := mv b u s 144503 63003
  0 < b ∧ 0 < u ∧ z*b ≤ 144500 ∧ z*u ≤ 63000 ∧
    33*vRate u ≤ s ∧ 40*b ≤ s+40 ∧ k ≤ κ ∧
    0 < q ∧ 144503*20*q ≤ p*s ∧ 63003*q ≤ p*vRate u ∧
    117200*y*p*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f) ≤ ε^2*f*(q*6*f) ∧
    startValidI (occI 144500 63000 b u r t z) (hv b u s) k c (y+ε+z*c) (720*n) f κ (depthBound 144500 r z L₀) m j

instance : Decidable (startGateI b u r t z n m L₀ s f κ ε p q j) := by
  unfold startGateI;dsimp only;infer_instance

theorem startGateI.sound (hg : startGateI b u r t z n m L₀ s f κ ε p q j) :
    Gate 144500 63000 b u r t z n m L₀ s f κ ε ((p:ℚ)/q) freshSum := by
  obtain ⟨hb,hu,ha,hw,hs,hb',hk,hq,hh,ht,he,hg'⟩ := hg
  refine ⟨by exact_mod_cast hs,by exact_mod_cast hb',?_,?_,
    horizontalI hq hh,verticalI hq ht,?_,?_,le_rfl⟩
  · rw [←hv_eq hs]
    exact_mod_cast hg'.1
  · rw [←mv_eq hs]
    exact_mod_cast hk
  · rw [←mv_eq hs]
    exact improvedMargin hg'.2.2.2.1 hq he
  rw [←hv_eq hs,←mv_eq hs,←mv_eq hs,←mv_eq hs,density_eq,
    ←occI_eq hb hu ha hw]
  have hh' : Valid (hv b u s) (mv b u s b u) (mv b u s r t)
      (↑(mv b u s 144503 63003+ε+z*mv b u s r t:ℕ)) ((↑(720*n:ℕ):ℚ)/f)
      (depthBound 144500 r z L₀) m (occI 144500 63000 b u r t z) κ freshSum := startValidI.sound hg'
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hh' ⊢
  intro J
  exact hh'
def startWindowI (D : Window) (u r t z n f : ℕ) :=
  let κ := max (mv D.lo u D.left D.lo u) (mv D.hi u D.right D.hi u)
  let s := min D.left D.right
  let v := vRate u
  let p := max (144503*20*v) (63003*s)
  let q := s*v
  D.hi ≤ 220 ∧ 0 < D.eps ∧
    startGateI D.lo u r t z n D.hi D.lo D.left f κ D.eps p q D.first ∧
    startGateI D.hi u r t z n D.hi D.lo D.right f κ D.eps p q D.last

instance : Decidable (startWindowI D u r t z n f) := by
  unfold startWindowI;dsimp only;infer_instance

theorem startWindowI.sound (h : startWindowI D u r t z n f) (hu : 3 ≤ u) (hl : D.lo ≤ b) (hv : b ≤ D.hi) :
    Licensed 144500 63000 b u r t z n f freshSum := by
  obtain ⟨ha,hb,h₁,h₂⟩ := h
  exact Licensed.between h₁.1 h₁.sound h₂.sound (by positivity) (by positivity) hu ha hl hv

def openingLight (l u r t z : ℕ) :=
  0 < l ∧ 0 < u ∧
    (if z*l ≤ 7619 ∧ z*u ≤ 3284 then occI 7619 3284 l u r t z
     else occI 7619 3284 l u 0 0 0)*46339 < 17711116783558918356

instance : Decidable (openingLight l u r t z) := by unfold openingLight;infer_instance

theorem openingLight.sound (h : openingLight l u r t z) (hl : l ≤ b) :
    (occupancy 7619 3284 b u r t z 7619:ℚ) < tinySum := by
  obtain ⟨hb,hu,hh⟩ := h
  refine lt_of_le_of_lt (Nat.cast_le.mpr (occupancy_width hl ..)) ?_
  split at hh
  · rename_i ha
    rw [←occI_eq hb hu ha.1 ha.2,tinySum,lt_div_iff₀ (by norm_num)]
    exact_mod_cast hh
  · rename_i ha
    rw [occupancy_unshifted ha,←occI_eq hb hu (by simp) (by simp),tinySum,
        lt_div_iff₀ (by norm_num)]
    exact_mod_cast hh


def peakFee (b u : ℕ) : ℕ :=
  if 15 ≤ u ∧ u ≤ 95 then Trace.fresh (vRate u) (decide (90 ≤ u ∧ 201 ≤ b)) else 7650000000

theorem peak_pos (b u : ℕ) : 0 < (peakFee b u:ℚ) := by
  unfold peakFee
  split
  · unfold Trace.fresh Trace.cash
    positivity
  norm_num

def widePair (b u : ℕ) :=
  (b=5 ∧ u=13) ∨ (b=219 ∧ u=93) ∨ (b=220 ∧ u=93)
instance {b u : ℕ} : Decidable (widePair b u) := by unfold widePair;infer_instance

def firstFee (b u n : ℕ) :=
  Licensed 144500 63000 b u 0 0 0 n (117200^2) freshSum ∨
    ((occupancy 7619 3284 b u 0 0 0 7619:ℚ) < tinySum ∧
      ((90 ≤ u ∧ 201 ≤ b) → (occupancy 253 110 b u 0 0 0 253:ℚ) < compactSum) ∧
      (Licensed 144500 63000 b u 0 0 0 n (peakFee b u) freshSum ∨
        (widePair b u ∧ n = 2695*u*1000000000000)))

def firstRate (u : ℕ) := 2695*u*1000000000000

def initialI (u : ℕ) (D : Window) :=
  if openingLight D.lo u 0 0 0 then
    (u ≤ 89 ∨ D.hi ≤ 200 ∨ 201 ≤ D.lo) ∧
    ((90 ≤ u ∧ 201 ≤ D.lo) → occI 253 110 D.lo u 0 0 0 * 46339 < 48668059094) ∧
    ((widePair D.lo u ∧ D.hi = D.lo) ∨
      startWindowI D u 0 0 0 (firstRate u) (peakFee D.lo u))
    else startWindowI D u 0 0 0 (firstRate u) (117200^2)

instance : Decidable (initialI u D) := by unfold initialI;infer_instance

theorem initialI.sound (h : initialI u D) (hu : 3≤u) (hl : D.lo≤b) (hv : b≤D.hi) :
    firstFee b u (firstRate u) := by
  unfold initialI at h
  split at h
  · rename_i hh
    obtain ⟨cut,hw,ht⟩ := h
    have transfer : 90 ≤ u ∧ 201 ≤ b ↔ 90 ≤ u ∧ 201 ≤ D.lo := by omega
    have eq : peakFee D.lo u = peakFee b u := by
      simp only [peakFee,transfer]
    rw [eq] at ht
    refine Or.inr ⟨hh.sound hl,?_,?_⟩
    case refine_2 =>
      rcases ht with ⟨hp,he⟩|ht
      · have hb : b = D.lo := by omega
        exact Or.inr ⟨hb.symm ▸ hp,rfl⟩
      exact Or.inl (ht.sound hu hl hv)
    intro hot
    have hh' := hw (transfer.mp hot)
    refine lt_of_le_of_lt (Nat.cast_le.mpr (occupancy_width hl ..)) ?_
    rw [←occI_eq (by omega) (by omega) (by simp) (by simp),compactSum,lt_div_iff₀ (by norm_num)]
    exact_mod_cast hh'
  exact Or.inl (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using h.sound hu hl hv)

def initialCover (u : ℕ) : ℕ → List Window → Bool
  | l,[] => decide (220<l)
  | l,D::L => decide (D.lo≤l ∧ initialI u D) && initialCover u (D.hi+1) L

theorem initialCover.sound {L : List Window} (hc : initialCover u l L=true)
    (hu : 3≤u) (hl : l≤b) (hb : b≤220) : firstFee b u (firstRate u) := by
  induction L generalizing l with
  | nil =>
    rw [initialCover,decide_eq_true_eq] at hc
    omega
  | cons D L ih =>
    rw [initialCover,Bool.and_eq_true,decide_eq_true_eq] at hc
    rcases le_or_gt b D.hi with he|he
    · exact hc.1.2.sound hu (hc.1.1.trans hl) he
    exact ih hc.2 he

def initialScan : ℕ → List (List Window) → Bool
  | i,[] => decide (93 < i)
  | i,L::M => initialCover i (lowerI broad false i) L && initialScan (i+1) M

theorem initialScan.sound {M : List (List Window)} (hc : initialScan i M=true)
    (hi : i≤u) (hu : 3≤u) (hu' : u≤93) (hh : u≤3*b) (hl : broad.limit u<b)
    (hb : b≤220) : firstFee b u (firstRate u) := by
  induction M generalizing i with
  | nil =>
    rw [initialScan,decide_eq_true_eq] at hc
    omega
  | cons L M ih =>
    rw [initialScan,Bool.and_eq_true] at hc
    rcases eq_or_lt_of_le hi with rfl|he
    · exact initialCover.sound hc.1 hu (by simp [lowerI];omega) hb
    exact ih hc.2 he

end Aster71.Tests
end
