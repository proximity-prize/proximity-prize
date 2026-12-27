-- PrimeWindow
import ProximityPrize.SubmissionLower.JointRows
set_option linter.all false
set_option Elab.async false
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

def startBudget := 963306434694938472384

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
  | 2 => [⟨219,0,188382297230,188382297230⟩,
      ⟨446,32,182317230994,1037304541901⟩,
      ⟨877,15,170801620650,571576922638⟩,
      ⟨1703,7,148732260687,335760734948⟩,
      ⟨2212,3,135132618773,215287679171⟩]
  | 3 => [⟨218,0,207075046923,207075046923⟩,
      ⟨453,33,200404973821,1137053537169⟩,
      ⟨921,15,187121594195,612870941171⟩,
      ⟨1811,7,161860466275,360543494864⟩,
      ⟨2253,3,149315052184,234464921580⟩]
  | 4 => [⟨185,0,209222046447,209222046447⟩,
      ⟨368,39,204027904414,1310976206552⟩,
      ⟨717,19,194122136274,733404642444⟩,
      ⟨1445,9,173459101301,428908709487⟩,
      ⟨2260,4,150326720115,263859879309⟩]
  | 5 => [⟨212,0,211644896444,211644896444⟩,
      ⟨440,34,205099122576,1181223295873⟩,
      ⟨884,16,192352089254,651704641394⟩,
      ⟨1797,7,166140284247,367107025809⟩,
      ⟨2264,3,152732931632,238861535159⟩]
  | 6 => [⟨178,0,213874218057,213874218057⟩,
      ⟨352,41,208878759052,1385969673910⟩,
      ⟨685,20,199318484061,773509174236⟩,
      ⟨1358,10,179996967337,467092312425⟩,
      ⟨2272,4,153756452796,268594590831⟩]
  | 7 => [⟨145,0,216074830136,216074830136⟩,
      ⟨267,52,212572266926,1705468061380⟩,
      ⟨484,27,206342297937,981499729673⟩,
      ⟨950,14,192963654856,594897137979⟩,
      ⟨1834,7,167584426351,368551167913⟩,
      ⟨2279,3,154808683494,240937287021⟩]
  | 8 => [⟨111,0,218304151749,218304151749⟩,
      ⟨189,68,216064808057,2168313154651⟩,
      ⟨304,40,212763211589,1361144591938⟩,
      ⟨525,24,206418404462,895447232672⟩,
      ⟨1011,13,192465570691,565689519305⟩,
      ⟨2003,6,163985712459,336242919512⟩,
      ⟨2286,3,155860914193,241989517720⟩]
  | 9 => [⟨235,0,214040090143,214040090143⟩,
      ⟨501,31,206316572871,1106425728662⟩,
      ⟨1030,14,190956645664,597457554731⟩,
      ⟨2057,6,161136900406,335351575721⟩,
      ⟨2268,3,155010350991,242117688649⟩]
  | 10 => [⟨203,0,216266278358,216266278358⟩,
      ⟨417,36,210052621605,1255340673491⟩,
      ⟨837,17,197857594333,691465841057⟩,
      ⟨1670,8,173670790244,405957023997⟩,
      ⟨2276,4,156075108037,272218224914⟩]
  | 11 => [⟨170,0,218521502352,218521502352⟩,
      ⟨330,44,213875777677,1491450063316⟩,
      ⟨630,22,205165043912,843952186732⟩,
      ⟨1254,11,187046717679,506440289089⟩,
      ⟨2283,5,157168900862,302347796958⟩]
  | 12 => [⟨136,0,220805762126,220805762126⟩,
      ⟨247,56,217582790632,1843586426899⟩,
      ⟨436,30,212095028360,1083168404932⟩,
      ⟨839,16,200393609335,664966076840⟩,
      ⟨1651,8,176816556609,409102790362⟩,
      ⟨2291,4,158233657909,274376774786⟩]
  | 13 => [⟨102,0,223090021899,223090021899⟩,
      ⟨170,75,221115588912,2398799030341⟩,
      ⟨266,45,218328154107,1524938218965⟩,
      ⟨443,28,213188821185,1026190639319⟩,
      ⟨825,16,202097153524,666669621029⟩,
      ⟨1628,8,178781422811,411067656564⟩,
      ⟨2298,4,159327450734,275470567611⟩]
  | 14 => [⟨67,0,225403317452,225403317452⟩,
      ⟨99,116,224474172517,3592624561927⟩,
      ⟨132,78,223515991803,2488306770889⟩,
      ⟨176,58,222238417517,1906313612222⟩,
      ⟨242,44,220322056088,1497896341727⟩,
      ⟨366,31,216721619465,1116830775256⟩,
      ⟨625,20,209201352648,789916937029⟩,
      ⟨1201,11,192476743817,511870315227⟩,
      ⟨2305,5,160421243560,305600139656⟩]
  | 15 => [⟨211,0,228214943625,228214943625⟩,
      ⟨443,35,221198530930,1279709066924⟩,
      ⟨913,16,206984246589,690874777329⟩,
      ⟨1875,7,177890328428,389592435627⟩,
      ⟨2293,3,165248688313,255978162827⟩]
  | 16 => [⟨178,0,230554867845,230554867845⟩,
      ⟨355,42,225201828849,1495414472042⟩,
      ⟨707,20,214556237172,819419400597⟩,
      ⟨1492,9,190815358008,463003781550⟩,
      ⟨2301,4,166348643047,287321275732⟩]
  | 17 => [⟨233,0,230692647989,230692647989⟩,
      ⟨502,32,222466845002,1201001029388⟩,
      ⟨1059,14,205434234355,633542940024⟩,
      ⟨2137,6,172469864019,355945023592⟩,
      ⟨2297,3,167577193097,259314772884⟩]
  | 18 => [⟨200,0,233089540487,233089540487⟩,
      ⟨412,38,226606751516,1388616095474⟩,
      ⟨854,17,213090748094,732937033549⟩,
      ⟨1733,8,186211637216,430845183313⟩,
      ⟨2304,4,168750917864,291067690913⟩]
  | 19 => [⟨167,0,235486432985,235486432985⟩,
      ⟨326,46,230624341256,1637267231310⟩,
      ⟨627,23,221420004084,924741449111⟩,
      ⟨1288,11,201207157338,537578283221⟩,
      ⟨2312,5,169894063438,322790029749⟩]
  | 20 => [⟨134,0,237883325482,237883325482⟩,
      ⟨244,58,234519614224,2008112823423⟩,
      ⟨436,31,228648409117,1176603400241⟩,
      ⟨836,17,216416731812,736263017267⟩,
      ⟨1698,8,190057467221,434691013318⟩,
      ⟨2319,4,171067788205,293384561254⟩]
  | 21 => [⟨100,0,240310797173,240310797173⟩,
      ⟨167,78,238261991225,2623439065665⟩,
      ⟨262,47,235356967865,1672579051181⟩,
      ⟨441,29,229883292271,1116679896871⟩,
      ⟨819,17,218324357218,738170642673⟩,
      ⟨1672,8,192240305365,436873851462⟩,
      ⟨2327,4,172210933779,294527706828⟩]
  | 22 => [⟨220,0,235528563362,235528563362⟩,
      ⟨469,34,227830671502,1278948435499⟩,
      ⟨990,15,211723837530,675452262823⟩,
      ⟨2094,6,177593425429,363084795546⟩,
      ⟨2307,3,171008481790,263754166849⟩]
  | 23 => [⟨187,0,237983458058,237983458058⟩,
      ⟨379,41,232047734214,1499572096681⟩,
      ⟨771,19,219928964699,807318303403⟩,
      ⟨1580,9,194918544962,473155600138⟩,
      ⟨2315,4,172195852123,295856765535⟩]
  | 24 => [⟨155,0,240407437525,240407437525⟩,
      ⟨297,50,236017475099,1781778892741⟩,
      ⟨566,25,227701278672,1000581987493⟩,
      ⟨1176,12,208842989377,579825729611⟩,
      ⟨2322,5,173414137684,327990279449⟩]
  | 25 => [⟨121,0,242893247449,242893247449⟩,
      ⟨215,65,239987215984,2249477058919⟩,
      ⟨369,36,235226270817,1348174491519⟩,
      ⟨694,20,225178821603,843483388660⟩,
      ⟨1409,10,203074433330,512226716859⟩,
      ⟨2330,5,174601508017,329177649782⟩]
  | 26 => [⟨87,0,245379057373,245379057373⟩,
      ⟨140,91,243740550270,3057026330378⟩,
      ⟨210,56,241576484285,1972829272044⟩,
      ⟨329,37,237897572111,1381761021166⟩,
      ⟨574,23,230323341165,941373593281⟩,
      ⟨1102,13,214000100595,615898069182⟩,
      ⟨2167,6,181075382399,366566752516⟩,
      ⟨2338,3,175788878351,268534563410⟩]
  | 27 => [⟨52,0,247895782525,247895782525⟩,
      ⟨73,154,247246562730,5008191729067⟩,
      ⟨91,110,246690088619,3647365207431⟩,
      ⟨110,88,246102699281,2966642794331⟩,
      ⟨133,73,245391649029,2502203318786⟩,
      ⟨165,60,244402361721,2099316062891⟩,
      ⟨216,48,242825685075,1726756646011⟩,
      ⟨310,36,239919653610,1352867874312⟩,
      ⟨500,25,234045760223,1006926469044⟩,
      ⟨924,15,220937703401,684666128694⟩,
      ⟨1878,7,191444575553,407851174023⟩,
      ⟨2346,4,176976248684,300637162096⟩]
  | 28 => [⟨211,0,240185575520,240185575520⟩,
      ⟨445,36,232866135880,1358933772876⟩,
      ⟨935,16,217539104154,718013609486⟩,
      ⟨1933,7,186322006884,405279602967⟩,
      ⟨2315,3,174373178069,268212147819⟩]
  | 29 => [⟨179,0,242669175171,242669175171⟩,
      ⟨360,43,237007557330,1582032790409⟩,
      ⟨712,21,225997118212,882869906460⟩,
      ⟨1458,10,202662494401,515459060234⟩,
      ⟨2323,4,175605591457,300724217790⟩]
  | 30 => [⟨146,0,245184054478,245184054478⟩,
      ⟨277,53,241086419466,1898908218377⟩,
      ⟨520,27,233485462916,1078036190663⟩,
      ⟨1044,14,217094922867,655010115033⟩,
      ⟨2142,6,182749859938,370427799438⟩,
      ⟨2331,3,176838004844,270676974594⟩]
  | 31 => [⟨113,0,247698933786,247698933786⟩,
      ⟨197,70,245071442633,2434647403459⟩,
      ⟨328,40,240973807620,1492160070949⟩,
      ⟨598,23,232528300343,951960401757⟩,
      ⟨1198,12,213760506393,589116385392⟩,
      ⟨2339,5,178070418231,334468701148⟩]
  | 32 => [⟨79,0,250245092749,250245092749⟩,
      ⟨124,101,248837508203,3408082823108⟩,
      ⟨179,64,247117127091,2249015148417⟩,
      ⟨267,44,244364517312,1620669406974⟩,
      ⟨437,29,239046975693,1146157016607⟩,
      ⟨816,17,227191985848,758946147763⟩,
      ⟨1689,8,199884845650,450122098316⟩,
      ⟨2347,4,179302831619,304421457952⟩]
  | 33 => [⟨45,0,252791251713,252791251713⟩,
      ⟨61,180,252290777208,5882628962187⟩,
      ⟨73,133,251915421329,4412109746897⟩,
      ⟨84,111,251571345107,3723613225844⟩,
      ⟨95,96,251227268884,3254074300873⟩,
      ⟨108,85,250820633349,2909591442923⟩,
      ⟨124,75,250320158843,2596294402585⟩,
      ⟨146,65,249632006398,2282809684308⟩,
      ⟨179,55,248599777731,1968980889808⟩,
      ⟨232,45,246941955932,1654526502177⟩,
      ⟨334,34,243751430961,1307259754791⟩,
      ⟨553,23,236901186169,956333287583⟩,
      ⟨1067,13,220823442685,627458978267⟩,
      ⟨2149,6,186978854262,374656793762⟩,
      ⟨2355,3,180535245006,274374214756⟩]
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
    (hh : 117300*y*p*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f) ≤ ε^2*f*(q*6*f)) :
    117300*(y:ℚ)*(p/q)*min (density f n+κ/2) (2*density f n+κ/6) ≤ (ε:ℚ)^2*f := by
  have hf' : (0:ℚ) < f := by exact_mod_cast hf
  have hq' : (0:ℚ) < q := by exact_mod_cast hq
  rcases le_total (6*(720*n)+3*κ*f) (12*(720*n)+κ*f) with ha|ha
  · rw [min_eq_left ha] at hh
    have he : 117300*(y:ℚ)*p*(6*(720*n)+3*κ*f) ≤ (ε:ℚ)^2*f*(q*6*f) := by exact_mod_cast hh
    refine le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)) ?_
    rw [density_eq,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
    linarith only [he]
  rw [min_eq_right ha] at hh
  have he : 117300*(y:ℚ)*p*(12*(720*n)+κ*f) ≤ (ε:ℚ)^2*f*(q*6*f) := by exact_mod_cast hh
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
    117300*y*p*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f) ≤ ε^2*f*(q*6*f) ∧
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
  D.hi ≤ 229 ∧ 0 < D.eps ∧
    startGateI D.lo u r t z n D.hi D.lo D.left f κ D.eps p q D.first ∧
    startGateI D.hi u r t z n D.hi D.lo D.right f κ D.eps p q D.last

instance : Decidable (startWindowI D u r t z n f) := by
  unfold startWindowI;dsimp only;infer_instance

theorem startWindowI.sound (h : startWindowI D u r t z n f) (hu : 3 ≤ u) (hl : D.lo ≤ b) (hv : b ≤ D.hi) :
    Licensed 144500 63000 b u r t z n f freshSum := by
  obtain ⟨ha,hb,h₁,h₂⟩ := h
  exact Licensed.between h₁.1 h₁.sound h₂.sound (by positivity) (by positivity) hu ha hl hv

private theorem cheapMixedChain (l : ℕ) (hi : l*46307 < 16732204148784413012) : l*46313 < 16824713012590282996 := by
  have ha : l < 361332069639243 := by
    exact lt_of_not_ge (fun h => hi.not_ge ((show 16732204148784413012 ≤ 361332069639243*46307 by decide).trans (Nat.mul_le_mul_right _ h)))
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (show l ≤ 361332069639242 from Nat.le_of_lt_succ ha)) (by decide)

def openingLight (l u r t z : ℕ) :=
  0 < l ∧ 0 < u ∧
    (if z*l ≤ 7619 ∧ z*u ≤ 3284 then occI 7619 3284 l u r t z
     else occI 7619 3284 l u 0 0 0)*46307 < 16732204148784413012

instance : Decidable (openingLight l u r t z) := by unfold openingLight;infer_instance

theorem openingLight.sound (h : openingLight l u r t z) (hl : l ≤ b) :
    (occupancy 7619 3284 b u r t z 7619:ℚ) < tinySum := by
  obtain ⟨hb,hu,hh⟩ := h
  replace hh := cheapMixedChain _ hh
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
  if 15 ≤ u ∧ u ≤ 98 then Trace.fresh (vRate u) (decide (90 ≤ u ∧ 201 ≤ b)) else 7655000000

theorem peak_pos (b u : ℕ) : 0 < (peakFee b u:ℚ) := by
  unfold peakFee
  split
  · unfold Trace.fresh Trace.cash
    positivity
  norm_num

def widePair (b u : ℕ) :=
  (b=217 ∧ u=89) ∨ (b=217 ∧ u=92) ∨ (b=215 ∧ u=93) ∨ (b=216 ∧ u=93) ∨ (b=217 ∧ u=93)
instance {b u : ℕ} : Decidable (widePair b u) := by unfold widePair;infer_instance

def firstFee (b u n : ℕ) :=
  Licensed 144500 63000 b u 0 0 0 n (117300^2) freshSum ∨
    ((occupancy 7619 3284 b u 0 0 0 7619:ℚ) < tinySum ∧
      ((90 ≤ u ∧ 201 ≤ b) → (occupancy 253 110 b u 0 0 0 253:ℚ) < compactSum) ∧
      (Licensed 144500 63000 b u 0 0 0 n (peakFee b u) freshSum ∨
        (widePair b u ∧ n = 2695*u*1000000000000)))

def firstRate (u : ℕ) := 2695*u*1000000000000

def initialI (u : ℕ) (D : Window) :=
  if openingLight D.lo u 0 0 0 then
    (u ≤ 89 ∨ D.hi ≤ 200 ∨ 201 ≤ D.lo) ∧
    ((90 ≤ u ∧ 201 ≤ D.lo) → occI 253 110 D.lo u 0 0 0 * 46313 < 13183243374) ∧
    ((widePair D.lo u ∧ D.hi = D.lo) ∨
      startWindowI D u 0 0 0 (firstRate u) (peakFee D.lo u))
    else startWindowI D u 0 0 0 (firstRate u) (117300^2)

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
  | l,[] => decide (217<l)
  | l,D::L => decide (D.lo≤l ∧ initialI u D) && initialCover u (D.hi+1) L

theorem initialCover.sound {L : List Window} (hc : initialCover u l L=true)
    (hu : 3≤u) (hl : l≤b) (hb : b≤217) : firstFee b u (firstRate u) := by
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
    (hb : b≤217) : firstFee b u (firstRate u) := by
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
