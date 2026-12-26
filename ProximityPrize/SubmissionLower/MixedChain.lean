-- PrimeWindow
import ProximityPrize.SubmissionLower.JointRows
set_option linter.all false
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
  | 2 => [⟨216,0,178810658166,178810658166⟩,⟨435,31,173098655886,981646923864⟩,⟨835,15,162665775008,553898807901⟩,⟨1611,7,142425986107,325001401457⟩,⟨2179,4,127611295261,231940104033⟩]
  | 3 => [⟨216,0,183102565208,183102565208⟩,⟨434,32,177347304642,1022156195181⟩,⟨845,15,166496790454,562500957894⟩,⟨1641,7,145482169302,330284114108⟩,⟨2192,4,130935616218,236536727536⟩]
  | 4 => [⟨183,0,185022502617,185022502617⟩,⟨352,38,180560855664,1183771413179⟩,⟨656,19,172535171203,674140449961⟩,⟨1234,10,157275810618,421278588912⟩,⟨2179,5,132327548069,264328937216⟩,⟨2199,3,131799542513,211000376001⟩]
  | 5 => [⟨149,0,186968840303,186968840303⟩,⟨271,47,183748006408,1424561064387⟩,⟨476,25,178335949453,838342895187⟩,⟨872,14,167881439432,537485329043⟩,⟨1641,7,147579625782,332381570588⟩,⟨2206,4,132663468808,238264580126⟩]
  | 6 => [⟨214,0,187428196518,187428196518⟩,⟨435,32,181523440402,1036510751309⟩,⟨856,15,170275013593,571050315581⟩,⟨1670,7,148526273872,335554748133⟩,⟨2205,4,134231954767,241105368631⟩]
  | 7 => [⟨181,0,189397594662,189397594662⟩,⟨348,39,184935629633,1226951414801⟩,⟨643,20,177053715361,711420784678⟩,⟨1238,10,161156295049,428339829708⟩,⟨2207,5,135266210540,268857977870⟩,⟨2212,3,135132618773,215287679171⟩]
  | 8 => [⟨147,0,191393711160,191393711160⟩,⟨268,48,188160790391,1470641756751⟩,⟨468,26,182817119697,877494309809⟩,⟨875,14,171942749837,545999698359⟩,⟨1664,7,150861968952,337890443213⟩,⟨2219,4,136033282779,242906696643⟩]
  | 9 => [⟨113,0,193389827658,193389827658⟩,⟨190,64,191332514441,1901307136255⟩,⟨298,38,188446932267,1203744363969⟩,⟨489,24,183343726755,824584209935⟩,⟨875,14,173030442317,547087390839⟩,⟨1654,7,152216844967,339245319228⟩,⟨2226,4,136933946785,243807360649⟩]
  | 10 => [⟨79,0,195385944156,195385944156⟩,⟨120,93,194290491664,2679097363987⟩,⟨165,61,193088165758,1822907727174⟩,⟨227,44,191431627843,1367039180340⟩,⟨328,32,188733074143,1043720385050⟩,⟨530,21,183335966743,744421389526⟩,⟨930,13,172648625356,519987220412⟩,⟨1688,7,152396113429,339424587690⟩,⟨2232,4,137861329144,244734743008⟩]
  | 11 => [⟨218,0,217551493981,217551493981⟩,⟨456,33,210514324196,1186256353113⟩,⟨933,15,196410416687,639929520741⟩,⟨1841,7,169562726922,376538308814⟩,⟨2263,3,157085056128,245788876939⟩]
  | 12 => [⟨185,0,219780433450,219780433450⟩,⟨367,40,214399068320,1397116679129⟩,⟨723,19,203872881584,765663746718⟩,⟨1466,9,181903901963,448015364395⟩,⟨2270,4,158131277986,276403039067⟩]
  | 13 => [⟨211,0,222336026686,222336026686⟩,⟨437,35,215577736338,1262215622039⟩,⟨890,16,202031251703,680494285167⟩,⟨1822,7,174160780004,383488357145⟩,⟨2275,3,160614295369,250326114144⟩]
  | 14 => [⟨178,0,224619899972,224619899972⟩,⟨351,42,219446518423,1475411981265⟩,⟨691,20,209279178962,807357970792⟩,⟨1379,10,188705268523,487744664438⟩,⟨2282,4,161702011072,281317769438⟩]
  | 15 => [⟨145,0,226903773259,226903773259⟩,⟨269,52,223195684749,1778200543505⟩,⟨490,27,216586914100,1023993283070⟩,⟨967,14,202322734915,620977889196⟩,⟨1995,6,171581485015,351005122564⟩,⟨2289,3,162789726775,252501545550⟩]
  | 16 => [⟨111,0,229217550485,229217550485⟩,⟨189,69,226885043197,2290256875008⟩,⟨307,40,223356378325,1419513961984⟩,⟨534,24,216568184038,934262734233⟩,⟨1032,13,201676022121,590427236810⟩,⟨2043,6,171443139194,350866776743⟩,⟨2297,3,163847538538,253559357313⟩]
  | 17 => [⟨231,0,232791098297,232791098297⟩,⟨496,32,224562616907,1218190558330⟩,⟨1044,14,207546738411,642258962784⟩,⟨2113,6,174353354992,360658594009⟩,⟨2289,3,168888401315,262041020824⟩]
  | 18 => [⟨223,0,237755213739,237755213739⟩,⟨478,33,229749263607,1265813398362⟩,⟨996,15,213486196280,684424439351⟩,⟨2091,6,179107704536,367483001765⟩,⟨2300,3,172545965015,266733613630⟩]
  | 19 => [⟨190,0,240179056994,240179056994⟩,⟨386,40,234025463951,1489860778806⟩,⟨775,19,221812465514,818334240070⟩,⟨1576,9,196664363334,479227309177⟩,⟨2307,4,173713972955,299297504441⟩]
  | 20 => [⟨157,0,242602900249,242602900249⟩,⟨301,49,238081893115,1776480153812⟩,⟨568,25,229699192389,1014596264173⟩,⟨1171,12,210767475017,587518069474⟩,⟨2315,5,174850585012,331829999369⟩]
  | 21 => [⟨213,0,242742564281,242742564281⟩,⟨452,35,235156490956,1346087731020⟩,⟨940,16,219666935381,727521216553⟩,⟨1931,7,188211710841,410397958854⟩,⟨2311,3,176150171663,271372849383⟩]
  | 22 => [⟨180,0,245224705896,245224705896⟩,⟨364,42,239384381663,1572501869739⟩,⟨731,20,227735474088,862553325553⟩,⟨1544,9,201930128426,487598161586⟩,⟨2318,4,177362677575,304326247868⟩]
  | 23 => [⟨147,0,247706847511,247706847511⟩,⟨277,53,243580531477,1925847837859⟩,⟨518,27,235930976367,1092935075845⟩,⟨1036,14,219489194014,663861690040⟩,⟨2128,6,184828139324,375273494764⟩,⟨2326,3,178543442594,273766120314⟩]
  | 24 => [⟨113,0,250220730019,250220730019⟩,⟨196,70,247586235935,2469448716062⟩,⟨325,40,243491660793,1513127363723⟩,⟨591,23,235048583369,965089112554⟩,⟨1184,12,216226234073,597116944952⟩,⟨2333,5,179755948506,338460411373⟩]
  | 25 => [⟨79,0,252734612526,252734612526⟩,⟨123,101,251338013253,3457168163150⟩,⟨177,64,249624005054,2281041129741⟩,⟨263,44,246894288293,1643493561516⟩,⟨429,29,241625300126,1162111184750⟩,⟨801,17,229817688088,769412861833⟩,⟨1574,9,205281978129,490950011289⟩,⟨2341,4,180936713526,307900283819⟩]
  | 26 => [⟨232,0,245272256292,245272256292⟩,⟨506,32,236480719068,1263229591872⟩,⟨1080,14,218063411162,667266043014⟩,⟨2187,6,182544317344,375059730995⟩,⟨2313,3,178501493657,274759200483⟩]
  | 27 => [⟨200,0,247781655804,247781655804⟩,⟨417,38,240819015011,1460083301466⟩,⟨873,17,226187843573,771648182250⟩,⟨1883,7,193781082275,418382398201⟩,⟨2321,3,179727457079,275985163905⟩]
  | 28 => [⟨167,0,250323141220,250323141220⟩,⟨330,46,245093139149,1721044643805⟩,⟨641,23,235114423541,973090175869⟩,⟨1325,11,213167666385,566112591412⟩,⟨2329,5,180953420501,341382931877⟩]
  | 29 => [⟨134,0,252864626635,252864626635⟩,⟨247,58,249238919678,2110221251635⟩,⟨446,31,242853825125,1237516795654⟩,⟨891,16,228575598612,741950035014⟩,⟨1885,7,196682211751,421283527677⟩,⟨2336,4,182211469825,310555078926⟩]
  | 30 => [⟨100,0,255438197952,255438197952⟩,⟨169,79,253224270695,2788010550430⟩,⟨268,47,250047766370,1758085173301⟩,⟨456,29,244015616742,1174506782721⟩,⟨881,16,230379108275,743753544677⟩,⟨1759,8,202207686078,458894904279⟩,⟨2344,4,183437433247,311781042348⟩]
  | 31 => [⟨66,0,258011769269,258011769269⟩,⟨99,122,256952934494,4171433012059⟩,⟨134,81,255829927915,2854788012200⟩,⟨180,60,254353976410,2179508112918⟩,⟨256,44,251915447837,1663695147943⟩,⟨398,31,247359249714,1242022220243⟩,⟨715,19,237188018693,846820161921⟩,⟨1421,10,214535371687,535394394439⟩,⟨2352,5,184663396668,345092908044⟩]
  | 1219 => [⟨72,0,259301904496,259301904496⟩,⟨109,112,258114726112,3851735780926⟩,⟨150,74,256799204118,2631155972477⟩,⟨210,53,254874049982,1955426870564⟩,⟨313,38,251569202047,1470833488502⟩,⟨523,25,244831162570,1046978719448⟩,⟨1011,14,229173242259,678375874111⟩,⟨1986,7,197889487541,422490803467⟩,⟨2359,3,185921445992,282179152818⟩]
  | 1220 => [⟨37,0,261907561715,261907561715⟩,⟨48,221,261554616790,7352539019591⟩,⟨55,170,261330015474,5715933402244⟩,⟨60,148,261169585963,5009883122681⟩,⟨64,136,261041242354,4624723951770⟩,⟨67,128,260944984647,4367940475863⟩,⟨70,122,260848726940,4175328804505⟩,⟨72,117,260784555136,4014835121325⟩,⟨74,113,260720383331,3886427340420⟩,⟨76,110,260656211527,3790105461790⟩,⟨78,107,260592039722,3693783583160⟩,⟨80,105,260527867917,3629547606805⟩,⟨82,102,260463696113,3533225728175⟩,⟨84,99,260399524308,3436903849545⟩,⟨86,97,260335352504,3372667873191⟩,⟨88,95,260271180699,3308431896836⟩,⟨90,93,260207008895,3244195920481⟩,⟨93,91,260110751188,3179927858224⟩,⟨96,88,260014493481,3083573893692⟩,⟨100,85,259886149872,2987187843257⟩,⟨105,81,259725720361,2858683804646⟩,⟨110,78,259565290849,2762265668309⟩,⟨117,74,259340689533,2633697457892⟩,⟨127,69,259019830511,2472947087495⟩,⟨140,64,258602713781,2312100459389⟩,⟨160,58,257960995735,2118943327692⟩,⟨191,51,256966332765,1893347348796⟩,⟨246,42,255201608140,1602809503695⟩,⟨355,32,251704244792,1278453117596⟩,⟨588,22,244228229562,950118079615⟩,⟨1157,12,225971351167,611002178469⟩,⟨2238,6,191286490808,383801904459⟩,⟨2367,3,187147409414,283405116240⟩]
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
    horizontalI hq hh,verticalI hq ht,?_,?_,by decide⟩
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
  if 13 ≤ u ∧ u ≤ 95 then Trace.fresh (vRate u) (decide (90 ≤ u ∧ 201 ≤ b)) else 7650000000

theorem peak_pos (b u : ℕ) : 0 < (peakFee b u:ℚ) := by
  unfold peakFee
  split
  · unfold Trace.fresh Trace.cash
    positivity
  norm_num

def widePair (b u : ℕ) :=
  (b=219 ∧ u=93) ∨ (b=220 ∧ u=93)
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
