import ProximityPrize.SubmissionLower.RevisedSky081
set_option Elab.async false
set_option linter.all false
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
namespace Quartz72.Pressure.Deck.Adjust.Round
variable (p : Round) (v : Profile) (A B : ℕ)

/-- Split the allowed drop into two positive parts. The truncation orders
are chosen after seeing the profile, so they need no separate case split. -/
def selectOrders : Round :=
  { p with μ := (2*v.n)/A, ν := (v.M*(p.d.bM+4))/B }

def toll (k : ℕ) : Row :=
  ⟨0,0,0,-((k:ℤ)*2*limit p.boost p.d*B),0,0,
    -((k:ℤ)*p.d.bM*(p.d.bM+4)*A),0,0⟩

def marginAt : Row := (p.margin.times (A*B)).add (p.toll A B p.primaryRate)
def floorAt : Row := (p.floorRow.times (A*B)).add (p.toll A B 1)

private theorem below_next (n d : ℕ) (hd : 0 < d) : n < d*(n/d+1) := by
  rw [mul_add,mul_one]
  have := Nat.mod_add_div n d
  have := Nat.mod_lt n hd
  omega

theorem loss_strict (ha : 0 < A) (hb : 0 < B) (hd : p.drop = A+B+2) :
    ¬(p.selectOrders v A B).lossRow.Holds v := by
  let μ := (2*v.n)/A
  let ν := (v.M*(p.d.bM+4))/B
  have x := Nat.mul_lt_mul_of_pos_right (below_next (2*v.n) A ha) (Nat.succ_pos ν)
  have y := Nat.mul_lt_mul_of_pos_right (below_next (v.M*(p.d.bM+4)) B hb) (Nat.succ_pos μ)
  have q : 2*v.n*(ν+1) + v.M*(p.d.bM+4)*(μ+1) + 2*(μ+1)*(ν+1) <
      p.drop*(μ+1)*(ν+1) := by
    rw [hd]
    calc
      _ < A*(μ+1)*(ν+1) + B*(ν+1)*(μ+1) + 2*(μ+1)*(ν+1) :=
        Nat.add_lt_add_right (Nat.add_lt_add x y) _
      _ = _ := by ring
  zify at q
  simp only [selectOrders,lossRow,Row.Holds,Row.dot]
  change ¬ (0:ℤ)*v.a + 0*v.b + 0*v.m + -(2*((ν:ℤ)+1))*v.n + 0*v.j +
    0*v.x + -(((p.d.bM:ℤ)+4)*((μ:ℤ)+1))*v.M + 0*v.R +
    ((p.drop:ℤ)*((μ:ℤ)+1)*((ν:ℤ)+1)-2*((μ:ℤ)+1)*((ν:ℤ)+1)) ≤ 0
  ring_nf at q ⊢
  omega

private theorem debit (x y r s A B : ℕ) :
    (A*B:ℕ) * (r*(x/A)+s*(y/B)) ≤ r*x*B+s*y*A := by
  calc
    _ = r*(x/A*A)*B+s*(y/B*B)*A := by ring
    _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)))
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)))

private theorem adjust_dot (r : Row) (k : ℕ) :
    ((r.times (A*B)).add (p.toll A B k)).dot v =
      (A:ℤ)*B*r.dot v - k*(limit p.boost p.d*(2*(v.n:ℤ))*B+
        p.d.bM*((v.M:ℤ)*(p.d.bM+4))*A) := by
  simp only [Row.dot,Row.add,Row.times,toll]
  push_cast
  ring

private theorem shift_yield (h₀ : p.μ = 0 ∧ p.ν = 0) :
    (p.selectOrders v A B).yieldRow.dot v =
      p.yieldRow.dot v - ((limit p.boost p.d:ℤ)*↑((2*v.n)/A) +
        (p.d.bM:ℤ)*↑((v.M*(p.d.bM+4))/B)) := by
  simp only [selectOrders,yieldRow,Row.dot,h₀.1,h₀.2]
  push_cast
  ring

private theorem adjust_nonpos (r : Row) (k : ℕ)
    (h : r.dot v - k*((limit p.boost p.d:ℤ)*↑((2*v.n)/A) +
          (p.d.bM:ℤ)*↑((v.M*(p.d.bM+4))/B)) ≤ 0) :
    ((r.times (A*B)).add (p.toll A B k)).Holds v := by
  rw [Row.Holds,adjust_dot]
  have a := mul_le_mul_of_nonneg_left h (show 0 ≤ (A:ℤ)*B by positivity)
  have d := debit (2*v.n) (v.M*(p.d.bM+4)) (limit p.boost p.d) p.d.bM A B
  have d := Int.ofNat_le.mpr d
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at d
  have b := mul_le_mul_of_nonneg_left d (Int.natCast_nonneg k)
  ring_nf at a b ⊢
  omega

theorem split_orders {b : Bool} (hc : v.Condition) (h : ¬Covered v b)
    (hs : p.Sound) (hm : p.boost = b)
    (hp : 0 < A ∧ 0 < B ∧ p.drop = A+B+2 ∧ p.μ = 0 ∧ p.ν = 0) :
    (p.marginAt A B).Holds v ∨ (p.floorAt A B).Holds v ∨ p.ceilingRow.Holds v := by
  have hh : (p.selectOrders v A B).Sound := ⟨hs.safe,hs.match_eq,hs.checked⟩
  rcases (p.selectOrders v A B).omitted v hc h hh hm with h₁|h₁|h₁|h₁
  · left
    apply adjust_nonpos
    rw [Row.Holds,margin_dot,shift_yield _ _ _ _ hp.2.2.2] at h₁
    rw [margin_dot]
    simp only [selectOrders,invoice] at h₁ ⊢
    ring_nf at h₁ ⊢
    exact h₁
  · right; left
    apply adjust_nonpos
    rw [Row.Holds,floor_dot,shift_yield _ _ _ _ hp.2.2.2] at h₁
    rw [floor_dot]
    simp only [selectOrders] at h₁
    ring_nf at h₁ ⊢
    exact h₁
  · exact (p.loss_strict v A B hp.1 hp.2.1 hp.2.2.1 h₁).elim
  · right; right
    rw [Row.Holds,ceiling_dot,shift_yield _ _ _ _ hp.2.2.2] at h₁
    rw [Row.Holds,ceiling_dot]
    have hx := Int.natCast_nonneg (limit p.boost p.d*((2*v.n)/A)+p.d.bM*((v.M*(p.d.bM+4))/B))
    simp only [Nat.cast_add,Nat.cast_mul] at hx
    omega
end Quartz72.Pressure.Deck.Adjust.Round
end
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72.Pressure.Deck.Adjust.Round
private theorem confirm {p : Round}
    (safe : p.Safe := by simp only [Safe,gain,charge_eq]; decide +kernel)
    (eq : p.Match := by unfold Match; decide +kernel)
    (ht : p.tests := by decide +kernel) : p.Sound :=
  ⟨safe,eq,p.by_tests ht⟩

private theorem splitRows {p : Round} {v : Profile} {A B : ℕ} {a b c : Row}
    (h : (p.marginAt A B).Holds v ∨ (p.floorAt A B).Holds v ∨ p.ceilingRow.Holds v)
    (ha : p.marginAt A B = a := by simp only [marginAt,toll,margin,yieldRow,limit,gain,charge_eq]; decide +kernel)
    (hb : p.floorAt A B = b := by simp only [floorAt,toll,floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel)
    (hc : p.ceilingRow = c := by simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel) :
    a.Holds v ∨ b.Holds v ∨ c.Holds v := by
  rwa [ha,hb,hc] at h

def r0 : Round := ⟨⟨118,29,80,0,31,26,11,31,24⟩,false,156,75,0,0,55791,3135,206570,2929,186441,35065,1848780,⟨932755,1220435,2509709,2347714,1882849,2597507⟩⟩
theorem sound0 : r0.Sound := confirm (p := r0)
theorem miss0 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨520033467386160,0,-191530131287040,-143617435889382,-212996712290544,302258488437360,8216744389840,-40685505850080,38449516430062679760⟩ v ∨
    Row.Holds ⟨49933119600,0,0,17307761562,-1331549856,-665774928,3310108480,-9986623920,-798702218574624⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,2,0,-5,15,65733280⟩ v :=
  splitRows (r0.split_orders v 17296 38493 hc h sound0 rfl (by decide +kernel))
def r1 : Round := ⟨⟨75,18,79,10,26,23,11,26,19⟩,false,241,75,0,0,96550,1273,53181,1143,45192,32473,2008230,⟨705809,689005,1330657,1567441,1499745,978885⟩⟩
theorem sound1 : r1.Sound := confirm (p := r1)
theorem miss1 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨910171277133300,0,35798003817360,411387754695696,285323128021560,-107389750799400,19316104696620,5858397435000,-26080247043573095460⟩ v ∨
    Row.Holds ⟨159774475500,0,0,70296649632,-29824568760,-23433589740,-14938905780,-4260652680,-2097900642778860⟩ v ∨
    Row.Holds ⟨-75,0,0,-33,14,10,7,2,71154454⟩ v :=
  splitRows (r1.split_orders v 34130 62418 hc h sound1 rfl (by decide +kernel))
def r2 : Round := ⟨⟨75,18,80,10,33,21,6,33,33⟩,false,227,65,0,0,112513,1273,53181,1143,45192,30653,1558797,⟨685180,670020,1507297,1439327,1273292,1366634⟩⟩
theorem sound2 : r2.Sound := confirm (p := r2)
theorem miss2 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨1161736833331104,0,40613424697680,484566577912116,358981417946202,-129159263293176,-19133411726793,34210648640460,-29996202970858854774⟩ v ∨
    Row.Holds ⟨174134076870,0,0,83043392334,5357971596,-29468843778,5316192639,-13394928990,-2160454701868110⟩ v ∨
    Row.Holds ⟨-65,0,0,-31,-2,10,-2,5,70976120⟩ v :=
  splitRows (r2.split_orders v 34217 78294 hc h sound2 rfl (by decide +kernel))
def r3 : Round := ⟨⟨126,29,89,0,25,21,11,25,25⟩,false,140,75,0,0,72823,3375,235970,3161,213933,33121,1666764,⟨1005444,1299707,2345637,2223537,1949166,2679967⟩⟩
theorem sound3 : r3.Sound := confirm (p := r3)
theorem miss3 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨959002092949098,0,-345277174634234,-267946494933402,-380106094256028,515550849796322,11606282134337,-66692752160602,70468239107388548914⟩ v ∨
    Row.Holds ⟨88002188850,0,0,24638175178,4693450072,-1173362518,4676001497,-11733625180,-754730238827960⟩ v ∨
    Row.Holds ⟨-75,0,0,-21,-4,0,-4,10,64128274⟩ v :=
  splitRows (r3.split_orders v 24067 48754 hc h sound3 rfl (by decide +kernel))
def r4 : Round := ⟨⟨118,29,80,0,30,25,14,30,20⟩,false,158,83,0,0,52157,3135,206570,2929,186441,35477,2136160,⟨943875,1235267,2502186,2339364,2017409,2489642⟩⟩
theorem sound4 : r4.Sound := confirm (p := r4)
theorem miss4 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨472981640080716,0,-170482163680512,-127135172298852,-191702919771468,269042164558308,7929248208588,-39955001928912,34231330456817780124⟩ v ∨
    Row.Holds ⟨48560082588,0,0,14624381520,-2925306180,-585061236,2908647540,-6435673596,-701873392257288⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-5,11,65733280⟩ v :=
  splitRows (r4.split_orders v 16332 35823 hc h sound4 rfl (by decide +kernel))
def r5 : Round := ⟨⟨118,29,80,0,32,25,14,32,22⟩,false,152,83,0,0,63057,3135,206570,2929,186441,34241,2058520,⟨910515,1190771,2486870,2255340,1944263,2466300⟩⟩
theorem sound5 : r5.Sound := confirm (p := r5)
theorem miss5 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨662756781459312,0,-237071595101184,-176505391685120,-265347857552112,374128611019056,6136466927760,-55469758995936,47571176370719891088⟩ v ∨
    Row.Holds ⟨70210601712,0,0,21144975056,-2537732592,-845910864,5899074480,-9305019504,-1014803735284512⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,3,0,-7,11,65733280⟩ v :=
  splitRows (r5.split_orders v 19359 43696 hc h sound5 rfl (by decide +kernel))
def r6 : Round := ⟨⟨126,29,87,0,27,26,15,27,25⟩,false,142,127,0,0,69048,3375,235970,3161,213933,33549,3442566,⟨981041,1271360,2384561,2364398,2058229,2650143⟩⟩
theorem sound6 : r6.Sound := confirm (p := r6)
theorem miss6 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨853136017210353,0,-302731132753851,-230287081652274,-332944913359126,464756246058729,13331736914025,-65557908081230,61333410233201036605⟩ v ∨
    Row.Holds ⟨132429685483,0,0,27109065572,-1042753429,-1042753429,1024077448,-11470287719,-1042636640615952⟩ v ∨
    Row.Holds ⟨-127,0,0,-26,1,0,-1,11,64484942⟩ v :=
  splitRows (r6.split_orders v 22313 46733 hc h sound6 rfl (by decide +kernel))
def r7 : Round := ⟨⟨126,29,87,0,27,25,16,27,25⟩,false,142,127,0,0,69048,3375,235970,3161,213933,33549,3442566,⟨981041,1271360,2384561,2329789,2093863,2650143⟩⟩
theorem sound7 : r7.Sound := confirm (p := r7)
theorem miss7 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨853136017210353,0,-302731132753851,-229181763017534,-334050231993866,464756246058729,12226418279285,-68837367615435,61333410233201036605⟩ v ∨
    Row.Holds ⟨132429685483,0,0,26066312143,0,-1042753429,2066830877,-9384780861,-1042636640615952⟩ v ∨
    Row.Holds ⟨-127,0,0,-25,0,0,-2,9,64484942⟩ v :=
  splitRows (r7.split_orders v 22313 46733 hc h sound7 rfl (by decide +kernel))
def r8 : Round := ⟨⟨102,24,94,8,26,18,10,26,26⟩,false,184,36,0,0,71396,2275,129025,2100,114400,34300,744624,⟨964924,1056368,1869252,1860978,1879660,1869024⟩⟩
theorem sound8 : r8.Sound := confirm (p := r8)
theorem miss8 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨549626333442048,0,-102534661907712,97678990751520,-9021848231808,123229072915200,-9901618215552,-20947821111936,13395610141394867712⟩ v ∨
    Row.Holds ⟨40366211328,0,0,29150875416,0,-10091552832,-18195840,0,-897159229870464⟩ v ∨
    Row.Holds ⟨-36,0,0,-26,0,8,0,0,67430876⟩ v :=
  splitRows (r8.split_orders v 23328 48066 hc h sound8 rfl (by decide +kernel))
def r9 : Round := ⟨⟨126,30,88,0,23,20,14,23,23⟩,false,135,75,0,0,75969,3472,243536,3255,221030,32550,1652130,⟨968435,1255865,2214747,2126646,1993208,2542932⟩⟩
theorem sound9 : r9.Sound := confirm (p := r9)
theorem miss9 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨1019647216465920,0,-371397505358880,-284061314917296,-411719777050176,563589221418720,11818858036734,-79933870773792,75488270027844945600⟩ v ∨
    Row.Holds ⟨96909901200,0,0,25840328544,3876396048,-1292132016,3860429517,-7752792096,-1061556226272864⟩ v ∨
    Row.Holds ⟨-75,0,0,-20,-3,0,-3,6,64306608⟩ v :=
  splitRows (r9.split_orders v 25711 50256 hc h sound9 rfl (by decide +kernel))
def r10 : Round := ⟨⟨126,29,89,0,24,21,14,24,24⟩,false,139,75,0,0,74711,3375,235970,3161,213933,32907,1655388,⟨998858,1291004,2296952,2208630,2039184,2629358⟩⟩
theorem sound10 : r10.Sound := confirm (p := r10)
theorem miss10 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨1009522622473218,0,-362927107755444,-281553086220878,-400022828267398,541904859525252,12366029268758,-75658573602342,74061927685530771644⟩ v ∨
    Row.Holds ⟨93170993550,0,0,26085491298,3726839742,-1242279914,3710051838,-8695959398,-799059286283080⟩ v ∨
    Row.Holds ⟨-75,0,0,-21,-3,0,-3,7,64128274⟩ v :=
  splitRows (r10.split_orders v 24982 49727 hc h sound10 rfl (by decide +kernel))
def r11 : Round := ⟨⟨126,30,89,0,28,21,13,28,26⟩,false,139,75,0,0,68311,3472,243536,3255,221030,33418,1698810,⟨1013375,1313525,2474928,2248397,2042607,2746047⟩⟩
theorem sound11 : r11.Sound := confirm (p := r11)
theorem miss11 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨819518804482920,0,-304602334454700,-236638612202780,-335463427210880,455853148804620,6850810270246,-62467073446692,62157350854060071632⟩ v ∨
    Row.Holds ⟨76112527350,0,0,21308905282,5074168490,-1014833698,7084269038,-8118669584,-652761331227560⟩ v ∨
    Row.Holds ⟨-75,0,0,-21,-5,0,-7,8,64128274⟩ v :=
  splitRows (r11.split_orders v 21838 46471 hc h sound11 rfl (by decide +kernel))
def r12 : Round := ⟨⟨127,30,92,1,26,22,13,26,25⟩,false,165,75,0,0,16799,3503,247473,3285,224720,39255,2002230,⟨1208930,1543625,2786840,2683109,2437997,3119667⟩⟩
theorem sound12 : r12.Sound := confirm (p := r12)
theorem miss12 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨65096949893670,0,-23131690522470,-16372966570434,-24745680479808,34520779935810,749288483964,-4763803356288,4663481640226562970⟩ v ∨
    Row.Holds ⟨5183455950,0,0,1589094426,138225492,-138225492,201717558,-552901968,-52772626801458⟩ v ∨
    Row.Holds ⟨-75,0,0,-23,-2,1,-3,8,64117556⟩ v :=
  splitRows (r12.split_orders v 7206 9591 hc h sound12 rfl (by decide +kernel))
def r13 : Round := ⟨⟨125,29,90,0,17,10,10,17,30⟩,false,147,18,0,0,61175,3345,232190,3132,210395,34443,309540,⟨1071185,1384501,2213749,1993500,2035067,3008983⟩⟩
theorem sound13 : r13.Sound := confirm (p := r13)
theorem miss13 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨285547305897984,0,-288198263382016,-243430583072164,-300438475470848,420613681692672,18852976150528,-38234680686592,59086748671925731328⟩ v ∨
    Row.Holds ⟨16556986368,0,0,9196252820,18396651520,-919832576,6429323264,0,-307053911357440⟩ v ∨
    Row.Holds ⟨-18,0,0,-10,-20,0,-7,0,63949940⟩ v :=
  splitRows (r13.split_orders v 26624 34549 hc h sound13 rfl (by decide +kernel))
def r14 : Round := ⟨⟨110,26,75,0,23,22,9,23,20⟩,false,165,10,0,0,73789,2646,161910,2457,144846,33642,155481,⟨844026,1101998,2050781,2035135,1651666,2256715⟩⟩
theorem sound14 : r14.Sound := confirm (p := r14)
theorem miss14 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨220570435028658,0,-314476128779384,-235364568889334,-352134466003008,491206515200856,21415972293326,-65677788249294,63318832998232068764⟩ v ∨
    Row.Holds ⟨12190320220,0,0,26816459040,-2438064044,-1219032022,1203523789,-15847416286,-1271157831260720⟩ v ∨
    Row.Holds ⟨-10,0,0,-22,2,0,-1,13,66624950⟩ v :=
  splitRows (r14.split_orders v 24973 48814 hc h sound14 rfl (by decide +kernel))
def r15 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,176,94,0,0,19459,3135,206570,2929,186441,39185,2793075,⟨1242540,1368755,2372410,2591436,2335725,2607541⟩⟩
theorem sound15 : r15.Sound := confirm (p := r15)
theorem miss15 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨75759148724430,0,-10739952664230,9292748992878,-1370415066810,13607145193020,-1601686710728,-1581359428848,1450656286712871630⟩ v ∨
    Row.Holds ⟨7998697068,0,0,2892274056,0,-850925220,-516502780,-595647654,-93873729900312⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65636818⟩ v :=
  splitRows (r15.split_orders v 6638 12819 hc h sound15 rfl (by decide +kernel))
def r16 : Round := ⟨⟨118,29,80,0,26,26,8,26,20⟩,false,179,83,0,0,14009,3135,206570,2929,186441,39803,2407900,⟨1060635,1391003,2648361,2674659,2025559,2807078⟩⟩
theorem sound16 : r16.Sound := confirm (p := r16)
theorem miss16 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨42289772152368,0,-15597212440576,-11756905367584,-17526704628784,24614350882784,982055142276,-3179892261728,3137787075537113792⟩ v ∨
    Row.Holds ⟨3918565456,0,0,1227208736,-283269792,-47211632,-6520020,-849809376,-56637812021856⟩ v ∨
    Row.Holds ⟨-83,0,0,-26,6,0,0,18,65733280⟩ v :=
  splitRows (r16.split_orders v 8359 5648 hc h sound16 rfl (by decide +kernel))
def r17 : Round := ⟨⟨123,30,89,2,26,28,10,26,29⟩,false,172,75,0,0,10526,3379,231911,3165,210140,39973,2083920,⟨1144290,1441967,2639675,2817156,2235548,3076779⟩⟩
theorem sound17 : r17.Sound := confirm (p := r17)
theorem miss17 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨19880399182125,0,-6474378004975,-3834696473825,-6516115631300,10032450837575,142508374515,-1260611163000,1260467672607641350⟩ v ∨
    Row.Holds ⟨1631225625,0,0,652320750,-21749675,-65249025,-93003920,-347994800,-28243584213125⟩ v ∨
    Row.Holds ⟨-75,0,0,-30,1,2,4,16,65176842⟩ v :=
  splitRows (r17.split_orders v 7699 2825 hc h sound17 rfl (by decide +kernel))
def r18 : Round := ⟨⟨128,31,87,0,27,27,10,27,25⟩,false,163,127,0,0,11816,3632,259232,3410,235755,39596,4097876,⟨1146810,1498350,2809215,2830464,2230163,3143846⟩⟩
theorem sound18 : r18.Sound := confirm (p := r18)
theorem miss18 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨27307535155200,0,-10313199288000,-7723919571600,-11517021952800,16206456024000,349501897872,-2136657613200,2078602793799890400⟩ v ∨
    Row.Holds ⟨3725824400,0,0,791912700,-58674400,-29337200,-6916968,-498732400,-37024426516000⟩ v ∨
    Row.Holds ⟨-127,0,0,-27,2,0,0,17,64484942⟩ v :=
  splitRows (r18.split_orders v 8264 3550 hc h sound18 rfl (by decide +kernel))
def r19 : Round := ⟨⟨128,31,87,0,24,27,11,24,25⟩,false,164,127,0,0,9857,3632,259232,3410,235755,39818,4121566,⟨1153335,1507045,2707035,2846842,2284043,3162283⟩⟩
theorem sound19 : r19.Sound := confirm (p := r19)
theorem miss19 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨16462208157120,0,-6225513885360,-4664114514972,-6953598567432,9782950391280,157221525096,-1307532162024,1254864556227912696⟩ v ∨
    Row.Holds ⟨2235278232,0,0,475090110,-35201232,-17600616,-57849912,-281609856,-22212505410480⟩ v ∨
    Row.Holds ⟨-127,0,0,-27,2,0,3,16,64484942⟩ v :=
  splitRows (r19.split_orders v 7512 2343 hc h sound19 rfl (by decide +kernel))
def r20 : Round := ⟨⟨118,29,104,8,31,25,8,31,30⟩,false,179,94,0,0,14009,3135,206570,2929,186441,39803,2838660,⟨1239059,1391003,2564929,2633448,2297717,2572242⟩⟩
theorem sound20 : r20.Sound := confirm (p := r20)
theorem miss20 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨38997425180304,0,-6563225942208,3057137644896,-2514080447496,8765913404016,-885847400649,-971715439872,997902347333680224⟩ v ∨
    Row.Holds ⟨4060333008,0,0,1425133512,-129585096,-388755288,-96614019,-388755288,-48115550875248⟩ v ∨
    Row.Holds ⟨-94,0,0,-33,3,8,2,9,65647536⟩ v :=
  splitRows (r20.split_orders v 9423 4584 hc h sound20 rfl (by decide +kernel))
def r21 : Round := ⟨⟨118,29,101,7,0,25,10,0,32⟩,false,181,94,0,0,10376,3135,206570,2929,186441,40215,2869050,⟨1228730,1405835,1514930,2661456,2371375,2758105⟩⟩
theorem sound21 : r21.Sound := confirm (p := r21)
theorem miss21 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨9451462680,0,-1837110165,321675847,-1002540077,2548801695,-1455892042,-328191347,301716584525180⟩ v ∨
    Row.Holds ⟨975062,0,0,331872,0,-82984,-331936,-82984,-11665807736⟩ v ∨
    Row.Holds ⟨-94,0,0,-32,0,7,32,8,65658254⟩ v :=
  splitRows (r21.split_orders v 10373 1 hc h sound21 rfl (by decide +kernel))
def r22 : Round := ⟨⟨118,29,80,0,27,26,11,27,20⟩,false,179,83,0,0,14009,3135,206570,2929,186441,39803,2407900,⟨1060635,1391003,2688116,2674659,2148039,2807078⟩⟩
theorem sound22 : r22.Sound := confirm (p := r22)
theorem miss22 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨39003553919550,0,-14385197305600,-10842537593934,-16164754129150,22701639497900,835686272850,-3066512253750,2893958542690470200⟩ v ∨
    Row.Holds ⟨3614064850,0,0,1131865222,-261257700,-43542950,35717000,-653144250,-52236648311100⟩ v ∨
    Row.Holds ⟨-83,0,0,-26,6,0,-1,15,65733280⟩ v :=
  splitRows (r22.split_orders v 9350 4657 hc h sound22 rfl (by decide +kernel))
def r23 : Round := ⟨⟨128,31,87,0,16,27,11,16,25⟩,false,165,127,0,0,7898,3632,259232,3410,235755,40040,4145256,⟨1159860,1515740,2419294,2863220,2297330,3180720⟩⟩
theorem sound23 : r23.Sound := confirm (p := r23)
theorem miss23 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨2990726729280,0,-1132488453600,-848664488160,-1265187027600,1779624712800,-84618397080,-237870945000,228296074556055600⟩ v ∨
    Row.Holds ⟨404141940,0,0,85896936,-6364440,-3182220,-37394820,-50915520,-4016057106600⟩ v ∨
    Row.Holds ⟨-127,0,0,-27,2,0,11,16,64484942⟩ v :=
  splitRows (r23.split_orders v 7470 426 hc h sound23 rfl (by decide +kernel))
def r24 : Round := ⟨⟨118,29,104,8,27,25,9,27,33⟩,false,180,94,0,0,12192,3135,206570,2929,186441,40009,2853855,⟨1245527,1398419,2418490,2647452,2351665,2704042⟩⟩
theorem sound24 : r24.Sound := confirm (p := r24)
theorem miss24 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨25992211584339,0,-4381522213068,2033857543542,-1621735225110,5852432336751,-619559605665,-695950520265,666593874407089629⟩ v ∨
    Row.Holds ⟨2693817126,0,0,945491811,0,-257918661,-179486307,-229261032,-31922134149906⟩ v ∨
    Row.Holds ⟨-94,0,0,-33,0,8,6,8,65647536⟩ v :=
  splitRows (r24.split_orders v 9009 3181 hc h sound24 rfl (by decide +kernel))
def r25 : Round := ⟨⟨118,29,80,0,25,26,9,25,20⟩,false,180,83,0,0,12192,3135,206570,2929,186441,40009,2420840,⟨1066195,1398419,2622549,2688874,2077143,2822194⟩⟩
theorem sound25 : r25.Sound := confirm (p := r25)
theorem miss25 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨31960863936087,0,-11799181537984,-8896805843117,-13260654280134,18620583364631,720767131331,-2430058030702,2373903528368322733⟩ v ∨
    Row.Holds ⟨2947806503,0,0,923158782,-213094446,-35515741,-40861166,-603767597,-42606742816578⟩ v ∨
    Row.Holds ⟨-83,0,0,-26,6,0,1,17,65733280⟩ v :=
  splitRows (r25.split_orders v 7373 4817 hc h sound25 rfl (by decide +kernel))
def r26 : Round := ⟨⟨118,29,80,0,29,26,10,29,20⟩,false,180,83,0,0,12192,3135,206570,2929,186441,40009,2420840,⟨1066195,1398419,2783172,2688874,2118237,2822194⟩⟩
theorem sound26 : r26.Sound := confirm (p := r26)
theorem miss26 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨26390507099112,0,-9742739894784,-7345588086892,-10949497223184,15375261396456,414061573068,-2038349492712,1960163468775161208⟩ v ∨
    Row.Holds ⟨2434042728,0,0,762279932,-175954896,-29325816,79467804,-469213056,-35180949770928⟩ v ∨
    Row.Holds ⟨-83,0,0,-26,6,0,-3,16,65733280⟩ v :=
  splitRows (r26.split_orders v 8892 3298 hc h sound26 rfl (by decide +kernel))
def r27 : Round := ⟨⟨118,29,80,0,25,27,10,25,25⟩,false,180,65,0,0,12192,3135,206570,2929,186441,40009,1766819,⟨1066195,1398419,2622549,2730542,2118237,3019592⟩⟩
theorem sound27 : r27.Sound := confirm (p := r27)
theorem miss27 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨26489799700224,0,-10555176411136,-8010703971456,-11725756861952,16657387773824,644740209050,-2155616719872,2123619375147528832⟩ v ∨
    Row.Holds ⟨2065132160,0,0,857620224,-63542528,-31771264,-69642678,-540111488,-38114651027712⟩ v ∨
    Row.Holds ⟨-65,0,0,-27,2,0,2,17,65733280⟩ v :=
  splitRows (r27.split_orders v 8414 3776 hc h sound27 rfl (by decide +kernel))
def r28 : Round := ⟨⟨118,29,83,1,25,26,11,25,25⟩,false,180,75,0,0,12192,3135,206570,2929,186441,40009,2121804,⟨1087880,1398419,2586962,2688874,2193754,2940564⟩⟩
theorem sound28 : r28.Sound := confirm (p := r28)
theorem miss28 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨28294328151579,0,-9997476728511,-6775913327522,-10678990434892,15590950009618,463491024881,-2092799848694,1982667824018885315⟩ v ∨
    Row.Holds ⟨2414546175,0,0,869027697,-64387898,-64387898,-70420623,-450715286,-38276673724060⟩ v ∨
    Row.Holds ⟨-75,0,0,-27,2,1,2,14,65722562⟩ v :=
  splitRows (r28.split_orders v 8321 3869 hc h sound28 rfl (by decide +kernel))
def r29 : Round := ⟨⟨118,29,86,2,25,26,11,25,22⟩,false,180,83,0,0,12192,3135,206570,2929,186441,40009,2420840,⟨1109774,1398419,2551397,2688874,2227967,2743401⟩⟩
theorem sound29 : r29.Sound := confirm (p := r29)
theorem miss29 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨28822091809392,0,-9244680495120,-5459822786096,-9434797848336,14229111668688,316449551250,-1896369353760,1802352980840220816⟩ v ∨
    Row.Holds ⟨2658312048,0,0,896565376,-192167136,-96083568,-102143118,-416362128,-37735924552032⟩ v ∨
    Row.Holds ⟨-83,0,0,-28,6,2,3,13,65711844⟩ v :=
  splitRows (r29.split_orders v 8358 3832 hc h sound29 rfl (by decide +kernel))
def r30 : Round := ⟨⟨118,29,80,0,24,27,13,24,25⟩,false,156,65,0,0,55791,3135,206570,2929,186441,35065,1538555,⟨932755,1220435,2258804,2384294,1956000,2632088⟩⟩
theorem sound30 : r30.Sound := confirm (p := r30)
theorem miss30 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨522785349230760,0,-203052492023040,-153306917539272,-224399542804272,320442213973860,13867801264020,-44196102754848,40762620877153501260⟩ v ∨
    Row.Holds ⟨45878795820,0,0,19055380572,-1411655256,-705827628,-2130514980,-9881586792,-846751760551224⟩ v ∨
    Row.Holds ⟨-65,0,0,-27,2,0,3,14,65733280⟩ v :=
  splitRows (r30.split_orders v 19393 36396 hc h sound30 rfl (by decide +kernel))
def r31 : Round := ⟨⟨118,29,80,0,21,27,11,21,25⟩,false,182,65,0,0,8559,3135,206570,2929,186441,40421,1785841,⟨1077315,1413251,2493030,2759396,2182629,3051884⟩⟩
theorem sound31 : r31.Sound := confirm (p := r31)
theorem miss31 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨6687439753680,0,-2669622923520,-2026988604000,-2966786310600,4212998676180,30358164375,-556031048580,537191767382620140⟩ v ∨
    Row.Holds ⟨516543300,0,0,214506900,-15893640,-7946820,-51616845,-127149120,-9533466187560⟩ v ∨
    Row.Holds ⟨-65,0,0,-27,2,0,6,16,65733280⟩ v :=
  splitRows (r31.split_orders v 7497 1060 hc h sound31 rfl (by decide +kernel))
def r32 : Round := ⟨⟨118,29,80,0,23,27,12,23,25⟩,false,181,65,0,0,10376,3135,206570,2929,186441,40215,1776330,⟨1071755,1405835,2557533,2744969,2213043,3035738⟩⟩
theorem sound32 : r32.Sound := confirm (p := r32)
theorem miss32 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨10976285642880,0,-4377698795520,-3322754973696,-4864096669056,6908555911680,125930870014,-934283843456,880828528067367680⟩ v ∨
    Row.Holds ⟨851743360,0,0,353721600,-26207488,-13103744,-57943118,-196556160,-15720011319552⟩ v ∨
    Row.Holds ⟨-65,0,0,-27,2,0,4,15,65733280⟩ v :=
  splitRows (r32.split_orders v 8902 1472 hc h sound32 rfl (by decide +kernel))
def r33 : Round := ⟨⟨117,28,80,0,25,25,10,25,23⟩,false,162,76,0,0,53472,3016,196533,2814,177072,35538,1899324,⟨951474,1242240,2330897,2350800,1876988,2602783⟩⟩
theorem sound33 : r33.Sound := confirm (p := r33)
theorem miss33 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨507072696057756,0,-183939772172814,-139306106077290,-204368457310611,286603831059966,12135425780937,-37486855476282,37122014902707299874⟩ v ∨
    Row.Holds ⟨48077913804,0,0,15813313275,-1265208258,-632604129,-12811475,-9489061935,-675992548395723⟩ v ∨
    Row.Holds ⟨-76,0,0,-25,2,0,0,15,65733280⟩ v :=
  splitRows (r33.split_orders v 17671 35799 hc h sound33 rfl (by decide +kernel))
def r34 : Round := ⟨⟨125,30,86,0,23,26,11,23,25⟩,false,146,75,0,0,56476,3441,239630,3225,217370,34761,1780500,⟨1001981,1304306,2318412,2437423,1977288,2737109⟩⟩
theorem sound34 : r34.Sound := confirm (p := r34)
theorem miss34 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨601544823123600,0,-220018798839600,-166963102919544,-243395773473936,340316847126000,10288902102888,-44596880816640,44507694892937633760⟩ v ∨
    Row.Holds ⟨54581691600,0,0,18919751032,-727755888,-727755888,-2195623080,-10916338320,-762070305875088⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,1,0,3,15,64663276⟩ v :=
  splitRows (r34.split_orders v 19896 36578 hc h sound34 rfl (by decide +kernel))
def r35 : Round := ⟨⟨117,28,80,0,25,25,11,25,23⟩,false,162,76,0,0,53472,3016,196533,2814,177072,35538,1899324,⟨951474,1242240,2330897,2350800,1913702,2602783⟩⟩
theorem sound35 : r35.Sound := confirm (p := r35)
theorem miss35 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨507072696057756,0,-183939772172814,-139306106077290,-204368457310611,286603831059966,12135425780937,-38230797931986,37122014902707299874⟩ v ∨
    Row.Holds ⟨48077913804,0,0,15813313275,-1265208258,-632604129,-12811475,-8856457806,-675992548395723⟩ v ∨
    Row.Holds ⟨-76,0,0,-25,2,0,0,14,65733280⟩ v :=
  splitRows (r35.split_orders v 17671 35799 hc h sound35 rfl (by decide +kernel))
def r36 : Round := ⟨⟨105,25,71,0,25,21,6,25,15⟩,false,170,87,0,0,81012,2431,142090,2250,126475,33020,2191410,⟨780845,1021670,2006507,1893092,1448760,1967788⟩⟩
theorem sound36 : r36.Sound := confirm (p := r36)
theorem miss36 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨989350572657330,0,-349698900180825,-258563971239402,-396152621828016,552156158180250,26462275373165,-74009980460568,70051921572408567825⟩ v ∨
    Row.Holds ⟨126331586487,0,0,30491119371,-8712523206,-1452087201,5788938379,-21781308015,-1598371917715941⟩ v ∨
    Row.Holds ⟨-87,0,0,-21,6,0,-4,15,67338286⟩ v :=
  splitRows (r36.split_orders v 26773 54237 hc h sound36 rfl (by decide +kernel))
def r37 : Round := ⟨⟨128,31,87,0,30,27,10,30,25⟩,false,163,127,0,0,11816,3632,259232,3410,235755,39596,4097876,⟨1146810,1498350,2929733,2830464,2230163,3143846⟩⟩
theorem sound37 : r37.Sound := confirm (p := r37)
theorem miss37 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨26688926942208,0,-10079570374020,-7549636485366,-11256122375862,15839324873460,220361817227,-2088255077403,2031515396402623866⟩ v ∨
    Row.Holds ⟨3641421851,0,0,773955771,-57345226,-28672613,77448819,-487434421,-36185697784390⟩ v ∨
    Row.Holds ⟨-127,0,0,-27,2,0,-3,17,64484942⟩ v :=
  splitRows (r37.split_orders v 8401 3413 hc h sound37 rfl (by decide +kernel))
def r38 : Round := ⟨⟨118,29,80,0,28,26,14,28,26⟩,false,180,83,0,0,12192,3135,206570,2929,186441,40009,2420840,⟨1066195,1398419,2742557,2688874,2285611,3059139⟩⟩
theorem sound38 : r38.Sound := confirm (p := r38)
theorem miss38 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨31098018705975,0,-11480639851200,-8656916990865,-12795219835125,18117884765175,633847286755,-2655526901625,2309815419226632525⟩ v ∨
    Row.Holds ⟨2868224775,0,0,898228890,0,-34556925,62210170,-414683100,-41456491531650⟩ v ∨
    Row.Holds ⟨-83,0,0,-26,0,0,-2,12,65733280⟩ v :=
  splitRows (r38.split_orders v 7705 4485 hc h sound38 rfl (by decide +kernel))
def r39 : Round := ⟨⟨118,29,80,0,0,26,11,0,26⟩,false,182,83,0,0,8559,3135,206570,2929,186441,40421,2446720,⟨1077315,1413251,1743938,2717304,2182629,3091843⟩⟩
theorem sound39 : r39.Sound := confirm (p := r39)
theorem miss39 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨7770755988,0,-2874268416,-2167685384,-3204555684,4535954844,-663774480,-612951840,578371318555812⟩ v ∨
    Row.Holds ⟨710148,0,0,222404,0,-8556,-222456,-128340,-10264273848⟩ v ∨
    Row.Holds ⟨-83,0,0,-26,0,0,26,15,65733280⟩ v :=
  splitRows (r39.split_orders v 8556 1 hc h sound39 rfl (by decide +kernel))
def r40 : Round := ⟨⟨118,29,80,0,24,26,11,24,20⟩,false,181,83,0,0,10376,3135,206570,2929,186441,40215,2433780,⟨1071755,1405835,2596779,2703089,2171099,2837310⟩⟩
theorem sound40 : r40.Sound := confirm (p := r40)
theorem miss40 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨18094267908360,0,-6686392043520,-5042247471576,-7515606329784,10551962443680,306855984960,-1425721794840,1345356347449549680⟩ v ∨
    Row.Holds ⟨1661190552,0,0,520239720,-120086064,-20014344,-45278352,-300215160,-24010367894352⟩ v ∨
    Row.Holds ⟨-83,0,0,-26,6,0,2,15,65733280⟩ v :=
  splitRows (r40.split_orders v 7812 2562 hc h sound40 rfl (by decide +kernel))
def r41 : Round := ⟨⟨118,29,80,0,25,27,12,25,25⟩,false,155,65,0,0,57607,3135,206570,2929,186441,34859,1529044,⟨927195,1213019,2279949,2369867,1907569,2615942⟩⟩
theorem sound41 : r41.Sound := confirm (p := r41)
theorem miss41 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨547908611988276,0,-212550684132864,-160441748224758,-234836886315948,335431548397176,14527937245900,-45055027917732,42664814468265465168⟩ v ∨
    Row.Holds ⟨48336719340,0,0,20076273630,-1487283672,-743641836,-1501444372,-11154627540,-892115877692088⟩ v ∨
    Row.Holds ⟨-65,0,0,-27,2,0,2,15,65733280⟩ v :=
  splitRows (r41.split_orders v 19532 38073 hc h sound41 rfl (by decide +kernel))
def r42 : Round := ⟨⟨113,26,80,0,23,23,9,23,22⟩,false,145,75,0,0,102530,2727,170982,2535,153270,30375,1588086,⟨831681,1076913,1955550,1969284,1587891,2206690⟩⟩
theorem sound42 : r42.Sound := confirm (p := r42)
theorem miss42 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨1624097595632400,0,-577185784531200,-456101480646600,-630257823479600,859169679264000,31670234631900,-103223221081200,117691065337760317600⟩ v ∨
    Row.Holds ⟨176522370000,0,0,54130406712,-2353631600,-2353631600,-21548700,-32950842400,-1281088740774800⟩ v ∨
    Row.Holds ⟨-75,0,0,-23,1,0,0,14,65733280⟩ v :=
  splitRows (r42.split_orders v 34700 67828 hc h sound42 rfl (by decide +kernel))
def r43 : Round := ⟨⟨126,31,87,0,28,27,15,28,25⟩,false,121,127,0,0,96799,3568,251072,3348,228098,29968,3102896,⟨872760,1133160,2164961,2140257,1837342,2365636⟩⟩
theorem sound43 : r43.Sound := confirm (p := r43)
theorem miss43 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨1432672520339840,0,-530649641978400,-403520395606214,-581422052999490,818716590480960,9896169845856,-115546717933246,107080622589624501792⟩ v ∨
    Row.Holds ⟨258803780842,0,0,55017588586,-4075650092,-2037825046,2010097430,-24453900552,-2037596809594848⟩ v ∨
    Row.Holds ⟨-127,0,0,-27,2,0,-1,12,64484942⟩ v :=
  splitRows (r43.split_orders v 30946 65851 hc h sound43 rfl (by decide +kernel))
def r44 : Round := ⟨⟨125,30,90,0,19,20,9,19,39⟩,false,143,18,0,0,62193,3441,239630,3225,217370,34113,310743,⟨1059440,1372550,2262031,2304256,1985120,3291506⟩⟩
theorem sound44 : r44.Sound := confirm (p := r44)
theorem miss44 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨289401201483624,0,-298770521369040,-238114369298226,-323573121611592,436977293158800,7330124871000,-53537471311848,61232380632050984880⟩ v ∨
    Row.Holds ⟨17175655152,0,0,19081357566,18129858216,-954203064,-966232800,-10496233704,-318527295809160⟩ v ∨
    Row.Holds ⟨-18,0,0,-20,-19,0,1,11,63949940⟩ v :=
  splitRows (r44.split_orders v 27528 34663 hc h sound44 rfl (by decide +kernel))
def r45 : Round := ⟨⟨84,21,60,0,16,16,15,16,14⟩,false,216,35,0,0,83667,1639,77000,1491,66710,33459,754320,⟨694061,910781,1602273,1619131,1651636,1792297⟩⟩
theorem sound45 : r45.Sound := confirm (p := r45)
theorem miss45 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨682093431961830,0,-354709207248480,-283217963963316,-392949452348856,524674035721710,27257809036092,-107964369448776,72125871955718487324⟩ v ∨
    Row.Holds ⟨57285078690,0,0,26185785376,-3273433068,-1636716534,-9981120,-1636716534,-507257735083416⟩ v ∨
    Row.Holds ⟨-35,0,0,-16,2,0,0,1,69299960⟩ v :=
  splitRows (r45.split_orders v 31191 52474 hc h sound45 rfl (by decide +kernel))
def r46 : Round := ⟨⟨125,29,90,0,12,12,12,12,38⟩,false,144,10,0,0,66812,3345,232190,3132,210395,33804,150513,⟨1051070,1357948,2014204,2017414,2066045,3219146⟩⟩
theorem sound46 : r46.Sound := confirm (p := r46)
theorem miss46 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨207795293214000,0,-340045987996000,-281329797349440,-357719895896000,496283333832000,3321991898400,-53887135742000,69695432262957158000⟩ v ∨
    Row.Holds ⟨11080820000,0,0,13294657640,28810132000,-1108082000,-6950400,0,-369894392830000⟩ v ∨
    Row.Holds ⟨-10,0,0,-12,-26,0,0,0,63949940⟩ v :=
  splitRows (r46.split_orders v 36200 30610 hc h sound46 rfl (by decide +kernel))
def r47 : Round := ⟨⟨124,30,104,5,0,1,1,20,21⟩,true,147,11,0,0,56146,3410,235755,3195,213740,34800,178122,⟨1167770,1384325,2141410,2172087,2176467,2376643⟩⟩
theorem sound47 : r47.Sound := confirm (p := r47)
theorem miss47 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨11491236954,0,-12158047365,-3199479166,-11484387508,16420143210,-231477589,-245906340,2271046910425615⟩ v ∨
    Row.Holds ⟨617573,0,0,1178961,0,-336858,-56143,0,-18386158784⟩ v ∨
    Row.Holds ⟨-11,0,0,-21,0,5,1,0,64074684⟩ v :=
  splitRows (r47.split_orders v 56143 1 hc h sound47 rfl (by decide +kernel))
def r48 : Round := ⟨⟨122,29,97,3,9,8,5,21,14⟩,true,154,74,0,0,52909,3255,221030,3045,199955,35385,1794555,⟨1138775,1396823,2264634,2233464,2158413,2295902⟩⟩
theorem sound48 : r48.Sound := confirm (p := r48)
theorem miss48 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨574547336330520,0,-179942338953216,-89950272185782,-191587602859616,250847352398160,2823188203200,-21689478355968,35266794116900497240⟩ v ∨
    Row.Holds ⟨51601768208,0,0,13945378754,-4183927152,-2789284768,694042384,-2091963576,-184871005138272⟩ v ∨
    Row.Holds ⟨-74,0,0,-20,6,3,-1,3,64274454⟩ v :=
  splitRows (r48.split_orders v 28024 24883 hc h sound48 rfl (by decide +kernel))
def r49 : Round := ⟨⟨118,29,95,3,0,0,0,12,14⟩,true,154,66,0,0,59424,3135,206570,2929,186441,34653,1549359,⟨1097648,1347920,1918435,1918435,1918435,2225242⟩⟩
theorem sound49 : r49.Sound := confirm (p := r49)
theorem miss49 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨43837189119,0,-14871412512,-9192151143,-14112546921,20451400938,0,0,2914386498828993⟩ v ∨
    Row.Holds ⟨3921786,0,0,713024,118842,-237684,0,0,-5793547500⟩ v ∨
    Row.Holds ⟨-66,0,0,-12,-2,3,0,0,64631122⟩ v :=
  splitRows (r49.split_orders v 59421 1 hc h sound49 rfl (by decide +kernel))
def r50 : Round := ⟨⟨126,31,92,0,0,7,7,0,7⟩,true,170,74,0,0,1680,3568,251072,3348,228098,40748,2077085,⟨1306650,1699575,2087261,2333847,2370134,2746979⟩⟩
theorem sound50 : r50.Sound := confirm (p := r50)
theorem miss50 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨1573473759,0,-658935225,-585903844,-692822364,948866724,-64816050,-60853299,135586731922278⟩ v ∨
    Row.Holds ⟨124098,0,0,11725,0,-1677,-11739,0,-181481586⟩ v ∨
    Row.Holds ⟨-74,0,0,-7,0,0,7,0,63593272⟩ v :=
  splitRows (r50.split_orders v 1677 1 hc h sound50 rfl (by decide +kernel))
def r51 : Round := ⟨⟨122,29,97,3,15,8,4,27,14⟩,true,153,74,0,0,54761,3255,221030,3045,199955,35175,1783370,⟨1131950,1388267,2448595,2219721,2109117,2281592⟩⟩
theorem sound51 : r51.Sound := confirm (p := r51)
theorem miss51 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨608245653372120,0,-190223896551138,-95017385744406,-202546440815994,265178866778910,12629892201264,-22335539158944,37275860993689222920⟩ v ∨
    Row.Holds ⟨54918590436,0,0,14841235962,-4452858684,-2968572456,5187978828,-2968572456,-196754013811224⟩ v ∨
    Row.Holds ⟨-74,0,0,-20,6,3,-7,4,64274454⟩ v :=
  splitRows (r51.split_orders v 24642 30117 hc h sound51 rfl (by decide +kernel))
def r52 : Round := ⟨⟨119,27,95,3,19,8,2,31,14⟩,true,144,74,0,0,88832,2982,196644,2781,177165,31725,1594215,⟨1001772,1220310,2291072,1959007,1794224,2001177⟩⟩
theorem sound52 : r52.Sound := confirm (p := r52)
theorem miss52 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨1442868530419035,0,-418512018821418,-199645151903567,-445288300507720,579319083132588,31873051470535,-48962179507487,81571267484078366023⟩ v ∨
    Row.Holds ⟨141713978314,0,0,38297850786,-11490322566,-7660215044,21049499720,-11490322566,-437725753205531⟩ v ∨
    Row.Holds ⟨-74,0,0,-20,6,3,-11,6,64631122⟩ v :=
  splitRows (r52.split_orders v 36823 52007 hc h sound52 rfl (by decide +kernel))
end Quartz72.Pressure.Deck.Adjust.Round
end
