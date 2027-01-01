import ProximityPrize.SubmissionLower.FixedShiftGlide19
set_option autoImplicit false
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
section
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset
def nb6U(u:ℕ):ℕ:=
 (if u≤13 then
 (if u≤8 then
 (if u≤5 then
 (if u≤4 then
 (if u≤3 then
 672756791320771145649760235694098708580049995252948199046141241900238182727811072 else
 1720901122240984693035944580963788353656000164497581711490394018799314106339104924034464881836032) else
 5137476095649788764108550977454895786125276572109653389952875016258254237856592679773895876694288730363032240128) else
 (if u≤7 then
 (if u≤6 then
 14635329919848735789258320087592305768279514835258099258319501091833857842498555978188355653500278823945458307500948867732471808 else
 890316012021595018359384249644722641216692692584741428707325240657271614710712810173907335771503000279537965879525724571500307267039789056) else
 1662281350272502711263955460939834132947992777136025682494770279872511750260562139286318215875117019560287342720907984752799611296799594902648426533486592)) else
 (if u≤11 then
 (if u≤10 then
 (if u≤9 then
 2248432322245682488912085371120893582630518371418942926695534178816193402748826167680415100381239235389679981612118363387958294183290700177232703941141670080919822663680 else
 3291813253791130111007277787912571633702040701722318099767189551088202318175290015422848866330108518429345117618270620917433856021700673979800270746268787537832725256411043284381597696) else
 7411247724236379745206094997012494341326838779360128619498941638681349694068671116555630222549896307911378094830257393613995566938837176646534768457008664767628015647475349021344470630299328248283136) else
 (if u≤12 then
 18353464582496374780910181309913216047873887143766357305075469302582949702876410778307752569678749214299595190473557778875637203825579948490877797625660066908402899008898411049937853982512678143599817179032325193728 else
 47174399143506129632467688341423637266572139645370919438477305607924271903300260511196164343789624589642799379190912980244750574165709377176791636213765521201537330003513651699899448788415717459426803944036344545464920804930960848840428003807079161107010776009793306079190106045578485647973509446142174173699883663360))) else
 (if u≤19 then
 (if u≤16 then
 (if u≤15 then
 (if u≤14 then
 377338756166922477328330665535305983752721833197092583301332797437696346863652619359541800154913184114381163105716868093343286708370545738112057241515430324644868395752575812528492231500397353273473157618268408856585400599202949513705740795141113730951994716691269786189343911532798534933841707458484585508110336 else
 22920156399739482143189481521701548657241687025833022854587519730585079301253537618904002989611283216576892550136284246772989762233160217127245241934298910692631791081025559807119239033064790153472504968226312237174681979841849291591293460245400239097845746941111801369891534739962448341258456306548736) else
 1367514203891597234055423978365507883402894022227599498286792890565613099255717335931308907101221410175463833065225971469864891514882245478651443172248505518499289684621578932975728602276595101314197913224016792320992122276000368023910779644376949493519963489180427866804779878218359247994880) else
 (if u≤18 then
 (if u≤17 then
 80439604793795351840569830648931855707134733529100635992199214988926331088391088554638732850851982619064315685490090519929603658365806092917852504442025328702507114734783041623644520488858868053125329870818703665139304291460510364204143125590780871536471737113149552666981194268672 else
 2134302133415945597054158601415820017633863985148627081967132603602696978310818560901098635418526933308492913176383527859960083437322411126911491188985005587794546983604180930286929616329131715020858841852905397277786496394422952758121915086493870425374720) else
 424452567163389212220866377742259941334690164315046650707303941605964541359346473689624946269485513596181173524110918489326595420774283920663449541765433996841984744163956892888873673504715516042511643320537688132765068820480)) else
 (if u≤22 then
 (if u≤21 then
 (if u≤20 then
 83697371405724843659074044889464861098645971013566918294840848127708317507239526079635762713726635187940467084155529055373197410342237520982873345204484793033951252849337556456948200286309056512 else
 2192722867428743366306432996733849170083072183334522178613087469562674332403851475440582053877856623858484727919521453925115777636995173584282729839976224285503617236992) else
 1016958317114950868478543650670719335091502794045146245454789587522315765394594593244610513252770113592156319709255214154566710408112993166714690852618240) else
 (if u≤23 then
 7904328669203539680242926815975944718958483196791486918872633628945682509343228806095520528917363954685694901707819095553074960565166741622431416320 else
 62295468582500291168244924917924425211871543839977153216123789729940537291177969133065324127698357994528611287111920077772091780489553981210624))))
def nag0(b u:ℕ):ℕ:=
 let θ:=200*b+1500*u
 if u≤24 then
  if b≤61 then max θ ((nb6U u >>> (17*b))%131072)
  else θ
 else if b≤33 then nau9 b u else θ
theorem nag0.base(b u:ℕ):200*b+1500*u≤nag0 b u:=by
 unfold nag0 nau9
 dsimp only
 split_ifs<;>omega
theorem nag0.low{b u:ℕ}(h:200*b+1500*u<nag0 b u)
  (hu:u≤24):b≤61∧nag0 b u=(nb6U u >>> (17*b))%131072:=by
 dsimp only[nag0] at *
 rw[if_pos hu] at *
 split_ifs at *<;>omega
theorem nag0.high{b u:ℕ}(h:200*b+1500*u<nag0 b u)
  (hu:25≤u):b≤33∧nag0 b u=nau9 b u:=by
 dsimp only[nag0] at *
 split_ifs at *<;>omega
end Aster71.Layers
end
end
section
set_option maxHeartbeats 30000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Finset

/- A row stores the costs at horizontal totals 0 through 63.  Each entry
occupies 18 bits.  Empty cells are zero, and the empty group is handled
explicitly as the initial state. -/
private def nn0Z (z : ℕ) : ℕ :=
  (if z ≤ 6 then
  (if z ≤ 3 then
  (if z ≤ 1 then
  (if z ≤ 0 then
  0 else
  0) else
  (if z ≤ 2 then
  0 else
  22044816666999165497730643763547644334682528976958317477786522681928620453441493270528)) else
  (if z ≤ 5 then
  (if z ≤ 4 then
  451122182881053708538595165287701208442807483907598125613575468696047687455496404767960224232567209984 else
  10774027168978596681720135939111269568893119949289481015267054160217395579056349729011737442122607787115436772320870400) else
  83644112537617472576931274370538274898908718469620657709441101284221129778381645380272338745365736108293912760618051426425756893897164490496701190578269424857424855040)) else
  (if z ≤ 10 then
  (if z ≤ 8 then
  (if z ≤ 7 then
  1609240145320642170354419294706449085350208431224303569636427440580943803151075026174379676181660430991837675030866839767550138451648925840724386898181561309299485402441580830756175872 else
  34011847065900532286748407291643490648245223596527536216106764532528916884172933026783385904255419912646026405478749017389571124517555878325394864083518564477119513852732252573959808529706485475704832) else
  (if z ≤ 9 then
  238026596324276029138203879793466108102352727660229007846735917694179982304907905795388459910353343875888263455139163136548292967424344478760308084491679765602293324712084120112583980916132146690736123534331824938420066536449133556151295317515436032 else
  4482252092985886395406435267392845383439738590775040165745938029656737232381237011708706457460087699957471225442205750871701314151283789080131443403059436171786722914650242554250580954807829737456702837092191260231243578748187255182713984061346204381787495669432320)) else
  (if z ≤ 12 then
  (if z ≤ 11 then
  90273171589827763941092424663073336395557297267999107121155765466042700216119149651368118565078369038754438658793550563498851841471670424225735834139528966505325021903389282535548153850702482508880847204671606449495627342651658221241201152323186547978291396523381176531173685329920 else
  602092285261388314479818765506500033419059966816635638295704607329838453325852235523488461087864915016665772652743444026782988342521156753807089441854962920914149276554658181316200914338388013389294001436236290066698049471184235038124704183572608489249629762504662127391673436848822183585052898441252458734309477359692239796699136) else
  11215031716682231296757406614500586437500108913659979243065593682922342925147583851109533949304137750008638471866856873582488432207627172830299325198225005014846242637590163427337370882195851825751382673481146208712183383879657504246893697907312093916844447726402233582632773012759526656187480378488650449279688560651402827811845169446613315223552)))

def naF9 (r z : ℕ) : ℕ := (nn0Z z >>> (18*r)) % 262144

namespace naF9
private def every (f : ℕ → Bool) : ℕ → Bool
  | 0 => f 0
  | n+1 => f (n+1) && every f n

private theorem every_at {f : ℕ → Bool} {i n : ℕ} (h : every f n = true)
    (hi : i ≤ n) : f i = true := by
  induction n with
  | zero => simpa [show i = 0 by omega] using (show f 0 = true from h)
  | succ n ih =>
    rw [every,Bool.and_eq_true] at h
    rcases hi.eq_or_lt with h'|h'
    · exact h' ▸ h.1
    exact ih h.2 (by omega)

private def item (b u : ℕ) : ℕ := (nb6U u >>> (17*b)) % 131072

private def valid (b u r z : ℕ) : Bool :=
  if r+z=0 ∨ 0 < naF9 r z then
    decide (b+r ≤ 63 ∧ item b u + naF9 r z ≤ naF9 (b+r) (u+z))
  else true

private def row (u : ℕ) : Bool := every (fun b =>
  if item b u = 0 then true
  else every (fun z => every (fun r => valid b u r z) 63) (13-u)) 61

private theorem ok3 : row 3 = true := by decide +kernel
private theorem ok4 : row 4 = true := by decide +kernel
private theorem ok5 : row 5 = true := by decide +kernel
private theorem ok6 : row 6 = true := by decide +kernel
private theorem ok7 : row 7 = true := by decide +kernel
private theorem ok8 : row 8 = true := by decide +kernel
private theorem ok9 : row 9 = true := by decide +kernel
private theorem ok10 : row 10 = true := by decide +kernel
private theorem ok11 : row 11 = true := by decide +kernel
private theorem ok12 : row 12 = true := by decide +kernel
private theorem ok13 : row 13 = true := by decide +kernel

private theorem all_rows {u : ℕ} (hu : 3 ≤ u) (hz : u ≤ 13) : row u = true := by
  interval_cases u
  · exact ok3
  · exact ok4
  · exact ok5
  · exact ok6
  · exact ok7
  · exact ok8
  · exact ok9
  · exact ok10
  · exact ok11
  · exact ok12
  · exact ok13

private theorem transition {b u r z : ℕ} (hu : 3 ≤ u) (hz : u+z ≤ 13)
    (hb : 200*b+1500*u < nag0 b u)
    (hr : r ≤ 63) (hs : r+z=0 ∨ 0 < naF9 r z) :
    b+r ≤ 63 ∧ nag0 b u + naF9 r z ≤ naF9 (b+r) (u+z) := by
  obtain ⟨hc,he⟩ := nag0.low hb (by omega)
  change nag0 b u = item b u at he
  have hn : item b u ≠ 0 := by omega
  have h := all_rows hu (by omega)
  unfold row at h
  have h' := every_at h hc
  rw [if_neg hn] at h'
  have hz' := every_at h' (show z ≤ 13-u by omega)
  change every (fun r => valid b u r z) 63 = true at hz'
  have ha := every_at hz' hr
  change valid b u r z = true at ha
  rw [valid,if_pos hs,decide_eq_true_eq] at ha
  rw [he]
  exact ha

variable {α : Type*} {D : Finset α} {b u : α → ℕ} {m : α → ℚ}

private theorem packed
    (h : ∀ i ∈ D, 3 ≤ u i ∧ u i ≤ 3*b i ∧ b i ≤ 130 ∧ u i ≤ 37 ∧
      ((naa8*(200*b i+1500*u i):ℕ):ℚ) < m i ∧
        m i ≤ ((naa8*nag0 (b i) (u i):ℕ):ℚ))
    (hz : (∑ i ∈ D,u i) ≤ 13) :
    (∑ i ∈ D,b i) ≤ 63 ∧
    ((∑ i ∈ D,b i)+(∑ i ∈ D,u i)=0 ∨ 0 < naF9 (∑ i ∈ D,b i) (∑ i ∈ D,u i)) ∧
    ∑ i ∈ D,m i ≤ ((naa8*naF9 (∑ i ∈ D,b i) (∑ i ∈ D,u i):ℕ):ℚ) := by
  classical
  induction D using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact ⟨by decide,Or.inl rfl,Nat.cast_nonneg _⟩
  | @insert i D hi ih =>
    rw [sum_insert hi] at hz
    obtain ⟨hu,_,_,_,hl,hm⟩ := h i (mem_insert_self i D)
    have hp : 200*b i+1500*u i < nag0 (b i) (u i) :=
      Nat.lt_of_mul_lt_mul_left (Nat.cast_lt.mp (hl.trans_le hm))
    obtain ⟨hr,hs,hc⟩ := ih (fun a ha => h a (mem_insert_of_mem ha)) (by omega)
    obtain ⟨hr',hc'⟩ := transition hu hz hp hr hs
    simp only [sum_insert hi]
    refine ⟨hr',Or.inr ?_,le_trans (add_le_add hm hc) ?_⟩
    · exact lt_of_lt_of_le (Nat.add_pos_left (Nat.zero_le _ |>.trans_lt hp) _) hc'
    rw [←Nat.cast_add,←Nat.mul_add]
    exact Nat.cast_le.mpr (Nat.mul_le_mul_left _ hc')

theorem bound
    (h : ∀ i ∈ D, 3 ≤ u i ∧ u i ≤ 3*b i ∧ b i ≤ 130 ∧ u i ≤ 37 ∧
      ((naa8*(200*b i+1500*u i):ℕ):ℚ) < m i ∧
        m i ≤ ((naa8*nag0 (b i) (u i):ℕ):ℚ))
    (hz : (∑ i ∈ D,u i) ≤ 13) :
    ∑ i ∈ D,m i ≤ ((naa8*naF9 (∑ i ∈ D,b i) (∑ i ∈ D,u i):ℕ):ℚ) :=
  (packed h hz).2.2

theorem ceiling
    (h : ∀ i ∈ D, 3 ≤ u i ∧ u i ≤ 3*b i ∧ b i ≤ 130 ∧ u i ≤ 37 ∧
      ((naa8*(200*b i+1500*u i):ℕ):ℚ) < m i ∧
        m i ≤ ((naa8*nag0 (b i) (u i):ℕ):ℚ))
    (hz : (∑ i ∈ D,u i) ≤ 13) :
    (∑ i ∈ D,b i) ≤ 63 := (packed h hz).1

end naF9
end Aster71.Layers
end
end
section
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset
variable{α:Type*}
structure HighTwin19(j g c v d w:ℕ) (t t' z:ℚ) (S:Finset α)
  (b u:α→ℕ)(m:α→ℚ):Prop where
 hB:j+c+d+(∑i∈S,b i)≤335
 hU:g+v+w+(∑i∈S,u i)≤145
 hD:g-j+(v-c)+(w-d)+(∑i∈S,(u i-b i))≤81
 first:Item19 j g t
 second:Frugal19 c v t'
 dim:c≤33
 high:25≤v
 start:(naf4 200 1500 c v:ℚ)≤t'
 cap:t'≤((naa8*nau9 c v:ℕ):ℚ)
 third:Frugal19 d w z
 dimW:d≤33
 highW:25≤w
 startW:(naf4 200 1500 d w:ℚ)≤z
 capW:z≤((naa8*(200*d+1500*w+7000):ℕ):ℚ)
 extra:∀i∈S,Frugal19 (b i) (u i) (m i)∧m i≤(naf4 200 1500 (b i) (u i):ℚ)
 mass:((naa8*nae2 (j+c+d+∑i∈S,b i) (g+v+w+∑i∈S,u i)
  (g-j+(v-c)+(w-d)+∑i∈S,(u i-b i)):ℕ):ℚ)≤t+t'+z+∑i∈S,m i
def nbs0(wide:Bool)(j g c v d w:ℕ)(t t' z:ℚ)(S:Finset α)
  (b u:α→ℕ)(m:α→ℚ):Prop:=
 let B:=j+c+d+∑i∈S,b i
 let U:=g+v+w+∑i∈S,u i
 ∃(μ μ' κ:ℚ) (ν:α→ℚ),(nae3 144500 63000 B U 0 0 0:ℚ)+μ+μ'+κ+(∑i∈S,ν i) ≤
  nag5∧nag3 wide j g B U 0 0 t μ∧nag3 wide c v B U 0 0 t' μ' ∧
  nag3 wide d w B U 0 0 z κ∧ ∀i∈S,nag3 wide (b i) (u i) B U 0 0 (m i) (ν i)
structure ShiftMix19(j g:ℕ) (t:ℚ) (D H S:Finset α)
  (b u:α→ℕ)(m:α→ℚ)(see:α→Bool):Prop where
 prev:D.Nonempty
 size:H.card≤1
 hB:j+(∑i∈H,b i)+(∑i∈S,b i)+(∑i∈D,b i)≤335
 hU:g+(∑i∈H,u i)+(∑i∈S,u i)+(∑i∈D,u i)≤145
 hD:g-j+(∑i∈H,(u i-b i))+(∑i∈S,(u i-b i))+(∑i∈D,(u i-b i))≤81
 first:Item19 j g t
 leading:∀i∈D,Frugal19 (b i) (u i) (m i) ∧
   (naf4 200 1500 (b i) (u i):ℚ)< m i ∧
   m i≤((naa8*nag0 (b i) (u i):ℕ):ℚ)
 high:∀i∈D,25≤u i→see i=true∧H.Nonempty ∧
   (D.card=1→((naa8*(200*b i+1500*u i+7000):ℕ):ℚ)≤ m i)
 second:∀i∈H,Frugal19 (b i) (u i) (m i)∧b i≤33∧25≤u i ∧
   m i≤((naa8*nau9 (b i) (u i):ℕ):ℚ)
 extra:∀i∈S,Frugal19 (b i) (u i) (m i)∧m i≤(naf4 200 1500 (b i) (u i):ℚ)
 caps:(∑i∈D,m i)≤((naa8*nae2 (∑i∈D,b i) (∑i∈D,u i)
  (∑i∈D,(u i-b i)):ℕ):ℚ)
 mass:((naa8*nae2 (j+(∑i∈H,b i)+(∑i∈S,b i)+∑i∈D,b i)
  (g+(∑i∈H,u i)+(∑i∈S,u i)+∑i∈D,u i)
  (g-j+(∑i∈H,(u i-b i))+(∑i∈S,(u i-b i))+∑i∈D,(u i-b i)):ℕ):ℚ) ≤
   t+(∑i∈H,m i)+(∑i∈S,m i)+∑i∈D,m i
def na6t(wide:Bool)(j g:ℕ)(t:ℚ)(D H S:Finset α)
  (b u:α→ℕ)(m:α→ℚ)(see:α→Bool):Prop:=
 let B:=j+(∑i∈H,b i)+∑i∈S,b i
 let U:=g+(∑i∈H,u i)+∑i∈S,u i
 let R:= ∑i∈D,b i
 let W:= ∑i∈D,u i
 ∃(μ:ℚ) (η ν ξ:α→ℚ),(nae3 144500 63000 (B+R) (U+W) 0 0 0:ℚ)+μ+
   (∑i∈H,η i)+(∑i∈S,ν i)+(∑i∈D,ξ i)≤nag5 ∧
  nag3 wide j g B U R W t μ ∧
  (∀i∈H,nag3 wide (b i) (u i) B U R W (m i) (η i)) ∧
  (∀i∈S,nag3 wide (b i) (u i) B U R W (m i) (ν i)) ∧
  (∀i∈D,nav1 wide (see i) (b i) (u i) R W 0 0 (m i) (ξ i))
end Aster71.Layers
end
end
section
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset
structure Anchor19 where
 r:ℕ
 w:ℕ
 δ:ℤ
 η:ℤ
 β:ℤ
 E:ℕ
 tax:ℕ
 C:ℤ
 need:Bool
 deriving Repr,DecidableEq
namespace Anchor19
def Q(A:Anchor19)(R W:ℕ):ℤ:=
 84164+114*(R:ℤ)+979*(W:ℤ)-A.δ
structure accept(A:Anchor19) (R W:ℕ) (M e:ℚ) (has:Prop):Prop where
 small:A.r≤R
 few:A.w≤W
 first:M+e≤(A.Q R W:ℚ)*naa8
 second:A.η+A.Q R W≤55239+20*(R:ℤ)+1400*(W:ℤ)
 third:A.β+A.Q R W≤264939-3051*(335-(R:ℤ))
 bottom:0≤e
 top:e≤((A.E*naa8:ℕ):ℚ)
 gate:A.need=true→has
def covers{α:Type*}(A:Anchor19)(wide:Bool)(D H:Finset α)
  (b u:α→ℕ)(m:α→ℚ)(see:α→Bool):Prop:=
 let R:= ∑i∈D,b i
 let W:= ∑i∈D,u i
 ∃(ξ:α→ℚ) (e:ℚ),A.accept R W (∑i∈D,m i) e H.Nonempty ∧
  (∑i∈D,ξ i)≤(A.C:ℚ)*naa8+A.tax*e ∧
  (∀i∈D,nav1 wide (see i) (b i) (u i) R W 0 0 (m i) (ξ i))
end Anchor19
end Aster71.Layers
end
end
section
set_option maxHeartbeats 4000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset
variable{α:Type*}
structure ManyHigh19(I H S:Finset α)
  (b u:α→ℕ)(m:α→ℚ):Prop where
 hB:(∑i∈I,b i)+(∑i∈H,b i)+(∑i∈S,b i)≤335
 hU:(∑i∈I,u i)+(∑i∈H,u i)+(∑i∈S,u i)≤145
 hD:(∑i∈I,(u i-b i))+(∑i∈H,(u i-b i))+(∑i∈S,(u i-b i))≤81
 many:3≤I.card
 first:∀i∈I,Item19 (b i) (u i) (m i)
 nonempty:H.Nonempty
 size:H.card≤2
 high:∀i∈H,Frugal19 (b i) (u i) (m i)∧b i≤33∧25≤u i ∧
   (naf4 200 1500 (b i) (u i):ℚ)≤ m i ∧
   m i≤((naa8*nau9 (b i) (u i):ℕ):ℚ)
 light:H.card=2→ ∃i∈H,m i≤((naa8*(200*b i+1500*u i+7000):ℕ):ℚ)
 extra:∀i∈S,Frugal19 (b i) (u i) (m i)∧m i≤(naf4 200 1500 (b i) (u i):ℚ)
 mass:((naa8*nae2 ((∑i∈I,b i)+(∑i∈H,b i)+∑i∈S,b i)
  ((∑i∈I,u i)+(∑i∈H,u i)+∑i∈S,u i)
  ((∑i∈I,(u i-b i))+(∑i∈H,(u i-b i))+∑i∈S,(u i-b i)):ℕ):ℚ) ≤
  (∑i∈I,m i)+(∑i∈H,m i)+∑i∈S,m i
def nba0(wide:Bool)(I H S:Finset α)
  (b u:α→ℕ)(m:α→ℚ):Prop:=
 let B:=(∑i∈I,b i)+(∑i∈H,b i)+∑i∈S,b i
 let U:=(∑i∈I,u i)+(∑i∈H,u i)+∑i∈S,u i
 ∃(μ η ν:α→ℚ),(nae3 144500 63000 B U 0 0 0:ℚ)+(∑i∈I,μ i)+
  (∑i∈H,η i)+(∑i∈S,ν i)≤nag5 ∧
  (∀i∈I,nag3 wide (b i) (u i) B U 0 0 (m i) (μ i)) ∧
  (∀i∈H,nag3 wide (b i) (u i) B U 0 0 (m i) (η i)) ∧
  ∀i∈S,nag3 wide (b i) (u i) B U 0 0 (m i) (ν i)
structure ShiftMany19(I D H S:Finset α)
  (b u:α→ℕ)(m:α→ℚ)(see:α→Bool):Prop where
 prev:D.Nonempty
 size:H.card≤1
 hB:(∑i∈I,b i)+(∑i∈H,b i)+(∑i∈S,b i)+(∑i∈D,b i)≤335
 hU:(∑i∈I,u i)+(∑i∈H,u i)+(∑i∈S,u i)+(∑i∈D,u i)≤145
 hD:(∑i∈I,(u i-b i))+(∑i∈H,(u i-b i))+(∑i∈S,(u i-b i))+(∑i∈D,(u i-b i))≤81
 many:2≤I.card
 first:∀i∈I,Item19 (b i) (u i) (m i)
 leading:∀i∈D,Frugal19 (b i) (u i) (m i) ∧
   (naf4 200 1500 (b i) (u i):ℚ)< m i ∧
   m i≤((naa8*nag0 (b i) (u i):ℕ):ℚ)
 high:∀i∈D,25≤u i→see i=true∧H.Nonempty ∧
   (D.card=1→((naa8*(200*b i+1500*u i+7000):ℕ):ℚ)≤ m i)
 second:∀i∈H,Frugal19 (b i) (u i) (m i)∧b i≤33∧25≤u i ∧
   m i≤((naa8*nau9 (b i) (u i):ℕ):ℚ)
 extra:∀i∈S,Frugal19 (b i) (u i) (m i)∧m i≤(naf4 200 1500 (b i) (u i):ℚ)
 caps:(∑i∈D,m i)≤((naa8*nae2 (∑i∈D,b i) (∑i∈D,u i)
  (∑i∈D,(u i-b i)):ℕ):ℚ)
 mass:((naa8*nae2 ((∑i∈I,b i)+(∑i∈H,b i)+(∑i∈S,b i)+∑i∈D,b i)
  ((∑i∈I,u i)+(∑i∈H,u i)+(∑i∈S,u i)+∑i∈D,u i)
  ((∑i∈I,(u i-b i))+(∑i∈H,(u i-b i))+(∑i∈S,(u i-b i))+∑i∈D,(u i-b i)):ℕ):ℚ) ≤
   (∑i∈I,m i)+(∑i∈H,m i)+(∑i∈S,m i)+∑i∈D,m i
def na84(wide:Bool)(I D H S:Finset α)
  (b u:α→ℕ)(m:α→ℚ)(see:α→Bool):Prop:=
 let B:=(∑i∈I,b i)+(∑i∈H,b i)+∑i∈S,b i
 let U:=(∑i∈I,u i)+(∑i∈H,u i)+∑i∈S,u i
 let R:= ∑i∈D,b i
 let W:= ∑i∈D,u i
 ∃(μ η ν ξ:α→ℚ),(nae3 144500 63000 (B+R) (U+W) 0 0 0:ℚ)+(∑i∈I,μ i)+
   (∑i∈H,η i)+(∑i∈S,ν i)+(∑i∈D,ξ i)≤nag5 ∧
  (∀i∈I,nag3 wide (b i) (u i) B U R W (m i) (μ i)) ∧
  (∀i∈H,nag3 wide (b i) (u i) B U R W (m i) (η i)) ∧
  (∀i∈S,nag3 wide (b i) (u i) B U R W (m i) (ν i)) ∧
  (∀i∈D,nav1 wide (see i) (b i) (u i) R W 0 0 (m i) (ξ i))
end Aster71.Layers
end
end
