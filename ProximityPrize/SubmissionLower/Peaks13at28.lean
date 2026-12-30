import ProximityPrize.SubmissionLower.LinearGraph
import ProximityPrize.SubmissionLower.BevelQuartic
import ProximityPrize.SubmissionLower.BevelTangent
import ProximityPrize.SubmissionLower.Peaks12at28
import ProximityPrize.SubmissionLower.Peaks12at30
import ProximityPrize.SubmissionLower.Peaks13at17
import ProximityPrize.SubmissionLower.Peaks13at21
import ProximityPrize.SubmissionLower.Peaks13at24
import ProximityPrize.SubmissionLower.Peaks13at26

set_option linter.all false
set_option Elab.async false

section UnitPeaks13at28
set_option maxRecDepth 38000
set_option maxHeartbeats 57000000
set_option linter.style.longLine false
namespace Aster71.Bevel
open Swell
private def ns_pk13at28p0 : List Node := [⟨5605,32243385⟩,⟨7815,33104336⟩,⟨10025,34203119⟩,⟨12972,35867453⟩,⟨15873,37653736⟩,⟨16425,38116022⟩,⟨19741,41415862⟩,⟨20746,41473340⟩,⟨22087,41801406⟩,⟨23427,42339318⟩,⟨25215,43290758⟩,⟨28343,45383267⟩,⟨30131,46743951⟩,⟨32515,48684838⟩,⟨35028,50845990⟩,⟨38380,53859624⟩,⟨41732,56979650⟩,⟨46202,61254857⟩,⟨49553,64521446⟩,⟨54023,68938074⟩,⟨58493,73405209⟩,⟨64453,79418398⟩,⟨73252,88378696⟩,⟨84984,100424852⟩,⟨96716,112541958⟩,⟨112360,128767517⟩,⟨124092,140969113⟩,⟨139735,157268019⟩,⟨155378,173590837⟩,⟨176236,195380777⟩]
theorem card_pk13at28p0 : Card 28 13 196000 81340 378280 1600 122448235628851063475225 := by
  have hp : pageMix 28 13 196000 81340 378280 1600 3948 31952224 ns_pk13at28p0=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_pk13at28p0_0 : Coverage 28 13 196000 81340 81340 81340 13 13 378280 1600 122448235628851063475225 3669988 4017360 0 0 :=
  agree (xs:=[⟨179283,1608,3858359,72608180824721207768,23589⟩,⟨180809,1612,4017359,74047849117670992003,23589⟩]) (by decide +kernel)

private theorem pass_pk13at28p0_1 : Coverage 28 13 196000 81340 81340 81340 13 13 378280 1600 122448235628851063475225 3669988 4017360 1 1 :=
  agree (xs:=[⟨179261,1607,3858359,72612393283805831151,23589⟩,⟨180786,1611,4017359,74052001694322857386,23589⟩]) (by decide +kernel)

private theorem pass_pk13at28p0_2 : Coverage 28 13 196000 81340 81340 81340 13 13 378280 1600 122448235628851063475225 3669988 4017360 2 2 :=
  agree (xs:=[⟨179261,1607,3858359,72617599537224312996,23589⟩,⟨180786,1611,4017359,74057160970124293876,23589⟩]) (by decide +kernel)

private theorem pass_pk13at28p0_3 : Coverage 28 13 196000 81340 81340 81340 13 13 378280 1600 122448235628851063475225 3669988 4017360 3 3 :=
  agree (xs:=[⟨179261,1607,3858359,72622806043352248641,23589⟩,⟨180786,1611,4017359,74062340868968542313,23589⟩]) (by decide +kernel)

private theorem pass_pk13at28p0_4 : Coverage 28 13 196000 81340 81340 81340 13 13 378280 1600 122448235628851063475225 3669988 4017360 4 4 :=
  agree (xs:=[⟨179239,1606,3858359,72627018720602449391,23589⟩,⟨180763,1610,4017359,74066473815879383901,23589⟩]) (by decide +kernel)

private theorem pass_pk13at28p0_5 : Coverage 28 13 196000 81340 81340 81340 13 13 378280 1600 122448235628851063475225 3669988 4017360 5 5 :=
  agree (xs:=[⟨179239,1606,3858359,72632226278360678503,23589⟩,⟨180763,1610,4017359,74071634378087517805,23589⟩]) (by decide +kernel)

private theorem pass_pk13at28p0_6 : Coverage 28 13 196000 81340 81340 81340 13 13 378280 1600 122448235628851063475225 3669988 4017360 6 6 :=
  agree (xs:=[⟨179217,1605,3858359,72622385023946617684,26029⟩,⟨179978,1607,3937859,73353732766565909044,23589⟩,⟨180535,1600,4017359,74068731296548202374,23589⟩]) (by decide +kernel)

private theorem pass_pk13at28p0_7 : Coverage 28 13 196000 81340 81340 81340 13 13 378280 1600 122448235628851063475225 3669988 4017360 7 7 :=
  agree (xs:=[⟨179217,1605,3858359,72608741734769357441,29282⟩,⟨179978,1607,3937859,73324946770908165056,29282⟩,⟨180535,1600,4017359,74073890712188225854,23589⟩]) (by decide +kernel)

private theorem pass_pk13at28p0_8 : Coverage 28 13 196000 81340 81340 81340 13 13 378280 1600 122448235628851063475225 3669988 4017360 8 8 :=
  agree (xs:=[⟨179195,1604,3858359,72611081550329897080,30096⟩,⟨179955,1606,3937859,73331915009804600399,29282⟩,⟨180535,1600,4017359,74047417359952437566,29282⟩]) (by decide +kernel)

private theorem pass_pk13at28p0_9 : Coverage 28 13 196000 81340 81340 81340 13 13 378280 1600 122448235628851063475225 3669988 4017360 9 9 :=
  agree (xs:=[⟨179173,1603,3858359,72623704563842827901,29282⟩,⟨179933,1605,3937859,73339926280497906439,29282⟩,⟨180535,1600,4017359,74055800962097462886,29282⟩]) (by decide +kernel)

private theorem pass_pk13at28p0_10 : Coverage 28 13 196000 81340 81340 81340 13 13 378280 1600 122448235628851063475225 3669988 4017360 10 10 :=
  agree (xs:=[⟨179151,1602,3858359,72631185591867805157,29282⟩,⟨179911,1604,3937859,73347937587627244479,29282⟩,⟨180535,1600,4017359,74064184638829189006,29282⟩]) (by decide +kernel)

private theorem pass_pk13at28p0_11 : Coverage 28 13 196000 81340 81340 81340 13 13 378280 1600 122448235628851063475225 3669988 4017360 11 11 :=
  agree (xs:=[⟨180535,1600,4017359,74028380554033808304,36603⟩]) (by decide +kernel)

private theorem pass_pk13at28p0_12 : Coverage 28 13 196000 81340 81340 81340 13 13 378280 1600 122448235628851063475225 3669988 4017360 12 12 :=
  agree (xs:=[⟨180558,1601,4017359,74057383574650103983,34163⟩]) (by decide +kernel)

private theorem pass_pk13at28p0_13 : Coverage 28 13 196000 81340 81340 81340 13 13 378280 1600 122448235628851063475225 3669988 4017360 13 13 :=
  agree (xs:=[⟨180535,1600,4017359,74040766476212685344,39043⟩]) (by decide +kernel)

theorem edge_pk13at28p0 : Coverage 28 13 196000 81340 81340 81340 13 13 378280 1600 122448235628851063475225 3669988 4017360 0 13 :=
  (Coverage.stack (Coverage.stack (Coverage.stack pass_pk13at28p0_0 (Coverage.stack pass_pk13at28p0_1 pass_pk13at28p0_2)) (Coverage.stack (Coverage.stack pass_pk13at28p0_3 pass_pk13at28p0_4) (Coverage.stack pass_pk13at28p0_5 pass_pk13at28p0_6))) (Coverage.stack (Coverage.stack pass_pk13at28p0_7 (Coverage.stack pass_pk13at28p0_8 pass_pk13at28p0_9)) (Coverage.stack (Coverage.stack pass_pk13at28p0_10 pass_pk13at28p0_11) (Coverage.stack pass_pk13at28p0_12 pass_pk13at28p0_13))))

private def ns_pk13at28p1 : List Node := [⟨5277,32150828⟩,⟨7051,32770549⟩,⟨8824,33585255⟩,⟨11189,34838659⟩,⟨12568,35629164⟩,⟨16114,39016934⟩,⟨20844,43730017⟩,⟨21842,43785717⟩,⟨23173,44097768⟩,⟨24504,44611831⟩,⟨26280,45526007⟩,⟨29386,47549422⟩,⟨31161,48871353⟩,⟨33528,50763258⟩,⟨36024,52876863⟩,⟨39352,55830923⟩,⟨42680,58896299⟩,⟨47119,63105858⟩,⟨50447,66327287⟩,⟨54885,70686412⟩,⟨59323,75099713⟩,⟨65241,81046225⟩,⟨73977,89913939⟩,⟨85627,101847437⟩,⟨97276,113857488⟩,⟨112810,129947660⟩,⟨124459,142050591⟩,⟨139992,158221742⟩,⟨155525,174419353⟩,⟨176236,196044771⟩]
theorem card_pk13at28p1 : Card 28 13 196000 81340 378280 1510 123656135892616664466542 := by
  have hp : pageMix 28 13 196000 81340 378280 1510 3948 31952224 ns_pk13at28p1=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_pk13at28p1_0 : Coverage 28 13 196000 81340 81340 81340 13 13 378280 1510 123656135892616664466542 4017360 5019360 0 13 :=
  agree (xs:=[⟨180380,1581,4048671,74381999513212557128,0⟩,⟨180658,1581,4079984,74664401036749011470,0⟩,⟨180626,1556,4142609,75217787746336024071,0⟩,⟨181220,1558,4205234,75778276427969699411,0⟩,⟨181816,1560,4267859,76342907077452894244,0⟩,⟨181751,1535,4330484,76896112115776035975,0⟩,⟨182340,1537,4393109,77457457503351723806,0⟩,⟨182905,1538,4455734,78021680510461075920,0⟩,⟨182831,1514,4518359,78573403248690086199,0⟩,⟨184001,1518,4643609,79701692842771043890,0⟩,⟨184851,1510,4768859,80829022241659070189,0⟩,⟨185913,1510,4894109,81967941278327334585,0⟩,⟨186443,1510,4956734,82539058411849573712,0⟩,⟨186974,1510,5019359,83113067210404228678,0⟩]) (by decide +kernel)

theorem edge_pk13at28p1 : Coverage 28 13 196000 81340 81340 81340 13 13 378280 1510 123656135892616664466542 4017360 5019360 0 13 :=
  pass_pk13at28p1_0

private def ns_pk13at28p2 : List Node := [⟨5222,38009117⟩,⟨6937,39025457⟩,⟨8651,40344366⟩,⟨10938,42330949⟩,⟨14152,45339478⟩,⟨18439,49539997⟩,⟨22726,53845809⟩,⟨28442,59670525⟩,⟨30657,59940798⟩,⟨33612,61023896⟩,⟨36566,62635222⟩,⟨40506,65301828⟩,⟨42879,67101730⟩,⟨46045,69662863⟩,⟨49210,72360524⟩,⟨53432,76115537⟩,⟨56597,79018596⟩,⟨60818,82978546⟩,⟨65039,87016374⟩,⟨70668,92492072⟩,⟨78977,100711480⟩,⟨83725,105461765⟩,⟨90057,111841841⟩,⟨101137,123098161⟩,⟨107468,129569146⟩,⟨115911,138231919⟩,⟨126990,149643500⟩,⟨141764,164918011⟩,⟨156537,180238002⟩,⟨176236,200716704⟩]
theorem card_pk13at28p2 : Card 28 13 196000 81340 378280 1090 133647685701057830849142 := by
  have hp : pageMix 28 13 196000 81340 378280 1090 3937 37682597 ns_pk13at28p2=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_pk13at28p2_0 : Coverage 28 13 196000 81340 81340 81340 13 13 378280 1090 133647685701057830849142 5019360 7311285 0 13 :=
  agree (xs:=[⟨186025,1456,5090981,83689735038390222602,0⟩,⟨186668,1458,5162604,84334145826205394410,0⟩,⟨186603,1436,5234226,84967955897701472228,0⟩,⟨187240,1438,5305849,85610598852155660845,0⟩,⟨187149,1416,5377471,86247129810165865873,0⟩,⟨187780,1418,5449094,86888349286945778222,0⟩,⟨188443,1421,5520717,87533210090708619677,0⟩,⟨188319,1399,5592340,88166547410359629984,0⟩,⟨188977,1402,5663962,88809661487968678936,0⟩,⟨188859,1381,5735585,89445212493017899659,0⟩,⟨190136,1386,5878830,90732768548215198072,0⟩,⟨190637,1368,6022075,92008593943998337499,0⟩,⟨191110,1350,6165321,93286029284435994853,0⟩,⟨192373,1355,6308566,94580887392062860059,0⟩,⟨192807,1337,6451811,95855341489034883366,0⟩,⟨193248,1320,6595056,97129692605629157500,0⟩,⟨193662,1303,6738302,98405393079462792987,0⟩,⟨194088,1287,6881547,99682911275159867820,0⟩,⟨194488,1271,7024793,100961053589390327214,0⟩,⟨195712,1276,7168038,102252253313889358033,0⟩,⟨196078,1260,7311284,103527744650896064123,0⟩]) (by decide +kernel)

theorem edge_pk13at28p2 : Coverage 28 13 196000 81340 81340 81340 13 13 378280 1090 133647685701057830849142 5019360 7311285 0 13 :=
  pass_pk13at28p2_0

end Aster71.Bevel
end UnitPeaks13at28

section UnitPeakHalt
section BevelHaltProof
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam


open Clipped Bevel


def PeakRange (b u : ℕ) :=
  ∀ L, 131071*b ≤ L → L ≤ (b+u)*178324 →
    ∃ a w l d c, Card b u a w l d c ∧
      Bevel.Coverage b u a w w w u u l d c L (L+1) 0 u


def PeakPiece (b u i j : ℕ) :=
  ∀ L, i ≤ L → L < j →
    ∃ a w l d c, Card b u a w l d c ∧
      Bevel.Coverage b u a w w w u u l d c L (L+1) 0 u

theorem peakPiece_of {a w l d c : ℕ}
    (p : Card b u a w l d c)
    (lo : Bevel.Coverage b u a w w w u u l d c i j 0 u) :
    PeakPiece b u i j := by
  intro L hlow hhigh
  refine ⟨_,_,_,_,_,p,?_⟩
  intro h₀ L₀ g hh hd hL hR hg hg'
  exact lo _ _ _ hh hd (by omega) (by omega) hg hg'

theorem PeakPiece.join (lo : PeakPiece b u i j) (hi : PeakPiece b u j p) :
    PeakPiece b u i p := by
  intro L hlow hhigh
  rcases lt_or_ge L j with h|h
  · exact lo L hlow h
  exact hi L h hhigh

theorem PeakPiece.done (h : PeakPiece b u (131071*b) ((b+u)*178324+1)) :
    PeakRange b u := fun L h₀ h₁ => h L h₀ (by omega)

theorem peakRange_bound (h : edgePeak b u) : PeakRange b u := by
  rcases h with ⟨hu,hl,hr⟩|⟨hu,hl,hr⟩ <;> subst u <;> interval_cases b
  · exact PeakPiece.done (PeakPiece.join (peakPiece_of card_pk12at28p0 edge_pk12at28p0) (PeakPiece.join (peakPiece_of card_pk12at28p1 edge_pk12at28p1) (peakPiece_of card_pk12at28p2 edge_pk12at28p2)))
  · exact PeakPiece.done (PeakPiece.join (peakPiece_of card_pk12at29p0 edge_pk12at29p0) (PeakPiece.join (peakPiece_of card_pk12at29p1 edge_pk12at29p1) (peakPiece_of card_pk12at29p2 edge_pk12at29p2)))
  · exact PeakPiece.done (PeakPiece.join (peakPiece_of card_pk12at30p0 edge_pk12at30p0) (PeakPiece.join (peakPiece_of card_pk12at30p1 edge_pk12at30p1) (peakPiece_of card_pk12at30p2 edge_pk12at30p2)))
  · exact PeakPiece.done (peakPiece_of card_pk13at14p0 edge_pk13at14p0)
  · exact PeakPiece.done (peakPiece_of card_pk13at15p0 edge_pk13at15p0)
  · exact PeakPiece.done (peakPiece_of card_pk13at16p0 edge_pk13at16p0)
  · exact PeakPiece.done (peakPiece_of card_pk13at17p0 edge_pk13at17p0)
  · exact PeakPiece.done (peakPiece_of card_pk13at18p0 edge_pk13at18p0)
  · exact PeakPiece.done (peakPiece_of card_pk13at19p0 edge_pk13at19p0)
  · exact PeakPiece.done (peakPiece_of card_pk13at20p0 edge_pk13at20p0)
  · exact PeakPiece.done (PeakPiece.join (peakPiece_of card_pk13at21p0 edge_pk13at21p0) (peakPiece_of card_pk13at21p1 edge_pk13at21p1))
  · exact PeakPiece.done (PeakPiece.join (peakPiece_of card_pk13at22p0 edge_pk13at22p0) (peakPiece_of card_pk13at22p1 edge_pk13at22p1))
  · exact PeakPiece.done (PeakPiece.join (peakPiece_of card_pk13at23p0 edge_pk13at23p0) (peakPiece_of card_pk13at23p1 edge_pk13at23p1))
  · exact PeakPiece.done (PeakPiece.join (peakPiece_of card_pk13at24p0 edge_pk13at24p0) (PeakPiece.join (peakPiece_of card_pk13at24p1 edge_pk13at24p1) (peakPiece_of card_pk13at24p2 edge_pk13at24p2)))
  · exact PeakPiece.done (PeakPiece.join (peakPiece_of card_pk13at25p0 edge_pk13at25p0) (PeakPiece.join (peakPiece_of card_pk13at25p1 edge_pk13at25p1) (peakPiece_of card_pk13at25p2 edge_pk13at25p2)))
  · exact PeakPiece.done (PeakPiece.join (peakPiece_of card_pk13at26p0 edge_pk13at26p0) (PeakPiece.join (peakPiece_of card_pk13at26p1 edge_pk13at26p1) (peakPiece_of card_pk13at26p2 edge_pk13at26p2)))
  · exact PeakPiece.done (PeakPiece.join (peakPiece_of card_pk13at27p0 edge_pk13at27p0) (PeakPiece.join (peakPiece_of card_pk13at27p1 edge_pk13at27p1) (peakPiece_of card_pk13at27p2 edge_pk13at27p2)))
  · exact PeakPiece.done (PeakPiece.join (peakPiece_of card_pk13at28p0 edge_pk13at28p0) (PeakPiece.join (peakPiece_of card_pk13at28p1 edge_pk13at28p1) (peakPiece_of card_pk13at28p2 edge_pk13at28p2)))

theorem Trace.haltPeak (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 13)
    (hp : PeakRange H.totalDegree (Raw.index H)) : False := by
  let d := 131071+D.natDegree
  have hd : d≤132120 := (Nat.add_le_add_left τ.short 131071).trans (by decide)
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178324 := by
    by_contra! he
    exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le hd τ.fits).le
  have hd' := altitude_degree d hh.prime.ne_zero
  obtain ⟨a,w,l,d₀,c,p,hfund⟩ := hp (altitude d H)
    ((Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hd') hL
  have ⟨hs,ht⟩ := Bevel.slope_range H
  have hx := hfund _ _ (Bevel.topSlope H-H.totalDegree) τ.short hd' le_rfl
    (Nat.lt_succ_self _) (Nat.zero_le _) (by omega)
  rw [Bevel.FundsB,Nat.add_sub_of_le hs] at hx
  obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hx
  have hq := (Banner.width_bound (toE H)).trans hh.full.index.le
  obtain ⟨r,hr,hs⟩ := p.supply _ (full_width hh hu) hq
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateFull hh.toAtom τ.positive
    (Bevel.index_caps H).1 le_rfl (Bevel.index_caps H).2 le_rfl hS hS'
    (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr
  obtain ⟨table⟩ := g.table
  exact rejectB hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
    ρ h₀ hroof p.toBasics (hs n hn) τ.short he
    (fun z hz i j h₁ h₂ => τ.further hh hu hμ hφ hallow hy hz h₁ h₂)



theorem closePeak (src : Source ρ fam R E) (fit : Contact.Fits fam 132120)
    (τ : Trace ρ fam D S) (hh : PrimeCase fam jets R H)
    (hp : edgePeak H.totalDegree (Raw.index H)) : False :=
  τ.haltPeak ⟨src.seed,fit,src.table⟩ hh (by unfold edgePeak at hp;omega) (peakRange_bound hp)

end Aster71.Swell
end
end BevelHaltProof
end UnitPeakHalt
