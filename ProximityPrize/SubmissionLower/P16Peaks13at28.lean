import ProximityPrize.SubmissionLower.P16Peaks12at30
import ProximityPrize.SubmissionLower.P16Peaks13at26
import ProximityPrize.SubmissionLower.P16Fund12z1
import ProximityPrize.SubmissionLower.P16Climb18
set_option Elab.async false
set_option linter.all false

section
section UnitPeaks13at28
set_option maxRecDepth 38000
set_option maxHeartbeats 57000000
set_option linter.style.longLine false
namespace Pine71.Bevel
open Swell
private def ns_pk13at28p0 : List Node := [⟨5605,31903080⟩,⟨7815,32747551⟩,⟨10025,33825016⟩,⟨12972,35456651⟩,⟨15873,37207433⟩,⟨16425,37553607⟩,⟨19741,40666460⟩,⟨20746,40722155⟩,⟨22087,41044278⟩,⟨23427,41572447⟩,⟨25215,42506654⟩,⟨28343,44561263⟩,⟨30131,45897302⟩,⟨32515,47803035⟩,⟨35028,49925043⟩,⟨38380,52884092⟩,⟨41732,55947607⟩,⟨46202,60145379⟩,⟨49553,63352802⟩,⟨54023,67689434⟩,⟨58493,72075658⟩,⟨64453,77979933⟩,⟨73252,86777938⟩,⟨84984,98605908⟩,⟨96716,110503543⟩,⟨112360,126435217⟩,⟨124092,138415812⟩,⟨139735,154419504⟩,⟨155378,170446675⟩,⟨176236,191841945⟩]
theorem card_pk13at28p0 : Card 28 13 196000 81340 378280 1600 120282507905084403317755 := by
  have hp : pageMix 28 13 196000 81340 378280 1600 3948 31617316 ns_pk13at28p0=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_pk13at28p0_0 : Coverage 28 13 196000 81340 81340 81340 13 13 378280 1600 120282507905084403317755 3669988 4017360 0 0 :=
  agree (xs:=[⟨179292,1608,3858359,72617120822992006891,23589⟩,⟨180818,1612,4017359,74056907496198293574,23589⟩]) (by decide +kernel)

private theorem pass_pk13at28p0_1 : Coverage 28 13 196000 81340 81340 81340 13 13 378280 1600 120282507905084403317755 3669988 4017360 1 1 :=
  agree (xs:=[⟨179270,1607,3858359,72621335405167220931,23589⟩,⟨180795,1611,4017359,74061062196261280124,23589⟩]) (by decide +kernel)

private theorem pass_pk13at28p0_2 : Coverage 28 13 196000 81340 81340 81340 13 13 378280 1600 120282507905084403317755 3669988 4017360 2 2 :=
  agree (xs:=[⟨179270,1607,3858359,72626543843591146746,23589⟩,⟨180795,1611,4017359,74066224203354269654,23589⟩]) (by decide +kernel)

private theorem pass_pk13at28p0_3 : Coverage 28 13 196000 81340 81340 81340 13 13 378280 1600 120282507905084403317755 3669988 4017360 3 3 :=
  agree (xs:=[⟨179270,1607,3858359,72631753081288643631,23589⟩,⟨180795,1611,4017359,74071386457457544884,23589⟩]) (by decide +kernel)

private theorem pass_pk13at28p0_4 : Coverage 28 13 196000 81340 81340 81340 13 13 378280 1600 120282507905084403317755 3669988 4017360 4 4 :=
  agree (xs:=[⟨179248,1606,3858359,72635968429583721074,23589⟩,⟨180772,1610,4017359,74075541905827731071,23589⟩]) (by decide +kernel)

private theorem pass_pk13at28p0_5 : Coverage 28 13 196000 81340 81340 81340 13 13 378280 1600 120282507905084403317755 3669988 4017360 5 5 :=
  agree (xs:=[⟨179248,1606,3858359,72641178173181489498,23589⟩,⟨180772,1610,4017359,74080705200370048983,23589⟩]) (by decide +kernel)

private theorem pass_pk13at28p0_6 : Coverage 28 13 196000 81340 81340 81340 13 13 378280 1600 120282507905084403317755 3669988 4017360 6 6 :=
  agree (xs:=[⟨179226,1605,3858359,72631364567798643194,26029⟩,⟨179987,1607,3937859,73362762000970833057,23589⟩,⟨180544,1600,4017359,74077803818578725274,23589⟩]) (by decide +kernel)

private theorem pass_pk13at28p0_7 : Coverage 28 13 196000 81340 81340 81340 13 13 378280 1600 120282507905084403317755 3669988 4017360 7 7 :=
  agree (xs:=[⟨179226,1605,3858359,72617685009145837471,29282⟩,⟨179987,1607,3937859,73333934058025464693,29282⟩,⟨180544,1600,4017359,74082965967178633970,23589⟩]) (by decide +kernel)

private theorem pass_pk13at28p0_8 : Coverage 28 13 196000 81340 81340 81340 13 13 378280 1600 120282507905084403317755 3669988 4017360 8 8 :=
  agree (xs:=[⟨179204,1604,3858359,72620026883323821365,30096⟩,⟨179964,1606,3937859,73340937870714554433,29282⟩,⟨180544,1600,4017359,74056483569211648846,29282⟩]) (by decide +kernel)

private theorem pass_pk13at28p0_9 : Coverage 28 13 196000 81340 81340 81340 13 13 378280 1600 120282507905084403317755 3669988 4017360 9 9 :=
  agree (xs:=[⟨179182,1603,3858359,72632657128031020552,29282⟩,⟨179942,1605,3937859,73348953324907317993,29282⟩,⟨180544,1600,4017359,74064871354856131686,29282⟩]) (by decide +kernel)

private theorem pass_pk13at28p0_10 : Coverage 28 13 196000 81340 81340 81340 13 13 378280 1600 120282507905084403317755 3669988 4017360 10 10 :=
  agree (xs:=[⟨179160,1602,3858359,72640142278372323751,29282⟩,⟨179920,1604,3937859,73356969861893215873,29282⟩,⟨180544,1600,4017359,74073260261444417646,29282⟩]) (by decide +kernel)

private theorem pass_pk13at28p0_11 : Coverage 28 13 196000 81340 81340 81340 13 13 378280 1600 120282507905084403317755 3669988 4017360 11 11 :=
  agree (xs:=[⟨180544,1600,4017359,74037444742650189123,36603⟩]) (by decide +kernel)

private theorem pass_pk13at28p0_12 : Coverage 28 13 196000 81340 81340 81340 13 13 378280 1600 120282507905084403317755 3669988 4017360 12 12 :=
  agree (xs:=[⟨180567,1601,4017359,74066460160431567349,34163⟩]) (by decide +kernel)

private theorem pass_pk13at28p0_13 : Coverage 28 13 196000 81340 81340 81340 13 13 378280 1600 120282507905084403317755 3669988 4017360 13 13 :=
  agree (xs:=[⟨180544,1600,4017359,74049824628345530923,39043⟩]) (by decide +kernel)

theorem edge_pk13at28p0 : Coverage 28 13 196000 81340 81340 81340 13 13 378280 1600 120282507905084403317755 3669988 4017360 0 13 :=
  (Coverage.stack (Coverage.stack (Coverage.stack pass_pk13at28p0_0 (Coverage.stack pass_pk13at28p0_1 pass_pk13at28p0_2)) (Coverage.stack (Coverage.stack pass_pk13at28p0_3 pass_pk13at28p0_4) (Coverage.stack pass_pk13at28p0_5 pass_pk13at28p0_6))) (Coverage.stack (Coverage.stack pass_pk13at28p0_7 (Coverage.stack pass_pk13at28p0_8 pass_pk13at28p0_9)) (Coverage.stack (Coverage.stack pass_pk13at28p0_10 pass_pk13at28p0_11) (Coverage.stack pass_pk13at28p0_12 pass_pk13at28p0_13))))

private def ns_pk13at28p1 : List Node := [⟨5277,31812272⟩,⟨7051,32420185⟩,⟨8824,33219171⟩,⟨11189,34448120⟩,⟨12568,35223069⟩,⟨16114,38310240⟩,⟨20844,42938640⟩,⟨21842,42992648⟩,⟨23173,43299048⟩,⟨24504,43803799⟩,⟨26280,44701418⟩,⟨29386,46688183⟩,⟨31161,47986171⟩,⟨33528,49843809⟩,⟨36024,51919132⟩,⟨39352,54819686⟩,⟨42680,57829541⟩,⟨47119,61962854⟩,⟨50447,65125935⟩,⟨54885,69406105⟩,⟨59323,73739471⟩,⟨65241,79578277⟩,⟨73977,88285374⟩,⟨85627,100002726⟩,⟨97276,111795246⟩,⟨112810,127593984⟩,⟨124459,139477702⟩,⟨139992,155355953⟩,⟨155525,171260184⟩,⟨176236,192493912⟩]
theorem card_pk13at28p1 : Card 28 13 196000 81340 378280 1510 121460132887571543767965 := by
  have hp : pageMix 28 13 196000 81340 378280 1510 3948 31617316 ns_pk13at28p1=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_pk13at28p1_0 : Coverage 28 13 196000 81340 81340 81340 13 13 378280 1510 121460132887571543767965 4017360 5019360 0 13 :=
  agree (xs:=[⟨180389,1581,4048671,74391105240835605920,0⟩,⟨180667,1581,4079984,74673557038104551436,0⟩,⟨180635,1556,4142609,75226976586866473610,0⟩,⟨181229,1558,4205234,75787498328856595120,0⟩,⟨181825,1560,4267859,76352197556113405880,0⟩,⟨181760,1535,4330484,76905434668156177280,0⟩,⟨182349,1537,4393109,77466812399993475622,0⟩,⟨182914,1538,4455734,78031105265472974856,0⟩,⟨182840,1514,4518359,78582859258663969732,0⟩,⟨184010,1518,4643609,79711251734675943244,0⟩,⟨184861,1510,4768859,80839712367688603352,0⟩,⟨185922,1510,4894109,81977624358885418619,0⟩,⟨186453,1510,4956734,82549851615469704675,0⟩,⟨186983,1510,5019359,83122811783086480202,0⟩]) (by decide +kernel)

theorem edge_pk13at28p1 : Coverage 28 13 196000 81340 81340 81340 13 13 378280 1510 121460132887571543767965 4017360 5019360 0 13 :=
  pass_pk13at28p1_0

private def ns_pk13at28p2 : List Node := [⟨5222,37320677⟩,⟨6937,38318608⟩,⟨8651,39613629⟩,⟨10938,41564231⟩,⟨14152,44518267⟩,⟨18439,48642705⟩,⟨22726,52870528⟩,⟨28442,58590520⟩,⟨30657,58855121⟩,⟨33612,59918602⟩,⟨36566,61500742⟩,⟨40506,64119050⟩,⟨42879,65886350⟩,⟨46045,68401095⟩,⟨49210,71049895⟩,⟨53432,74736896⟩,⟨56597,77587373⟩,⟨60818,81475598⟩,⟨65039,85440291⟩,⟨70668,90816810⟩,⟨78977,98887344⟩,⟨83725,103551590⟩,⟨90057,109816107⟩,⟨101137,120868547⟩,⟨107468,127222327⟩,⟨115911,135728195⟩,⟨126990,146933084⟩,⟨141764,161930935⟩,⟨156537,176973443⟩,⟨176236,197081226⟩]
theorem card_pk13at28p2 : Card 28 13 196000 81340 378280 1090 131227031398810089064704 := by
  have hp : pageMix 28 13 196000 81340 378280 1090 3937 37000072 ns_pk13at28p2=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_pk13at28p2_0 : Coverage 28 13 196000 81340 81340 81340 13 13 378280 1090 131227031398810089064704 5019360 7311285 0 13 :=
  agree (xs:=[⟨186034,1456,5090981,83699594784223075686,0⟩,⟨186678,1458,5162604,84345189113355115446,0⟩,⟨186612,1436,5234226,84977927722887366811,0⟩,⟨187249,1438,5305849,85620651017420761623,0⟩,⟨187158,1416,5377471,86257214435744413983,0⟩,⟨187789,1418,5449094,86898515381209506714,0⟩,⟨188453,1421,5520717,87544541691806955292,0⟩,⟨188328,1399,5592340,88176828055023181590,0⟩,⟨188986,1402,5663962,88819923061808981799,0⟩,⟨188869,1381,5735585,89456705162615322131,0⟩,⟨190145,1386,5878830,90743173993452122669,0⟩,⟨190647,1368,6022075,92020281027426687984,0⟩,⟨191119,1350,6165321,93296661229440953024,0⟩,⟨192383,1355,6308566,94592828450545410099,0⟩,⟨192816,1337,6451811,95866203026577150702,0⟩,⟨193258,1320,6595056,97141888963150913409,0⟩,⟨193672,1303,6738302,98417718041089967404,0⟩,⟨194098,1287,6881547,99695296963700312268,0⟩,⟨194498,1271,7024793,100973567593422194699,0⟩,⟨195722,1276,7168038,102264896793628395185,0⟩,⟨196088,1260,7311284,103540517426511755024,0⟩]) (by decide +kernel)

theorem edge_pk13at28p2 : Coverage 28 13 196000 81340 81340 81340 13 13 378280 1090 131227031398810089064704 5019360 7311285 0 13 :=
  pass_pk13at28p2_0

end Pine71.Bevel
end UnitPeaks13at28

section UnitPeakHalt
section BevelHaltProof
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell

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
  ∀ L, 131071*b ≤ L → L ≤ (b+u)*178315 →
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
  have hd : d≤132102 := (Nat.add_le_add_left τ.short 131071).trans (by decide)
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178315 := by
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



theorem closePeak (src : Source ρ fam R E) (fit : Contact.Fits fam 132102)
    (τ : Trace ρ fam D S) (hh : PrimeCase fam jets R H)
    (hp : edgePeak H.totalDegree (Raw.index H)) : False :=
  τ.haltPeak ⟨src.seed,fit,src.table⟩ hh (by unfold edgePeak at hp;omega) (peakRange_bound hp)

end Pine71.Swell
end
end BevelHaltProof
end UnitPeakHalt
end

section
set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section
namespace PineFinal16
open ProximityPrize.Benchmark Pine71 Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Pine71.Raw Pine71.Tests Pine71.Contact Pine71.Layers
open scoped Classical
local notation "baseK" => AlgebraicClosure K
local notation "extK" => FractionRing (Polynomial baseK)
local notation "embedK" => algebraMap K baseK
local notation "sitesK" => fieldJet extK embedK

def Inner : Prop :=
  ∃ (fam : Family) (D : Polynomial baseK) (S : Banner.Axis baseK)
    (R H : Form baseK), Swell.Trace embedK fam D S ∧
    Source embedK fam R extK ∧ Fits fam 132102 ∧
    PrimeCase fam (sitesK fam) R H ∧ Raw.index H ≤ 12 ∧ (Raw.index H = 12 → H.totalDegree ≤ 27)

theorem low (inside : ¬ Inner) :
    GoalPacket7101.ExcludeAt 264940000000000000 1 1030 := by
  intro r g t B V F a w h hn hm lo hi
  have hd : 131071+B.natDegree-a≤132102 := by omega
  let fam : Family := ⟨r,g,t,by rw [← hn];decide,hm,fun {_} hz =>
    (h.degree _ hz).trans (hd.trans (by decide)),h.inj⟩
  let k := AlgebraicClosure K
  let ρ := algebraMap K k
  let E := FractionRing (Polynomial k)
  let _ : CharP k 2130706433 := charP_of_injective_ringHom ρ.injective 2130706433
  let _ : CharP E 2130706433 :=
    charP_of_injective_ringHom (lifted E (F:=k)).injective 2130706433
  let _ : Infinite E := Infinite.of_injective (algebraMap (Polynomial k) E)
    (IsFractionRing.injective ..)
  obtain ⟨D,hD,τ⟩ := Swell.exact_trace (fam:=fam) ρ h lo hi
  have hs : Fits fam 132102 := fun z hz => (h.degree z hz).trans hd
  obtain ⟨f,R,src,fit,τ',hit⟩ := entryPoint (E:=E) ρ fam hs hn.symm τ (fun src fit tr hh => Swell.closePeak src fit tr hh)
  have inlet : Inlet ρ f R E := ⟨src.seed,fit,src.table⟩
  obtain ⟨q⟩ := src.table
  obtain ⟨H,rich,cap,high,pick⟩ := src.seed.start_rank q hit
  rcases routes cap high with hg|hg|hg|hg
  · have hlo : 5 ≤ Raw.index H := by
      by_contra! hsmall
      have hb : H.totalDegree ≤ 30 := by unfold garden at hg;omega
      have hgood := inlet.beyond_four src rich (pick.short (by omega) hb) hg
      exact hsmall.not_ge hgood
    have hh : First15 f (fieldJet E ρ f) R H := ⟨rich,cap,fun h => False.elim (by omega)⟩
    obtain ⟨G,hh⟩ := settle src fit τ' hh pick ⟨hg,hlo⟩
    by_cases hp : edgePeak G.totalDegree (Raw.index G)
    · exact Swell.closePeak src fit τ' hh hp
    have hb := hh.band
    unfold core narrow at hb
    unfold edgePeak at hp
    exact inside ⟨f,D,_,R,G,τ',src,fit,hh,by omega,by omega⟩
  · exact rich.reject q src.seed (graph_sound hg)
  · exact hg.reject src fit rich
  exact hg.2.reject src fit rich pick

end PineFinal16
end
end
