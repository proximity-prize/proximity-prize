import ProximityPrize.SubmissionLower.EntrySeedGrid
import ProximityPrize.SubmissionLower.EntryStripAccess
import ProximityPrize.SubmissionLower.EntryStockCost
set_option linter.all false

set_option Elab.async false

private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option autoImplicit false
namespace Aster71.Contact.EarlyGrid
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
open MidGrid
set_option maxHeartbeats 15000000
set_option maxRecDepth 24000
def allowance(u:ℕ):=1350*u*1000000000000

theorem box3_15:Certificate 15 3 (allowance 3):=
 check_sound (xs:=[⟨4515,2799,4710,120,1990475,18822348182920⟩,
  ⟨6880,4499,7332,186,2115659,119137210254743⟩,
  ⟨3658,2516,4019,96,2433161,11755640890370⟩,
  ⟨241,165,259,5,3108623,242161245⟩,
  ⟨241,165,263,5,3209490,251321713⟩]) Kq

theorem box3_16:Certificate 16 3 (allowance 3):=
 check_sound (xs:=[⟨3678,2530,4033,96,2424743,12051713620248⟩,
  ⟨242,166,259,5,3067646,246228320⟩,
  ⟨242,166,271,5,3387795,275016622⟩]) Kq

theorem box3_17:Certificate 17 3 (allowance 3):=
 check_sound (xs:=[⟨2225,1530,2461,54,2713630,1744311200601⟩,
  ⟨120,78,126,2,3566100,14216653⟩]) Kq

theorem box3_18:Certificate 18 3 (allowance 3):=
 check_sound (xs:=[⟨703,483,783,16,3021880,18495844697⟩,
  ⟨703,483,783,13,3744405,21675782980⟩]) Kq

theorem box3_19:Certificate 19 3 (allowance 3):=
 check_sound (xs:=[⟨342,235,375,7,3287489,1071337243⟩,
  ⟨342,235,375,6,3922710,1200602984⟩]) Kq

theorem box3_20:Certificate 20 3 (allowance 3):=
 check_sound (xs:=[⟨311,213,342,6,3545709,765312937⟩,
  ⟨311,213,342,5,4101015,875599674⟩]) Kq

theorem box3_21:Certificate 21 3 (allowance 3):=
 check_sound (xs:=[⟨228,156,247,4,3777551,226070052⟩,
  ⟨228,156,247,3,4279320,278041716⟩]) Kq

theorem box3_22:Certificate 22 3 (allowance 3):=
 check_sound (xs:=[⟨231,158,256,4,4041367,255115929⟩,
  ⟨231,158,268,4,4457625,285619820⟩]) Kq

theorem box3_23:Certificate 23 3 (allowance 3):=
 check_sound (xs:=[⟨191,131,208,3,4275747,122290711⟩,
  ⟨191,131,216,3,4635930,134182877⟩]) Kq

theorem box3_24:Certificate 24 3 (allowance 3):=
 check_sound (xs:=[⟨262,171,284,4,4447232,396820861⟩,
  ⟨262,171,296,4,4814235,439778877⟩]) Kq

theorem box3_25:Certificate 25 3 (allowance 3):=
 check_sound (xs:=[⟨214,147,230,3,4739218,204937763⟩,
  ⟨214,147,238,3,4992540,222942304⟩]) Kq

theorem box3_26:Certificate 26 3 (allowance 3):=
 check_sound (xs:=[⟨217,149,237,3,4990700,228244691⟩,
  ⟨217,149,241,3,5170845,237846031⟩]) Kq

theorem box3_27:Certificate 27 3 (allowance 3):=
 check_sound (xs:=[⟨161,105,172,2,5178424,61412646⟩,
  ⟨161,105,176,2,5349150,65005271⟩]) Kq

theorem box3_28:Certificate 28 3 (allowance 3):=
 check_sound (xs:=[⟨304,209,333,4,5376830,942719370⟩,
  ⟨304,209,337,4,5527455,971072128⟩]) Kq

theorem box3_29:Certificate 29 3 (allowance 3):=
 check_sound (xs:=[⟨248,179,269,3,5677146,480015186⟩,
  ⟨248,179,270,3,5705760,484391802⟩]) Kq

theorem box3_30:Certificate 30 3 (allowance 3):=
 check_sound (xs:=[⟨184,120,195,2,5884065,114367285⟩]) Kq

theorem box3_31:Certificate 31 3 (allowance 3):=
 check_sound (xs:=[⟨185,120,198,2,6062370,119022005⟩]) Kq

theorem box3_32:Certificate 32 3 (allowance 3):=
 check_sound (xs:=[⟨206,134,211,2,6236297,180042994⟩,
  ⟨206,134,212,2,6240675,182169095⟩]) Kq

theorem box3_33:Certificate 33 3 (allowance 3):=
 check_sound (xs:=[⟨208,136,215,2,6418980,195512125⟩]) Kq

theorem box3_34:Certificate 34 3 (allowance 3):=
 check_sound (xs:=[⟨212,131,220,2,6597285,190074146⟩]) Kq

theorem box3_35:Certificate 35 3 (allowance 3):=
 check_sound (xs:=[⟨127,74,129,1,6775590,21242830⟩]) Kq

theorem box3_36:Certificate 36 3 (allowance 3):=
 check_sound (xs:=[⟨128,75,132,1,6953895,23225512⟩]) Kq

theorem box3_37:Certificate 37 3 (allowance 3):=
 check_sound (xs:=[⟨130,76,135,1,7132200,25346772⟩]) Kq

theorem box3_38:Certificate 38 3 (allowance 3):=
 check_sound (xs:=[⟨145,80,141,1,7310505,31728093⟩]) Kq

theorem box3_39:Certificate 39 3 (allowance 3):=
 check_sound (xs:=[⟨147,81,144,1,7488810,34428931⟩]) Kq

theorem box3_40:Certificate 40 3 (allowance 3):=
 check_sound (xs:=[⟨148,81,146,1,7667115,35664711⟩]) Kq

theorem box3_41:Certificate 41 3 (allowance 3):=
 check_sound (xs:=[⟨150,82,148,1,7845420,37976014⟩]) Kq

theorem box3_42:Certificate 42 3 (allowance 3):=
 check_sound (xs:=[⟨151,83,151,1,8023725,41094808⟩]) Kq

theorem box3_43:Certificate 43 3 (allowance 3):=
 check_sound (xs:=[⟨152,83,153,1,8202030,42501707⟩]) Kq

theorem box3_44:Certificate 44 3 (allowance 3):=
 check_sound (xs:=[⟨170,88,162,1,8380335,56056457⟩]) Kq

theorem box3_45:Certificate 45 3 (allowance 3):=
 check_sound (xs:=[⟨172,89,165,1,8558640,60271131⟩]) Kq

theorem box3_46:Certificate 46 3 (allowance 3):=
 check_sound (xs:=[⟨173,89,167,1,8736945,62141346⟩]) Kq

theorem box3_47:Certificate 47 3 (allowance 3):=
 check_sound (xs:=[⟨174,90,169,1,8915250,65733193⟩]) Kq

theorem box3_48:Certificate 48 3 (allowance 3):=
 check_sound (xs:=[⟨177,91,172,1,9093555,70497885⟩]) Kq

theorem box3_49:Certificate 49 3 (allowance 3):=
 check_sound (xs:=[⟨178,92,174,1,9271860,74466129⟩]) Kq

theorem box3_50:Certificate 50 3 (allowance 3):=
 check_sound (xs:=[⟨181,93,178,1,9450165,80854467⟩]) Kq

theorem box3_51:Certificate 51 3 (allowance 3):=
 check_sound (xs:=[⟨182,94,180,1,9628470,85289109⟩]) Kq

theorem box3_52:Certificate 52 3 (allowance 3):=
 check_sound (xs:=[⟨184,95,182,1,9806775,89900958⟩]) Kq

theorem box3_53:Certificate 53 3 (allowance 3):=
 check_sound (xs:=[⟨185,95,185,1,9985080,93697040⟩]) Kq

theorem box3_54:Certificate 54 3 (allowance 3):=
 check_sound (xs:=[⟨186,96,187,1,10163385,98694821⟩]) Kq

theorem box3_55:Certificate 55 3 (allowance 3):=
 check_sound (xs:=[⟨188,97,190,1,10341690,105259941⟩]) Kq

theorem box3_56:Certificate 56 3 (allowance 3):=
 check_sound (xs:=[⟨191,98,193,1,10519995,112138165⟩]) Kq

theorem box3_57:Certificate 57 3 (allowance 3):=
 check_sound (xs:=[⟨192,99,195,1,10698300,117914760⟩]) Kq

theorem box3_58:Certificate 58 3 (allowance 3):=
 check_sound (xs:=[⟨193,99,198,1,10876605,122555192⟩]) Kq

theorem box3_59:Certificate 59 3 (allowance 3):=
 check_sound (xs:=[⟨217,105,209,1,11054910,160668389⟩]) Kq

theorem box3_60:Certificate 60 3 (allowance 3):=
 check_sound (xs:=[⟨218,105,211,1,11233215,164564683⟩]) Kq

theorem box3_61:Certificate 61 3 (allowance 3):=
 check_sound (xs:=[⟨223,107,215,1,11411520,180320384⟩]) Kq

theorem box3_62:Certificate 62 3 (allowance 3):=
 check_sound (xs:=[⟨208,101,212,1,11589825,152183506⟩]) Kq

theorem box4_18:Certificate 18 4 (allowance 4):=
 check_sound (xs:=[⟨3058,1895,3187,66,2472684,4944881379532⟩,
  ⟨3397,2221,3642,72,2800009,9220492545702⟩,
  ⟨338,232,360,6,3497605,1097804832⟩,
  ⟨338,232,360,5,3922710,1252629845⟩]) Kq

theorem box4_19:Certificate 19 4 (allowance 4):=
 check_sound (xs:=[⟨1336,873,1441,28,2911282,225243885805⟩,
  ⟨342,235,370,6,3703855,1211846708⟩,
  ⟨342,235,370,5,4101015,1381787516⟩]) Kq

theorem box4_20:Certificate 20 4 (allowance 4):=
 check_sound (xs:=[⟨1495,977,1637,30,3205066,379563254650⟩,
  ⟨151,98,155,2,4279320,41311896⟩]) Kq

theorem box4_21:Certificate 21 4 (allowance 4):=
 check_sound (xs:=[⟨1213,834,1359,24,3484279,197409012198⟩,
  ⟨101,55,97,1,4457625,5427876⟩]) Kq

theorem box4_22:Certificate 22 4 (allowance 4):=
 check_sound (xs:=[⟨655,450,729,12,3755919,17346950330⟩,
  ⟨627,450,697,9,4635930,19178887701⟩]) Kq

theorem box4_23:Certificate 23 4 (allowance 4):=
 check_sound (xs:=[⟨357,245,392,6,3986819,1553017225⟩,
  ⟨357,245,392,5,4814235,1767286714⟩]) Kq

theorem box4_24:Certificate 24 4 (allowance 4):=
 check_sound (xs:=[⟨544,374,609,9,4296742,9040116219⟩,
  ⟨544,374,611,8,4992540,9933587493⟩]) Kq

theorem box4_25:Certificate 25 4 (allowance 4):=
 check_sound (xs:=[⟨324,222,360,5,4519069,1149569874⟩,
  ⟨324,222,360,4,5170845,1346313247⟩]) Kq

theorem box4_26:Certificate 26 4 (allowance 4):=
 check_sound (xs:=[⟨404,277,449,6,4762296,2890931585⟩,
  ⟨404,277,449,5,5349150,3302522817⟩]) Kq

theorem box4_27:Certificate 27 4 (allowance 4):=
 check_sound (xs:=[⟨297,194,323,4,5013883,759723641⟩,
  ⟨297,194,323,3,5527455,933604493⟩]) Kq

theorem box4_28:Certificate 28 4 (allowance 4):=
 check_sound (xs:=[⟨247,169,262,3,5247762,404096179⟩,
  ⟨247,169,274,3,5705760,451205635⟩]) Kq

theorem box4_29:Certificate 29 4 (allowance 4):=
 check_sound (xs:=[⟨248,170,269,3,5554453,438121008⟩,
  ⟨248,170,277,3,5884065,470947997⟩]) Kq

theorem box4_30:Certificate 30 4 (allowance 4):=
 check_sound (xs:=[⟨184,126,196,2,5784186,132877563⟩,
  ⟨184,126,204,2,6062370,146566658⟩]) Kq

theorem box4_31:Certificate 31 4 (allowance 4):=
 check_sound (xs:=[⟨345,237,374,4,5896946,1740998693⟩,
  ⟨345,237,386,4,6240675,1882507634⟩]) Kq

theorem box4_32:Certificate 32 4 (allowance 4):=
 check_sound (xs:=[⟨281,193,300,3,6175783,772500657⟩,
  ⟨281,193,308,3,6418980,824411308⟩]) Kq

theorem box4_33:Certificate 33 4 (allowance 4):=
 check_sound (xs:=[⟨208,136,218,2,6478927,206980523⟩,
  ⟨208,136,220,2,6597285,211702991⟩]) Kq

theorem box4_34:Certificate 34 4 (allowance 4):=
 check_sound (xs:=[⟨212,138,224,2,6738134,229308819⟩,
  ⟨212,138,225,2,6775590,231856704⟩]) Kq

theorem box4_35:Certificate 35 4 (allowance 4):=
 check_sound (xs:=[⟨213,139,227,2,6881647,241381141⟩,
  ⟨213,139,229,2,6953895,246679861⟩]) Kq

theorem box4_36:Certificate 36 4 (allowance 4):=
 check_sound (xs:=[⟨400,288,437,4,7047913,4058700314⟩,
  ⟨400,288,441,4,7132200,4150961377⟩]) Kq

theorem box4_37:Certificate 37 4 (allowance 4):=
 check_sound (xs:=[⟨241,157,247,2,7265551,395327760⟩,
  ⟨241,157,248,2,7310505,399297951⟩]) Kq

theorem box4_38:Certificate 38 4 (allowance 4):=
 check_sound (xs:=[⟨242,158,251,2,7488810,417988469⟩]) Kq

theorem box4_39:Certificate 39 4 (allowance 4):=
 check_sound (xs:=[⟨247,153,256,2,7667115,408120296⟩]) Kq

theorem box4_40:Certificate 40 4 (allowance 4):=
 check_sound (xs:=[⟨148,86,150,1,7845420,44522420⟩]) Kq

theorem box4_41:Certificate 41 4 (allowance 4):=
 check_sound (xs:=[⟨150,87,153,1,8023725,48075868⟩]) Kq

theorem box4_42:Certificate 42 4 (allowance 4):=
 check_sound (xs:=[⟨151,88,155,1,8202030,51036494⟩]) Kq

theorem box4_43:Certificate 43 4 (allowance 4):=
 check_sound (xs:=[⟨168,98,164,1,8380335,75197356⟩]) Kq

theorem box4_44:Certificate 44 4 (allowance 4):=
 check_sound (xs:=[⟨170,99,167,1,8558640,80598672⟩]) Kq

theorem box4_45:Certificate 45 4 (allowance 4):=
 check_sound (xs:=[⟨172,94,168,1,8736945,72638107⟩]) Kq

theorem box4_46:Certificate 46 4 (allowance 4):=
 check_sound (xs:=[⟨173,95,170,1,8915250,76714742⟩]) Kq

theorem box4_47:Certificate 47 4 (allowance 4):=
 check_sound (xs:=[⟨174,96,173,1,9093555,82159470⟩]) Kq

theorem box4_48:Certificate 48 4 (allowance 4):=
 check_sound (xs:=[⟨177,97,176,1,9271860,87884541⟩]) Kq

theorem box4_49:Certificate 49 4 (allowance 4):=
 check_sound (xs:=[⟨178,98,178,1,9450165,92640375⟩]) Kq

theorem box4_50:Certificate 50 4 (allowance 4):=
 check_sound (xs:=[⟨181,99,181,1,9628470,98930916⟩]) Kq

theorem box4_51:Certificate 51 4 (allowance 4):=
 check_sound (xs:=[⟨182,100,184,1,9806775,105593448⟩]) Kq

theorem box4_52:Certificate 52 4 (allowance 4):=
 check_sound (xs:=[⟨184,101,186,1,9985080,111082925⟩]) Kq

theorem box4_53:Certificate 53 4 (allowance 4):=
 check_sound (xs:=[⟨205,106,197,1,10163385,143301898⟩]) Kq

theorem box4_54:Certificate 54 4 (allowance 4):=
 check_sound (xs:=[⟨206,106,199,1,10341690,147027026⟩]) Kq

theorem box4_55:Certificate 55 4 (allowance 4):=
 check_sound (xs:=[⟨208,107,201,1,10519995,154126642⟩]) Kq

theorem box4_56:Certificate 56 4 (allowance 4):=
 check_sound (xs:=[⟨212,109,205,1,10698300,169111566⟩]) Kq

theorem box4_57:Certificate 57 4 (allowance 4):=
 check_sound (xs:=[⟨213,110,207,1,10876605,177077768⟩]) Kq

theorem box4_58:Certificate 58 4 (allowance 4):=
 check_sound (xs:=[⟨214,110,209,1,11054910,181449774⟩]) Kq

theorem box4_59:Certificate 59 4 (allowance 4):=
 check_sound (xs:=[⟨217,112,212,1,11233215,196188933⟩]) Kq

theorem box4_60:Certificate 60 4 (allowance 4):=
 check_sound (xs:=[⟨218,112,214,1,11411520,200919762⟩]) Kq

theorem box4_61:Certificate 61 4 (allowance 4):=
 check_sound (xs:=[⟨223,115,218,1,11589825,223925283⟩]) Kq

theorem box4_62:Certificate 62 4 (allowance 4):=
 check_sound (xs:=[⟨220,111,219,1,11768130,208572565⟩]) Kq

theorem band3_15_62{b:ℕ}(hl:15≤b)(hr:b≤62):
  Certificate b 3 (allowance 3):=by
 interval_cases b
 · exact box3_15
 · exact box3_16
 · exact box3_17
 · exact box3_18
 · exact box3_19
 · exact box3_20
 · exact box3_21
 · exact box3_22
 · exact box3_23
 · exact box3_24
 · exact box3_25
 · exact box3_26
 · exact box3_27
 · exact box3_28
 · exact box3_29
 · exact box3_30
 · exact box3_31
 · exact box3_32
 · exact box3_33
 · exact box3_34
 · exact box3_35
 · exact box3_36
 · exact box3_37
 · exact box3_38
 · exact box3_39
 · exact box3_40
 · exact box3_41
 · exact box3_42
 · exact box3_43
 · exact box3_44
 · exact box3_45
 · exact box3_46
 · exact box3_47
 · exact box3_48
 · exact box3_49
 · exact box3_50
 · exact box3_51
 · exact box3_52
 · exact box3_53
 · exact box3_54
 · exact box3_55
 · exact box3_56
 · exact box3_57
 · exact box3_58
 · exact box3_59
 · exact box3_60
 · exact box3_61
 · exact box3_62

theorem band4_18_62{b:ℕ}(hl:18≤b)(hr:b≤62):
  Certificate b 4 (allowance 4):=by
 interval_cases b
 · exact box4_18
 · exact box4_19
 · exact box4_20
 · exact box4_21
 · exact box4_22
 · exact box4_23
 · exact box4_24
 · exact box4_25
 · exact box4_26
 · exact box4_27
 · exact box4_28
 · exact box4_29
 · exact box4_30
 · exact box4_31
 · exact box4_32
 · exact box4_33
 · exact box4_34
 · exact box4_35
 · exact box4_36
 · exact box4_37
 · exact box4_38
 · exact box4_39
 · exact box4_40
 · exact box4_41
 · exact box4_42
 · exact box4_43
 · exact box4_44
 · exact box4_45
 · exact box4_46
 · exact box4_47
 · exact box4_48
 · exact box4_49
 · exact box4_50
 · exact box4_51
 · exact box4_52
 · exact box4_53
 · exact box4_54
 · exact box4_55
 · exact box4_56
 · exact box4_57
 · exact box4_58
 · exact box4_59
 · exact box4_60
 · exact box4_61
 · exact box4_62

end Aster71.Contact.EarlyGrid
section
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000
set_option backward.isDefEq.respectTransparency false


-- Arc018
section
section
noncomputable section
namespace Aster71
open Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:MidRate}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
namespace Census
open MvPolynomial
variable{b₀ u₀:ℕ}{w₀:K→ℕ}{a₀:ℚ}
 [CharP E 2130706433]
structure DeepBand(B:Box Coord) (R:MvPolynomial Coord E) (b u s v l:ℕ):Prop extends
  Model B R b u where
 active:3∈R.vars
 small:b≤292
 speed:Speeds B l s v
 scale:l≤49584
 multiple:3∣l
 deg:2*(b-1)≤ s
 indexSpeed:2*(u-3)+1≤v
namespace DeepBand
variable(h:DeepBand B₀ R b₀ u₀ s v₀ l)
include h

theorem mid_curve(hr:r.Valid b.d)(hn:1074472≤n)
  (hj:JetData f ι u d j₀ T 3 n):
  RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _=>1) 1 (117768/(l:ℚ)):=by
 have hβ:=hr.bounds.2.2.2.2.2.2.2.2.2.1
 have hc:=hr.bounds.2.2.2.1
 have hb:=h.small
 have hl:=h.scale
 refine(hj.mid_curve h.law h.active (p:=2130706433) (by omega) h.speed h.deg
  h.indexSpeed hr (by omega) (by omega)).mono ?_
 exact div_le_div_of_nonneg_right (by exact_mod_cast hr.bounds.2.2.2.2.1) (by positivity)

theorem mid_scene(hr:r.Valid b.d)(hn:1074472≤n)
  (hj:JetData f ι u d j₀ T 3 n)
  (ho:∀z∈T,R∈thick (j₀ z) (w₀ z))(hw:0 < ∑z∈T,w₀ z)
  (ha:0≤a₀)
  (hh:RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _=>1) 2 (a₀/(l:ℚ)^2)):
  B₀.Scene R T j₀ w₀ (a₀/(l:ℚ)^2) (117768/(l:ℚ)):=
 ⟨h.prime,h.room.toStandard,ho,hw,hh,h.mid_curve hr hn hj,by positivity,by positivity⟩

theorem mid_ordinary(hr:r.Valid b.d)(hn:1074472≤n)
  (hj:JetData f ι u d j₀ T 3 n):
  RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _=>1) 2 (117768^2/(l:ℚ)^2):=by
 have hβ:=hr.bounds.2.2.2.2.2.2.2.2.2.1
 have hc:=hr.bounds.2.2.2.1
 have hb:=h.small
 have hl:=h.scale
 exact(hj.mid_surface h.law h.active (p:=2130706433) (by omega) h.speed h.deg h.indexSpeed
  hr (by omega) (by omega)).mono (by rw[div_pow])
end DeepBand
end Census
end Aster71
end
end
section
/-! A scalar chart with rational slope s/20. Only the tile scale depends on the denominator. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}

variable{s:ℚ}{l:ℕ}

structure DeepGauge(B:Box Coord) (b u l:ℕ) (s:ℚ):Prop extends Room B where
 speed:Speeds B l (sRate b u) (vRate u)
 scale:l≤49584
 multiple:3∣l
 hor:(B.a:ℚ)*20=l*s
 vert:B.b=l*vRate u
 low:3≤u
 high:b≤292

namespace DeepGauge
variable(h:DeepGauge B b u l s)
include h

theorem band(hH:TypeCap H b u)(hi:3∈H.vars):
  DeepBand B H b u (sRate b u) (vRate u) l:=
 ⟨hH.model h.toRoom,hi,h.high,h.speed,h.scale,h.multiple,le_max_right ..,
  by have:=h.low;unfold vRate;omega⟩

theorem volume_eq:strength B l b u=costH b u s:=by
 have hl:0<(l:ℚ):=Nat.cast_pos.mpr h.speed.pos
 have he:(B.a:ℚ)=l*s/20:=by linarith only[h.hor]
 unfold strength Census.volume costH
 rw[he,h.vert,Nat.cast_mul]
 field_simp
 ring

theorem mixed_eq(a w:ℕ):charge B l b u a w=costM b u s a w:=by
 have hl:0<(l:ℚ):=Nat.cast_pos.mpr h.speed.pos
 have he:(B.a:ℚ)=l*s/20:=by linarith only[h.hor]
 unfold charge mixed costM
 rw[he,h.vert,Nat.cast_mul]
 field_simp
 ring

end DeepGauge

theorem deep_gauge{j:ℕ}(hu:3≤u)(hb:b≤292)
  (hv:33*(vRate u:ℚ)≤ s)(hs:40*((b-1:ℕ):ℚ)≤ s)
  (hl:1≤l)(hl':l≤292)(he:l*s=j):
  ∃B:Box Coord,∃l,DeepGauge B b u l s:=by
 have h₁:33*(l*vRate u)≤j:=by
  have hh:=mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg l)
  exact_mod_cast (show 33*((l:ℚ)*vRate u)≤(j:ℚ) by linarith only[hh,he])
 have h₂:40*(l*(b-1))≤j:=by
  have hh:=mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg l)
  exact_mod_cast (show 40*((l:ℚ)*((b-1:ℕ):ℚ))≤(j:ℚ) by linarith only[hh,he])
 have hv':0<vRate u:=by unfold vRate;omega
 have hp:0<l*vRate u:=by positivity
 have hm:120*l*vRate u<6*j:=by rw[mul_assoc];omega
 have hn:6*(20*l*vRate u)=120*l*vRate u:=by ring
 have hd:6*(20*l*vRate u)≤6*j:=hn.le.trans hm.le
 have hq:120*l*sRate b u≤6*j:=by
  unfold sRate
  rw[mul_max_of_nonneg _ _ (show 0≤120*l by omega)]
  refine max_le ?_ ?_
  · have h₃:20*(33*vRate u/20)≤33*vRate u:=by omega
    have h₄:=Nat.mul_le_mul_left l h₃
    rw[show 120*l*(33*vRate u/20)=6*(l*(20*(33*vRate u/20))) by ring]
    rw[show l*(33*vRate u)=33*(l*vRate u) by ring] at h₄
    omega
  rw[show 120*l*(2*(b-1))=240*(l*(b-1)) by ring]
  omega
 have h₀:=standard (show 0<20*l*vRate u by positivity) hd
 refine⟨scalarBox _ _ (by positivity) hd,120*l,
  ⟨h₀,hn.trans_lt hm,dvd_mul_right ..⟩,
  ⟨h₀.first,h₀.second,by positivity,by unfold sRate;omega,hv',hq,hn.ge⟩,
  by omega,by omega,?_,hn,hu,hb⟩
 change ((6*j:ℕ):ℚ)*20=((120*l:ℕ):ℚ)*s
 push_cast
 linarith only[he]

end Aster71.Layers
end
end
section
/-! Every intermediate test follows from the two endpoint tests and the common error tolerance. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}

variable{p₀ q₀ s s₁ s₂ κ ε τ f σ:ℚ}{l v:ℕ}

variable{L₀:ℕ}
namespace SmallGate
variable(h:SmallGate a w b u r t z n m L₀ s f κ ε τ σ)
include h

theorem deep_gate{j:ℕ}(hu:3≤u)(hb:b≤292)
  (hl:1≤l)(hl':l≤292)(he:l*s=j):
  ∃B:Box Coord,∃l,DeepGauge B b u l s:=by
 apply deep_gauge hu hb h.first _ hl hl' he
 rcases b with _|b
 · simp only[Nat.zero_sub,Nat.cast_zero,mul_zero]
   exact le_trans (by positivity) h.first
 have hh:=h.second
 rw[Nat.add_sub_cancel]
 push_cast at hh
 linarith only[hh]

theorem deep_fit(hg:DeepGauge B b u l s)(ht:0≤τ)(hε:0<ε):
  CoupledMargin B b u l a w n f κ ε:=by
 have hl:0<(l:ℚ):=Nat.cast_pos.mpr hg.speed.pos
 refine⟨hε,τ,ht,?_,?_,?_⟩
 · rw[div_mul_eq_mul_div,le_div_iff₀ hl]
   have h₁:=mul_le_mul_of_nonneg_left h.horizontal hl.le
   have h₂:=congrArg (fun x=>τ*x) hg.hor
   linarith only[h₁,h₂]
 · rw[hg.vert,Nat.cast_mul,←mul_assoc,div_mul_cancel₀ _ hl.ne']
   exact h.vertical
 rw[hg.mixed_eq]
 exact h.margin

end SmallGate

end Aster71.Layers
end
end

/- AsterLicense71 -/
section
/-! The common-denominator interpolation for points of an integral interval. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}

variable{s κ ε τ f σ:ℚ}{l v:ℕ}

def DeepLicensed(a w b u r t z n:ℕ)(f σ:ℚ):Prop:=
 ∃(B:Box Coord) (l m L₀:ℕ) (s κ ε τ:ℚ),
  b≤ m∧0<L₀∧L₀≤b∧0<ε∧0≤τ∧DeepGauge B b u l s∧SmallGate a w b u r t z n m L₀ s f κ ε τ σ

theorem DeepLicensed.between{s₁ s₂:ℕ}(hl₀:0<l)
  (h₁:SmallGate a w l u r t z n v l (s₁:ℚ) f κ ε τ σ)
  (h₂:SmallGate a w v u r t z n v l (s₂:ℚ) f κ ε τ σ)
  (hε:0<ε)(hτ:0≤τ)
  (hu:3≤u)(hc:v≤292)(hl:l≤b)(hv:b≤v):
  DeepLicensed a w b u r t z n f σ:=by
 obtain⟨p,q,i,j,hp,hq,hs,hb,hi,hi',he⟩:=coupled_bracket (s₁:=s₁) (s₂:=s₂) hl hv hc
 have hh:=SmallGate.blend h₁ h₂ hp hq hs hb rfl
 obtain⟨B,l,hg⟩:=hh.deep_gate hu (hv.trans hc) hi hi' he
 exact⟨B,l,_,_,_,_,_,_,hv,hl₀,hl,hε,hτ,hg,hh⟩

end Aster71.Layers
end
end

/- AsterDeny71 -/
section
/-! Application of a licensed numerical interval to the full unaided coupled_layer bound. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}

variable{s κ ε τ f σ:ℚ}{l:ℕ}{P:ℕ→MvPolynomial Coord E→ Prop}
 [Infinite E]

theorem SmallGate.deep_deny{L₀:ℕ}(h:SmallGate a w b u r t z n m L₀ s f κ ε τ σ)
  (hh:Supply T y a w a P σ)(hp:Prior D T y a w r t z)
  (he:0<ε)(hτ:0≤τ)(hm:b≤ m)(hl₀:0<L₀)(hb₀:L₀≤b)
  (hg:DeepGauge B b u l s)
  (ht:CoupledTested B H b u l S y e f κ)
  (hS:S⊆T)(hn:S.card=n)(hS':S.Nonempty)
  (hD:∀x∈S,eval (y x) D≠0):False:=by
 subst n
 have h₀:0<strength B l b u:=hg.volume_eq.symm ▸ h.pos
 have h₁:=hh.coupled_account hl₀ hb₀ h.size ht hp hS hD (h.deep_fit hg hτ he) hS' h₀
 have h₂:=h.valid S e hS' (fun x hx=>
  ⟨ht.positive x hx,(ht.orders x hx).upper.trans (le_trans (by
   have hd:=ht.model.degree
   rw[hg.first,one_weight] at hd
   exact hd.le) hm)⟩) ht.budget
 simp only[center,hg.volume_eq,hg.mixed_eq] at h₁
 exact h₂.not_ge h₁

theorem DeepLicensed.deny(h:DeepLicensed a w b u r t z n f σ)
  (hh:Supply T y a w a P σ)(hp:Prior D T y a w r t z)
  (hH:TypeCap H b u)(hi:3∈H.vars)(hd:pderiv 3 H≠0)
  (ha:Accessible (Ideal.span {H}))(hf:0<f)
  (hS:S⊆T)(hn:S.card=n)(hS':S.Nonempty)
  (hD:∀x∈S,eval (y x) D≠0)
  (hX:∀x∈S,eval (y x) H=0)
  (hc:∀{B:Box Coord}{l:ℕ},DeepBand B H b u (sRate b u) (vRate u) l →
   ∀e:J→ℕ,(∀x∈S,H∈thick (y x) (e x))→0 < ∑x∈S,e x →
    B.Scene H S y e (f/(l:ℚ)^2) (117768/(l:ℚ))):False:=by
 obtain⟨B,l,m,L₀,s,κ,ε,τ,hm,hl₀,hb₀,hε,hτ,hg,ha'⟩:=h
 choose e he using fun x=>Exact.of_ne (y x) hH.prime.ne_zero
 have hv (x) (hx:x∈S):0<e x:=(he x).vanishes.mp (hX x hx)
 have hsum:0 < ∑x∈S,e x:=sum_pos hv hS'
 have ht:CoupledTested B H b u l S y e f κ:=
  ⟨hH.model hg.toRoom,ha,hd,hg.speed.pos,hf,
   hc (hg.band hH hi) e (fun x _=>(he x).contact) hsum,fun x _=>he x,hv,
   (hg.mixed_eq _ _).le.trans ha'.cap⟩
 exact ha'.deep_deny hh hp hε hτ hm hl₀ hb₀ hg ht hS hn hS' hD

end Aster71.Layers
end
end
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset Contact
variable{a b u v i j m n l r t z s w d c A f κ h k p q ε L₀:ℕ}{W V:Trial}{D:Window}{x:ℚ}
def deepWindowI(D:Window)(u r t z n f:ℕ):=
 let κ:=max (mv D.lo u D.left D.lo u) (mv D.hi u D.right D.hi u)
 let s:=min D.left D.right
 let v:=vRate u
 let p:=max (144503*20*v) (63003*s)
 let q:=s*v
 D.hi≤292∧0<D.eps ∧
  smallGateI D.lo u r t z n D.hi D.lo D.left f κ D.eps p q D.first ∧
  smallGateI D.hi u r t z n D.hi D.lo D.right f κ D.eps p q D.last

instance:Decidable (deepWindowI D u r t z n f):=by
 unfold deepWindowI;dsimp only;infer_instance

theorem deepWindowI.sound(h:deepWindowI D u r t z n f)(hu:3≤u)(hl:D.lo≤b)(hv:b≤D.hi):
  DeepLicensed 144500 63000 b u r t z n f midLongSum:=by
 obtain⟨ha,hb,h₁,h₂⟩:=h
 exact DeepLicensed.between h₁.1 h₁.sound h₂.sound (by positivity) (by positivity) hu ha hl hv


def deepCover(u n:ℕ):ℕ→ List Window→Bool
 | i,[]=>decide (292< i)
 | i,D::Ds=>decide (D.lo≤ i∧deepWindowI D u 0 0 0 n (117768^2)) &&
   deepCover u n (D.hi+1) Ds

theorem deepCover.sound{R:List Window}
  (ht:deepCover u n i R=true)(hi:i≤b)
  (hb:b≤292)(hu:3≤u):
  DeepLicensed 144500 63000 b u 0 0 0 n (117768^2) midLongSum:=by
 induction R generalizing i with
 | nil=>rw[deepCover,decide_eq_true_eq] at ht;omega
 | cons D Ds ih=>
  rw[deepCover,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain⟨⟨hl,hg⟩,hn⟩:=ht
  rcases le_or_gt b D.hi with he|he
  · convert hg.sound hu (hl.trans hi) he using 2<;>norm_num
  exact ih hn he

set_option maxHeartbeats 14000000 in
theorem deepCover3:deepCover 3 (1350*3*1000000000000) 63 [⟨63,66,2480,2600,849204767,1,1⟩,⟨67,70,2640,2760,874893767,1,1⟩,⟨71,77,2800,3040,918127142,1,1⟩,⟨78,91,3080,3600,999016064,1,1⟩,⟨92,120,3640,4760,1148662896,1,1⟩,⟨121,177,4800,7040,1397061255,1,1⟩,⟨178,292,7080,11640,1797276370,1,1⟩]=true:=
 by decide+kernel

set_option maxHeartbeats 14000000 in
theorem deepCover4:deepCover 4 (1350*4*1000000000000) 63 [⟨63,64,2480,2520,1171182374,1,1⟩,⟨65,66,2560,2600,1189564898,1,1⟩,⟨67,70,2640,2760,1225514932,1,1⟩,⟨71,77,2800,3040,1286047988,1,1⟩,⟨78,91,3080,3600,1399407898,1,1⟩,⟨92,120,3640,4760,1609487798,1,1⟩,⟨121,177,4800,7040,1959295326,1,1⟩,⟨178,235,7080,9360,2262133079,1,1⟩,⟨236,292,9400,11640,2526181232,1,1⟩]=true:=
 by decide+kernel
end Aster71.Tests
end
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
noncomputable section
namespace Aster71.Contact.Entry
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open ProximityPrize.Benchmark Aster71.Raw Aster71.Layers
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][CharP k 2130706433][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{ρ:K →+* k}
 {F H:Form k}{b u m c:ℕ}{f:Family}{T:Finset K}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f

open Aster71.Tests Aster71.Factors
theorem Leading.shallow_access(a:Leading ρ f E F H c)(hu:Raw.index H≤5):
  Accessible (Ideal.span {toE H}):=by
 let L:=SeparableClosure E
 let _:Infinite L:=Infinite.of_injective (algebraMap E L) (algebraMap E L).injective
 let _:CharP L 2130706433:=charP_of_injective_ringHom (algebraMap E L).injective _
 have h:=a.incidence.toTypeCap
 have hd:=active_partial ((h.degree.le.trans a.degree).trans_lt
  (by decide:292<2130706433)) a.active
 refine Accessible.of_map (L:=L) h.prime ?_ hd
 by_contra hn
 obtain⟨P,hP,hp⟩:=first_factor (L:=L) h
 have ht:TypeCap P P.totalDegree (idx P):=⟨hP,rfl,rfl⟩
 have hj:=(paired h ht hp hn).2.1
 have hm:3≤ idx P:=ht.mem_index (Factors.active h.prime hP hp hd)
 omega

theorem Leading.deep_bound(a:Leading ρ f E F H c)(g:MidConcrete k f jets)
  (hc:1350≤c)(hu:Raw.index H≤4):
  H.totalDegree≤62:=by
 have h:=a.incidence
 have hl:3≤Raw.index H:=h.mem_index a.active
 have hd:=active_partial ((h.degree.le.trans a.degree).trans_lt
  (by decide:292<2130706433)) a.active
 have ha:=a.shallow_access (by omega)
 by_contra! high
 have bound:DeepLicensed 144500 63000 H.totalDegree (Raw.index H)
   0 0 0 (1350*Raw.index H*1000000000000) (117768^2) midLongSum:=by
  rcases (show Raw.index H=3∨Raw.index H=4 by omega) with e|e
  · rw[e]
    exact deepCover.sound deepCover3 high a.degree Dp
  · rw[e]
    exact deepCover.sound deepCover4 high a.degree Dp
 have hn:1350*Raw.index H*1000000000000≤(hits f jets H).card:=
  (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)).trans a.many.le
 obtain⟨S,hS,hs⟩:=exists_subset_card_eq hn
 refine DeepLicensed.deny bound g.supply (Prior.none _ _ _ _ _) h.toTypeCap a.active hd ha
  (by positivity) (hS.trans h.inside) hs (card_pos.mp (by rw[hs];omega))
  (fun _ _=>by simp) (fun x hx=>h.vanishes x (hS hx)) ?_
 intro B l hb e ho hw
 have hj:=g.jets.sub (hS.trans h.inside) (le_refl (3:Coord))
 exact hb.mid_scene g.rates Dp hj ho hw (by positivity)
  (hb.mid_ordinary g.rates Dp hj)

theorem Leading.deep_early(a:Leading ρ f E F H c)(g:MidConcrete k f jets)
  (fit:Fits f 132125)(hc:1350≤c)(hu:Raw.index H≤4):
  (Raw.index H=3∧H.totalDegree≤14)∨(Raw.index H=4∧H.totalDegree≤17):=by
 have hb:=a.deep_bound g hc hu
 have h:Full f jets (toE H) H.totalDegree (Raw.index H) (hits f jets H):=
  ⟨a.incidence,a.active,hb.trans Dp⟩
 have hl:=h.low
 by_contra! hn
 refine MidGrid.reject a.toAtom h g a.box fit
  (show EarlyGrid.allowance (Raw.index H)≤(hits f jets H).card from
   (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)).trans a.many.le) ?_
 rcases (show Raw.index H=3∨Raw.index H=4 by omega) with e|e
 · rw[e]
   exact EarlyGrid.band3_15_62 (by omega) hb
 · rw[e]
   exact EarlyGrid.band4_18_62 (by omega) hb

end Aster71.Contact.Entry
end
end
end
noncomputable section
namespace Aster71.Contact.Entry
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open ProximityPrize.Benchmark Aster71.Raw Aster71.Layers
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][CharP k 2130706433][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{ρ:K →+* k}
 {F H:Form k}{b u m c:ℕ}{f:Family}{T:Finset K}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f
open Aster71.Tests
open JointSeed.Ordinary
variable{D:Form k}{j i r t z n l:ℕ}
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
def stripGrade(b u z n:ℕ):=
 (u=3∧6≤b∧b≤14∧n≤11115000000000000∧n+16245000000000000≤3420000000000000*b∧z=16) ∨
 (u=4∧4≤b∧b≤17∧n≤51300000000000000∧n+6840000000000000≤3420000000000000*b ∧
  (z=16∨(z=25∧n≤8276000000000000)))

def stripRecord(r t j z n:ℕ):=
 ∃x y:ℕ,t=3*x+4*y∧(j=3∧y=0∨j=4∧0<y) ∧
  6*x+4*y≤r∧r≤14*x+17*y∧x≤4∧z≤25 ∧
  n≤11115000000000000*x+51300000000000000*y ∧
  n+16245000000000000*x+6840000000000000*y≤3420000000000000*r ∧
  (z≤16∨n+42000000000000000≤11115000000000000*x+51300000000000000*y) ∧
  (t=11→z≤16→ r≤40)∧(12≤t→0<y→ r≤37)

def stripStop(r t z b u:ℕ):=
 (u=3∧12≤t∧24≤r)∨(u=4∧7≤t∧z≤16∧41≤r+b)∨(u=4∧8≤t∧38≤r+b)


theorem strip_add(h:stripRecord r t j z n)(step:stripGrade b u l m)
  (hj:j≤u)(hc:¬stripStop r t z b u)(hi:i≤n+m):
  stripRecord (r+b) (t+u) u (max z l) i:=by
 obtain⟨x,y,ht,hd,hr,hr',hx,hz,hcost,hcost',hbad,_,_⟩:=h
 have stop₁:u=3→12≤t→ r<24:=
  fun h₁ h₂=>lt_of_not_ge (fun h₃=>hc (Or.inl ⟨h₁,h₂,h₃⟩))
 have stop₂:u=4→7≤t→z≤16→ r+b≤40:=
  fun h₁ h₂ h₃=>Nat.le_of_not_gt (fun h₄=>hc (Or.inr (Or.inl ⟨h₁,h₂,h₃,h₄⟩)))
 have stop₃:u=4→8≤t→ r+b≤37:=
  fun h₁ h₂=>Nat.le_of_not_gt (fun h₃=>hc (Or.inr (Or.inr ⟨h₁,h₂,h₃⟩)))
 clear hc
 rcases step with he|he
 · obtain⟨hu,hb,hb',h₁,h₂,hl⟩:=he
   have hne:=stop₁ hu
   have hyn:y=0:=by omega
   refine⟨x+1,y,?_,Or.inl ⟨hu,hyn⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
   · omega
   · omega
   · omega
   · omega
   · omega
   · linarith only[hcost,h₁,hi]
   · linarith only[hcost',h₂,hi]
   · rcases hbad with bad|bad
     · exact Or.inl (by omega)
     · right;linarith only[bad,h₁,hi]
   · omega
   · omega
 · obtain⟨hu,hb,hb',h₁,h₂,hl⟩:=he
   refine⟨x,y+1,?_,Or.inr ⟨hu,by omega⟩,?_,?_,hx,?_,?_,?_,?_,?_,?_⟩
   · omega
   · omega
   · omega
   · omega
   · linarith only[hcost,h₁,hi]
   · linarith only[hcost',h₂,hi]
   · rcases hbad with bad|bad
     · rcases hl with hl|⟨hl,hpay⟩
       · exact Or.inl (by omega)
       · right;linarith only[hpay,hi,hcost]
     · right;linarith only[bad,h₁,hi]
   · exact fun hcase hm=>stop₂ hu (by omega) (by omega)
   · exact fun hcase _=>stop₃ hu (by omega)

theorem stripRecord.cash(h:stripRecord r t j z n):
  t≤36∧n≤106875000000000000 ∧
  n+292+1350*(128-t)*1000000000000<264940000000000000:=by
 obtain⟨x,y,ht,_,hr,_,hx,_,hcost,hcost',hbad,h₁,h₂⟩:=h
 by_cases hy:y=0
 · omega
 by_cases large:12≤t
 · have hh:=h₂ large (by omega)
   omega
 by_cases hi:t=11
 · have hy':y≤2:=by omega
   interval_cases y<;>omega
 have hy':y≤2:=by omega
 interval_cases y<;>omega


structure StripPool(ρ:K →+* k) (f:Family) (E:Type) [Field E]
  [Algebra (Polynomial k) E](F D:Form k)(j z:ℕ):Prop where
 divides:D∣F
 guard:∀H,Excess f (fieldJet E ρ f) F D H (fee 1350)→j≤Raw.index H
 ledger:stripRecord D.totalDegree (Raw.index D) j z (hits f (fieldJet E ρ f) D).card
 prior:Prior (MvPolynomial.map (algebraMap (Polynomial k) E) D) f.labels (fieldJet E ρ f) 144500 63000 D.totalDegree (Raw.index D) z


end Aster71.Contact.Entry
end
namespace Aster71.Contact.Entry
set_option Elab.async false
set_option linter.all false
open Aster71.Tests
set_option maxHeartbeats 12000000 in
theorem swall0:priorCover 3 24 12 25 (1350*3*1000000000000) 6
  [⟨6,78,3080,3080,924138820,1,1⟩,⟨79,150,3120,5960,2305446553,1,1⟩]=true:=by decide+kernel

set_option maxHeartbeats 12000000 in
theorem swall1:priorCover 4 37 7 16 (1350*4*1000000000000) 4
  [⟨4,40,180,1560,922859582,1,1⟩,⟨41,77,1600,3040,2305434888,1,1⟩,⟨78,150,3080,5960,3227092932,1,1⟩]=true:=by decide+kernel

set_option maxHeartbeats 12000000 in
theorem swall2:priorCover 4 36 7 16 (1350*4*1000000000000) 5
  [⟨5,41,180,1600,934509716,1,1⟩,⟨42,77,1640,3040,2305434888,1,1⟩,⟨78,150,3080,5960,3227092932,1,1⟩]=true:=by decide+kernel

set_option maxHeartbeats 12000000 in
theorem swall3:priorCover 4 35 7 16 (1350*4*1000000000000) 6
  [⟨6,42,200,1640,946017677,1,1⟩,⟨43,78,1680,3080,2320500686,1,1⟩,⟨79,150,3120,5960,3227092932,1,1⟩]=true:=by decide+kernel

set_option maxHeartbeats 12000000 in
theorem swall4:priorCover 4 34 7 16 (1350*4*1000000000000) 7
  [⟨7,42,240,1640,946017677,1,1⟩,⟨43,78,1680,3080,2320500686,1,1⟩,⟨79,150,3120,5960,3227092932,1,1⟩]=true:=by decide+kernel

set_option maxHeartbeats 12000000 in
theorem swall5:priorCover 4 33 7 16 (1350*4*1000000000000) 8
  [⟨8,43,280,1680,957388591,1,1⟩,⟨44,79,1720,3120,2335470233,1,1⟩,⟨80,150,3160,5960,3227092932,1,1⟩]=true:=by decide+kernel

set_option maxHeartbeats 12000000 in
theorem swall6:priorCover 4 32 7 16 (1350*4*1000000000000) 9
  [⟨9,44,320,1720,968627286,1,1⟩,⟨45,79,1760,3120,2335470233,1,1⟩,⟨80,150,3160,5960,3227092932,1,1⟩]=true:=by decide+kernel

set_option maxHeartbeats 12000000 in
theorem swall7:priorCover 4 31 7 16 (1350*4*1000000000000) 10
  [⟨10,45,360,1760,979738311,1,1⟩,⟨46,80,1800,3160,2350345369,1,1⟩,⟨81,150,3200,5960,3227092932,1,1⟩]=true:=by decide+kernel

set_option maxHeartbeats 12000000 in
theorem swall8:priorCover 4 30 7 16 (1350*4*1000000000000) 11
  [⟨11,45,400,1760,979738311,1,1⟩,⟨46,80,1800,3160,2350345369,1,1⟩,⟨81,150,3200,5960,3227092932,1,1⟩]=true:=by decide+kernel

set_option maxHeartbeats 12000000 in
theorem swall9:priorCover 4 29 7 16 (1350*4*1000000000000) 12
  [⟨12,29,440,1120,783457645,1,1⟩,⟨30,46,1160,1800,1776710756,1,1⟩,⟨47,81,1840,3200,2365127875,1,1⟩,⟨82,150,3240,5960,3227092932,1,1⟩]=true:=by decide+kernel

set_option maxHeartbeats 12000000 in
theorem swall10:priorCover 4 28 7 16 (1350*4*1000000000000) 13
  [⟨13,30,480,1160,797130919,1,1⟩,⟨31,47,1200,1840,1796179028,1,1⟩,⟨48,81,1880,3200,2365127875,1,1⟩,⟨82,150,3240,5960,3227092932,1,1⟩]=true:=by decide+kernel

set_option maxHeartbeats 12000000 in
theorem swall11:priorCover 4 27 7 16 (1350*4*1000000000000) 14
  [⟨14,31,520,1200,810575078,1,1⟩,⟨32,48,1240,1880,1815439742,1,1⟩,⟨49,82,1920,3240,2379819477,1,1⟩,⟨83,150,3280,5960,3227092932,1,1⟩]=true:=by decide+kernel

set_option maxHeartbeats 12000000 in
theorem swall12:priorCover 4 26 7 16 (1350*4*1000000000000) 15
  [⟨15,31,560,1200,810575078,1,1⟩,⟨32,48,1240,1880,1815439742,1,1⟩,⟨49,82,1920,3240,2379819477,1,1⟩,⟨83,150,3280,5960,3227092932,1,1⟩]=true:=by decide+kernel

set_option maxHeartbeats 12000000 in
theorem swall13:priorCover 4 25 7 16 (1350*4*1000000000000) 16
  [⟨16,32,600,1240,823801340,1,1⟩,⟨33,49,1280,1920,1834499436,1,1⟩,⟨50,83,1960,3280,2394421849,1,1⟩,⟨84,150,3320,5960,3227092932,1,1⟩]=true:=by decide+kernel

set_option maxHeartbeats 12000000 in
theorem swall14:priorCover 4 24 7 16 (1350*4*1000000000000) 17
  [⟨17,33,640,1280,836820035,1,1⟩,⟨34,50,1320,1960,1853364312,1,1⟩,⟨51,83,2000,3280,2394421849,1,1⟩,⟨84,150,3320,5960,3227092932,1,1⟩]=true:=by decide+kernel

set_option maxHeartbeats 12000000 in
theorem swall15:priorCover 4 34 8 25 (1350*4*1000000000000) 4
  [⟨4,22,120,840,728352392,1,1⟩,⟨23,40,880,1560,922859582,1,1⟩,⟨41,77,1600,3040,2305434888,1,1⟩,⟨78,150,3080,5960,3227092932,1,1⟩]=true:=by decide+kernel

set_option maxHeartbeats 12000000 in
theorem swall16:priorCover 4 33 8 25 (1350*4*1000000000000) 5
  [⟨5,23,160,880,695834809,1,1⟩,⟨24,41,920,1600,934509716,1,1⟩,⟨42,77,1640,3040,2305434888,1,1⟩,⟨78,150,3080,5960,3227092932,1,1⟩]=true:=by decide+kernel

set_option maxHeartbeats 12000000 in
theorem swall17:priorCover 4 32 8 25 (1350*4*1000000000000) 6
  [⟨6,24,200,920,711184431,1,1⟩,⟨25,42,960,1640,946017677,1,1⟩,⟨43,78,1680,3080,2320500686,1,1⟩,⟨79,150,3120,5960,3227092932,1,1⟩]=true:=by decide+kernel

set_option maxHeartbeats 12000000 in
theorem swall18:priorCover 4 31 8 25 (1350*4*1000000000000) 7
  [⟨7,24,240,920,711184431,1,1⟩,⟨25,42,960,1640,946017677,1,1⟩,⟨43,78,1680,3080,2320500686,1,1⟩,⟨79,150,3120,5960,3227092932,1,1⟩]=true:=by decide+kernel

set_option maxHeartbeats 12000000 in
theorem swall19:priorCover 4 30 8 25 (1350*4*1000000000000) 8
  [⟨8,25,280,960,726211363,1,1⟩,⟨26,43,1000,1680,957388591,1,1⟩,⟨44,79,1720,3120,2335470233,1,1⟩,⟨80,150,3160,5960,3227092932,1,1⟩]=true:=by decide+kernel

set_option maxHeartbeats 12000000 in
theorem swall20:priorCover 4 29 8 25 (1350*4*1000000000000) 9
  [⟨9,26,320,1000,740935237,1,1⟩,⟨27,44,1040,1720,968627286,1,1⟩,⟨45,79,1760,3120,2335470233,1,1⟩,⟨80,150,3160,5960,3227092932,1,1⟩]=true:=by decide+kernel

set_option maxHeartbeats 12000000 in
theorem swall21:priorCover 4 28 8 25 (1350*4*1000000000000) 10
  [⟨10,27,360,1040,755373777,1,1⟩,⟨28,45,1080,1760,979738311,1,1⟩,⟨46,80,1800,3160,2350345369,1,1⟩,⟨81,150,3200,5960,3227092932,1,1⟩]=true:=by decide+kernel

set_option maxHeartbeats 12000000 in
theorem swall22:priorCover 4 27 8 25 (1350*4*1000000000000) 11
  [⟨11,28,400,1080,769543043,1,1⟩,⟨29,45,1120,1760,979738311,1,1⟩,⟨46,80,1800,3160,2350345369,1,1⟩,⟨81,150,3200,5960,3227092932,1,1⟩]=true:=by decide+kernel

set_option maxHeartbeats 12000000 in
theorem swall23:priorCover 4 26 8 25 (1350*4*1000000000000) 12
  [⟨12,29,440,1120,783457645,1,1⟩,⟨30,46,1160,1800,990725961,1,1⟩,⟨47,81,1840,3200,2365127875,1,1⟩,⟨82,150,3240,5960,3227092932,1,1⟩]=true:=by decide+kernel

set_option maxHeartbeats 12000000 in
theorem swall24:priorCover 4 25 8 25 (1350*4*1000000000000) 13
  [⟨13,30,480,1160,797130919,1,1⟩,⟨31,47,1200,1840,1001594298,1,1⟩,⟨48,81,1880,3200,2365127875,1,1⟩,⟨82,150,3240,5960,3227092932,1,1⟩]=true:=by decide+kernel

set_option maxHeartbeats 12000000 in
theorem swall25:priorCover 4 24 8 25 (1350*4*1000000000000) 14
  [⟨14,31,520,1200,810575078,1,1⟩,⟨32,48,1240,1880,1012347164,1,1⟩,⟨49,82,1920,3240,2379819477,1,1⟩,⟨83,150,3280,5960,3227092932,1,1⟩]=true:=by decide+kernel

set_option maxHeartbeats 12000000 in
theorem swall26:priorCover 4 23 8 25 (1350*4*1000000000000) 15
  [⟨15,31,560,1200,810575078,1,1⟩,⟨32,48,1240,1880,1012347164,1,1⟩,⟨49,82,1920,3240,2379819477,1,1⟩,⟨83,150,3280,5960,3227092932,1,1⟩]=true:=by decide+kernel

set_option maxHeartbeats 12000000 in
theorem swall27:priorCover 4 22 8 25 (1350*4*1000000000000) 16
  [⟨16,32,600,1240,823801340,1,1⟩,⟨33,49,1280,1920,1022988200,1,1⟩,⟨50,83,1960,3280,2394421849,1,1⟩,⟨84,150,3320,5960,3227092932,1,1⟩]=true:=by decide+kernel

set_option maxHeartbeats 12000000 in
theorem swall28:priorCover 4 21 8 25 (1350*4*1000000000000) 17
  [⟨17,25,640,960,726211363,1,1⟩,⟨26,33,1000,1280,836820035,1,1⟩,⟨34,50,1320,1960,1033520860,1,1⟩,⟨51,83,2000,3280,2394421849,1,1⟩,⟨84,150,3320,5960,3227092932,1,1⟩]=true:=by decide+kernel
end Aster71.Contact.Entry
noncomputable section
namespace Aster71.Contact.Entry
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open ProximityPrize.Benchmark Aster71.Raw Aster71.Layers
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][CharP k 2130706433][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{ρ:K →+* k}
 {F H:Form k}{b u m c:ℕ}{f:Family}{T:Finset K}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f
open Aster71.Tests
open JointSeed.Ordinary
variable{D:Form k}{j i r t z n l:ℕ}
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
section
private theorem strip_exclude(a:Leading ρ f E F H 1350)
  (e:Excess f jets F D H (fee 1350))
  (g:MidConcrete k f jets)(h:StripPool ρ f E F D j z)
  (h₁:H.totalDegree≤17)(h₂:Raw.index H≤4)
  (hr:r≤D.totalDegree)(ht:t≤Raw.index D){z' lo:ℕ}(hz:z≤z')
  (hb:lo≤H.totalDegree)(hu:Raw.index H=u)
  {R:List Window}(hc:priorCover u r t z' (1350*u*1000000000000) lo R=true):False:=by
 rw[←hu] at hc
 have hi:Full f jets (toE H) H.totalDegree (Raw.index H) (sites f jets D H):=
  ⟨e.incidence,a.active,h₁.trans Dp⟩
 exact e.large.not_ge (hi.mid_afford g (h.prior.narrow le_rfl le_rfl hr ht hz)
  (fun _ hx=>(site_mem.mp hx).1.2) (a.shallow_access (by omega))
   a.box le_rfl (by have:=hi.low;omega) (priorCover.sound hc hb (h₁.trans Dp) hi.low)).le


set_option maxHeartbeats 12000000 in
theorem strip_clear(a:Leading ρ f E F H 1350)
  (e:Excess f jets F D H (fee 1350))
  (g:MidConcrete k f jets)(h:StripPool ρ f E F D j z)
  (h₁:H.totalDegree≤17)(h₂:Raw.index H≤4)
  (hh:stripGrade H.totalDegree (Raw.index H) l n):
  ¬stripStop D.totalDegree (Raw.index D) z H.totalDegree (Raw.index H):=by
 have hz:z≤25:=by
  obtain⟨_,_,_,_,_,_,_,hz,_⟩:=h.ledger
  exact hz
 have hb:Raw.index H=4→4≤H.totalDegree:=by
  rcases hh with hd|hd<;>omega
 have hb':Raw.index H=3→6≤H.totalDegree:=by
  rcases hh with hd|hd<;>omega
 intro hs
 rcases hs with he|he|he
 · exact strip_exclude a e g h h₁ h₂ (r:=24) (t:=12) (z':=25) (lo:=6) (u:=3) (by omega) (by omega) (by omega) (by omega) (by omega) swall0
 · have hmin:=hb he.1
   generalize heq:H.totalDegree=b at hmin h₁
   interval_cases b
   · have hk:H.totalDegree≤17:=heq.le.trans Dp
     exact strip_exclude a e g h hk h₂ (r:=37) (t:=7) (z':=16) (lo:=4) (u:=4) (by omega) (by omega) (by omega) (by omega) (by omega) swall1
   · have hk:H.totalDegree≤17:=heq.le.trans Dp
     exact strip_exclude a e g h hk h₂ (r:=36) (t:=7) (z':=16) (lo:=5) (u:=4) (by omega) (by omega) (by omega) (by omega) (by omega) swall2
   · have hk:H.totalDegree≤17:=heq.le.trans Dp
     exact strip_exclude a e g h hk h₂ (r:=35) (t:=7) (z':=16) (lo:=6) (u:=4) (by omega) (by omega) (by omega) (by omega) (by omega) swall3
   · have hk:H.totalDegree≤17:=heq.le.trans Dp
     exact strip_exclude a e g h hk h₂ (r:=34) (t:=7) (z':=16) (lo:=7) (u:=4) (by omega) (by omega) (by omega) (by omega) (by omega) swall4
   · have hk:H.totalDegree≤17:=heq.le.trans Dp
     exact strip_exclude a e g h hk h₂ (r:=33) (t:=7) (z':=16) (lo:=8) (u:=4) (by omega) (by omega) (by omega) (by omega) (by omega) swall5
   · have hk:H.totalDegree≤17:=heq.le.trans Dp
     exact strip_exclude a e g h hk h₂ (r:=32) (t:=7) (z':=16) (lo:=9) (u:=4) (by omega) (by omega) (by omega) (by omega) (by omega) swall6
   · have hk:H.totalDegree≤17:=heq.le.trans Dp
     exact strip_exclude a e g h hk h₂ (r:=31) (t:=7) (z':=16) (lo:=10) (u:=4) (by omega) (by omega) (by omega) (by omega) (by omega) swall7
   · have hk:H.totalDegree≤17:=heq.le.trans Dp
     exact strip_exclude a e g h hk h₂ (r:=30) (t:=7) (z':=16) (lo:=11) (u:=4) (by omega) (by omega) (by omega) (by omega) (by omega) swall8
   · have hk:H.totalDegree≤17:=heq.le.trans Dp
     exact strip_exclude a e g h hk h₂ (r:=29) (t:=7) (z':=16) (lo:=12) (u:=4) (by omega) (by omega) (by omega) (by omega) (by omega) swall9
   · have hk:H.totalDegree≤17:=heq.le.trans Dp
     exact strip_exclude a e g h hk h₂ (r:=28) (t:=7) (z':=16) (lo:=13) (u:=4) (by omega) (by omega) (by omega) (by omega) (by omega) swall10
   · have hk:H.totalDegree≤17:=heq.le.trans Dp
     exact strip_exclude a e g h hk h₂ (r:=27) (t:=7) (z':=16) (lo:=14) (u:=4) (by omega) (by omega) (by omega) (by omega) (by omega) swall11
   · have hk:H.totalDegree≤17:=heq.le.trans Dp
     exact strip_exclude a e g h hk h₂ (r:=26) (t:=7) (z':=16) (lo:=15) (u:=4) (by omega) (by omega) (by omega) (by omega) (by omega) swall12
   · have hk:H.totalDegree≤17:=heq.le.trans Dp
     exact strip_exclude a e g h hk h₂ (r:=25) (t:=7) (z':=16) (lo:=16) (u:=4) (by omega) (by omega) (by omega) (by omega) (by omega) swall13
   · have hk:H.totalDegree≤17:=heq.le.trans Dp
     exact strip_exclude a e g h hk h₂ (r:=24) (t:=7) (z':=16) (lo:=17) (u:=4) (by omega) (by omega) (by omega) (by omega) (by omega) swall14
 · have hmin:=hb he.1
   generalize heq:H.totalDegree=b at hmin h₁
   interval_cases b
   · have hk:H.totalDegree≤17:=heq.le.trans Dp
     exact strip_exclude a e g h hk h₂ (r:=34) (t:=8) (z':=25) (lo:=4) (u:=4) (by omega) (by omega) (by omega) (by omega) (by omega) swall15
   · have hk:H.totalDegree≤17:=heq.le.trans Dp
     exact strip_exclude a e g h hk h₂ (r:=33) (t:=8) (z':=25) (lo:=5) (u:=4) (by omega) (by omega) (by omega) (by omega) (by omega) swall16
   · have hk:H.totalDegree≤17:=heq.le.trans Dp
     exact strip_exclude a e g h hk h₂ (r:=32) (t:=8) (z':=25) (lo:=6) (u:=4) (by omega) (by omega) (by omega) (by omega) (by omega) swall17
   · have hk:H.totalDegree≤17:=heq.le.trans Dp
     exact strip_exclude a e g h hk h₂ (r:=31) (t:=8) (z':=25) (lo:=7) (u:=4) (by omega) (by omega) (by omega) (by omega) (by omega) swall18
   · have hk:H.totalDegree≤17:=heq.le.trans Dp
     exact strip_exclude a e g h hk h₂ (r:=30) (t:=8) (z':=25) (lo:=8) (u:=4) (by omega) (by omega) (by omega) (by omega) (by omega) swall19
   · have hk:H.totalDegree≤17:=heq.le.trans Dp
     exact strip_exclude a e g h hk h₂ (r:=29) (t:=8) (z':=25) (lo:=9) (u:=4) (by omega) (by omega) (by omega) (by omega) (by omega) swall20
   · have hk:H.totalDegree≤17:=heq.le.trans Dp
     exact strip_exclude a e g h hk h₂ (r:=28) (t:=8) (z':=25) (lo:=10) (u:=4) (by omega) (by omega) (by omega) (by omega) (by omega) swall21
   · have hk:H.totalDegree≤17:=heq.le.trans Dp
     exact strip_exclude a e g h hk h₂ (r:=27) (t:=8) (z':=25) (lo:=11) (u:=4) (by omega) (by omega) (by omega) (by omega) (by omega) swall22
   · have hk:H.totalDegree≤17:=heq.le.trans Dp
     exact strip_exclude a e g h hk h₂ (r:=26) (t:=8) (z':=25) (lo:=12) (u:=4) (by omega) (by omega) (by omega) (by omega) (by omega) swall23
   · have hk:H.totalDegree≤17:=heq.le.trans Dp
     exact strip_exclude a e g h hk h₂ (r:=25) (t:=8) (z':=25) (lo:=13) (u:=4) (by omega) (by omega) (by omega) (by omega) (by omega) swall24
   · have hk:H.totalDegree≤17:=heq.le.trans Dp
     exact strip_exclude a e g h hk h₂ (r:=24) (t:=8) (z':=25) (lo:=14) (u:=4) (by omega) (by omega) (by omega) (by omega) (by omega) swall25
   · have hk:H.totalDegree≤17:=heq.le.trans Dp
     exact strip_exclude a e g h hk h₂ (r:=23) (t:=8) (z':=25) (lo:=15) (u:=4) (by omega) (by omega) (by omega) (by omega) (by omega) swall26
   · have hk:H.totalDegree≤17:=heq.le.trans Dp
     exact strip_exclude a e g h hk h₂ (r:=22) (t:=8) (z':=25) (lo:=16) (u:=4) (by omega) (by omega) (by omega) (by omega) (by omega) swall27
   · have hk:H.totalDegree≤17:=heq.le.trans Dp
     exact strip_exclude a e g h hk h₂ (r:=21) (t:=8) (z':=25) (lo:=17) (u:=4) (by omega) (by omega) (by omega) (by omega) (by omega) swall28

end
section
def StripAfter(f:Family)(y:K→ Coord→E)(F D:Form k)(j:ℕ):=
 ∀G,Excess f y F D G (fee 1350)→j≤Raw.index G




theorem StripPool.start(g:MidConcrete k f jets)(s:RawSeed ρ f F):
  StripPool ρ f E F 1 3 0:=by
 have hi:Raw.index (1:Form k)=0:=by
  have h:=index_le_degree (1:Form k)
  rw[totalDegree_one] at h
  omega
 refine⟨one_dvd _,?_,?_,?_⟩
 · intro H e
   have a:=prime_early g s e.toAtom (le_rfl:1350≤1350)
    (e.large.trans_le (card_le_card (sites_subset ..)))
   exact a.incidence.mem_index a.active
 · rw[totalDegree_one,hi]
   have hh:hits f jets (1:Form k)= ∅ := by simp[hits,locus]
   rw[hh,card_empty]
   exact⟨0,0,by decide⟩
 · rw[map_one,totalDegree_one,hi]
   exact Prior.none ..


end
section
theorem tier_before(h:u=3∧b≤14∨u=4∧b≤17)
  (hc:1350*u*1000000000000<n)(he:n≤ stockEarly b u):
  ∃z d,stripGrade b u z n∧paidPrior b u z d∧d≤n:=by
 rcases h with ⟨rfl,hb⟩|⟨rfl,hb⟩
 · change n≤855000000000000*max (b-1) (3-2) at he
   have hl:6≤b:=by omega
   exact⟨16,4050000000000000,Or.inl (by omega),by interval_cases b<;>decide+kernel,by omega⟩
 · change n≤3420000000000000*(max (b-1) (4-2)-1) at he
   have hl:4≤b:=by omega
   by_cases ht:8276000000000000≤n
   · exact⟨16,8276000000000000,Or.inr (by omega),by interval_cases b<;>decide+kernel,ht⟩
   exact⟨25,5400000000000000,Or.inr (by omega),by interval_cases b<;>decide+kernel,by omega⟩


end
section
theorem StripPool.expand(h:StripPool ρ f E F D j z)(g:MidConcrete k f jets)
  (fit:Fits f 132125)(s:RawSeed ρ f F)
  (e:Excess f jets F D H (fee 1350))(hu:Raw.index H≤4)
  (guard:∀G,Excess f jets F (D*H) G (fee 1350)→Raw.index H≤Raw.index G):
  ∃l,StripPool ρ f E F (D*H) (Raw.index H) l:=by
 have a:=prime_early g s e.toAtom (le_rfl:1350≤1350)
  (e.large.trans_le (card_le_card (sites_subset ..)))
 have hb:=a.deep_early g fit le_rfl hu
 have hm:H.totalDegree≤17:=by omega
 have ht:Full f jets (toE H) H.totalDegree (Raw.index H) (hits f jets H):=
  ⟨a.incidence,a.active,hm.trans Dp⟩
 obtain⟨l,d,hg,hc,hd⟩:=tier_before hb a.many
  (stockEarly_graph ht g a.short (by omega) (by omega))
 have hp:=ht.mid_prior g.toMidSetup (hc.sound.trans_le
  (mul_le_mul_of_nonneg_left (sub_le_sub (Nat.cast_le.mpr hd) le_rfl) (by positivity)))
 have hclear:=strip_clear a e g h hm hu hg
 have hn:=ne_zero_of_dvd_ne_zero s.ne e.joint
 have nd:=left_ne_zero_of_mul hn
 have nh:=right_ne_zero_of_mul hn
 refine⟨max z l,e.joint,guard,?_,?_⟩
 · rw[index_mul nd nh,totalDegree_mul_of_isDomain nd nh]
   refine strip_add h.ledger hg (h.guard H e) hclear ?_
   rw[hits,locus_mul]
   exact card_union_le _ _
 · rw[index_mul nd nh,totalDegree_mul_of_isDomain nd nh,map_mul]
   exact(h.prior.narrow le_rfl le_rfl le_rfl le_rfl (le_max_left _ l)).two
    (hp.narrow le_rfl le_rfl le_rfl le_rfl (le_max_right z _)) e.coprime





end
end Aster71.Contact.Entry
end
noncomputable section
namespace Aster71.Layers
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
section
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {H V D:MvPolynomial Coord E}{M:Motion E Coord}
 {B:Box Coord}{b u i j m n a w q r t z l v:ℕ}
 {f:Family}{T S:Finset K}{y:K→ Coord→E}{e:K→ℕ}
 {A C₀ σ s:ℚ}
set_option maxHeartbeats 1600000
theorem Incidence.charged_aux(h:Incidence f y H b u T)
  (g:MidConcrete k f y)(ha:Accessible (Ideal.span {H}))(hR:PolyBox k m H)
  (hm:m≤1100000000)(h₀:0<n)
  (hi:3∈H.vars)(hb:b≤150)(hu:u≤65)(hu':19≤u)
  (hp:Prior D f.labels y 144500 63000 r t z)
  (hd:∀x∈T,eval (y x) D≠0)
  (haux:SmallAux k y H u T)
  (he:SmallLicensed 144500 63000 b u r t z n (Trace.smallCharge (vRate u)) midLongSum):
  T.card<n:=by
 have hp':=active_partial ((h.degree.le.trans hb).trans_lt (by decide:150<2130706433)) hi
 obtain⟨V,hV,hdeg,hfw,hcut,hsf,hv⟩:=haux
 have hpay:0<(Trace.smallCharge (vRate u):ℚ):=by unfold Trace.smallCharge;positivity
 by_contra! hn
 obtain⟨S,hS,hs⟩:=exists_subset_card_eq hn
 refine SmallLicensed.deny he g.supply hp h.toTypeCap hi hp' ha
  hpay (hS.trans h.inside) hs (card_pos.mp (hs.symm ▸ h₀))
  (fun x hx=>hd x (hS hx)) (fun x hx=>h.vanishes x (hS hx)) ?_
 intro B l hg e ho hw
 have hj:=g.jets_at (hS.trans h.inside)
 obtain⟨κ₀,hι⟩:=g.properties.inclusion
 have hβ:=g.rates.bounds.2.2.2.2.2.2.2.2.2.1
 have hmax:=g.rates.bounds.2.2.1
 have hc:=g.rates.bounds.2.2.2.1
 have hl:=hg.scale
 refine⟨h.prime,hg.room.toStandard,ho,hw,?_,?_,by positivity,by positivity⟩
 · exact hj.small_reduced hg.speed hι g.properties.deriv g.properties.char g.rates
    (by omega) g.properties.upper g.rates.ceiling hg.scale hg.multiple
    (hg.speed.vertical.trans hg.room.flat.le)
    (by unfold sRate vRate;omega) (by unfold vRate;omega) (by unfold sRate vRate;omega)
    hg.law hg.deg hg.indexSpeed (by unfold sRate vRate;omega) hg.active hb hu hg.prime hR hm
    ⟨V,hV,hdeg,hfw,fun t=>hcut (by unfold vRate at t;omega),hsf,fun x hx=>hv x (hS hx)⟩
 · refine(hj.mid_curve hg.law hi (by omega:b<2130706433)
    hg.speed hg.deg hg.indexSpeed g.rates (by omega) (by omega)).mono ?_
   exact div_le_div_of_nonneg_right
    (by have:=g.rates.tight;exact_mod_cast (show g.rate.c+1≤117768 by omega)) (by positivity)
end
section
open Contact Contact.JointSeed.Common
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][CharP k 2130706433][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{ρ:K →+* k}
 {H D:MvPolynomial Coord E}{b u m r t z n:ℕ}
 {f:Family}{T:Finset K}
set_option maxHeartbeats 1600000
theorem Incidence.charged_count(h:Incidence f (fieldJet E ρ f) H b u T)
  (g:MidConcrete k f (fieldJet E ρ f))
  (fit:∀{z},z∈f.labels→(f.g z).natDegree≤132125)
  (ha:Accessible (Ideal.span {H}))(hR:PolyBox k m H)
  (hm:m≤1100000000)(hi:3∈H.vars)(hb:b≤150)(hu:u≤65)(hu':19≤u)
  (hp:Prior D f.labels (fieldJet E ρ f) 144500 63000 r t z)
  (hd':∀x∈T,eval (fieldJet E ρ f x) D≠0)(hn:0<n)
  (he:SmallLicensed 144500 63000 b u r t z n (Trace.smallCharge (vRate u)) midLongSum):
  T.card<n:=by
 have hd:=active_partial ((h.degree.le.trans hb).trans_lt (by decide:150<2130706433)) hi
 refine h.charged_aux g ha hR hm hn hi hb hu hu' hp hd' ?_ he
 by_cases hm':51≤u
 · obtain⟨V,hV,h₁,h₂,h₃,h₄⟩:=shorter ρ f fit h.toTypeCap hd hm'
   exact⟨V,hV,h₁.trans Dp,h₂.mono Dp,fun _=>⟨h₁,h₂⟩,h₃,
    fun x hx=>h₄ x (h.inside hx)⟩
 obtain⟨V,hV,h₁,h₂,h₃,h₄⟩:=longer g h.toTypeCap hd hu'
 exact⟨V,hV,h₁.trans Dp,h₂,fun h=>(hm' h).elim,h₃,fun x hx=>h₄ x (h.inside hx)⟩

end
end Aster71.Layers
end
noncomputable section
namespace Aster71.Tests
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open Layers Raw Census Finset Contact
variable{a b u v i j m n l r t z s w d c A f κ h k p q ε L₀:ℕ}{W V:Trial}{D:Window}{x:ℚ}
set_option maxHeartbeats 1600000
def priceCover(r t z c u:ℕ):ℕ→ List Window→Bool
 | i,[]=>decide (150< i)
 | i,D::Ds=>decide (D.lo≤ i ∧
   smallWindowI D u r t z (c*u*1000000000000) (Trace.smallCharge (vRate u))) &&
   priceCover r t z c u (D.hi+1) Ds

theorem priceCover.sound{R:List Window}(ht:priceCover r t z c u i R=true)
  (hi:i≤b)(hb:b≤150)(hu:19≤u):
  SmallLicensed 144500 63000 b u r t z (c*u*1000000000000)
   (Trace.smallCharge (vRate u)) midLongSum:=by
 induction R generalizing i with
 | nil=>rw[priceCover,decide_eq_true_eq] at ht;omega
 | cons D Ds ih=>
  rw[priceCover,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain⟨⟨hl,hg⟩,hn⟩:=ht
  rcases le_or_gt b D.hi with he|he
  · exact hg.sound (by omega) (hl.trans hi) he
  exact ih hn he

def priceGrid(r t z c:ℕ):ℕ→ List (List Window)→Bool
 | i,[]=>decide (65< i)
 | i,R::Rs=>priceCover r t z c i ((i+2)/3) R && priceGrid r t z c (i+1) Rs

theorem priceGrid.sound{R:List (List Window)}(ht:priceGrid r t z c i R=true)
  (hi:i≤u)(hb:b≤150)(hu:19≤u)(hu':u≤65)(hin:u≤3*b):
  SmallLicensed 144500 63000 b u r t z (c*u*1000000000000)
   (Trace.smallCharge (vRate u)) midLongSum:=by
 induction R generalizing i with
 | nil=>rw[priceGrid,decide_eq_true_eq] at ht;omega
 | cons R Rs ih=>
  rw[priceGrid,Bool.and_eq_true] at ht
  rcases eq_or_lt_of_le hi with rfl|hlt
  · exact priceCover.sound ht.1 (by omega) hb hu
  exact ih ht.2 hlt

def priceRows1722:List (List Window):=[
[⟨7,78,1518,3080,17433346980,1,1⟩,⟨79,150,3120,5960,25158143850,1,1⟩],
[⟨7,78,1610,3080,18485365740,1,1⟩,⟨79,150,3120,5960,26790499635,1,1⟩],
[⟨7,78,1702,3080,19553133038,1,1⟩,⟨79,150,3120,5960,28462843372,1,1⟩],
[⟨8,79,1794,3120,20783466735,1,1⟩,⟨80,150,3160,5960,30176372574,1,1⟩],
[⟨8,79,1886,3120,21893291902,1,1⟩,⟨80,150,3160,5960,31932198253,1,1⟩],
[⟨8,79,1978,3120,23020395602,1,1⟩,⟨80,150,3160,5960,33731348353,1,1⟩],
[⟨9,79,2070,3120,24165126143,1,1⟩,⟨80,150,3160,5960,35574771291,1,1⟩],
[⟨9,79,2162,3120,25327800652,1,1⟩,⟨80,150,3160,5960,37463339580,1,1⟩],
[⟨9,79,2254,3120,26508705867,1,1⟩,⟨80,150,3160,5960,39397853484,1,1⟩],
[⟨10,80,2346,3160,27914600588,1,1⟩,⟨81,150,3200,5960,41379044655,1,1⟩],
[⟨10,80,2438,3160,29144057678,1,1⟩,⟨81,150,3200,5960,43407579747,1,1⟩],
[⟨10,80,2530,3160,30392804064,1,1⟩,⟨81,150,3200,5960,45484063947,1,1⟩],
[⟨11,80,2622,3160,31661019950,1,1⟩,⟨81,150,3200,5960,47609044431,1,1⟩],
[⟨11,80,2714,3160,32948858948,1,1⟩,⟨81,150,3200,5960,49783013696,1,1⟩],
[⟨11,80,2806,3160,34256448930,1,1⟩,⟨81,150,3200,5960,52006412788,1,1⟩],
[⟨12,81,2898,3200,35863630347,1,1⟩,⟨82,150,3240,5960,54279634380,1,1⟩],
[⟨12,81,2990,3200,37224694134,1,1⟩,⟨82,150,3240,5960,56603025727,1,1⟩],
[⟨12,81,3082,3200,38606156126,1,1⟩,⟨82,150,3240,5960,58976891465,1,1⟩],
[⟨13,150,4968,5960,61401496268,1,1⟩],
[⟨13,150,5960,5960,63877067366,1,1⟩],
[⟨13,150,5960,5960,66403796908,1,1⟩],
[⟨14,150,5960,5960,68981844191,1,1⟩],
[⟨14,150,5960,5960,71611337755,1,1⟩],
[⟨14,150,5960,5960,74292377335,1,1⟩],
[⟨15,150,5960,5960,77025035698,1,1⟩],
[⟨15,150,5960,5960,79809360349,1,1⟩],
[⟨15,150,5960,5960,82645375129,1,1⟩],
[⟨16,150,5960,5960,85533081702,1,1⟩],
[⟨16,150,5960,5960,88472460933,1,1⟩],
[⟨16,150,5960,5960,91463474178,1,1⟩],
[⟨17,150,5960,5960,94506064476,1,1⟩],
[⟨17,83,4370,4370,70306828462,1,1⟩,⟨84,150,3320,5960,111819126347,1,1⟩],
[⟨17,150,5960,5960,108286280016,1,1⟩],
[⟨18,150,5960,5960,111671818508,1,1⟩],
[⟨18,150,5960,5960,115110761574,1,1⟩],
[⟨18,150,5960,5960,118022394041,1,1⟩],
[⟨19,150,5960,5960,120711667952,1,1⟩],
[⟨19,150,5960,5960,123423172539,1,1⟩],
[⟨19,84,5014,5014,99506312137,1,1⟩,⟨85,150,3597,5960,148739808941,1,1⟩],
[⟨20,85,5106,5106,103494947289,1,1⟩,⟨86,150,3663,5960,151989446303,1,1⟩],
[⟨20,85,5198,5198,107290097425,1,1⟩,⟨86,150,3729,5960,155265612286,1,1⟩],
[⟨20,85,5290,5290,111186570551,1,1⟩,⟨86,150,3795,5960,158568393618,1,1⟩],
[⟨21,85,5382,5382,115186110746,1,1⟩,⟨86,150,3861,5960,161897867583,1,1⟩],
[⟨21,85,5474,5474,119290456266,1,1⟩,⟨86,150,3927,5960,165254102188,1,1⟩],
[⟨21,53,5566,5566,111852339082,1,1⟩,⟨54,85,3993,3993,120585344857,1,1⟩,⟨86,150,3993,5960,168637156324,1,1⟩],
[⟨22,54,5658,5658,116593603374,1,1⟩,⟨55,86,4059,4059,125433114218,1,1⟩,⟨87,150,4059,5960,172850453502,1,1⟩],
[⟨22,54,5750,5750,120632497086,1,1⟩,⟨55,86,4125,4125,129465300352,1,1⟩,⟨87,150,4125,5960,176300770640,1,1⟩]]
set_option maxHeartbeats 50000000 in
theorem priceReady1722:priceGrid 4 3 25 1722 19 priceRows1722=true:=Kq

def priceRows1350:List (List Window):=[
[⟨7,150,2376,5960,22796099799,1,1⟩],
[⟨7,78,1155,3080,19565510888,1,1⟩,⟨79,150,3120,5960,24327087943,1,1⟩],
[⟨7,78,1221,3080,20722237283,1,1⟩,⟨79,150,3120,5960,25901217005,1,1⟩],
[⟨8,79,1287,3120,22059489994,1,1⟩,⟨80,150,3160,5960,27519651071,1,1⟩],
[⟨8,79,1353,3120,23268582135,1,1⟩,⟨80,150,3160,5960,29183455348,1,1⟩],
[⟨8,79,1978,3120,20779893133,1,1⟩,⟨80,150,3160,5960,30893601366,1,1⟩],
[⟨9,79,2070,3120,21842967340,1,1⟩,⟨80,150,3160,5960,32650972212,1,1⟩],
[⟨9,79,2162,3120,22925303772,1,1⟩,⟨80,150,3160,5960,34456367719,1,1⟩],
[⟨9,79,2254,3120,24027179260,1,1⟩,⟨80,150,3160,5960,36310509558,1,1⟩],
[⟨10,150,3672,5960,38214046197,1,1⟩],
[⟨10,150,5960,5960,40167557682,1,1⟩],
[⟨10,150,5960,5960,42171560225,1,1⟩],
[⟨11,150,5960,5960,44226510578,1,1⟩],
[⟨11,150,5960,5960,46332810169,1,1⟩],
[⟨11,150,5960,5960,48490809018,1,1⟩],
[⟨12,150,5960,5960,50700809412,1,1⟩],
[⟨12,150,5960,5960,52963069341,1,1⟩],
[⟨12,150,5960,5960,55277805718,1,1⟩],
[⟨13,150,5960,5960,57645197365,1,1⟩],
[⟨13,150,5960,5960,60065387799,1,1⟩],
[⟨13,150,5960,5960,62538487801,1,1⟩],
[⟨14,150,5960,5960,65064577804,1,1⟩],
[⟨14,150,5960,5960,67643710097,1,1⟩],
[⟨14,150,5960,5960,70275910854,1,1⟩],
[⟨15,150,5960,5960,72961182006,1,1⟩],
[⟨15,150,5960,5960,75699502968,1,1⟩],
[⟨15,150,5960,5960,78119651267,1,1⟩],
[⟨16,150,5960,5960,80262554971,1,1⟩],
[⟨16,150,5960,5960,82427429273,1,1⟩],
[⟨16,150,5960,5960,84614436052,1,1⟩],
[⟨17,150,5960,5960,86823726337,1,1⟩],
[⟨17,83,4370,4370,66095080134,1,1⟩,⟨84,150,3320,5960,102029564244,1,1⟩],
[⟨17,150,5960,5960,99953406687,1,1⟩],
[⟨18,150,5960,5960,102410819402,1,1⟩],
[⟨18,150,5960,5960,104891592089,1,1⟩],
[⟨18,150,5960,5960,107395837133,1,1⟩],
[⟨19,150,5960,5960,109923657210,1,1⟩],
[⟨19,84,4922,4922,90707297728,1,1⟩,⟨85,150,3531,5960,132608819341,1,1⟩],
[⟨19,84,5014,5014,94228546185,1,1⟩,⟨85,150,3597,5960,135645041950,1,1⟩],
[⟨20,85,5106,5106,98155222375,1,1⟩,⟨86,150,3663,5960,138709356484,1,1⟩],
[⟨20,85,5198,5198,101463600235,1,1⟩,⟨86,150,3729,5960,141801840546,1,1⟩],
[⟨20,85,5290,5290,104367090941,1,1⟩,⟨86,150,3795,5960,144922561448,1,1⟩],
[⟨21,85,5382,5382,107322326034,1,1⟩,⟨86,150,3861,5960,148071576431,1,1⟩],
[⟨21,53,5474,5474,102357656231,1,1⟩,⟨54,85,3927,3927,110412963168,1,1⟩,⟨86,150,3927,5960,151248932884,1,1⟩],
[⟨21,53,5566,5566,106106372708,1,1⟩,⟨54,85,3993,3993,114164767514,1,1⟩,⟨86,150,3993,5960,154454668560,1,1⟩],
[⟨22,54,5658,5658,110108585442,1,1⟩,⟨55,86,4059,4059,118899064564,1,1⟩,⟨87,150,4059,5960,158404210187,1,1⟩],
[⟨22,38,5750,5750,108386461284,1,1⟩,⟨39,54,5750,5750,113102800251,1,1⟩,⟨55,86,4125,4125,122859706787,1,1⟩,⟨87,150,4125,5960,161678970967,1,1⟩]]
set_option maxHeartbeats 50000000 in
theorem priceReady1350:priceGrid 8 7 25 1350 19 priceRows1350=true:=Kq
end Aster71.Tests
end
noncomputable section
namespace Aster71.Contact.Entry
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open ProximityPrize.Benchmark Aster71.Raw Aster71.Layers
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][CharP k 2130706433][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{ρ:K →+* k}
 {F H:Form k}{b u m c:ℕ}{f:Family}{T:Finset K}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f
open Aster71.Tests MidGrid
variable{D:Form k}
set_option maxHeartbeats 1600000
private theorem small_pair_early{n m:ℕ}(hb:n≤75)(hu:m≤32):
  mid_discard n m≤1350*(2*(m:ℚ))*1000000000000:=by
 have hv:(vRate m:ℚ)≤59:=by
  exact_mod_cast (show vRate m≤59 by unfold vRate;omega)
 have hr:(originRate n m:ℚ)≤3000:=by
  exact_mod_cast (show originRate n m≤3000 by unfold originRate vRate;omega)
 have hm:(m:ℚ)≤32:=by exact_mod_cast hu
 have hn:(n:ℚ)≤75:=by exact_mod_cast hb
 have hw:(0:ℚ)≤ m:=Nat.cast_nonneg _
 have hp:6*(m:ℚ)*n+6*m*n-11*m*m≤12*75*m:=by
  nlinarith [mul_nonneg hw (sub_nonneg.mpr hn)]
 have hs:12*(m:ℚ)*m≤12*m*32:=by gcongr
 unfold mid_discard mid_slice costM
 dsimp only
 calc
  _≤117768^2/720*((vRate m:ℚ)*(20*vRate m*(12*75*(m:ℚ)) +
     12*m*m*originRate n m)):=by
   gcongr
  _≤117768^2/720*(59*(20*59*(12*75*(m:ℚ))+12*m*32*3000)):=by
   gcongr<;>first | assumption | positivity | linarith | nlinarith
  _≤_:=by linarith

open Aster71.Factors

theorem Leading.early_access(a:Leading ρ f E F H c)(g:MidConcrete k f jets)
  (hc:1350≤c)(hb:H.totalDegree≤150)(hu:Raw.index H≤65):
  Accessible (Ideal.span {toE H}):=by
 let L:=SeparableClosure E
 let _:Infinite L:=Infinite.of_injective (algebraMap E L) (algebraMap E L).injective
 let _:CharP L 2130706433:=charP_of_injective_ringHom (algebraMap E L).injective _
 have h:Full f jets (toE H) H.totalDegree (Raw.index H) (hits f jets H):=
  ⟨a.incidence,a.active,by omega⟩
 refine Accessible.of_map (L:=L) h.prime ?_ h.derivative
 by_contra hn
 obtain⟨P,hP,hp⟩:=first_factor (L:=L) h.toTypeCap
 have ht:TypeCap P P.totalDegree (idx P):=⟨hP,rfl,rfl⟩
 obtain⟨hb',hu',Q,hQ,hq,nd⟩:=paired h.toTypeCap ht hp hn
 have hg:=Factors.full h ht hp hb'
 obtain⟨D,hD⟩:=extend_jets L g.jets
 let g':MidSetup f (extended L jets):=
  ⟨g.basis,g.rate,g.rates,_,_,D,hD,long_lift L g.supply⟩
 have fee:=hg.mid_intersection g' (flat_mem.mpr ⟨hQ.degree.le,hQ.index.le⟩) nd
  (fun z hz=>through h.prime hQ.prime hq (h.vanishes z hz))
 have total:=fee.trans (small_pair_early (n:=P.totalDegree) (m:=idx P) (by omega) (by omega))
 apply a.many.not_ge
 refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hc hu'))
 exact_mod_cast total


variable{j z n r t:ℕ}

def stripFloor(t:ℕ):=if t=0 then 2069 else if t≤6 then 1722 else 1350

theorem stripRecord.price(h:stripRecord r t j z n):
  1350≤ stripFloor t∧n+292+stripFloor t*(128-t)*1000000000000<264940000000000000:=by
 refine⟨by unfold stripFloor;split_ifs<;>omega,?_⟩
 by_cases ht:6<t
 · rw[show stripFloor t=1350 by unfold stripFloor;split_ifs<;>omega]
   exact h.cash.2.2
 obtain⟨x,y,hx,_,_,_,_,_,hcost,_⟩:=h
 have h₁:x≤2:=by omega
 have h₂:y≤1:=by omega
 interval_cases x<;>interval_cases y<;>first | omega | (
  subst t
  norm_num[stripFloor]
  omega)

theorem StripPool.reduce(p:StripPool ρ f E F D j z)
  (g:MidConcrete k f jets)(fit:Fits f 132125)
  (a:Leading ρ f E F H c)(e:Excess f jets F D H (fee c))
  (lo:stripFloor (Raw.index D)≤c)
  (hb:H.totalDegree≤150)(hu:Raw.index H≤65):Raw.index H≤18:=by
 by_contra! high
 have hh:=p.ledger
 have ha:=a.early_access g (hh.price.1.trans lo) hb hu
 obtain⟨x,y,he,_,hr,_,_,hz,_⟩:=hh
 by_cases h0:Raw.index D=0
 · exact high.not_ge (a.low g fit (by rw[h0] at lo;exact lo) hb hu)
 have hd:∀x∈sites f jets D H,eval (jets x) (toE D)≠0:=fun _ hx=>(site_mem.mp hx).1.2
 have hi:=e.incidence
 have hin:=hi.index_le
 by_cases ht:Raw.index D≤6
 · have he':stripFloor (Raw.index D)=1722:=by simp[stripFloor,h0,ht]
   rw[he'] at lo
   have hc:=priceGrid.sound priceReady1722 high hb high hu hin
   have hm:=hi.charged_count g (fun {_} h=>fit _ h) ha a.box le_rfl a.active hb hu high
    (p.prior.narrow le_rfl le_rfl (by omega) (by omega) hz) hd (by omega) hc
   exact e.large.not_ge (hm.le.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ lo)))
 have he':stripFloor (Raw.index D)=1350:=by simp[stripFloor,h0,ht]
 rw[he'] at lo
 have hc:=priceGrid.sound priceReady1350 high hb high hu hin
 have hm:=hi.charged_count g (fun {_} h=>fit _ h) ha a.box le_rfl a.active hb hu high
  (p.prior.narrow le_rfl le_rfl (by omega) (by omega) hz) hd (by omega) hc
 exact e.large.not_ge (hm.le.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ lo)))


end Aster71.Contact.Entry
end
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
noncomputable section
namespace Aster71.Tests
def sweepLimit3(u:ℕ):ℕ:=([45,44,42,40,37,34,29,22,16,10,0,0,0,0]:List ℕ)[u-5]?.getD 0
def sweepRows3:List (List Window):=[
 [⟨46,46,1800,1800,1439704839,1,1⟩,⟨47,47,1840,1840,1455457796,1,1⟩,⟨48,49,1880,1920,1486472146,1,1⟩,⟨50,58,1960,2280,2901142579,1,1⟩,⟨59,76,2320,3000,3324935364,1,1⟩,⟨77,150,3040,5960,4685960003,1,1⟩],
 [⟨45,49,1760,1920,1819989703,1,1⟩,⟨50,58,1960,2280,3548911610,1,1⟩,⟨59,76,2320,3000,4067319416,1,1⟩,⟨77,150,3040,5960,5737744719,1,1⟩],
 [⟨43,44,1680,1720,2041999029,1,1⟩,⟨45,49,1760,1920,3858348912,1,1⟩,⟨50,58,1960,2280,4200483219,1,1⟩,⟨59,76,2320,3000,4814681388,1,1⟩,⟨77,150,3040,5960,6801665313,1,1⟩],
 [⟨41,41,1600,1600,4078596675,1,1⟩,⟨42,42,1640,1640,4128254910,1,1⟩,⟨43,44,1680,1720,4225884287,1,1⟩,⟨45,49,1760,1920,4460968022,1,1⟩,⟨50,58,1960,2280,4856675260,1,1⟩,⟨59,76,2320,3000,5568182376,1,1⟩,⟨77,150,3040,5960,7880609132,1,1⟩],
 [⟨38,39,1480,1520,4519018783,1,1⟩,⟨40,76,1560,3000,6328809331,1,1⟩,⟨77,150,3040,5960,8977179608,1,1⟩],
 [⟨35,36,1360,1400,4865876515,1,1⟩,⟨37,40,1440,1560,5129351437,1,1⟩,⟨41,77,1600,3040,7145034877,1,1⟩,⟨78,150,3080,5960,10093794293,1,1⟩],
 [⟨30,31,1160,1200,2804715053,1,1⟩,⟨32,40,1240,1560,5686456314,1,1⟩,⟨41,77,1600,3040,7927996224,1,1⟩,⟨78,150,3080,5960,11232724412,1,1⟩],
 [⟨23,23,880,880,2658345791,1,1⟩,⟨24,24,920,920,2714963892,1,1⟩,⟨25,25,960,960,2770540227,1,1⟩,⟨26,27,1000,1040,5139037559,1,1⟩,⟨28,31,1080,1200,5502340049,1,1⟩,⟨32,40,1240,1560,6248300915,1,1⟩,⟨41,77,1600,3040,8720718105,1,1⟩,⟨78,150,3080,5960,12396112177,1,1⟩],
 [⟨17,17,693,693,3030141653,1,1⟩,⟨18,19,693,720,3115998034,1,1⟩,⟨20,23,760,880,5834719865,1,1⟩,⟨24,41,920,1600,7060719039,1,1⟩,⟨42,77,1640,3040,9523935138,1,1⟩,⟨78,150,3080,5960,13585978972,1,1⟩],
 [⟨11,11,759,759,3233475590,1,1⟩,⟨12,12,759,759,5829194480,1,1⟩,⟨13,14,759,759,5921003377,1,1⟩,⟨15,23,759,880,6624529898,1,1⟩,⟨24,41,920,1600,8009604442,1,1⟩,⟨42,77,1640,3040,10338339208,1,1⟩,⟨78,150,3080,5960,14804229694,1,1⟩],
 [⟨5,23,825,880,7143005746,1,1⟩,⟨24,41,920,1600,9003400454,1,1⟩,⟨42,77,1640,3040,11164581847,1,1⟩,⟨78,150,3080,5960,16052655590,1,1⟩],
 [⟨6,42,1242,1640,8760746250,1,1⟩,⟨43,78,1680,3080,12086149187,1,1⟩,⟨79,150,3120,5960,17332936661,1,1⟩],
 [⟨6,42,957,1640,11040826726,1,1⟩,⟨43,78,1680,3080,12944546136,1,1⟩,⟨79,150,3120,5960,18646644139,1,1⟩],
 [⟨6,42,1023,1640,11759830409,1,1⟩,⟨43,78,1680,3080,13816756554,1,1⟩,⟨79,150,3120,5960,19995243239,1,1⟩]]
set_option maxHeartbeats 48000000 in
theorem sweepReady3:priorGrid 6 3 16 1722 sweepLimit3 5 sweepRows3=true:=Kq
theorem sweepClear3:∀i:Fin 19,17<3+i.val→sweepLimit3 i.val=0:=Kq

def sweepLimit4(u:ℕ):ℕ:=([45,43,41,39,35,30,24,16,10,0,0,0,0,0]:List ℕ)[u-5]?.getD 0
def sweepRows4:List (List Window):=[
 [⟨46,46,1800,1800,1439704839,1,1⟩,⟨47,47,1840,1840,1455457796,1,1⟩,⟨48,49,1880,1920,1486472146,1,1⟩,⟨50,58,1960,2280,1618838816,1,1⟩,⟨59,76,2320,3000,3324935364,1,1⟩,⟨77,150,3040,5960,4685960003,1,1⟩],
 [⟨44,44,1720,1720,1723569480,1,1⟩,⟨45,49,1760,1920,1819989703,1,1⟩,⟨50,58,1960,2280,3548911610,1,1⟩,⟨59,76,2320,3000,4067319416,1,1⟩,⟨77,150,3040,5960,5737744719,1,1⟩],
 [⟨42,42,1640,1640,1994531073,1,1⟩,⟨43,44,1680,1720,2041999029,1,1⟩,⟨45,49,1760,1920,2156312908,1,1⟩,⟨50,58,1960,2280,4200483219,1,1⟩,⟨59,76,2320,3000,4814681388,1,1⟩,⟨77,150,3040,5960,6801665313,1,1⟩],
 [⟨40,44,1560,1720,2363438440,1,1⟩,⟨45,49,1760,1920,4460968022,1,1⟩,⟨50,58,1960,2280,4856675260,1,1⟩,⟨59,76,2320,3000,5568182376,1,1⟩,⟨77,150,3040,5960,7880609132,1,1⟩],
 [⟨36,39,1400,1520,2528905419,1,1⟩,⟨40,76,1560,3000,6328809331,1,1⟩,⟨77,150,3040,5960,8977179608,1,1⟩],
 [⟨31,31,1200,1200,2527208287,1,1⟩,⟨32,36,1240,1400,2724931816,1,1⟩,⟨37,40,1440,1560,5129351437,1,1⟩,⟨41,77,1600,3040,7145034877,1,1⟩,⟨78,150,3080,5960,10093794293,1,1⟩],
 [⟨25,25,960,960,2518679135,1,1⟩,⟨26,27,1000,1040,2617169820,1,1⟩,⟨28,31,1080,1200,2804715053,1,1⟩,⟨32,40,1240,1560,5686456314,1,1⟩,⟨41,77,1600,3040,7927996224,1,1⟩,⟨78,150,3080,5960,11232724412,1,1⟩],
 [⟨17,17,640,640,2675094232,1,1⟩,⟨18,18,680,680,2668371716,1,1⟩,⟨19,22,720,840,2861277052,1,1⟩,⟨23,40,880,1560,3510750841,1,1⟩,⟨41,77,1600,3040,8720718105,1,1⟩,⟨78,150,3080,5960,12396112177,1,1⟩],
 [⟨11,11,693,693,2883815309,1,1⟩,⟨12,12,693,693,2908644454,1,1⟩,⟨13,14,693,693,2957759889,1,1⟩,⟨15,23,693,880,3422156754,1,1⟩,⟨24,41,920,1600,7060719039,1,1⟩,⟨42,77,1640,3040,9523935138,1,1⟩,⟨78,150,3080,5960,13585978972,1,1⟩],
 [⟨5,5,759,759,3070820381,1,1⟩,⟨6,6,759,759,3098429866,1,1⟩,⟨7,7,759,759,3125832257,1,1⟩,⟨8,9,759,759,3180037132,1,1⟩,⟨10,14,759,759,3312277246,1,1⟩,⟨15,23,759,880,6624529898,1,1⟩,⟨24,41,920,1600,8009604442,1,1⟩,⟨42,77,1640,3040,10338339208,1,1⟩,⟨78,150,3080,5960,14804229694,1,1⟩],
 [⟨5,41,1150,1600,8064132626,1,1⟩,⟨42,77,1640,3040,11164581847,1,1⟩,⟨78,150,3080,5960,16052655590,1,1⟩],
 [⟨6,42,891,1640,10328968340,1,1⟩,⟨43,78,1680,3080,12086149187,1,1⟩,⟨79,150,3120,5960,17332936661,1,1⟩],
 [⟨6,78,1740,3080,12944546136,1,1⟩,⟨79,150,3120,5960,18646644139,1,1⟩],
 [⟨6,78,1550,3080,13816756554,1,1⟩,⟨79,150,3120,5960,19995243239,1,1⟩]]
set_option maxHeartbeats 48000000 in
theorem sweepReady4:priorGrid 4 4 25 1722 sweepLimit4 5 sweepRows4=true:=Kq
theorem sweepClear4:∀i:Fin 19,17<4+i.val→sweepLimit4 i.val=0:=Kq

def sweepLimit6(u:ℕ):ℕ:=([29,26,22,17,11,4,0,0,0,0,0,0,0,0]:List ℕ)[u-5]?.getD 0
def sweepRows6:List (List Window):=[
 [⟨30,30,1160,1160,1159426462,1,1⟩,⟨31,39,1200,1520,1324293483,1,1⟩,⟨40,76,1560,3000,1856052220,1,1⟩,⟨77,150,3040,5960,4685960003,1,1⟩],
 [⟨27,27,1040,1040,1346663147,1,1⟩,⟨28,28,1080,1080,1371633891,1,1⟩,⟨29,30,1120,1160,1420284257,1,1⟩,⟨31,39,1200,1520,1621610717,1,1⟩,⟨40,76,1560,3000,2273270425,1,1⟩,⟨77,150,3040,5960,5737744719,1,1⟩],
 [⟨23,23,880,880,1472508495,1,1⟩,⟨24,24,920,920,1504350144,1,1⟩,⟨25,26,960,1000,1566142286,1,1⟩,⟨27,30,1040,1160,1683119359,1,1⟩,⟨31,39,1200,1520,1921232878,1,1⟩,⟨40,76,1560,3000,4814681388,1,1⟩,⟨77,150,3040,5960,6801665313,1,1⟩],
 [⟨18,21,680,800,1629373005,1,1⟩,⟨22,39,840,1520,2223557456,1,1⟩,⟨40,76,1560,3000,5568182376,1,1⟩,⟨77,150,3040,5960,7880609132,1,1⟩],
 [⟨12,12,440,440,1638131219,1,1⟩,⟨13,21,480,800,2066637230,1,1⟩,⟨22,39,840,1520,2528905419,1,1⟩,⟨40,76,1560,3000,6328809331,1,1⟩,⟨77,150,3040,5960,8977179608,1,1⟩],
 [⟨5,5,495,495,1795479389,1,1⟩,⟨6,6,495,495,1816702870,1,1⟩,⟨7,8,495,495,1858459603,1,1⟩,⟨9,13,495,495,1959164617,1,1⟩,⟨14,22,520,840,2449709389,1,1⟩,⟨23,40,880,1560,2874208758,1,1⟩,⟨41,77,1600,3040,7145034877,1,1⟩,⟨78,150,3080,5960,10093794293,1,1⟩],
 [⟨4,40,850,1560,3190548339,1,1⟩,⟨41,77,1600,3040,7927996224,1,1⟩,⟨78,150,3080,5960,11232724412,1,1⟩],
 [⟨4,40,627,1560,4139194681,1,1⟩,⟨41,77,1600,3040,8720718105,1,1⟩,⟨78,150,3080,5960,12396112177,1,1⟩],
 [⟨5,77,1260,3040,5411945364,1,1⟩,⟨78,150,3080,5960,13585978972,1,1⟩],
 [⟨5,77,759,3040,12188959173,1,1⟩,⟨78,150,3080,5960,14804229694,1,1⟩],
 [⟨5,150,1500,5960,16052655590,1,1⟩],
 [⟨6,150,1620,5960,17332936661,1,1⟩],
 [⟨6,150,1740,5960,18646644139,1,1⟩],
 [⟨6,150,1860,5960,19995243239,1,1⟩]]
set_option maxHeartbeats 48000000 in
theorem sweepReady6:priorGrid 12 6 25 1722 sweepLimit6 5 sweepRows6=true:=Kq
theorem sweepClear6:∀i:Fin 19,17<6+i.val→sweepLimit6 i.val=0:=Kq

def sweepLimit7(u:ℕ):ℕ:=([28,25,19,13,6,0,0,0,0,0,0,0,0,0]:List ℕ)[u-5]?.getD 0
def sweepRows7:List (List Window):=[
 [⟨29,30,1120,1160,1026976466,1,1⟩,⟨31,39,1200,1520,1173154858,1,1⟩,⟨40,76,1560,3000,1645058662,1,1⟩,⟨77,150,3040,5960,4153751194,1,1⟩],
 [⟨26,30,1000,1160,1258392326,1,1⟩,⟨31,39,1200,1520,1437084507,1,1⟩,⟨40,76,1560,3000,2016384784,1,1⟩,⟨77,150,3040,5960,5090428743,1,1⟩],
 [⟨20,20,760,760,1216175799,1,1⟩,⟨21,21,800,800,1246388977,1,1⟩,⟨22,39,840,1520,1703413953,1,1⟩,⟨40,76,1560,3000,4269574790,1,1⟩,⟨77,150,3040,5960,6040769429,1,1⟩],
 [⟨14,14,520,520,1179723840,1,1⟩,⟨15,15,560,560,1220871842,1,1⟩,⟨16,17,600,640,1299378701,1,1⟩,⟨18,21,680,800,1444052984,1,1⟩,⟨22,39,840,1520,1972560197,1,1⟩,⟨40,76,1560,3000,4940936482,1,1⟩,⟨77,150,3040,5960,7007889911,1,1⟩],
 [⟨7,7,429,429,1374867412,1,1⟩,⟨8,12,429,440,1469782548,1,1⟩,⟨13,21,480,800,1832136674,1,1⟩,⟨22,39,840,1520,2244867420,1,1⟩,⟨40,76,1560,3000,5620037376,1,1⟩,⟨77,150,3040,5960,7994619717,1,1⟩],
 [⟨4,22,495,840,2226853751,1,1⟩,⟨23,40,880,1560,2553431372,1,1⟩,⟨41,77,1600,3040,6350457863,1,1⟩,⟨78,150,3080,5960,9003585318,1,1⟩],
 [⟨4,40,782,1560,2836728278,1,1⟩,⟨41,77,1600,3040,7052909322,1,1⟩,⟨78,150,3080,5960,10037243314,1,1⟩],
 [⟨4,40,627,1560,3683338579,1,1⟩,⟨41,77,1600,3040,7765981421,1,1⟩,⟨78,150,3080,5960,11097894834,1,1⟩],
 [⟨5,77,693,3040,10010316324,1,1⟩,⟨78,150,3080,5960,12187692649,1,1⟩],
 [⟨5,77,759,3040,10878847691,1,1⟩,⟨78,150,3080,5960,13308645610,1,1⟩],
 [⟨5,77,825,3040,11762557997,1,1⟩,⟨78,150,3080,5960,14462622383,1,1⟩],
 [⟨6,78,891,3080,12751390160,1,1⟩,⟨79,150,3120,5960,15651355294,1,1⟩],
 [⟨6,78,957,3080,13675247097,1,1⟩,⟨79,150,3120,5960,16876444633,1,1⟩],
 [⟨6,78,1023,3080,14616772861,1,1⟩,⟨79,150,3120,5960,18139363484,1,1⟩]]
set_option maxHeartbeats 48000000 in
theorem sweepReady7:priorGrid 10 7 25 1350 sweepLimit7 5 sweepRows7=true:=Kq
theorem sweepClear7:∀i:Fin 19,17<7+i.val→sweepLimit7 i.val=0:=Kq

def sweepLimit8(u:ℕ):ℕ:=([26,21,15,8,0,0,0,0,0,0,0,0,0,0]:List ℕ)[u-5]?.getD 0
def sweepRows8:List (List Window):=[
 [⟨27,27,1040,1040,973468326,1,1⟩,⟨28,28,1080,1080,991620648,1,1⟩,⟨29,30,1120,1160,1026976466,1,1⟩,⟨31,39,1200,1520,1173154858,1,1⟩,⟨40,76,1560,3000,1645058662,1,1⟩,⟨77,150,3040,5960,4153751194,1,1⟩],
 [⟨22,22,840,840,1075658573,1,1⟩,⟨23,23,880,880,1100123200,1,1⟩,⟨24,25,920,960,1147520140,1,1⟩,⟨26,30,1000,1160,1258392326,1,1⟩,⟨31,39,1200,1520,1437084507,1,1⟩,⟨40,76,1560,3000,2016384784,1,1⟩,⟨77,150,3040,5960,5090428743,1,1⟩],
 [⟨16,17,600,640,1120798868,1,1⟩,⟨18,21,680,800,1246388977,1,1⟩,⟨22,39,840,1520,1703413953,1,1⟩,⟨40,76,1560,3000,4269574790,1,1⟩,⟨77,150,3040,5960,6040769429,1,1⟩],
 [⟨9,9,363,363,1165890277,1,1⟩,⟨10,10,363,363,1180833926,1,1⟩,⟨11,12,400,440,1227523380,1,1⟩,⟨13,21,480,800,1480579278,1,1⟩,⟨22,39,840,1520,1972560197,1,1⟩,⟨40,76,1560,3000,4940936482,1,1⟩,⟨77,150,3040,5960,7007889911,1,1⟩],
 [⟨3,21,598,800,1643743301,1,1⟩,⟨22,39,840,1520,2244867420,1,1⟩,⟨40,76,1560,3000,5620037376,1,1⟩,⟨77,150,3040,5960,7994619717,1,1⟩],
 [⟨4,40,495,1560,3010509726,1,1⟩,⟨41,77,1600,3040,6350457863,1,1⟩,⟨78,150,3080,5960,9003585318,1,1⟩],
 [⟨4,77,1020,3040,3998129147,1,1⟩,⟨78,150,3080,5960,10037243314,1,1⟩],
 [⟨4,77,874,3040,4417984033,1,1⟩,⟨78,150,3080,5960,11097894834,1,1⟩],
 [⟨5,150,1260,5960,12187692649,1,1⟩],
 [⟨5,150,1380,5960,13308645610,1,1⟩],
 [⟨5,150,1500,5960,14462622383,1,1⟩],
 [⟨6,150,1620,5960,15651355294,1,1⟩],
 [⟨6,150,1740,5960,16876444633,1,1⟩],
 [⟨6,78,1023,3080,14616772861,1,1⟩,⟨79,150,3120,5960,18139363484,1,1⟩]]
set_option maxHeartbeats 48000000 in
theorem sweepReady8:priorGrid 8 8 25 1350 sweepLimit8 5 sweepRows8=true:=Kq
theorem sweepClear8:∀i:Fin 19,17<8+i.val→sweepLimit8 i.val=0:=Kq

def sweepLimit9(u:ℕ):ℕ:=([10,4,0,0,0,0,0,0,0,0,0,0,0,0]:List ℕ)[u-5]?.getD 0
def sweepRows9:List (List Window):=[
 [⟨11,11,400,400,614933664,1,1⟩,⟨12,20,440,760,835582975,1,1⟩,⟨21,39,800,1520,1173154858,1,1⟩,⟨40,76,1560,3000,2945643225,1,1⟩,⟨77,150,3040,5960,4153751194,1,1⟩],
 [⟨5,6,231,231,687803992,1,1⟩,⟨7,11,240,400,875651498,1,1⟩,⟨12,20,440,760,1025014161,1,1⟩,⟨21,39,800,1520,1437084507,1,1⟩,⟨40,76,1560,3000,3604886929,1,1⟩,⟨77,150,3040,5960,5090428743,1,1⟩],
 [⟨3,76,414,3000,2392850983,1,1⟩,⟨77,150,3040,5960,6040769429,1,1⟩],
 [⟨3,76,363,3000,3272378819,1,1⟩,⟨77,150,3040,5960,7007889911,1,1⟩],
 [⟨3,76,429,3000,3732051498,1,1⟩,⟨77,150,3040,5960,7994619717,1,1⟩],
 [⟨4,77,495,3040,4230390737,1,1⟩,⟨78,150,3080,5960,9003585318,1,1⟩],
 [⟨4,77,561,3040,4713816404,1,1⟩,⟨78,150,3080,5960,10037243314,1,1⟩],
 [⟨4,150,627,5960,13084479462,1,1⟩],
 [⟨5,150,693,5960,14369357120,1,1⟩],
 [⟨5,150,759,5960,15690966869,1,1⟩],
 [⟨5,150,825,5960,17051511874,1,1⟩],
 [⟨6,150,1242,5960,15651355294,1,1⟩],
 [⟨6,150,1334,5960,16876444633,1,1⟩],
 [⟨6,150,1426,5960,18139363484,1,1⟩]]
set_option maxHeartbeats 48000000 in
theorem sweepReady9:priorGrid 18 9 25 1350 sweepLimit9 5 sweepRows9=true:=Kq
theorem sweepClear9:∀i:Fin 19,17<9+i.val→sweepLimit9 i.val=0:=Kq

def sweepLimit10(u:ℕ):ℕ:=([6,0,0,0,0,0,0,0,0,0,0,0,0,0]:List ℕ)[u-5]?.getD 0
def sweepRows10:List (List Window):=[
 [⟨7,11,240,400,614933664,1,1⟩,⟨12,20,440,760,835582975,1,1⟩,⟨21,39,800,1520,1173154858,1,1⟩,⟨40,76,1560,3000,2945643225,1,1⟩,⟨77,150,3040,5960,4153751194,1,1⟩],
 [⟨2,39,322,1520,1437084507,1,1⟩,⟨40,76,1560,3000,3604886929,1,1⟩,⟨77,150,3040,5960,5090428743,1,1⟩],
 [⟨3,150,540,5960,3404072215,1,1⟩],
 [⟨3,150,506,5960,3966890058,1,1⟩],
 [⟨3,76,429,3000,3732051498,1,1⟩,⟨77,150,3040,5960,7994619717,1,1⟩],
 [⟨4,77,495,3040,4230390737,1,1⟩,⟨78,150,3080,5960,9003585318,1,1⟩],
 [⟨4,77,561,3040,4713816404,1,1⟩,⟨78,150,3080,5960,10037243314,1,1⟩],
 [⟨4,150,627,5960,13084479462,1,1⟩],
 [⟨5,150,693,5960,14369357120,1,1⟩],
 [⟨5,150,759,5960,15690966869,1,1⟩],
 [⟨5,150,825,5960,17051511874,1,1⟩],
 [⟨6,150,891,5960,18453034558,1,1⟩],
 [⟨6,150,1334,5960,16876444633,1,1⟩],
 [⟨6,150,1426,5960,18139363484,1,1⟩]]
set_option maxHeartbeats 48000000 in
theorem sweepReady10:priorGrid 16 10 25 1350 sweepLimit10 5 sweepRows10=true:=Kq
theorem sweepClear10:∀i:Fin 19,17<10+i.val→sweepLimit10 i.val=0:=Kq

def sweepLimit11(u:ℕ):ℕ:=0
def sweepRows11:List (List Window):=[
 [⟨2,20,230,760,835582975,1,1⟩,⟨21,39,800,1520,1173154858,1,1⟩,⟨40,76,1560,3000,2945643225,1,1⟩,⟨77,150,3040,5960,4153751194,1,1⟩],
 [⟨2,150,420,5960,2857555203,1,1⟩],
 [⟨3,150,414,5960,3404072215,1,1⟩],
 [⟨3,150,506,5960,3966890058,1,1⟩],
 [⟨3,150,598,5960,4548557929,1,1⟩],
 [⟨4,150,690,5960,5151408211,1,1⟩],
 [⟨4,150,561,5960,11833965447,1,1⟩],
 [⟨4,150,627,5960,13084479462,1,1⟩],
 [⟨5,150,693,5960,14369357120,1,1⟩],
 [⟨5,150,759,5960,15690966869,1,1⟩],
 [⟨5,150,825,5960,17051511874,1,1⟩],
 [⟨6,150,891,5960,18453034558,1,1⟩],
 [⟨6,150,1334,5960,16876444633,1,1⟩],
 [⟨6,150,1426,5960,18139363484,1,1⟩]]
set_option maxHeartbeats 48000000 in
theorem sweepReady11:priorGrid 14 11 25 1350 sweepLimit11 5 sweepRows11=true:=Kq

def sweepLimit12(u:ℕ):ℕ:=0
def sweepRows12:List (List Window):=[
 [⟨2,150,360,5960,2324531043,1,1⟩],
 [⟨2,150,322,5960,2857555203,1,1⟩],
 [⟨3,150,414,5960,3404072215,1,1⟩],
 [⟨3,150,363,5960,4676985345,1,1⟩],
 [⟨3,150,429,5960,5362774985,1,1⟩],
 [⟨4,150,495,5960,6073538805,1,1⟩],
 [⟨4,150,561,5960,11833965447,1,1⟩],
 [⟨4,150,627,5960,13084479462,1,1⟩],
 [⟨5,150,693,5960,14369357120,1,1⟩],
 [⟨5,150,759,5960,15690966869,1,1⟩],
 [⟨5,150,825,5960,17051511874,1,1⟩],
 [⟨6,150,891,5960,18453034558,1,1⟩],
 [⟨6,150,957,5960,19897421672,1,1⟩],
 [⟨6,150,1426,5960,18139363484,1,1⟩]]
set_option maxHeartbeats 48000000 in
theorem sweepReady12:priorGrid 12 12 25 1350 sweepLimit12 5 sweepRows12=true:=Kq

end Aster71.Tests
end
noncomputable section
namespace Aster71.Contact.Entry
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open ProximityPrize.Benchmark Aster71.Raw Aster71.Layers
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][CharP k 2130706433][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{ρ:K →+* k}
 {F H:Form k}{b u m c:ℕ}{f:Family}{T:Finset K}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f
open Aster71.Tests
open JointSeed.Ordinary
variable{D:Form k}{j i r t z n l:ℕ}
def stripCap(t u:ℕ):ℕ:=match t with
 | 0=>ticketLimit u
 | 3=>sweepLimit3 u
 | 4=>sweepLimit4 u
 | 6=>sweepLimit6 u
 | 7=>sweepLimit7 u
 | 8=>sweepLimit8 u
 | 9=>sweepLimit9 u
 | 10=>sweepLimit10 u
 | _=>0

private theorem StripPool.sweep(p:StripPool ρ f E F D j z)(g:MidConcrete k f jets)
  (a:Leading ρ f E F H c)(e:Excess f jets F D H (fee c))
  (h₅:5≤Raw.index H)(hb:H.totalDegree≤150)(hu:Raw.index H≤18)
  (hr:r≤D.totalDegree)(ht:t≤Raw.index D)(hz:z≤l)
  (lo:m≤c)(hm:1350≤ m)
  {R:List (List Window)}{bound:ℕ→ℕ}(hw:priorGrid r t l m bound 5 R=true):
  H.totalDegree≤bound (Raw.index H):=by
 have h:Full f jets (toE H) H.totalDegree (Raw.index H) (sites f jets D H):=
  ⟨e.incidence,a.active,by omega⟩
 by_contra! high
 have hp:0< m*Raw.index H*1000000000000:=
  Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) Dp
 have hx:=h.mid_afford g (p.prior.narrow le_rfl le_rfl hr ht hz)
  (fun _ hx=>(site_mem.mp hx).1.2)
  (a.early_access g (hm.trans lo) hb (by omega)) a.box le_rfl hp
  (priorGrid.sound hw h₅ hb h.low hu h.index_le high)
 exact e.large.not_ge (hx.le.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ lo)))

theorem StripPool.tail(p:StripPool ρ f E F D j z)
  (g:MidConcrete k f jets)(fit:Fits f 132125)
  (a:Leading ρ f E F H c)(e:Excess f jets F D H (fee c))(hc:c=stripFloor (Raw.index D))
  (h₅:5≤Raw.index H)(hb:H.totalDegree≤150)(hu:Raw.index H≤18):
  Raw.index D≤10∧(Raw.index D=0∨Raw.index D+Raw.index H≤17) ∧
  H.totalDegree≤ stripCap (Raw.index D) (Raw.index H):=by
 have hi:=a.incidence.index_le
 by_cases h0:Raw.index D=0
 · rw[h0] at hc
   change c=2069 at hc
   subst c
   have hf:Full f jets (toE H) H.totalDegree (Raw.index H) (hits f jets H):=
    ⟨a.incidence,a.active,by omega⟩
   have h:Ticket ρ f E F D H:=⟨a,e,hb,hu,hf.stock_hit g (a.access g le_rfl hb (by omega))
    a.box le_rfl hb hu a.many.le⟩
   exact⟨by omega,Or.inl h0,by rw[h0];exact h.limit g fit⟩
 obtain⟨x,y,he,_,hr,_,hx,hz,_,_,hz',_,_⟩:=p.ledger
 have hmin:12≤Raw.index D ∨
  (Raw.index D=3∧6≤D.totalDegree∧z≤16) ∨
  (Raw.index D=4∧4≤D.totalDegree) ∨
  (Raw.index D=6∧12≤D.totalDegree) ∨
  (Raw.index D=7∧10≤D.totalDegree) ∨
  (Raw.index D=8∧8≤D.totalDegree) ∨
  (Raw.index D=9∧18≤D.totalDegree) ∨
  (Raw.index D=10∧16≤D.totalDegree) ∨
  (Raw.index D=11∧14≤D.totalDegree):=by
  interval_cases x<;>omega
 have htop:Raw.index D≤D.totalDegree:=by omega
 clear he hr hx hz' h0

 rcases hmin with h12|⟨h3,hr⟩|⟨h4,hr⟩|⟨h6,hr⟩|⟨h7,hr⟩|⟨h8,hr⟩|⟨h9,hr⟩|⟨h10,hr⟩|⟨h11,hr⟩
 · have hw:=p.sweep g a e h₅ hb hu (r:=12) (t:=12) (l:=25) (m:=1350)
    (by omega) (by omega) (by omega) (by rw[hc];unfold stripFloor;split_ifs<;>omega) Dp sweepReady12
   unfold sweepLimit12 at hw
   omega
 · have hw:=p.sweep g a e h₅ hb hu (r:=6) (t:=3) (l:=16) (m:=1722)
    (by omega) (by omega) (by omega) (by rw[hc];unfold stripFloor;split_ifs<;>omega) Dp sweepReady3
   have ht:Raw.index D+Raw.index H≤17:=by
    by_contra! big
    have:=sweepClear3 ⟨Raw.index H,by omega⟩ (by dsimp;omega)
    dsimp at this
    omega
   exact⟨by omega,Or.inr ht,by rw[h3];exact hw⟩
 · have hw:=p.sweep g a e h₅ hb hu (r:=4) (t:=4) (l:=25) (m:=1722)
    (by omega) (by omega) (by omega) (by rw[hc];unfold stripFloor;split_ifs<;>omega) Dp sweepReady4
   have ht:Raw.index D+Raw.index H≤17:=by
    by_contra! big
    have:=sweepClear4 ⟨Raw.index H,by omega⟩ (by dsimp;omega)
    dsimp at this
    omega
   exact⟨by omega,Or.inr ht,by rw[h4];exact hw⟩
 · have hw:=p.sweep g a e h₅ hb hu (r:=12) (t:=6) (l:=25) (m:=1722)
    (by omega) (by omega) (by omega) (by rw[hc];unfold stripFloor;split_ifs<;>omega) Dp sweepReady6
   have ht:Raw.index D+Raw.index H≤17:=by
    by_contra! big
    have:=sweepClear6 ⟨Raw.index H,by omega⟩ (by dsimp;omega)
    dsimp at this
    omega
   exact⟨by omega,Or.inr ht,by rw[h6];exact hw⟩
 · have hw:=p.sweep g a e h₅ hb hu (r:=10) (t:=7) (l:=25) (m:=1350)
    (by omega) (by omega) (by omega) (by rw[hc];unfold stripFloor;split_ifs<;>omega) Dp sweepReady7
   have ht:Raw.index D+Raw.index H≤17:=by
    by_contra! big
    have:=sweepClear7 ⟨Raw.index H,by omega⟩ (by dsimp;omega)
    dsimp at this
    omega
   exact⟨by omega,Or.inr ht,by rw[h7];exact hw⟩
 · have hw:=p.sweep g a e h₅ hb hu (r:=8) (t:=8) (l:=25) (m:=1350)
    (by omega) (by omega) (by omega) (by rw[hc];unfold stripFloor;split_ifs<;>omega) Dp sweepReady8
   have ht:Raw.index D+Raw.index H≤17:=by
    by_contra! big
    have:=sweepClear8 ⟨Raw.index H,by omega⟩ (by dsimp;omega)
    dsimp at this
    omega
   exact⟨by omega,Or.inr ht,by rw[h8];exact hw⟩
 · have hw:=p.sweep g a e h₅ hb hu (r:=18) (t:=9) (l:=25) (m:=1350)
    (by omega) (by omega) (by omega) (by rw[hc];unfold stripFloor;split_ifs<;>omega) Dp sweepReady9
   have ht:Raw.index D+Raw.index H≤17:=by
    by_contra! big
    have:=sweepClear9 ⟨Raw.index H,by omega⟩ (by dsimp;omega)
    dsimp at this
    omega
   exact⟨by omega,Or.inr ht,by rw[h9];exact hw⟩
 · have hw:=p.sweep g a e h₅ hb hu (r:=16) (t:=10) (l:=25) (m:=1350)
    (by omega) (by omega) (by omega) (by rw[hc];unfold stripFloor;split_ifs<;>omega) Dp sweepReady10
   have ht:Raw.index D+Raw.index H≤17:=by
    by_contra! big
    have:=sweepClear10 ⟨Raw.index H,by omega⟩ (by dsimp;omega)
    dsimp at this
    omega
   exact⟨by omega,Or.inr ht,by rw[h10];exact hw⟩
 · have hw:=p.sweep g a e h₅ hb hu (r:=14) (t:=11) (l:=25) (m:=1350)
    (by omega) (by omega) (by omega) (by rw[hc];unfold stripFloor;split_ifs<;>omega) Dp sweepReady11
   unfold sweepLimit11 at hw
   omega

end Aster71.Contact.Entry
end
