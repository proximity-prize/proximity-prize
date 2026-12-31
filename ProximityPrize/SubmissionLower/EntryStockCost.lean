import ProximityPrize.SubmissionLower.EntrySolid
import ProximityPrize.SubmissionLower.AtlasMinimum
import ProximityPrize.SubmissionLower.EntryFresh
import ProximityPrize.SubmissionLower.JetInlet
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{b u i j m n a w q r t z l v:ℕ}
 {f:Family}{T S:Finset K}{y:K→ Coord→E}{e:K→ℕ}
 {A C₀ σ s:ℚ}
local notation "ν" => algebraMap (Polynomial k) E
def MidPlain(b u r t z n:ℕ):=
 SmallLicensed 144500 63000 b u r t z n (117768^2) midLongSum


def MidAfford(b u r t z n:ℕ):=
 MidPlain b u r t z n ∨
  ((occupancy 7619 3284 b u r t z 7619:ℚ)< midShortSum ∧
   SmallLicensed 144500 63000 b u r t z n 7729500000 midLongSum)

namespace Full
variable(h:Full f y H b u T)
include h

theorem mid_prior(g:MidSetup f y)
  (hh:mid_slice b u a w<((z:ℚ)+1)*((T.card:ℚ)-mid_discard b u)):
  Prior H f.labels y a w b u z:=by
 obtain⟨B,l,hg⟩:=origin_gauge h.low h.small
 apply Prior.of_model (h.model hg.toRoom) (h.mid_unit g hg) h.derivative h.inside
 rw[hg.mid_convert,hg.mid_convert]
 exact hh
theorem mid_plain(g:MidSetup f y)(hp:Prior D f.labels y 144500 63000 r t z)
  (hd:∀x∈T,eval (y x) D≠0)
  (ha:Accessible (Ideal.span {H}))(h₀:0<n)
  (he:MidPlain b u r t z n):T.card<n:=by
 by_contra! hn
 obtain⟨S,hS,hs⟩:=exists_subset_card_eq hn
 refine SmallLicensed.deny he g.supply hp h.toTypeCap h.active h.derivative ha
  (by positivity) (hS.trans h.inside) hs (card_pos.mp (hs.symm ▸ h₀))
  (fun x hx=>hd x (hS hx)) (fun x hx=>h.vanishes x (hS hx)) ?_
 intro B l hb e ho hw
 have hj:=g.jets.sub (hS.trans h.inside) (le_refl (3:Coord))
 exact hb.mid_scene g.rates (by decide) hj ho hw (by positivity)
  (hb.mid_ordinary g.rates (by decide) hj)

theorem mid_afford(g:MidConcrete k f y)(hp:Prior D f.labels y 144500 63000 r t z)
  (hd:∀x∈T,eval (y x) D≠0)
  (ha:Accessible (Ideal.span {H}))(hR:PolyBox k m H)
  (hm:m≤1100000000)(h₀:0<n)(he:MidAfford b u r t z n):
  T.card<n:=by
 rcases he with he|⟨hs₀,he⟩
 · exact h.mid_plain g.toMidSetup hp hd ha h₀ he

 have hc:(0:ℚ)<7729500000:=by norm_num
 have hx:=g.supply'.auxiliary (hp.narrow (by decide) (by decide) le_rfl le_rfl le_rfl)
  h.toTypeCap h.derivative (h.coprime hd) (by decide) hs₀
 by_contra! hn
 obtain⟨S,hS,hs⟩:=exists_subset_card_eq hn
 refine SmallLicensed.deny he g.supply hp h.toTypeCap h.active h.derivative ha
  hc (hS.trans h.inside) hs (card_pos.mp (hs.symm ▸ h₀))
  (fun x hx=>hd x (hS hx)) (fun x hx=>h.vanishes x (hS hx)) ?_
 intro B l hb e ho hw
 have hj:=g.jets_at (hS.trans h.inside)
 obtain⟨F,hF,hdeg,hfw,hsf,hv⟩:=hx.subset (hS.trans h.inside)
 refine hb.mid_scene g.rates (by decide) hj ho hw hc.le ?_
 exact hb.mid_solid g.rates g.properties hj hR hm ⟨F,hF,hdeg.trans (by decide),hsf,hv⟩

end Full
end Aster71.Layers
end
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset Contact
variable{a b u v i j m n l r t z s w d c A f κ h k p q ε L₀:ℕ}{D:Window}
def priorCover(u r t z n:ℕ):ℕ→ List Window→Bool
 | i,[]=>decide (150< i)
 | i,D::Ds=>decide (D.lo≤ i ∧
   ((coupledLight D.lo u r t z∧smallWindowI D u r t z n 7729500000) ∨
    smallWindowI D u r t z n (117768^2))) &&
   priorCover u r t z n (D.hi+1) Ds

theorem priorCover.sound{R:List Window}(ht:priorCover u r t z n i R=true)(hi:i≤b)
  (hb:b≤150)(hu:3≤u):
  MidAfford b u r t z n:=by
 induction R generalizing i with
 | nil=>rw[priorCover,decide_eq_true_eq] at ht;omega
 | cons D Ds ih=>
  rw[priorCover,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain⟨⟨hl,hg⟩,hn⟩:=ht
  rcases le_or_gt b D.hi with he|he
  · rcases hg with ⟨hc,hg⟩|hg
    · exact Or.inr ⟨hc.sound (hl.trans hi),hg.sound hu (hl.trans hi) he⟩
    · left
      change MidPlain b u r t z n
      unfold MidPlain
      convert hg.sound hu (hl.trans hi) he using 2<;>norm_num
  exact ih hn he

def priorGrid(r t z c:ℕ)(bound:ℕ→ℕ):ℕ→ List (List Window)→Bool
 | i,[]=>decide (18< i)
 | i,R::Rs=>priorCover i r t z (c*i*1000000000000) (max ((i+2)/3) (bound i+1)) R &&
   priorGrid r t z c bound (i+1) Rs

theorem priorGrid.sound{R:List (List Window)}{bound:ℕ→ℕ}
  (ht:priorGrid r t z c bound i R=true)(hi:i≤u)
  (hb:b≤150)(hu:3≤u)(hu':u≤18)(hin:u≤3*b)(h:bound u<b):
  MidAfford b u r t z (c*u*1000000000000):=by
 induction R generalizing i with
 | nil=>rw[priorGrid,decide_eq_true_eq] at ht;omega
 | cons R Rs ih=>
  rw[priorGrid,Bool.and_eq_true] at ht
  rcases eq_or_lt_of_le hi with rfl|hlt
  · exact priorCover.sound ht.1 (by omega) hb hu
  exact ih ht.2 hlt

def prior2069Bound(u:ℕ):ℕ:=([59,57,56,55,54,53,51,49,47,44,40,35,29,22,17,11]:List ℕ)[u-3]?.getD 0
def prior2069Rows:List (List Window):=[
 [⟨60,60,2360,2360,1796997534,1,1⟩,⟨61,62,2400,2440,1827116558,1,1⟩,⟨63,66,2480,2600,1885913619,1,1⟩,⟨67,75,2640,2960,2011941185,1,1⟩,⟨76,150,3000,5960,2853602660,1,1⟩],
 [⟨58,58,2280,2280,2472623436,1,1⟩,⟨59,76,2320,3000,2834158075,1,1⟩,⟨77,150,3040,5960,3991846614,1,1⟩],
 [⟨57,58,2240,2280,3179208702,1,1⟩,⟨59,76,2320,3000,3643314274,1,1⟩,⟨77,150,3040,5960,5132896437,1,1⟩],
 [⟨56,56,2200,2200,3820175745,1,1⟩,⟨57,58,2240,2280,3888296037,1,1⟩,⟨59,76,2320,3000,4455618034,1,1⟩,⟨77,150,3040,5960,6281712537,1,1⟩],
 [⟨55,58,2160,2280,4601037834,1,1⟩,⟨59,76,2320,3000,5272594871,1,1⟩,⟨77,150,3040,5960,7441619632,1,1⟩],
 [⟨54,54,2120,2120,5130334132,1,1⟩,⟨55,58,2160,2280,5318231112,1,1⟩,⟨59,76,2320,3000,6095363747,1,1⟩,⟨77,150,3040,5960,8615350363,1,1⟩],
 [⟨52,52,2040,2040,5717354123,1,1⟩,⟨53,54,2080,2120,5826959465,1,1⟩,⟨55,58,2160,2280,6040513894,1,1⟩,⟨59,76,2320,3000,6924859656,1,1⟩,⟨77,150,3040,5960,9805349402,1,1⟩],
 [⟨50,50,1960,1960,6280783197,1,1⟩,⟨51,59,2000,2320,6827111337,1,1⟩,⟨60,77,2360,3040,7813711410,1,1⟩,⟨78,150,3080,5960,11013882844,1,1⟩],
 [⟨48,48,1880,1880,6819687221,1,1⟩,⟨49,50,1920,1960,6961163910,1,1⟩,⟨51,59,2000,2320,7567672708,1,1⟩,⟨60,77,2360,3040,8664969547,1,1⟩,⟨78,150,3080,5960,12243083009,1,1⟩],
 [⟨45,45,1760,1760,7252475999,1,1⟩,⟨46,50,1800,1960,7647208454,1,1⟩,⟨51,59,2000,2320,8314948977,1,1⟩,⟨60,77,2360,3040,9525416248,1,1⟩,⟨78,114,3080,4520,11674235662,1,1⟩,⟨115,150,4560,5960,13494968368,1,1⟩],
 [⟨41,41,1600,1600,7547471738,1,1⟩,⟨42,46,1640,1800,7996004770,1,1⟩,⟨47,50,1840,1960,8339236687,1,1⟩,⟨51,59,2000,2320,9069374564,1,1⟩,⟨60,77,2360,3040,10395738101,1,1⟩,⟨78,114,3080,4520,12759362335,1,1⟩,⟨115,150,4560,5960,14771452982,1,1⟩],
 [⟨36,36,1400,1400,7664288829,1,1⟩,⟨37,37,1440,1440,7769485858,1,1⟩,⟨38,41,1480,1600,8178132803,1,1⟩,⟨42,59,1640,2320,9831354187,1,1⟩,⟨60,77,2360,3040,11276583059,1,1⟩,⟨78,114,3080,4520,13862427694,1,1⟩,⟨115,150,4560,5960,16074351294,1,1⟩],
 [⟨30,30,1160,1160,7547975172,1,1⟩,⟨31,32,1200,1240,7791739255,1,1⟩,⟨33,41,1280,1600,8814140474,1,1⟩,⟨42,77,1640,3040,12168563065,1,1⟩,⟨78,114,3080,4520,14984582862,1,1⟩,⟨115,150,4560,5960,17405380880,1,1⟩],
 [⟨23,23,891,891,8423314524,1,1⟩,⟨24,24,920,920,8427387954,1,1⟩,⟨25,29,960,1120,9045102274,1,1⟩,⟨30,33,1160,1280,8768727807,1,1⟩,⟨34,42,1320,1640,9570879798,1,1⟩,⟨43,78,1680,3080,13161374921,1,1⟩,⟨79,114,3120,4520,16126919059,1,1⟩,⟨115,150,4560,5960,18766164384,1,1⟩],
 [⟨18,18,957,957,8931889712,1,1⟩,⟨19,20,957,957,9044916708,1,1⟩,⟨21,24,957,957,9267485810,1,1⟩,⟨25,42,960,1640,12037856530,1,1⟩,⟨43,78,1680,3080,14084284203,1,1⟩,⟨79,114,3120,4520,17290468847,1,1⟩,⟨115,150,4560,5960,20158231243,1,1⟩],
 [⟨12,12,1023,1023,9367648952,1,1⟩,⟨13,13,1023,1023,9429023072,1,1⟩,⟨14,15,1023,1023,9550792087,1,1⟩,⟨16,24,1023,1023,10083753583,1,1⟩,⟨25,42,1023,1640,12836256256,1,1⟩,⟨43,78,1680,3080,15020192511,1,1⟩,⟨79,114,3120,4520,18476207213,1,1⟩,⟨115,150,4560,5960,21583019490,1,1⟩]]

set_option maxHeartbeats 48000000 in
theorem prior2069Ready:priorGrid 0 0 0 2069 prior2069Bound 3 prior2069Rows=true:=by decide+kernel

def prior2429Bound(u:ℕ):ℕ:=([59,57,56,55,53,52,50,48,45,42,38,33,27,21,15,9]:List ℕ)[u-3]?.getD 0
def prior2429Rows:List (List Window):=[
 [⟨60,60,2360,2360,1947030498,1,1⟩,⟨61,62,2400,2440,1979662908,1,1⟩,⟨63,66,2480,2600,2043366310,1,1⟩,⟨67,75,2640,2960,2179909435,1,1⟩,⟨76,150,3000,5960,3091762751,1,1⟩],
 [⟨58,58,2280,2280,2678886548,1,1⟩,⟨59,76,2320,3000,3070496000,1,1⟩,⟨77,150,3040,5960,4324237950,1,1⟩],
 [⟨57,58,2240,2280,3444045515,1,1⟩,⟨59,76,2320,3000,3946567887,1,1⟩,⟨77,150,3040,5960,5558726257,1,1⟩],
 [⟨56,56,2200,2200,4137855016,1,1⟩,⟨57,58,2240,2280,4211588812,1,1⟩,⟨59,76,2320,3000,4825553012,1,1⟩,⟨77,150,3040,5960,6800224794,1,1⟩],
 [⟨54,54,2120,2120,4806829209,1,1⟩,⟨55,58,2160,2280,4982681799,1,1⟩,⟨59,76,2320,3000,5708975944,1,1⟩,⟨77,150,3040,5960,8051971221,1,1⟩],
 [⟨53,54,2080,2120,5554969247,1,1⟩,⟨55,58,2160,2280,5758108313,1,1⟩,⟨59,76,2320,3000,6597925590,1,1⟩,⟨77,150,3040,5960,9316576446,1,1⟩],
 [⟨51,51,2000,2000,6129325120,1,1⟩,⟨52,52,2040,2040,6189357522,1,1⟩,⟨53,54,2080,2120,6307782130,1,1⟩,⟨55,58,2160,2280,6538483600,1,1⟩,⟨59,76,2320,3000,7493296665,1,1⟩,⟨77,150,3040,5960,10596355828,1,1⟩],
 [⟨49,50,1920,1960,6797905811,1,1⟩,⟨51,59,2000,2320,7387652260,1,1⟩,⟨60,77,2360,3040,8451708962,1,1⟩,⟨78,150,3080,5960,11893449152,1,1⟩],
 [⟨46,47,1800,1840,7302203151,1,1⟩,⟨48,48,1880,1880,7379643824,1,1⟩,⟨49,50,1920,1960,7532291272,1,1⟩,⟨51,59,2000,2320,8186389770,1,1⟩,⟨60,77,2360,3040,9368479138,1,1⟩,⟨78,150,3080,5960,13209870283,1,1⟩],
 [⟨43,43,1680,1680,7670323201,1,1⟩,⟨44,45,1720,1760,7846638791,1,1⟩,⟨46,50,1800,1960,8272210592,1,1⟩,⟨51,59,2000,2320,8991610378,1,1⟩,⟨60,77,2360,3040,10293991202,1,1⟩,⟨78,150,3080,5960,14547529587,1,1⟩],
 [⟨39,39,1520,1520,7964128589,1,1⟩,⟨40,41,1560,1600,8164958129,1,1⟩,⟨42,59,1640,2320,9803722566,1,1⟩,⟨60,77,2360,3040,11228891370,1,1⟩,⟨78,150,3080,5960,15908244662,1,1⟩],
 [⟨34,34,1320,1320,8060191040,1,1⟩,⟨35,35,1360,1360,8176485330,1,1⟩,⟨36,37,1400,1440,8404650907,1,1⟩,⟨38,41,1480,1600,8844872066,1,1⟩,⟨42,77,1640,3040,12173790099,1,1⟩,⟨78,150,3080,5960,17293745766,1,1⟩],
 [⟨28,28,1080,1080,8136333697,1,1⟩,⟨29,32,1120,1240,8529446863,1,1⟩,⟨33,41,1280,1600,9530066105,1,1⟩,⟨42,77,1640,3040,13129264980,1,1⟩,⟨78,114,3080,4520,16134505680,1,1⟩,⟨115,150,4560,5960,18705678756,1,1⟩],
 [⟨22,22,891,891,9059551191,1,1⟩,⟨23,24,891,920,9267340181,1,1⟩,⟨25,33,960,1280,10424629178,1,1⟩,⟨34,42,1320,1640,10344524412,1,1⟩,⟨43,78,1680,3080,14191039569,1,1⟩,⟨79,114,3120,4520,17349285335,1,1⟩,⟨115,150,4560,5960,20145606916,1,1⟩],
 [⟨16,18,957,957,9666536549,1,1⟩,⟨19,20,957,957,9788122988,1,1⟩,⟨21,24,957,957,10027474422,1,1⟩,⟨25,42,960,1640,13006820692,1,1⟩,⟨43,78,1680,3080,15176526468,1,1⟩,⟨79,114,3120,4520,18584065646,1,1⟩,⟨115,150,4560,5960,21615012345,1,1⟩],
 [⟨10,10,1023,1023,10005692134,1,1⟩,⟨11,15,1023,1023,10335659763,1,1⟩,⟨16,24,1023,1023,10908218661,1,1⟩,⟨25,42,1023,1640,13864964090,1,1⟩,⟨43,78,1680,3080,16174354165,1,1⟩,⟨79,150,3120,5960,23115297251,1,1⟩]]

set_option maxHeartbeats 48000000 in
theorem prior2429Ready:priorGrid 0 0 0 2429 prior2429Bound 3 prior2429Rows=true:=by decide+kernel

def prior2523Bound(u:ℕ):ℕ:=([59,57,56,55,53,52,50,48,45,42,38,33,27,21,14,8]:List ℕ)[u-3]?.getD 0
def prior2523Rows:List (List Window):=[
 [⟨60,60,2360,2360,1984338953,1,1⟩,⟨61,62,2400,2440,2017596378,1,1⟩,⟨63,66,2480,2600,2082519862,1,1⟩,⟨67,75,2640,2960,2221677949,1,1⟩,⟨76,150,3000,5960,3150986649,1,1⟩],
 [⟨58,58,2280,2280,2730179673,1,1⟩,⟨59,76,2320,3000,3129269019,1,1⟩,⟨77,150,3040,5960,4406903191,1,1⟩],
 [⟨57,58,2240,2280,3509908786,1,1⟩,⟨59,76,2320,3000,4021987926,1,1⟩,⟨77,150,3040,5960,5664647151,1,1⟩],
 [⟨56,56,2200,2200,4216866076,1,1⟩,⟨57,58,2240,2280,4291996601,1,1⟩,⟨59,76,2320,3000,4917567340,1,1⟩,⟨77,150,3040,5960,6929228798,1,1⟩],
 [⟨54,54,2120,2120,4898449263,1,1⟩,⟨55,58,2160,2280,5077612603,1,1⟩,⟨59,76,2320,3000,5817532969,1,1⟩,⟨77,150,3040,5960,8203867846,1,1⟩],
 [⟨53,54,2080,2120,5660603956,1,1⟩,⟨55,58,2160,2280,5867538199,1,1⟩,⟨59,76,2320,3000,6722967530,1,1⟩,⟨77,150,3040,5960,9491148256,1,1⟩],
 [⟨51,51,2000,2000,6245642420,1,1⟩,⟨52,52,2040,2040,6306789449,1,1⟩,⟨53,54,2080,2120,6427410804,1,1⟩,⟨55,58,2160,2280,6662383752,1,1⟩,⟨59,76,2320,3000,7634756899,1,1⟩,⟨77,150,3040,5960,10793356133,1,1⟩],
 [⟨49,50,1920,1960,6926578701,1,1⟩,⟨51,59,2000,2320,7527146069,1,1⟩,⟨60,77,2360,3040,8610517539,1,1⟩,⟨78,150,3080,5960,12112602301,1,1⟩],
 [⟨46,50,1800,1960,7674424242,1,1⟩,⟨51,59,2000,2320,8340390140,1,1⟩,⟨60,77,2360,3040,9543638759,1,1⟩,⟨78,150,3080,5960,13450873147,1,1⟩],
 [⟨43,43,1680,1680,7814997791,1,1⟩,⟨44,45,1720,1760,7994514047,1,1⟩,⟨46,50,1800,1960,8427777745,1,1⟩,⟨51,59,2000,2320,9160068015,1,1⟩,⟨60,77,2360,3040,10485403289,1,1⟩,⟨78,150,3080,5960,14810053647,1,1⟩],
 [⟨39,39,1520,1520,8114190597,1,1⟩,⟨40,41,1560,1600,8318647517,1,1⟩,⟨42,59,1640,2320,9986582249,1,1⟩,⟨60,77,2360,3040,11436448044,1,1⟩,⟨78,150,3080,5960,16191938436,1,1⟩],
 [⟨34,34,1320,1320,8212082110,1,1⟩,⟨35,35,1360,1360,8330474613,1,1⟩,⟨36,37,1400,1440,8562745800,1,1⟩,⟨38,41,1480,1600,9010846151,1,1⟩,⟨42,77,1640,3040,12397374777,1,1⟩,⟨78,150,3080,5960,17598237397,1,1⟩],
 [⟨28,28,1080,1080,8289920899,1,1⟩,⟨29,32,1120,1240,8689997826,1,1⟩,⟨33,41,1280,1600,9708313710,1,1⟩,⟨42,77,1640,3040,13368753033,1,1⟩,⟨78,150,3080,5960,19030578682,1,1⟩],
 [⟨22,22,891,891,9230970588,1,1⟩,⟨23,24,891,920,9442501866,1,1⟩,⟨25,33,960,1280,10620211920,1,1⟩,⟨34,42,1320,1640,10537183706,1,1⟩,⟨43,78,1680,3080,14447819520,1,1⟩,⟨79,114,3120,4520,17654529621,1,1⟩,⟨115,150,4560,5960,20490510541,1,1⟩],
 [⟨15,15,957,957,9661175537,1,1⟩,⟨16,20,957,957,9973067750,1,1⟩,⟨21,24,957,957,10216612138,1,1⟩,⟨25,42,960,1640,13248164813,1,1⟩,⟨43,78,1680,3080,15449014179,1,1⟩,⟨79,150,3120,5960,21979502665,1,1⟩],
 [⟨9,9,1023,1023,10126950114,1,1⟩,⟨10,10,1023,1023,10195239609,1,1⟩,⟨11,15,1023,1023,10530970794,1,1⟩,⟨16,24,1023,1023,11113429849,1,1⟩,⟨25,42,1023,1640,14121238088,1,1⟩,⟨43,78,1680,3080,16462401389,1,1⟩,⟨79,150,3120,5960,23498947397,1,1⟩]]

set_option maxHeartbeats 48000000 in
theorem prior2523Ready:priorGrid 0 0 0 2523 prior2523Bound 3 prior2523Rows=true:=by decide+kernel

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
theorem Leading.low2069(a:Leading ρ f E F H c)(g:MidConcrete k f jets)
  (hc:2069≤c)(hb:H.totalDegree≤150)(hu:Raw.index H≤18):
  H.totalDegree≤prior2069Bound (Raw.index H):=by
 have h:Full f jets (toE H) H.totalDegree (Raw.index H) (hits f jets H):=
  ⟨a.incidence,a.active,by omega⟩
 by_contra! high
 have ht:=h.mid_afford g (Prior.none _ _ _ _ _) (fun _ _=>by simp)
  (a.access g (by omega) hb (by omega)) a.box le_rfl
  (by have:=h.low;omega)
  (priorGrid.sound prior2069Ready h.low hb h.low hu h.index_le high)
 exact a.many.not_ge (ht.le.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)))



end Aster71.Contact.Entry
end
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset Contact
variable{a b u r t z n:ℕ}
def priorCharge(b u a w:ℕ):=117768^2*mv b u (originRate b u) a w

theorem priorCharge_cast(b u a w:ℕ):
  (priorCharge b u a w:ℚ)=720*mid_slice b u a w:=by
 have hs:33*vRate u≤originRate b u:=le_max_left _ _
 unfold priorCharge mid_slice
 rw[Nat.cast_mul,mv_eq hs]
 push_cast
 ring

def paidPrior(b u z n:ℕ):=
 priorCharge b u 144500 63000+(z+1)*priorCharge b u b u<(z+1)*720*n
instance:Decidable (paidPrior b u z n):=by unfold paidPrior;infer_instance

theorem paidPrior.sound(h:paidPrior b u z n):
  mid_slice b u 144500 63000<((z:ℚ)+1)*((n:ℚ)-mid_discard b u):=by
 unfold paidPrior at h
 have he:(priorCharge b u 144500 63000:ℚ)+(z+1:ℚ)*priorCharge b u b u <
   (z+1:ℚ)*720*n:=by exact_mod_cast h
 rw[priorCharge_cast,priorCharge_cast] at he
 unfold mid_discard
 linarith

structure PriorStamp where
 r:ℕ
 t:ℕ
 z:ℕ
 start:ℕ

def PriorStamp.check(P:PriorStamp)(a w:ℕ):=
 decide (P.r≤a∧P.t≤w∧P.start≤ max w (18-w) ∧
  paidPrior a w P.z (2069*w*1000000000000))

def PriorStamp.grant(P:PriorStamp):=
 ∃R,priorGrid P.r P.t P.z 2069 (fun _=>0) P.start R=true
def priorList(L:List PriorStamp):Bool:=
 (List.range 16).all fun i=>
  let w:=i+3
  (List.range (prior2069Bound w+1)).all fun a=>
   decide (w>3*a) || L.any (fun P=>P.check a w)

theorem priorList.sound{L:List PriorStamp}(h:priorList L=true)
  (ha:a≤prior2069Bound t)(ht:3≤t)(ht':t≤18)(hm:t≤3*a):
  ∃P∈L,P.r≤a∧P.t≤t∧P.start≤ max t (18-t) ∧
   paidPrior a t P.z (2069*t*1000000000000):=by
 unfold priorList at h
 have h₁:=List.all_eq_true.mp h (t-3) (List.mem_range.mpr (by omega))
 simp only[Nat.sub_add_cancel ht] at h₁
 have h₂:=List.all_eq_true.mp h₁ a (List.mem_range.mpr (by omega))
 rw[Bool.or_eq_true,decide_eq_true_eq] at h₂
 obtain⟨P,hP,hq⟩:=List.any_eq_true.mp (h₂.resolve_left (not_lt.mpr hm))
 unfold PriorStamp.check at hq
 exact⟨P,hP,of_decide_eq_true hq⟩

def prior_stamps:List PriorStamp:=[⟨1,3,7,15⟩,⟨28,3,17,15⟩,⟨2,4,6,14⟩,⟨8,4,56,14⟩,⟨2,5,31,13⟩,⟨19,5,98,13⟩,⟨2,6,37,12⟩,⟨16,6,141,12⟩,⟨3,7,60,11⟩,⟨19,7,185,11⟩,⟨3,8,76,10⟩,⟨19,8,228,10⟩,⟨3,9,102,9⟩,⟨21,9,267,9⟩,⟨4,10,76,10⟩,⟨11,10,303,10⟩,⟨4,11,368,11⟩]
set_option maxHeartbeats 48000000 in
theorem prior_ready:priorList prior_stamps=true:=by decide+kernel

def residual0:List (List Window):=[
 [⟨5,14,1150,1150,6913248343,1,1⟩,⟨15,23,825,880,7818919545,1,1⟩,⟨24,41,920,1600,9840765278,1,1⟩,⟨42,77,1640,3040,12168563065,1,1⟩,⟨78,150,3080,5960,17405380880,1,1⟩],
 [⟨6,42,1242,1640,9570879798,1,1⟩,⟨43,78,1680,3080,13161374921,1,1⟩,⟨79,150,3120,5960,18766164384,1,1⟩],
 [⟨6,42,1334,1640,10226169003,1,1⟩,⟨43,78,1680,3080,14084284203,1,1⟩,⟨79,150,3120,5960,20158231243,1,1⟩],
 [⟨6,42,1426,1640,10887358752,1,1⟩,⟨43,78,1680,3080,15020192511,1,1⟩,⟨79,150,3120,5960,21583019490,1,1⟩]]
set_option maxHeartbeats 22000000 in
theorem residual0_test:priorGrid 1 3 7 2069 (fun _=>0) 15 residual0=true:=
 by decide+kernel

def residual1:List (List Window):=[
 [⟨5,150,1150,5960,17405380880,1,1⟩],
 [⟨6,150,1242,5960,18766164384,1,1⟩],
 [⟨6,150,1334,5960,20158231243,1,1⟩],
 [⟨6,150,1426,5960,21583019490,1,1⟩]]
set_option maxHeartbeats 22000000 in
theorem residual1_test:priorGrid 28 3 17 2069 (fun _=>0) 15 residual1=true:=
 by decide+kernel

def residual2:List (List Window):=[
 [⟨5,23,759,880,7252591828,1,1⟩,⟨24,41,920,1600,8757839418,1,1⟩,⟨42,77,1640,3040,11276583059,1,1⟩,⟨78,150,3080,5960,16074351294,1,1⟩],
 [⟨5,41,1150,1600,8814140474,1,1⟩,⟨42,77,1640,3040,12168563065,1,1⟩,⟨78,150,3080,5960,17405380880,1,1⟩],
 [⟨6,78,1620,3080,13161374921,1,1⟩,⟨79,150,3120,5960,18766164384,1,1⟩],
 [⟨6,78,1334,3080,14084284203,1,1⟩,⟨79,150,3120,5960,20158231243,1,1⟩],
 [⟨6,78,1426,3080,15020192511,1,1⟩,⟨79,150,3120,5960,21583019490,1,1⟩]]
set_option maxHeartbeats 22000000 in
theorem residual2_test:priorGrid 2 4 6 2069 (fun _=>0) 14 residual2=true:=
 by decide+kernel

def residual3:List (List Window):=[
 [⟨5,23,1058,1058,3668241223,1,1⟩,⟨24,41,920,1600,8757839418,1,1⟩,⟨42,77,1640,3040,11276583059,1,1⟩,⟨78,150,3080,5960,16074351294,1,1⟩],
 [⟨5,41,1600,1600,4967404254,1,1⟩,⟨42,77,1640,3040,12168563065,1,1⟩,⟨78,150,3080,5960,17405380880,1,1⟩],
 [⟨6,42,1242,1640,5404062857,1,1⟩,⟨43,78,1680,3080,13161374921,1,1⟩,⟨79,150,3120,5960,18766164384,1,1⟩],
 [⟨6,78,1334,3080,14084284203,1,1⟩,⟨79,150,3120,5960,20158231243,1,1⟩],
 [⟨6,78,1426,3080,15020192511,1,1⟩,⟨79,150,3120,5960,21583019490,1,1⟩]]
set_option maxHeartbeats 22000000 in
theorem residual3_test:priorGrid 8 4 56 2069 (fun _=>0) 14 residual3=true:=
 by decide+kernel

def residual4:List (List Window):=[
 [⟨5,14,966,966,3100201676,1,1⟩,⟨15,23,693,880,3744158389,1,1⟩,⟨24,41,920,1600,7723071293,1,1⟩,⟨42,77,1640,3040,10395738101,1,1⟩,⟨78,150,3080,5960,14771452982,1,1⟩],
 [⟨5,23,759,880,4061198139,1,1⟩,⟨24,41,920,1600,8757839418,1,1⟩,⟨42,77,1640,3040,11276583059,1,1⟩,⟨78,150,3080,5960,16074351294,1,1⟩],
 [⟨5,77,1150,3040,12168563065,1,1⟩,⟨78,150,3080,5960,17405380880,1,1⟩],
 [⟨6,78,1242,3080,13161374921,1,1⟩,⟨79,150,3120,5960,18766164384,1,1⟩],
 [⟨6,78,1334,3080,14084284203,1,1⟩,⟨79,150,3120,5960,20158231243,1,1⟩],
 [⟨6,78,1426,3080,15020192511,1,1⟩,⟨79,150,3120,5960,21583019490,1,1⟩]]
set_option maxHeartbeats 22000000 in
theorem residual4_test:priorGrid 2 5 31 2069 (fun _=>0) 13 residual4=true:=
 by decide+kernel

def residual5:List (List Window):=[
 [⟨5,41,693,1600,5000670915,1,1⟩,⟨42,77,1640,3040,10395738101,1,1⟩,⟨78,150,3080,5960,14771452982,1,1⟩],
 [⟨5,77,1058,3040,6405877727,1,1⟩,⟨78,150,3080,5960,16074351294,1,1⟩],
 [⟨5,77,1150,3040,6932689805,1,1⟩,⟨78,150,3080,5960,17405380880,1,1⟩],
 [⟨6,78,1242,3080,7523558572,1,1⟩,⟨79,150,3120,5960,18766164384,1,1⟩],
 [⟨6,78,1334,3080,8076823099,1,1⟩,⟨79,150,3120,5960,20158231243,1,1⟩],
 [⟨6,150,1426,5960,21583019490,1,1⟩]]
set_option maxHeartbeats 22000000 in
theorem residual5_test:priorGrid 19 5 98 2069 (fun _=>0) 13 residual5=true:=
 by decide+kernel

def residual6:List (List Window):=[
 [⟨4,22,874,874,2884647043,1,1⟩,⟨23,40,880,1560,3836443887,1,1⟩,⟨41,77,1600,3040,9525416248,1,1⟩,⟨78,150,3080,5960,13494968368,1,1⟩],
 [⟨5,41,966,1600,4241431238,1,1⟩,⟨42,77,1640,3040,10395738101,1,1⟩,⟨78,150,3080,5960,14771452982,1,1⟩],
 [⟨5,41,1058,1600,4602234417,1,1⟩,⟨42,77,1640,3040,11276583059,1,1⟩,⟨78,150,3080,5960,16074351294,1,1⟩],
 [⟨5,77,1150,3040,12168563065,1,1⟩,⟨78,150,3080,5960,17405380880,1,1⟩],
 [⟨6,78,1242,3080,13161374921,1,1⟩,⟨79,150,3120,5960,18766164384,1,1⟩],
 [⟨6,78,1334,3080,14084284203,1,1⟩,⟨79,150,3120,5960,20158231243,1,1⟩],
 [⟨6,78,1426,3080,15020192511,1,1⟩,⟨79,150,3120,5960,21583019490,1,1⟩]]
set_option maxHeartbeats 22000000 in
theorem residual6_test:priorGrid 2 6 37 2069 (fun _=>0) 12 residual6=true:=
 by decide+kernel

def residual7:List (List Window):=[
 [⟨4,40,627,1560,4523188586,1,1⟩,⟨41,77,1600,3040,9525416248,1,1⟩,⟨78,150,3080,5960,13494968368,1,1⟩],
 [⟨5,77,1050,3040,5889222711,1,1⟩,⟨78,150,3080,5960,14771452982,1,1⟩],
 [⟨5,77,1058,3040,6405877727,1,1⟩,⟨78,150,3080,5960,16074351294,1,1⟩],
 [⟨5,77,1150,3040,6932689805,1,1⟩,⟨78,150,3080,5960,17405380880,1,1⟩],
 [⟨6,78,1242,3080,7523558572,1,1⟩,⟨79,150,3120,5960,18766164384,1,1⟩],
 [⟨6,78,1334,3080,8076823099,1,1⟩,⟨79,150,3120,5960,20158231243,1,1⟩],
 [⟨6,150,1426,5960,21583019490,1,1⟩]]
set_option maxHeartbeats 22000000 in
theorem residual7_test:priorGrid 16 6 141 2069 (fun _=>0) 12 residual7=true:=
 by decide+kernel

def residual8:List (List Window):=[
 [⟨4,22,782,840,2587951837,1,1⟩,⟨23,40,880,1560,3488388183,1,1⟩,⟨41,77,1600,3040,8664969547,1,1⟩,⟨78,150,3080,5960,12243083009,1,1⟩],
 [⟨4,40,874,1560,3836443887,1,1⟩,⟨41,77,1600,3040,9525416248,1,1⟩,⟨78,150,3080,5960,13494968368,1,1⟩],
 [⟨5,77,1512,3040,5889222711,1,1⟩,⟨78,150,3080,5960,14771452982,1,1⟩],
 [⟨5,77,1150,3040,6405877727,1,1⟩,⟨78,150,3080,5960,16074351294,1,1⟩],
 [⟨5,77,1150,3040,6932689805,1,1⟩,⟨78,150,3080,5960,17405380880,1,1⟩],
 [⟨6,150,1620,5960,18766164384,1,1⟩],
 [⟨6,150,1740,5960,20158231243,1,1⟩],
 [⟨6,150,1860,5960,21583019490,1,1⟩]]
set_option maxHeartbeats 22000000 in
theorem residual8_test:priorGrid 3 7 60 2069 (fun _=>0) 11 residual8=true:=
 by decide+kernel

def residual9:List (List Window):=[
 [⟨4,40,561,1560,4112828984,1,1⟩,⟨41,77,1600,3040,4884150823,1,1⟩,⟨78,150,3080,5960,12243083009,1,1⟩],
 [⟨4,77,874,3040,5382176427,1,1⟩,⟨78,150,3080,5960,13494968368,1,1⟩],
 [⟨5,77,693,3040,6943426186,1,1⟩,⟨78,150,3080,5960,14771452982,1,1⟩],
 [⟨5,77,759,3040,7552565312,1,1⟩,⟨78,150,3080,5960,16074351294,1,1⟩],
 [⟨5,77,825,3040,8173679669,1,1⟩,⟨78,150,3080,5960,17405380880,1,1⟩],
 [⟨6,78,891,3080,8870317216,1,1⟩,⟨79,150,3120,5960,18766164384,1,1⟩],
 [⟨6,78,957,3080,9522619158,1,1⟩,⟨79,150,3120,5960,20158231243,1,1⟩],
 [⟨6,150,1426,5960,21583019490,1,1⟩]]
set_option maxHeartbeats 22000000 in
theorem residual9_test:priorGrid 19 7 185 2069 (fun _=>0) 11 residual9=true:=
 by decide+kernel

def residual10:List (List Window):=[
 [⟨4,22,690,840,2331939800,1,1⟩,⟨23,40,880,1560,3144063166,1,1⟩,⟨41,77,1600,3040,4394516542,1,1⟩,⟨78,150,3080,5960,11013882844,1,1⟩],
 [⟨4,40,782,1560,3488388183,1,1⟩,⟨41,77,1600,3040,8664969547,1,1⟩,⟨78,150,3080,5960,12243083009,1,1⟩],
 [⟨4,77,950,3040,5382176427,1,1⟩,⟨78,150,3080,5960,13494968368,1,1⟩],
 [⟨5,77,966,3040,5889222711,1,1⟩,⟨78,150,3080,5960,14771452982,1,1⟩],
 [⟨5,77,1058,3040,6405877727,1,1⟩,⟨78,150,3080,5960,16074351294,1,1⟩],
 [⟨5,77,1150,3040,6932689805,1,1⟩,⟨78,150,3080,5960,17405380880,1,1⟩],
 [⟨6,78,1242,3080,7523558572,1,1⟩,⟨79,150,3120,5960,18766164384,1,1⟩],
 [⟨6,150,1334,5960,20158231243,1,1⟩],
 [⟨6,150,1426,5960,21583019490,1,1⟩]]
set_option maxHeartbeats 22000000 in
theorem residual10_test:priorGrid 3 8 76 2069 (fun _=>0) 10 residual10=true:=
 by decide+kernel

def residual11:List (List Window):=[
 [⟨4,40,690,1560,3144063166,1,1⟩,⟨41,77,1600,3040,4394516542,1,1⟩,⟨78,150,3080,5960,11013882844,1,1⟩],
 [⟨4,77,782,3040,4884150823,1,1⟩,⟨78,150,3080,5960,12243083009,1,1⟩],
 [⟨4,77,874,3040,5382176427,1,1⟩,⟨78,150,3080,5960,13494968368,1,1⟩],
 [⟨5,77,693,3040,6943426186,1,1⟩,⟨78,150,3080,5960,14771452982,1,1⟩],
 [⟨5,77,759,3040,7552565312,1,1⟩,⟨78,150,3080,5960,16074351294,1,1⟩],
 [⟨5,77,825,3040,8173679669,1,1⟩,⟨78,150,3080,5960,17405380880,1,1⟩],
 [⟨6,78,891,3080,8870317216,1,1⟩,⟨79,150,3120,5960,18766164384,1,1⟩],
 [⟨6,78,957,3080,9522619158,1,1⟩,⟨79,150,3120,5960,20158231243,1,1⟩],
 [⟨6,150,1426,5960,21583019490,1,1⟩]]
set_option maxHeartbeats 22000000 in
theorem residual11_test:priorGrid 19 8 228 2069 (fun _=>0) 10 residual11=true:=
 by decide+kernel

def residual12:List (List Window):=[
 [⟨3,5,598,598,1605432735,1,1⟩,⟨6,7,429,429,1700897598,1,1⟩,⟨8,12,429,440,1817832442,1,1⟩,⟨13,21,480,800,2263583789,1,1⟩,⟨22,39,840,1520,2767701389,1,1⟩,⟨40,76,1560,3000,3886383993,1,1⟩,⟨77,150,3040,5960,9805349402,1,1⟩],
 [⟨4,40,495,1560,3706867882,1,1⟩,⟨41,77,1600,3040,4394516542,1,1⟩,⟨78,150,3080,5960,11013882844,1,1⟩],
 [⟨4,77,782,3040,4884150823,1,1⟩,⟨78,150,3080,5960,12243083009,1,1⟩],
 [⟨4,77,874,3040,5382176427,1,1⟩,⟨78,150,3080,5960,13494968368,1,1⟩],
 [⟨5,77,966,3040,5889222711,1,1⟩,⟨78,150,3080,5960,14771452982,1,1⟩],
 [⟨5,77,1058,3040,6405877727,1,1⟩,⟨78,150,3080,5960,16074351294,1,1⟩],
 [⟨5,77,1150,3040,6932689805,1,1⟩,⟨78,150,3080,5960,17405380880,1,1⟩],
 [⟨6,78,1242,3080,7523558572,1,1⟩,⟨79,150,3120,5960,18766164384,1,1⟩],
 [⟨6,150,1334,5960,20158231243,1,1⟩],
 [⟨6,150,1426,5960,21583019490,1,1⟩]]
set_option maxHeartbeats 22000000 in
theorem residual12_test:priorGrid 3 9 102 2069 (fun _=>0) 9 residual12=true:=
 by decide+kernel

def residual13:List (List Window):=[
 [⟨3,21,598,800,2030825944,1,1⟩,⟨22,39,840,1520,2767701389,1,1⟩,⟨40,76,1560,3000,3886383993,1,1⟩,⟨77,150,3040,5960,9805349402,1,1⟩],
 [⟨4,77,690,3040,4394516542,1,1⟩,⟨78,150,3080,5960,11013882844,1,1⟩],
 [⟨4,77,561,3040,5758440865,1,1⟩,⟨78,150,3080,5960,12243083009,1,1⟩],
 [⟨4,77,627,3040,6345615810,1,1⟩,⟨78,150,3080,5960,13494968368,1,1⟩],
 [⟨5,77,693,3040,6943426186,1,1⟩,⟨78,150,3080,5960,14771452982,1,1⟩],
 [⟨5,77,759,3040,7552565312,1,1⟩,⟨78,150,3080,5960,16074351294,1,1⟩],
 [⟨5,77,825,3040,8173679669,1,1⟩,⟨78,150,3080,5960,17405380880,1,1⟩],
 [⟨6,78,891,3080,8870317216,1,1⟩,⟨79,150,3120,5960,18766164384,1,1⟩],
 [⟨6,78,957,3080,9522619158,1,1⟩,⟨79,150,3120,5960,20158231243,1,1⟩],
 [⟨6,150,1426,5960,21583019490,1,1⟩]]
set_option maxHeartbeats 22000000 in
theorem residual13_test:priorGrid 21 9 267 2069 (fun _=>0) 9 residual13=true:=
 by decide+kernel

def residual14:List (List Window):=[
 [⟨4,150,1080,5960,6247852114,1,1⟩],
 [⟨4,150,1020,5960,6974602823,1,1⟩],
 [⟨4,150,1140,5960,7722811050,1,1⟩],
 [⟨5,150,1050,5960,8494139354,1,1⟩],
 [⟨5,150,1380,5960,9290127204,1,1⟩],
 [⟨5,150,1500,5960,10112194703,1,1⟩],
 [⟨6,150,1620,5960,10961646675,1,1⟩],
 [⟨6,150,1334,5960,20158231243,1,1⟩],
 [⟨6,150,1426,5960,21583019490,1,1⟩]]
set_option maxHeartbeats 22000000 in
theorem residual14_test:priorGrid 4 10 76 2069 (fun _=>0) 10 residual14=true:=
 by decide+kernel

def residual15:List (List Window):=[
 [⟨4,40,690,1560,3144063166,1,1⟩,⟨41,77,1600,3040,4394516542,1,1⟩,⟨78,150,3080,5960,11013882844,1,1⟩],
 [⟨4,77,1020,3040,4884150823,1,1⟩,⟨78,150,3080,5960,12243083009,1,1⟩],
 [⟨4,77,874,3040,5382176427,1,1⟩,⟨78,150,3080,5960,13494968368,1,1⟩],
 [⟨5,77,966,3040,5889222711,1,1⟩,⟨78,150,3080,5960,14771452982,1,1⟩],
 [⟨5,77,1058,3040,6405877727,1,1⟩,⟨78,150,3080,5960,16074351294,1,1⟩],
 [⟨5,77,1150,3040,6932689805,1,1⟩,⟨78,150,3080,5960,17405380880,1,1⟩],
 [⟨6,78,1242,3080,7523558572,1,1⟩,⟨79,150,3120,5960,18766164384,1,1⟩],
 [⟨6,78,1334,3080,8076823099,1,1⟩,⟨79,150,3120,5960,20158231243,1,1⟩],
 [⟨6,150,1426,5960,21583019490,1,1⟩]]
set_option maxHeartbeats 22000000 in
theorem residual15_test:priorGrid 11 10 303 2069 (fun _=>0) 10 residual15=true:=
 by decide+kernel

def residual16:List (List Window):=[
 [⟨4,40,782,1560,3488388183,1,1⟩,⟨41,77,1600,3040,4884150823,1,1⟩,⟨78,150,3080,5960,12243083009,1,1⟩],
 [⟨4,40,627,1560,4523188586,1,1⟩,⟨41,77,1600,3040,9525416248,1,1⟩,⟨78,150,3080,5960,13494968368,1,1⟩],
 [⟨5,77,966,3040,5889222711,1,1⟩,⟨78,150,3080,5960,14771452982,1,1⟩],
 [⟨5,77,1058,3040,6405877727,1,1⟩,⟨78,150,3080,5960,16074351294,1,1⟩],
 [⟨5,77,1150,3040,6932689805,1,1⟩,⟨78,150,3080,5960,17405380880,1,1⟩],
 [⟨6,78,1242,3080,7523558572,1,1⟩,⟨79,150,3120,5960,18766164384,1,1⟩],
 [⟨6,78,1334,3080,8076823099,1,1⟩,⟨79,150,3120,5960,20158231243,1,1⟩],
 [⟨6,150,1550,5960,21583019490,1,1⟩]]
set_option maxHeartbeats 22000000 in
theorem residual16_test:priorGrid 4 11 368 2069 (fun _=>0) 11 residual16=true:=
 by decide+kernel

theorem prior_grants(P:PriorStamp)(h:P∈prior_stamps):P.grant:=by
 simp only[prior_stamps,List.mem_cons,List.not_mem_nil,or_false] at h
 rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact⟨residual0,residual0_test⟩
 · exact⟨residual1,residual1_test⟩
 · exact⟨residual2,residual2_test⟩
 · exact⟨residual3,residual3_test⟩
 · exact⟨residual4,residual4_test⟩
 · exact⟨residual5,residual5_test⟩
 · exact⟨residual6,residual6_test⟩
 · exact⟨residual7,residual7_test⟩
 · exact⟨residual8,residual8_test⟩
 · exact⟨residual9,residual9_test⟩
 · exact⟨residual10,residual10_test⟩
 · exact⟨residual11,residual11_test⟩
 · exact⟨residual12,residual12_test⟩
 · exact⟨residual13,residual13_test⟩
 · exact⟨residual14,residual14_test⟩
 · exact⟨residual15,residual15_test⟩
 · exact⟨residual16,residual16_test⟩

end Aster71.Tests
end
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{b u i j m n a w q r t z l v:ℕ}
 {f:Family}{T S:Finset K}{y:K→ Coord→E}{e:K→ℕ}
 {A C₀ σ s:ℚ}
local notation "ν" => algebraMap (Polynomial k) E
open Aster71.Tests
theorem Full.prior_pair(h:Full f y D a t S)(h':Full f y H b u T)
  (g:MidConcrete k f y)
  (ha:Accessible (Ideal.span {H}))(hR:PolyBox k m H)(hm:m≤1100000000)
  (hat:a≤prior2069Bound t)(hb:b≤150)(ht:t≤u)(hu:u≤18)
  (hd:∀x∈T,eval (y x) D≠0)
  (h₁:2069*t*1000000000000≤S.card)(h₂:2069*u*1000000000000≤T.card):
  t+u≤17:=by
 by_contra! high
 obtain⟨P,hP,h₃,h₄,h₅,h₆⟩:=priorList.sound prior_ready hat h.low (ht.trans hu) h.index_le
 have hp:Prior D f.labels y 144500 63000 a t P.z:=by
  refine h.mid_prior g.toMidSetup (h₆.sound.trans_le ?_)
  exact mul_le_mul_of_nonneg_left (sub_le_sub (Nat.cast_le.mpr h₁) le_rfl) (by positivity)
 obtain⟨R,hg⟩:=prior_grants P hP
 have he:=priorGrid.sound hg (show P.start≤u by omega) hb h'.low hu h'.index_le
  (show 0<b by have:=h'.low;have:=h'.index_le;omega)
 exact h₂.not_gt (h'.mid_afford g (hp.narrow le_rfl le_rfl h₃ h₄ le_rfl)
  hd ha hR hm (by have:=h'.low;omega) he)

end Aster71.Layers
end
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset Contact
variable{a b u r t z n w:ℕ}
def PriorStamp.inherits(P:PriorStamp)(a w u:ℕ):=
 decide (P.r≤ max a ((18-u+2)/3)∧P.t≤18-u∧P.start≤u∧(9≤P.start∨P.start=u) ∧
  paidPrior a w P.z (2069*w*1000000000000))

def priorChain(L:List PriorStamp):Bool:=
 (List.range 13).all fun i=>
  let u:=i+3
  (List.range (min (u-2) (15-u))).all fun j=>
   let w:=j+3
   (List.range (prior2069Bound w+1)).all fun a=>
    decide (w>3*a) || L.any (fun P=>P.inherits a w u)

theorem priorChain.sound{L:List PriorStamp}(h:priorChain L=true)
  (ha:a≤prior2069Bound w)(hw:3≤w)(hm:w≤3*a)
  (hl:w≤u)(hs:w+u≤17):
  ∃P∈L,P.r≤ max a ((18-u+2)/3)∧P.t≤18-u∧P.start≤u∧(9≤P.start∨P.start=u) ∧
   paidPrior a w P.z (2069*w*1000000000000):=by
 unfold priorChain at h
 have h₁:=List.all_eq_true.mp h (u-3) (List.mem_range.mpr (by omega))
 simp only[Nat.sub_add_cancel (hw.trans hl)] at h₁
 have h₂:=List.all_eq_true.mp h₁ (w-3) (List.mem_range.mpr (by omega))
 simp only[Nat.sub_add_cancel hw] at h₂
 have h₃:=List.all_eq_true.mp h₂ a (List.mem_range.mpr (by omega))
 rw[Bool.or_eq_true,decide_eq_true_eq] at h₃
 obtain⟨P,hP,hq⟩:=List.any_eq_true.mp (h₃.resolve_left (not_lt.mpr hm))
 unfold PriorStamp.inherits at hq
 exact⟨P,hP,of_decide_eq_true hq⟩

def stack_stamps:List PriorStamp:=[⟨5,15,17,3⟩,⟨5,14,56,4⟩,⟨5,13,20,5⟩,⟨7,13,98,5⟩,⟨4,12,32,6⟩,⟨12,12,141,6⟩,⟨4,11,52,7⟩,⟨14,11,185,7⟩,⟨4,10,72,8⟩,⟨17,10,228,8⟩]
set_option maxHeartbeats 48000000 in
theorem stack_ready:priorChain (prior_stamps ++ stack_stamps)=true:=by decide+kernel

def chainRow0:List Window:=[⟨1,75,2960,2960,1121417948,1,1⟩,⟨76,150,3000,5960,2853602660,1,1⟩]
set_option maxHeartbeats 22000000 in
theorem chainReady0:priorCover 3 5 15 17 (2069*3*1000000000000)
  (max ((3+2)/3) 1) chainRow0=true:=by decide+kernel

def chainRow1:List Window:=[⟨2,76,216,3000,1580460130,1,1⟩,⟨77,150,3040,5960,3991846614,1,1⟩]
set_option maxHeartbeats 22000000 in
theorem chainReady1:priorCover 4 5 14 56 (2069*4*1000000000000)
  (max ((4+2)/3) 1) chainRow1=true:=by decide+kernel

def chainRow2:List Window:=[⟨2,150,300,5960,2868391910,1,1⟩]
set_option maxHeartbeats 22000000 in
theorem chainReady2:priorCover 5 5 13 20 (2069*5*1000000000000)
  (max ((5+2)/3) 1) chainRow2=true:=by decide+kernel

def chainRow3:List Window:=[⟨2,39,230,1520,1451153727,1,1⟩,⟨40,76,1560,3000,2033223321,1,1⟩,⟨77,150,3040,5960,5132896437,1,1⟩]
set_option maxHeartbeats 22000000 in
theorem chainReady3:priorCover 5 7 13 98 (2069*5*1000000000000)
  (max ((5+2)/3) 1) chainRow3=true:=by decide+kernel

def chainRow4:List Window:=[⟨2,150,504,5960,3517581973,1,1⟩]
set_option maxHeartbeats 22000000 in
theorem chainReady4:priorCover 6 4 12 32 (2069*6*1000000000000)
  (max ((6+2)/3) 1) chainRow4=true:=by decide+kernel

def chainRow5:List Window:=[⟨2,39,322,1520,1776541587,1,1⟩,⟨40,76,1560,3000,2489106952,1,1⟩,⟨77,150,3040,5960,6281712537,1,1⟩]
set_option maxHeartbeats 22000000 in
theorem chainReady5:priorCover 6 12 12 141 (2069*6*1000000000000)
  (max ((6+2)/3) 1) chainRow5=true:=by decide+kernel

def chainRow6:List Window:=[⟨3,76,414,3000,2949310245,1,1⟩,⟨77,150,3040,5960,7441619632,1,1⟩]
set_option maxHeartbeats 22000000 in
theorem chainReady6:priorCover 7 4 11 52 (2069*7*1000000000000)
  (max ((7+2)/3) 1) chainRow6=true:=by decide+kernel

def chainRow7:List Window:=[⟨3,12,297,440,1372922056,1,1⟩,⟨13,21,480,800,1541314333,1,1⟩,⟨22,39,840,1520,2104184767,1,1⟩,⟨40,76,1560,3000,2949310245,1,1⟩,⟨77,150,3040,5960,7441619632,1,1⟩]
set_option maxHeartbeats 22000000 in
theorem chainReady7:priorCover 7 14 11 185 (2069*7*1000000000000)
  (max ((7+2)/3) 1) chainRow7=true:=by decide+kernel

def chainRow8:List Window:=[⟨3,39,506,1520,2434469403,1,1⟩,⟨40,76,1560,3000,3414790097,1,1⟩,⟨77,150,3040,5960,8615350363,1,1⟩]
set_option maxHeartbeats 22000000 in
theorem chainReady8:priorCover 8 4 10 72 (2069*8*1000000000000)
  (max ((8+2)/3) 1) chainRow8=true:=by decide+kernel

def chainRow9:List Window:=[⟨3,5,363,363,1366393531,1,1⟩,⟨6,7,363,363,1404991835,1,1⟩,⟨8,12,363,440,1594034981,1,1⟩,⟨13,21,480,800,1830127729,1,1⟩,⟨22,39,840,1520,2434469403,1,1⟩,⟨40,76,1560,3000,3414790097,1,1⟩,⟨77,150,3040,5960,8615350363,1,1⟩]
set_option maxHeartbeats 22000000 in
theorem chainReady9:priorCover 8 17 10 228 (2069*8*1000000000000)
  (max ((8+2)/3) 1) chainRow9=true:=by decide+kernel

theorem chain_grant{P:PriorStamp}(h:P∈stack_stamps):
  ∃R,priorCover P.start P.r P.t P.z (2069*P.start*1000000000000)
   (max ((P.start+2)/3) 1) R=true:=by
 simp only[stack_stamps,List.mem_cons,List.not_mem_nil,or_false] at h
 rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact⟨chainRow0,chainReady0⟩
 · exact⟨chainRow1,chainReady1⟩
 · exact⟨chainRow2,chainReady2⟩
 · exact⟨chainRow3,chainReady3⟩
 · exact⟨chainRow4,chainReady4⟩
 · exact⟨chainRow5,chainReady5⟩
 · exact⟨chainRow6,chainReady6⟩
 · exact⟨chainRow7,chainReady7⟩
 · exact⟨chainRow8,chainReady8⟩
 · exact⟨chainRow9,chainReady9⟩

end Aster71.Tests
end
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{b u i j m n a w q r t z l v:ℕ}
 {f:Family}{T S:Finset K}{y:K→ Coord→E}{e:K→ℕ}
 {A C₀ σ s:ℚ}
local notation "ν" => algebraMap (Polynomial k) E
open Aster71.Tests
def PriorStock(f:Family)(y:K→ Coord→E)(D:MvPolynomial Coord E)(r t j:ℕ):Prop:=
 t≤3*r∧ ∃z,Prior D f.labels y 144500 63000 r t z ∧
  ∃a w,3≤w∧w≤j∧w≤t∧w≤3*a∧a≤r∧a≤prior2069Bound w ∧
   ∀l,paidPrior a w l (2069*w*1000000000000)→z≤l

theorem Full.stock(h:Full f y D r t S)(g:MidSetup f y)
  (hr:r≤prior2069Bound t)(ht:t≤18)
  (h₁:2069*t*1000000000000≤S.card):PriorStock f y D r t t:=by
 obtain⟨P,_,_,_,_,hP⟩:=priorList.sound prior_ready hr h.low ht h.index_le
 have hex:∃l,paidPrior r t l (2069*t*1000000000000):=⟨P.z,hP⟩
 refine⟨h.index_le,Nat.find hex,?_,r,t,h.low,le_rfl,le_rfl,h.index_le,le_rfl,hr,
  fun _=>Nat.find_min' hex⟩
 refine h.mid_prior g ((Nat.find_spec hex).sound.trans_le ?_)
 exact mul_le_mul_of_nonneg_left (sub_le_sub (Nat.cast_le.mpr h₁) le_rfl) (by positivity)

theorem PriorStock.mul(p:PriorStock f y D r t j)(q:PriorStock f y H a u m)
  (hc:IsRelPrime D H):
  PriorStock f y (D*H) (r+a) (t+u) (max j m):=by
 obtain⟨hr,z,hz,b,w,hb,hw,ht,hq,hd,hc₁,hmin⟩:=p
 obtain⟨ha,z',hz',b',w',hb',hw',ht',hq',hd',hc₂,hmin'⟩:=q
 refine⟨by omega,max z z',
  (hz.narrow le_rfl le_rfl le_rfl le_rfl (le_max_left _ z')).two
   (hz'.narrow le_rfl le_rfl le_rfl le_rfl (le_max_right z _)) hc,?_⟩
 rcases le_total z z' with h|h
 · rw[max_eq_right h]
   exact⟨b',w',hb',by omega,by omega,hq',by omega,hc₂,hmin'⟩
 · rw[max_eq_left h]
   exact⟨b,w,hb,by omega,by omega,hq,by omega,hc₁,hmin⟩

theorem PriorStock.bound(p:PriorStock f y D r t j)(h:Full f y H b u T)
  (g:MidConcrete k f y)
  (ha:Accessible (Ideal.span {H}))(hR:PolyBox k m H)(hm:m≤1100000000)
  (hb:b≤150)(ht:j≤u)(hu:u≤18)
  (hd:∀x∈T,eval (y x) D≠0)
  (h₂:2069*u*1000000000000≤T.card):
  t+u≤17:=by
 by_contra! high
 obtain⟨hr,z,hz,a,w,hw,hj,hwt,hq,hd',hc,hmin⟩:=p
 have hp:∃P:PriorStamp,P.r≤r∧P.t≤t∧P.start≤u ∧
   (P∈prior_stamps∨(P∈stack_stamps∧P.start=u))∧z≤P.z:=by
  by_cases hs:w+u≤17
  · obtain⟨P,hP,h₁,h₂,h₃,h₄,hc'⟩:=priorChain.sound stack_ready hc hw hq (hj.trans ht) hs
    refine⟨P,by omega,by omega,h₃,?_,hmin _ hc'⟩
    rcases List.mem_append.mp hP with hps|hps
    · exact Or.inl hps
    refine Or.inr ⟨hps,?_⟩
    have hp':P.start<9:=by
     simp only[stack_stamps,List.mem_cons,List.not_mem_nil,or_false] at hps
     rcases hps with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl<;>decide
    omega
  · obtain⟨P,hP,h₁,h₂,h₃,hc'⟩:=priorList.sound prior_ready hc hw (by omega) hq
    exact⟨P,by omega,by omega,by omega,Or.inl hP,hmin _ hc'⟩
 obtain⟨P,hpr,hpt,hu₀,hP,hpz⟩:=hp
 have hpos:1≤b:=by have:=h.low;have:=h.index_le;omega
 have he:MidAfford b u P.r P.t P.z (2069*u*1000000000000):=by
  rcases hP with hP|⟨hP,hst⟩
  · obtain⟨R,hg⟩:=prior_grants P hP
    exact priorGrid.sound hg hu₀ hb h.low hu h.index_le hpos
  · obtain⟨R,hg⟩:=chain_grant hP
    rw[hst] at hg
    exact priorCover.sound hg (by have:=h.index_le;omega) hb h.low
 exact h₂.not_gt (h.mid_afford g (hz.narrow le_rfl le_rfl hpr hpt hpz)
  hd ha hR hm (by have:=h.low;omega) he)

theorem Full.stock_hit(h:Full f y H b u T)
  (g:MidConcrete k f y)
  (ha:Accessible (Ideal.span {H}))(hR:PolyBox k m H)(hm:m≤1100000000)
  (hb:b≤150)(hu:u≤18)(hc:2069*u*1000000000000≤T.card):
  PriorStock f y H b u u:=by
 refine h.stock g.toMidSetup ?_ hu hc
 by_contra! high
 exact hc.not_gt (h.mid_afford g (Prior.none _ _ _ _ _) (fun _ _=>by simp) ha hR hm
  (by have:=h.low;omega) (priorGrid.sound prior2069Ready h.low hb h.low hu h.index_le high))

end Aster71.Layers
end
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
namespace Census.Model
open MvPolynomial
variable{a₀ c₀:ℚ}

theorem mid_graph_count[CharP E 2130706433]
  (hm:Model B₀ R y (v₀+2))
  (hp:PhysicalBase k d ι n)
  (hj:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (hr:r.Valid b.d)(hsc:B₀.Scene R T j₀ (fun _=>1) a₀ c₀)
  (hs:s≤19)(hv:0<v₀)(hv':v₀≤3)(hy:y≤ s+1)(hw:v₀≤ s)
  (hd:pderiv 3 R≠0)(hshort:ShortEq k R)
  (h₁:firstCost s v₀≤e)
  (h₂:pderiv 2 (pderiv 3 R)≠0→3≤v₀→secondCost s v₀≤e):
  (T.card:ℚ)≤569750000000000*e+a₀*mixed B₀.a B₀.b y (↑(v₀+2:ℕ)) y (↑(v₀+2:ℕ)):=by
 obtain⟨G,rfl,hb⟩:=graph_decomp hm.law hv hv' hw hy
 let p:=fun z=>eval (j₀ z) (pderiv 3 G.law)=0
 have hh:∀z∈T.filter (fun z=> ¬p z),eval (j₀ z) G.law=0:=by
  intro z hz
  simpa only[thick_one,aeval_eq_eval] using hsc.orders z (mem_filter.mp hz).1
 have ha:∀z∈T.filter (fun z=> ¬p z),eval (j₀ z) G.A≠0:=by
  intro z hz
  rw[←G.pd_law]
  exact(mem_filter.mp hz).2
 have hh':G.a≠0→3≤v₀→secondCost s v₀≤e:=by
  rw[G.pd_law] at h₂
  exact h₂
 have hg:=Graph.mid_regular_count_five hp (hj.sub (filter_subset _ _) le_rfl)
  hr hb hs (by omega) hh ha hshort h₁ hh'
 have hc:=hm.derivative_bound hsc hd
 rw[←card_filter_add_card_filter_not p,Nat.cast_add,add_comm]
 exact add_le_add hg hc
end Census.Model
end Aster71
end
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{b u i j m n a w q r t z l v:ℕ}
 {f:Family}{T S:Finset K}{y:K→ Coord→E}{e:K→ℕ}
 {A C₀ σ s:ℚ}
local notation "ν" => algebraMap (Polynomial k) E
namespace Full
variable(h:Full f y H b u T)
include h

theorem mid_graph_count(g:MidConcrete k f y)(hF:ShortEq k H)(hu:u=v+2)
  (hs:m≤19)(hv:0<v)(hv':v≤3)(hy:b≤ m+1)(hw:v≤ m)
  (h₁:firstCost m v≤A)
  (h₂:pderiv 2 (pderiv 3 H)≠0→3≤v→secondCost m v≤A):
  (T.card:ℚ)≤569750000000000*A+mid_discard b u:=by
 subst u
 obtain⟨B,l,hg⟩:=origin_gauge h.low h.small
 rw[mid_discard,←hg.mid_convert]
 exact(h.model hg.toRoom).mid_graph_count g.properties (g.jets_at h.inside)
  g.rates (h.mid_unit g.toMidSetup hg) hs hv hv' hy hw h.derivative hF h₁ h₂
end Full
end Aster71.Layers
end
noncomputable section
namespace Aster71.Contact.Entry
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Aster71.Raw Aster71.Layers Aster71.Tests Aster71.Swell
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {R H:Form k}{b u m n:ℕ}{f:Family}{T:Finset K}{y:K→ Coord→E}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
def stockPrice(b u:ℕ):=
 if u=5∧b=18 then 119300000000000000
 else if u=6∧b=16 then 177812000000000000
 else mid_cost (income b u)

def stockEarly(b u:ℕ):=
 if u=3 then 855000000000000*graphSpeed b u
 else if u=4 then 3420000000000000*(graphSpeed b u-1)
 else 13680000000000000*(graphSpeed b u-1)

theorem graph_limit(h:Full f y (toE H) b u T)
  (g:MidConcrete k f y)(hf:ShortEq k (toE H))(hb:b≤20)(hu:u≤5)
  (h₁:569750000000000*firstCost (graphSpeed b u) (↑(u-2:ℕ))+mid_discard b u≤n)
  (h₂:mixedLead E H→u=5 →
   569750000000000*secondCost (graphSpeed b u) (↑(u-2:ℕ))+mid_discard b u≤n):
  T.card≤n:=by
 have hl:=h.low
 let A:=((n:ℚ)-mid_discard b u)/569750000000000
 have ha:firstCost (graphSpeed b u) (↑(u-2:ℕ))≤A:=by unfold A;linarith only[h₁]
 have hc (hd:pderiv 2 (pderiv 3 (toE H))≠0) (hv:3≤u-2):
   secondCost (graphSpeed b u) (↑(u-2:ℕ))≤A:=by
  unfold A
  linarith only[h₂ hd (show u=5 by omega)]
 have ht:=h.mid_graph_count g hf
  (show u=u-2+2 by omega) (show graphSpeed b u≤19 by unfold graphSpeed;omega)
  (by omega) (by omega) (by unfold graphSpeed;omega) (le_max_right ..) ha hc
 exact(Nat.cast_le (α:=ℚ)).mp (ht.trans_eq (by unfold A;ring))

theorem stockEarly_graph(h:Full f y (toE H) b u T)
  (g:MidConcrete k f y)(hf:ShortEq k (toE H))(hb:b≤20)(hu:u≤5):
  T.card≤ stockEarly b u:=by
 have hl:=h.low
 refine graph_limit h g hf hb hu ?_ ?_
 · interval_cases u<;>interval_cases b<;>decide+kernel
 · intro _ hh
   subst u
   interval_cases b<;>decide+kernel

private theorem price_five(hl:15≤b)(hh:b≤20):
  569750000000000*firstCost (graphSpeed b 5) (↑(5-2:ℕ))+mid_discard b 5 ≤
   (stockPrice b 5:ℚ):=by
 interval_cases b<;>decide+kernel

private theorem stock_gross(b u:ℕ):
  income b u≤ mid_cost (income b u)∧mid_cost (income b u)≤ stockPrice b u:=by
 refine⟨by unfold mid_cost;omega,?_⟩
 unfold stockPrice
 split
 · rename_i he
   obtain⟨rfl,rfl⟩:=he
   decide+kernel
 split
 · rename_i he
   obtain⟨rfl,rfl⟩:=he
   decide+kernel
 exact le_rfl

private theorem stock_security:
  ((List.range 13).all fun u=>(List.range 36).all fun b=>
   decide (Below b u (251+b) (109+u) (income b u)))=true:=by decide+kernel

theorem stock_below(h:core b u):
  Layers.slice b u (251+b) (109+u)< income b u:=by
 have hc:=stock_security
 unfold core narrow at h
 have hu:=List.all_eq_true.mp hc u (List.mem_range.mpr (by omega))
 have hh:=List.all_eq_true.mp hu b (List.mem_range.mpr (by omega))
 exact Below.sound (of_decide_eq_true hh)

theorem stock_promote(hx:Atom R H)
  (h:Full f y (toE H) H.totalDegree (Raw.index H) T)
  (g:MidConcrete k f y)(hf:ShortEq k (toE H))
  (hband:core H.totalDegree (Raw.index H))
  (hh:stockPrice H.totalDegree (Raw.index H)<T.card):
  MidPrimeCase f y R H:=by
 have hs:T⊆hits f y H:=fun z hz=>mem_filter.mpr ⟨h.inside hz,h.vanishes z hz⟩
 have hb:=hh.trans_le (card_le_card hs)
 have high:=stock_gross H.totalDegree (Raw.index H)
 have hc:Full f y (toE H) H.totalDegree (Raw.index H) (hits f y H):=
  ⟨⟨h.toTypeCap,filter_subset _ _,h.nonempty.mono hs,fun _ hz=>(mem_filter.mp hz).2⟩,
   h.active,h.small⟩
 refine⟨⟨⟨hx,hc,high.1.trans_lt (high.2.trans_lt hb)⟩,hband,?_,stock_below hband⟩,
  high.2.trans_lt hb,hf,?_⟩
 · intro hu
   by_contra hn
   have hw:15≤H.totalDegree∧H.totalDegree≤20:=by
    unfold core narrow at hband
    omega
   apply hh.not_ge
   refine graph_limit h g hf hw.2 (by omega) ?_ ?_
   · rw[hu]
     exact price_five hw.1 hw.2
   · exact fun hm=>(hn hm).elim
 · intro hb' hu _ _
   have he:stockPrice H.totalDegree (Raw.index H)=177812000000000000:=by
    rw[hb',hu];decide
   rw[he] at hb
   exact hb

end Aster71.Contact.Entry
end
