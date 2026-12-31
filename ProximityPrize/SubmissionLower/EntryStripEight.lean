import ProximityPrize.SubmissionLower.EntryStripTail
set_option linter.all false

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000
set_option backward.isDefEq.respectTransparency false


noncomputable section
namespace Aster71.Tests
open Aster71.Layers Aster71.Raw
variable{b u i n r t z B c:ℕ}
def sweepCover(r t z B u n:ℕ):ℕ→ List Window→Bool
 | i,[]=>decide (B< i)
 | i,D::Ds=>decide (D.lo≤ i∧deepWindowI D u r t z n (117768^2)) &&
   sweepCover r t z B u n (D.hi+1) Ds

theorem sweepCover.sound{R:List Window}
  (ht:sweepCover r t z B u n i R=true)(hi:i≤b)
  (hb:b≤B)(hu:3≤u):
  DeepLicensed 144500 63000 b u r t z n (117768^2) midLongSum:=by
 induction R generalizing i with
 | nil=>rw[sweepCover,decide_eq_true_eq] at ht;omega
 | cons D Ds ih=>
  rw[sweepCover,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain⟨⟨hl,hg⟩,hn⟩:=ht
  rcases le_or_gt b D.hi with he|he
  · convert hg.sound hu (hl.trans hi) he using 2<;>norm_num
  exact ih hn he


def sweepGrid(r t z c B:ℕ):ℕ→ List (List Window)→Bool
 | i,[]=>decide (8< i)
 | i,R::Rs=>sweepCover r t z B i (c*i*1000000000000) 151 R && sweepGrid r t z c B (i+1) Rs

theorem sweepGrid.sound{R:List (List Window)}(ht:sweepGrid r t z c B i R=true)
  (hi:i≤u)(hb:b≤B)(hu:5≤u)(hu':u≤8)(hl:151≤b):
  DeepLicensed 144500 63000 b u r t z (c*u*1000000000000) (117768^2) midLongSum:=by
 induction R generalizing i with
 | nil=>rw[sweepGrid,decide_eq_true_eq] at ht;omega
 | cons R Rs ih=>
  rw[sweepGrid,Bool.and_eq_true] at ht
  rcases eq_or_lt_of_le hi with rfl|hlt
  · exact sweepCover.sound ht.1 hl hb (by omega)
  exact ih ht.2 hlt

def sweepEightRows0:List (List Window):=[
[⟨151,221,6000,8800,3493169272,1,1⟩,⟨222,292,8840,11640,4027737073,1,1⟩],
[⟨151,221,6000,8800,4292350468,1,1⟩,⟨222,292,8840,11640,4959456955,1,1⟩],
[⟨151,186,6000,7400,4670789898,1,1⟩,⟨187,221,7440,8800,5110987822,1,1⟩,⟨222,257,8840,10240,5533321900,1,1⟩,⟨258,292,10280,11640,5920548537,1,1⟩],
[⟨151,186,6000,7400,5432319511,1,1⟩,⟨187,221,7440,8800,5953240796,1,1⟩,⟨222,239,8840,9520,6207946612,1,1⟩,⟨240,257,9560,10240,6455095586,1,1⟩,⟨258,275,10280,10960,6695524597,1,1⟩,⟨276,284,11000,11320,6813442207,1,1⟩,⟨285,292,11360,11640,6917057885,1,1⟩]]

set_option maxHeartbeats 30000000 in
theorem sweepEight0:sweepGrid 0 0 25 2069 292 5 sweepEightRows0=true:=by decide+kernel

def sweepEightRows1:List (List Window):=[
[⟨151,218,6000,8680,3170338786,1,1⟩,⟨219,286,8720,11400,3644107277,1,1⟩],
[⟨151,218,6000,8680,3900500270,1,1⟩,⟨219,286,8720,11400,4494016795,1,1⟩],
[⟨151,218,6000,8680,4651488091,1,1⟩,⟨219,252,8720,10040,5023283163,1,1⟩,⟨253,286,10080,11400,5374994613,1,1⟩],
[⟨151,184,6000,7320,4955623709,1,1⟩,⟨185,218,7360,8680,5427627529,1,1⟩,⟨219,235,8720,9360,5652663099,1,1⟩,⟨236,252,9400,10040,5871517796,1,1⟩,⟨253,261,10080,10400,5985111971,1,1⟩,⟨262,269,10440,10720,6084858581,1,1⟩,⟨270,278,10760,11080,6195766442,1,1⟩,⟨279,282,11120,11240,6244633026,1,1⟩,⟨283,284,11280,11320,6268970936,1,1⟩,⟨285,286,11360,11400,6293246241,1,1⟩]]

set_option maxHeartbeats 30000000 in
theorem sweepEight1:sweepGrid 6 3 16 1722 286 5 sweepEightRows1=true:=by decide+kernel

def sweepEightRows2:List (List Window):=[
[⟨151,219,6000,8720,3177769761,1,1⟩,⟨220,288,8760,11480,3657199730,1,1⟩],
[⟨151,219,6000,8720,3909778357,1,1⟩,⟨220,288,8760,11480,4510477322,1,1⟩],
[⟨151,219,6000,8720,4662754318,1,1⟩,⟨220,254,8760,10120,5044485841,1,1⟩,⟨255,288,10160,11480,5395143153,1,1⟩],
[⟨151,185,6000,7360,4969981396,1,1⟩,⟨186,219,7400,8720,5441049649,1,1⟩,⟨220,237,8760,9440,5678717515,1,1⟩,⟨238,254,9480,10120,5896891189,1,1⟩,⟨255,271,10160,10800,6109621949,1,1⟩,⟨272,280,10840,11160,6220231778,1,1⟩,⟨281,288,11200,11480,6317459665,1,1⟩]]

set_option maxHeartbeats 30000000 in
theorem sweepEight2:sweepGrid 4 4 25 1722 288 5 sweepEightRows2=true:=by decide+kernel

def sweepEightRows3:List (List Window):=[
[⟨151,221,6000,8800,2994128028,1,1⟩,⟨222,292,8840,11640,3455945119,1,1⟩],
[⟨151,221,6000,8800,3688204105,1,1⟩,⟨222,292,8840,11640,4269047892,1,1⟩],
[⟨151,221,6000,8800,4404894703,1,1⟩,⟨222,257,8840,10240,4775371347,1,1⟩,⟨258,292,10280,11640,5116193324,1,1⟩],
[⟨151,186,6000,7400,4689579274,1,1⟩,⟨187,221,7440,8800,5148783387,1,1⟩,⟨222,239,8840,9520,5374079030,1,1⟩,⟨240,257,9560,10240,5593175591,1,1⟩,⟨258,275,10280,10960,5806774810,1,1⟩,⟨276,284,11000,11320,5911699731,1,1⟩,⟨285,288,11360,11480,5957956309,1,1⟩,⟨289,292,11520,11640,6003988662,1,1⟩]]

set_option maxHeartbeats 30000000 in
theorem sweepEight3:sweepGrid 8 7 25 1510 292 5 sweepEightRows3=true:=by decide+kernel

def sweepEightRows4:List (List Window):=[
[⟨151,274,6000,10920,3167781184,1,1⟩],
[⟨151,212,6000,8440,3420795422,1,1⟩,⟨213,274,8480,10920,3915401398,1,1⟩],
[⟨151,212,6000,8440,4088826289,1,1⟩,⟨213,243,8480,9680,4399876817,1,1⟩,⟨244,274,9720,10920,4695672942,1,1⟩],
[⟨151,181,6000,7200,4388920872,1,1⟩,⟨182,212,7240,8440,4783758287,1,1⟩,⟨213,243,8480,9680,5157651358,1,1⟩,⟨244,259,9720,10320,5343886362,1,1⟩,⟨260,267,10360,10640,5435487027,1,1⟩,⟨268,271,10680,10800,5480930423,1,1⟩,⟨272,274,10840,10920,5514861644,1,1⟩]]

set_option maxHeartbeats 30000000 in
theorem sweepEight4:sweepGrid 18 7 25 1350 274 5 sweepEightRows4=true:=by decide+kernel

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
private theorem small_pair_eight{n m:ℕ}(hb:n≤146)(hu:m≤4):
  mid_discard n m≤1350*(2*(m:ℚ))*1000000000000:=by
 have hv:(vRate m:ℚ)≤3:=by
  exact_mod_cast (show vRate m≤3 by unfold vRate;omega)
 have hr:(originRate n m:ℚ)≤5840:=by
  exact_mod_cast (show originRate n m≤5840 by unfold originRate vRate;omega)
 have hm:(m:ℚ)≤4:=by exact_mod_cast hu
 have hn:(n:ℚ)≤146:=by exact_mod_cast hb
 have hw:(0:ℚ)≤ m:=Nat.cast_nonneg _
 have hp:6*(m:ℚ)*n+6*m*n-11*m*m≤12*146*m:=by
  nlinarith [mul_nonneg hw (sub_nonneg.mpr hn)]
 have hs:12*(m:ℚ)*m≤12*m*4:=by gcongr
 unfold mid_discard mid_slice costM
 dsimp only
 calc
  _≤117768^2/720*((vRate m:ℚ)*(20*vRate m*(12*146*(m:ℚ)) +
     12*m*m*originRate n m)):=by
   gcongr
  _≤117768^2/720*(3*(20*3*(12*146*(m:ℚ))+12*m*4*5840)):=by
   gcongr<;>first | assumption | positivity | linarith | nlinarith
  _≤_:=by linarith

open Aster71.Factors

theorem Leading.eight_access(a:Leading ρ f E F H c)(g:MidConcrete k f jets)
  (hc:1350≤c)(hb:H.totalDegree≤292)(hu:Raw.index H≤8):
  Accessible (Ideal.span {toE H}):=by
 let L:=SeparableClosure E
 let _:Infinite L:=Infinite.of_injective (algebraMap E L) (algebraMap E L).injective
 let _:CharP L 2130706433:=charP_of_injective_ringHom (algebraMap E L).injective _
 have h:=a.incidence
 have hd:=active_partial ((h.degree.le.trans a.degree).trans_lt
  (by decide:292<2130706433)) a.active
 refine Accessible.of_map (L:=L) h.prime ?_ hd
 by_contra hn
 obtain⟨P,hP,hp⟩:=first_factor (L:=L) h.toTypeCap
 have ht:TypeCap P P.totalDegree (idx P):=⟨hP,rfl,rfl⟩
 obtain⟨hb',hu',Q,hQ,hq,nd⟩:=paired h.toTypeCap ht hp hn
 have hg:Full f (extended L jets) P P.totalDegree (idx P) (hits f jets H):=
  ⟨⟨ht,h.inside,h.nonempty,fun x hx=>through h.prime hP hp (h.vanishes x hx)⟩,
   Factors.active h.prime hP hp hd,by omega⟩
 obtain⟨D,hD⟩:=extend_jets L g.jets
 let g':MidSetup f (extended L jets):=
  ⟨g.basis,g.rate,g.rates,_,_,D,hD,long_lift L g.supply⟩
 have fee:=hg.mid_intersection g' (flat_mem.mpr ⟨hQ.degree.le,hQ.index.le⟩) nd
  (fun z hz=>through h.prime hQ.prime hq (h.vanishes z hz))
 have total:=fee.trans (small_pair_eight (n:=P.totalDegree) (m:=idx P) (by omega) (by omega))
 apply a.many.not_ge
 refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hc hu'))
 exact_mod_cast total



def stripEightFloor(r t:ℕ):=if 7≤t∧r≤17 then 1510 else stripFloor t

theorem stripRecord.eight_price(h:stripRecord r t j z n):
  stripFloor t≤ stripEightFloor r t ∧
   n+292+stripEightFloor r t*(128-t)*1000000000000<264940000000000000:=by
 unfold stripEightFloor
 split
 · rename_i hn
   obtain⟨x,y,he,_,_,_,_,_,_,hcost,_⟩:=h
   exact⟨by unfold stripFloor;split_ifs<;>omega,by omega⟩
 exact⟨le_rfl,h.price.2⟩

private theorem StripPool.eight_block(p:StripPool ρ f E F D j z)(g:MidConcrete k f jets)
  (a:Leading ρ f E F H c)(e:Excess f jets F D H (fee c))(hc:1350≤c)
  (h₅:5≤Raw.index H)(hu:Raw.index H≤8)(hb:151≤H.totalDegree)
  (hr:r≤D.totalDegree)(ht:t≤Raw.index D)(hz:z≤l)
  (hn:H.totalDegree≤n)(lo:m≤c)(hm:1350≤ m)
  {R:List (List Window)}(hw:sweepGrid r t l m n 5 R=true):False:=by
 have h:=e.incidence
 have hd:=active_partial ((h.degree.le.trans a.degree).trans_lt
  (by decide:292<2130706433)) a.active
 have hc':m*Raw.index H*1000000000000≤(sites f jets D H).card:=
  (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ lo)).trans e.large.le
 obtain⟨S,hS,hs⟩:=exists_subset_card_eq hc'
 have bound:=sweepGrid.sound hw h₅ hn h₅ hu hb
 refine DeepLicensed.deny bound g.supply (p.prior.narrow le_rfl le_rfl hr ht hz)
  h.toTypeCap a.active hd (a.eight_access g hc a.degree hu) (by positivity)
  (hS.trans h.inside) hs (card_pos.mp ?_)
  (fun x hx=>(site_mem.mp (hS hx)).1.2) (fun x hx=>h.vanishes x (hS hx)) ?_
 · rw[hs]
   exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by decide)
 intro B l hb' e ho hw'
 have hj:=g.jets.sub (hS.trans h.inside) (le_refl (3:Coord))
 exact hb'.mid_scene g.rates (by decide) hj ho hw' (by positivity)
  (hb'.mid_ordinary g.rates (by decide) hj)


theorem StripPool.eight(p:StripPool ρ f E F D j z)(g:MidConcrete k f jets)
  (s:RawSeed ρ f F)(a:Leading ρ f E F H c)(e:Excess f jets F D H (fee c))
  (h₅:5≤Raw.index H)(hu:Raw.index H≤8)
  (hc:c=stripEightFloor D.totalDegree (Raw.index D)):H.totalDegree≤150:=by
 have low:1350≤c:=by
  rw[hc]
  exact p.ledger.price.1.trans p.ledger.eight_price.1
 have total:=(degree_factor s.ne e.joint).trans s.degree
 have hd:=ne_zero_of_dvd_ne_zero s.ne p.divides
 rw[totalDegree_mul_of_isDomain hd e.prime.ne_zero] at total
 obtain⟨x,y,he,_,hr,_,hx,hz,_,_,hz',_,_⟩:=p.ledger
 have htop:Raw.index D≤D.totalDegree:=by omega
 have h₃:Raw.index D=3→6≤D.totalDegree∧z≤16:=by
  interval_cases x<;>omega
 have hh:Raw.index D=0∨Raw.index D=3∨4≤Raw.index D:=by omega
 have h₇:7≤Raw.index D→8≤D.totalDegree:=by omega
 clear he hr hx hz'
 by_contra! high
 rcases hh with h0|ht|ht
 · exact p.eight_block g a e low h₅ hu high (r:=0) (t:=0) (l:=25) (n:=292) (m:=2069)
    (by omega) (by omega) hz a.degree (by rw[hc,h0];simp[stripEightFloor,stripFloor])
    (by decide) sweepEight0
 · have hh':=h₃ ht
   exact p.eight_block g a e low h₅ hu high (r:=6) (t:=3) (l:=16) (n:=286) (m:=1722)
    hh'.1 ht.ge hh'.2 (by omega) (by rw[hc,ht];simp[stripEightFloor,stripFloor])
    (by decide) sweepEight1
 by_cases hs:Raw.index D≤6
 · exact p.eight_block g a e low h₅ hu high (r:=4) (t:=4) (l:=25) (n:=288) (m:=1722)
    (by omega) ht hz (by omega)
    (by rw[hc];unfold stripEightFloor stripFloor;split_ifs<;>omega)
    (by decide) sweepEight2
 by_cases hr:D.totalDegree≤17
 · exact p.eight_block g a e low h₅ hu high (r:=8) (t:=7) (l:=25) (n:=292) (m:=1510)
    (h₇ (by omega)) (by omega) hz a.degree
    (by rw[hc];unfold stripEightFloor;split_ifs<;>omega)
    (by decide) sweepEight3
 exact p.eight_block g a e low h₅ hu high (r:=18) (t:=7) (l:=25) (n:=274) (m:=1350)
  (by omega) (by omega) hz (by omega) low (by decide) sweepEight4



end Aster71.Contact.Entry
end
