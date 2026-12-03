import ProximityPrize.SubmissionLower.CP_LowJoinFastFees

/- Transported from Checkpoint.LowJoinCachedReserve. -/
section PackedOriginalSource


set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace LowJoinCachedReserve
open K1_13 (Shape)
open Height2307Bands (Band start endWidth Admits)
open LowJoinFastFees.Retained (price)

private def table : Fin 42 → List ℕ := ![
  [0],
  [2828933258015315],
  [2828933258015315],
  [2828933258015315],
  [3204301350270543],
  [3586961912743352],
  [3979049324228460],
  [4382697963520589],
  [4800042209414457],
  [5233216440704785],
  [5989951306426468],
  [5989951306426468],
  [5989951306426468],
  [6898198891431543,7815873325448919,8745108987273315,9688040255699450,10646801509522046,11623527127535821,12620351488535497,13639408971315792,14682833954671428],
  [5684355036186293,6155592374653701,6649062834901730,7166900795725098,7711240635918526,8284216734276735,8887963469594443,9524615220666371,10196306366287240,10905171285251768,11653344356354676],
  [12442959958390684,13276152470154512,14155056270440880,15081805738044509,16058535251760117,17087379190382426,18170471932706154],
  [15752760817397124,16851323938287599,17980657696137575,19142896469741771,20340174637894906,21574626579391702,22848386673026878,24163589297595153,25522368831891249,26926859654709885,28379196144845780,29881512681093656],
  [12116723761281655,12116723761281655,12116723761281655,12116723761281655,13791461062863254,15477759592251873,17177753728242233,18893577849629052],
  [20627366335207051,22381253563770950,24157373914115469,25957861765035328,27784851495325247,29640477483779947,31526874109194146],
  [33446175750362564,35400516786079923,37392031595140942,39422854556340341,41495120048472841,43610962450333160],
  [20477792682775201,20477792682775201,20477792682775201,20477792682775201,20477792682775201,22858514628486356,25252932180799251,27663179718508605,30091391620409139,32539702265295573,35010246031962627,37505157299205022,40026570445817477,42576619850594711,45157439892331445,47771164949822399,50419929401862294,53105867627245848],
  [55155998626323066,55155998626323076,55155998626323090],
  [58429191059221763,64988333144302847,74002199704310933],
  [83070492942255624,92201750373315798,101404509512670336],
  [110687307875498118,120058682976978024],
  [129527172332288934,139101313456609728],
  [148789643865119286,158600701072996488],
  [168543022595420214,178625145947569344],
  [188855608644622758],
  [31249025260869572,31249025260869572,31249025260869572,31249025260869572,31249025260869572,34337866229505002,37442537183536891,40565172501759960,43707906562968930,46872873745958519,50062208429523450,53278044992458439],
  [101723284371721629,101723284371721643,101723284371721661],
  [106632182709789482,116464846459943313,130087281165833524],
  [143772680064839219,157529580672139278],
  [171366520502912581],
  [185292037072338008],
  [199314667895594439],
  [212790564097320121],
  [44432555874359486,44432555874359486,44432555874359486,44432555874359486],
  [164837264663938295],
  [164837264663938309,164837264663938327,164837264663938349],
  [44432555874359486],
  [171384714766906837]]

def get (k : Band) (b : ℕ) : ℕ :=
  ((table k)[b-(start k).b]?).getD 0

private theorem checked (k : Band) : table k =
    (List.range (endWidth k+1-(start k).b)).map (fun i =>
      price ⟨(start k).b+i,(start k).j,(start k).t⟩) := by
  fin_cases k <;> decide +kernel

theorem get_eq {k : Band} {r : Shape} (hr : Admits k r) : get k r.b = price r := by
  have hl : r.b-(start k).b < endWidth k+1-(start k).b := by
    obtain ⟨h1,h2,_,_⟩ := hr
    omega
  unfold get
  rw [checked,List.getElem?_map,List.getElem?_range] <;> try exact hl
  simp only [Option.map_some,Option.getD_some]
  have add : (start k).b+(r.b-(start k).b)=r.b := by
    have := hr.1
    omega
  rw [add,←hr.2.2.1,←hr.2.2.2]

end LowJoinCachedReserve

end PackedOriginalSource

/- Transported from Checkpoint.LowJoinTileMono. -/
section PackedOriginalSource


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace LowJoinTileRectangle
open K1_13 (Shape InBox ceilDiv)
open K1_13_8_2 (Chamber mixed_mono)
open LowJoinOrdinary (contractedPrice cutPrice fourSurface chamberHull residualBox hull_valid)
open LowJoinOrdinaryPrices (physicalPrice physicalPriceOld)
open LowJoinGeometryCut (chargedPrice)
open Low6969Monotone (box_refl normalize_mono normalize_chamber plus_mono plus_chamber scale_mono scale_chamber chart_mono chart_chamber)
open Low6969Monotone (box_refl normalize_mono normalize_chamber plus_mono plus_chamber
  scale_mono scale_chamber chart_mono chart_chamber)

/-- `physicalPriceOld` with the mixed surface numerator left free. -/
def charge (x : Shape) (l scale S : ℕ) : ℕ :=
  let p := x.chamber
  let q := LowJoinOrdinaryPrices.primaryBox
  let h := K1_13.chart LowJoinOrdinaryPrices.taylorLength p
  let numerator := ceilDiv S scale +
    ceilDiv ((LowJoinOrdinaryPrices.errors + 2 * LowJoinOrdinaryPrices.incidenceGap) * x.b * q.b *
      (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 1) p).b) LowJoinOrdinaryPrices.incidenceGap
  let auxBox := q.plus (p.scale 4)
  let curves := K1_13.mixed32 p q auxBox h + 2 * x.t * K1_13.mixed32 p p p h
  let points := K1_13.mixed32 p q auxBox p + 2 * x.t * K1_13.mixed32 p p p p
  ceilDiv numerator l + 2 * LowJoinOrdinaryPrices.physicalDegree * x.b * q.b +
    ceilDiv (LowJoinOrdinaryPrices.errors * curves + 2 * LowJoinOrdinaryPrices.incidenceGap * points)
      (32 * LowJoinOrdinaryPrices.incidenceGap)

theorem cut_eq (x : Shape) (l scale S : ℕ) : cutPrice x l scale S = charge x l scale S := by
  simp only [cutPrice, charge, chargedPrice, LowJoinGeometryCut.auxCurves32,
    LowJoinGeometryCut.auxPoints32, LowJoinGeometryCut.membershipDegree, Nat.mul_assoc]

theorem charge_mono {x y : Shape} (h : InBox x y) (hx : 3 * x.t ≤ x.j)
    (hy : 3 * y.t ≤ y.j) (l scale : ℕ) {S S' : ℕ} (hS : S ≤ S') : charge x l scale S ≤ charge y l scale S' := by
  let p := x.chamber
  let p' := y.chamber
  let q : Shape := LowJoinOrdinaryPrices.primaryBox
  let L := LowJoinOrdinaryPrices.taylorLength
  let A := q.plus (p.scale 4)
  let A' := q.plus (p'.scale 4)
  have hp := normalize_mono h
  have hpc : Chamber p := normalize_chamber x hx
  have hp'c : Chamber p' := normalize_chamber y hy
  have hqc : Chamber q := ⟨by decide, by decide⟩
  have ha : InBox A A' := plus_mono (box_refl q) (scale_mono hp 4)
  have hac : Chamber A := plus_chamber hqc (scale_chamber hpc 4)
  have ha'c : Chamber A' := plus_chamber hqc (scale_chamber hp'c 4)
  have hb := (chart_mono (L+1) hp).1
  have hmain : (LowJoinOrdinaryPrices.errors + 2*LowJoinOrdinaryPrices.incidenceGap) * x.b * q.b * (K1_13.chart (L+1) p).b ≤
      (LowJoinOrdinaryPrices.errors + 2*LowJoinOrdinaryPrices.incidenceGap) * y.b * q.b * (K1_13.chart (L+1) p').b := by
    have := h.1
    gcongr
  have hcurve := mixed_mono hp (box_refl q) ha (chart_mono L hp) hp'c hqc ha'c hqc hac (chart_chamber L p)
  have hpoint := mixed_mono hp (box_refl q) ha hp hp'c hqc ha'c hqc hac hpc
  have hcurve' := mixed_mono hp hp hp (chart_mono L hp) hp'c hp'c hp'c hpc hpc (chart_chamber L p)
  have hpoint' := mixed_mono hp hp hp hp hp'c hp'c hp'c hpc hpc hpc
  have htc := Nat.mul_le_mul_left 2 h.2.2
  have hc := Nat.add_le_add hcurve (Nat.mul_le_mul htc hcurve')
  have hn := Nat.add_le_add hpoint (Nat.mul_le_mul htc hpoint')
  have hgeom := Nat.add_le_add (Nat.mul_le_mul_left LowJoinOrdinaryPrices.errors hc)
    (Nat.mul_le_mul_left (2*LowJoinOrdinaryPrices.incidenceGap) hn)
  have hraw := Nat.mul_le_mul_right q.b (Nat.mul_le_mul_left (2*LowJoinOrdinaryPrices.physicalDegree) h.1)
  exact Nat.add_le_add
    (Nat.add_le_add (Low6969Monotone.ceil_mono (Nat.add_le_add
      (Low6969Monotone.ceil_mono hS _) (Low6969Monotone.ceil_mono hmain _)) l) hraw)
    (Low6969Monotone.ceil_mono hgeom _)

end LowJoinTileRectangle

namespace LowJoinTileWidthAffine
open K1_13 (Shape)
open LowJoinOrdinaryPrices (BentCap addBent bentIntegral ambientMix tiltedSurface tiltedFits
  bentGraph bentLift taylorLength)
open Final50SharedPrice (signedFive signed_five_nonneg)

private abbrev Slot := BentCap × ℕ
private def atWidth (x : ℕ) (s : Slot) : BentCap :=
  (⟨s.1.1.b+x*s.2,s.1.1.j,s.1.1.t⟩,s.1.2)
private def add (a b : Slot) : Slot := (addBent a.1 b.1,a.2+b.2)
private def zero : Slot := ((⟨0,0,0⟩,0),0)

private theorem at_add (x : ℕ) (a b : Slot) :
    atWidth x (add a b) = addBent (atWidth x a) (atWidth x b) := by
  simp only [atWidth,add,addBent,Shape.plus,Prod.mk.injEq,Shape.mk.injEq,and_true]
  ring

private theorem fold_slots (x : ℕ) (s : List Slot) :
    (s.map (atWidth x)).foldl addBent (⟨0,0,0⟩,0) = atWidth x (s.foldl add zero) := by
  change (s.map (atWidth x)).foldl addBent (atWidth x zero) = _
  rw [List.foldl_map]
  exact List.foldl_hom (atWidth x) (fun a b => (at_add x a b).symm)

private def raw (s : List BentCap) : ℤ :=
  s.sublists.foldl (fun acc boxes =>
    let p := boxes.foldl addBent (⟨0,0,0⟩,0)
    acc + (-1 : ℤ) ^ (5-boxes.length) * bentIntegral p.1.b p.1.j p.1.t p.2) 0

private theorem integral_affine (B x W J T H : ℤ) :
    bentIntegral (B+x*W) J T H = bentIntegral B J T H + x *
      (bentIntegral (B+W) J T H-bentIntegral B J T H) := by
  simp only [bentIntegral]
  ring

private def integralTerm (boxes : List Slot) (x : ℕ) : ℤ :=
  let p := atWidth x (boxes.foldl add zero)
  (-1 : ℤ) ^ (5-boxes.length) * bentIntegral p.1.b p.1.j p.1.t p.2

private theorem term_affine (boxes : List Slot) (x : ℕ) :
    integralTerm boxes x = integralTerm boxes 0 + (x : ℤ) *
      (integralTerm boxes 1-integralTerm boxes 0) := by
  simp only [integralTerm, atWidth, Nat.cast_add, Nat.cast_mul, zero_mul, one_mul, add_zero, integral_affine]
  ring

private theorem raw_eq_sum (s : List Slot) (x : ℕ) :
    raw (s.map (atWidth x)) = (s.sublists.map (fun a => integralTerm a x)).sum := by
  simp only [raw,List.sublists_map,List.sum_eq_foldl]
  rw [List.foldl_map,List.foldl_map]
  simp only [fold_slots,List.length_map,integralTerm]

private theorem raw_affine (s : List Slot) (x : ℕ) :
    raw (s.map (atWidth x)) = raw (s.map (atWidth 0)) + (x : ℤ) *
      (raw (s.map (atWidth 1))-raw (s.map (atWidth 0))) := by
  simp only [raw_eq_sum]
  generalize s.sublists = rows
  induction rows with
  | nil => simp
  | cons boxes rows ih =>
    simp only [List.map_cons,List.sum_cons,term_affine boxes x,ih]
    ring

private def slots (j t : ℕ) (q : Shape) : List Slot :=
  let p : Shape := ⟨j+1,j,t⟩
  [((p,0),1), ((q,0),0), (bentGraph p,1),
    (bentLift (taylorLength-4) p,taylorLength-4),
    (bentLift (taylorLength-3) p,taylorLength-3)]

private theorem map_slots (j t x : ℕ) (q : Shape) :
    (slots j t q).map (atWidth x) =
      let p : Shape := ⟨j+1+x,j,t⟩
      [(p,0),(q,0),bentGraph p,bentLift (taylorLength-4) p,bentLift (taylorLength-3) p] := by
  simp [slots, atWidth, bentGraph, bentLift, Nat.add_mul, Nat.add_assoc,
    Nat.add_comm, Nat.add_left_comm, Nat.mul_comm]

private theorem raw_nonneg (j t x : ℕ) (q : Shape) (ht : 1≤t) (hj : 3*t+3≤j) :
    0 ≤ raw ((slots j t q).map (atWidth x)) := by
  rw [map_slots]
  let p : Shape := ⟨j+1+x,j,t⟩
  have hb : p.j ≤ p.b := by dsimp [p]; omega
  change 0 ≤ signedFive (p,0) (q,0) (bentGraph p) (bentLift (taylorLength-4) p)
    (bentLift (taylorLength-3) p)
  have hch : 3*p.t≤p.j := by dsimp [p]; omega
  exact signed_five_nonneg _ _ _ _ _ ⟨hb,hch,Nat.zero_le _⟩
    (Low48BentSupport.graph_chamber ht hj)
    (Low48BentSupport.lifted_chamber hb hj (by decide))
    (Low48BentSupport.lifted_chamber hb hj (by decide))

/-- Within one index and top degree, the tilted surface increases with width. -/
theorem tilted_width_mono (q : Shape) {b B j t : ℕ} (hb : j+1≤b) (hB : b≤B)
    (ht : 1≤t) (hj : 3*t+3≤j) :
    tiltedSurface (⟨b,j,t⟩ : Shape).chamber q ≤ tiltedSurface (⟨B,j,t⟩ : Shape).chamber q := by
  let s := slots j t q
  let f (x : ℕ) := raw (s.map (atWidth x))
  have ha (x : ℕ) : f x = f 0 + (x : ℤ) * (f 1-f 0) := raw_affine s x
  have hp (x : ℕ) : 0≤f x := raw_nonneg j t x q ht hj
  have hs : 0≤f 1-f 0 := by
    by_contra! h
    have hle : f 1-f 0 ≤ -1 := by omega
    let wid := (f 0).toNat+1
    have hwid : (wid : ℤ)=f 0+1 := by simp [wid,Int.toNat_of_nonneg (hp 0)]
    have hmul := mul_le_mul_of_nonneg_left hle (Int.natCast_nonneg wid)
    have hx := hp wid
    rw [ha wid,hwid] at hx
    rw [hwid] at hmul
    simp only [mul_neg,mul_one] at hmul
    omega
  have hr (a : ℕ) (h : j+1≤a) :
      tiltedSurface (⟨a,j,t⟩ : Shape).chamber q = (f (a-(j+1))).toNat := by
    have hmax : max a j = a := max_eq_left (by omega)
    have eq : j+1+(a-(j+1))=a := Nat.add_sub_of_le h
    simp only [f,s,map_slots,eq,tiltedSurface,Shape.chamber,hmax,ambientMix,raw]
  rw [hr _ hb,hr _ (hb.trans hB)]
  apply Int.toNat_le_toNat
  rw [ha (b-(j+1)),ha (B-(j+1))]
  have hw : ((b-(j+1) : ℕ) : ℤ) ≤ ((B-(j+1) : ℕ) : ℤ) := by
    exact_mod_cast Nat.sub_le_sub_right hB (j+1)
  exact add_le_add (le_refl (f 0)) (mul_le_mul_of_nonneg_right hw hs)

end LowJoinTileWidthAffine


end PackedOriginalSource

/- Transported from Checkpoint.LowJoinReserve. -/
section PackedOriginalSource


set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 3000000

namespace LowJoinReserve
open K1_13 (Shape)
open Height2307Bands (Band Admits start endWidth)
open LowJoinAllocation (factorCap)
open LowJoinFastFees.Retained

private theorem cap_at_zero (k : Band) : ∀ b : Fin 28,
    (start k).b≤b.val → b.val≤endWidth k →
    price ⟨b.val,(start k).j,(start k).t⟩ ≤ factorCap 0 := by
  fin_cases k <;> decide +kernel

theorem safe : LowJoinAllocation.ReserveSafe := by
  intro k r hr top ht
  have width : endWidth k < 28 := by fin_cases k <;> decide
  have rb : r.b < 28 := hr.2.1.trans_lt width
  have eq : r = ⟨r.b,(start k).j,(start k).t⟩ := by
    cases r with
    | mk b j t => exact congrArg₂ (fun a c => (⟨b,a,c⟩ : Shape)) hr.2.2.1 hr.2.2.2
  have paid := cap_at_zero k ⟨r.b,rb⟩ hr.1 hr.2.1
  rw [price_eq, ← eq] at paid
  exact paid.trans (LowJoinAllocation.factorCap_mono (Nat.zero_le _) ht)

#print axioms safe
end LowJoinReserve

end PackedOriginalSource
