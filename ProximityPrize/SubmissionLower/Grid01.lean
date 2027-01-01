import ProximityPrize.SubmissionLower.Dues
import ProximityPrize.SubmissionLower.GridFast18
set_option linter.all false

set_option Elab.async false

private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
section
noncomputable section
namespace Aster71.Biv
open Aster71.Bevel Aster71.Bevel.Flat Finset
open scoped Classical
variable {a b d e i j l m n p q u w y L δ r x : ℕ}
theorem OnLine.volume_hi (h : OnLine p q i j l) (a w r d : ℕ) :
    BelowLine p q (volume a w w w r d i) (volume a w w w r d j) (volume a w w w r d l) := by
  simp only [volume,BelowLine,mul_sum,←sum_add_distrib]
  exact sum_le_sum fun t _ => h.cut (OnLine.fixed p q (d*t.degree))
theorem OnLine.volume_eq (h : OnLine p q i j l) (r : ℕ)
    (hi : d*a ≤ i) (hj : d*a ≤ j) (hl : d*a ≤ l) :
    OnLine p q (volume a w w w r d i) (volume a w w w r d j) (volume a w w w r d l) := by
  simp only [volume,OnLine,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun t ht => ?_
  have hd := Nat.mul_le_mul_left d (tile.mp ht).1
  exact h.sub (OnLine.fixed p q _) (hd.trans hi) (hd.trans hj) (hd.trans hl)
def entryFee (d L b u a w y r m e δ : ℕ) :=
  volumeTest b u a w y r d (Contact.limitAt d L m e) L δ
def interval (b u d r n i l a w y m e δ : ℕ) :=
  decide ((d≤178295 ∧ e*(l+178295-d)+l≤m*178295) ∧ d*a≤Contact.limitAt d l m e ∧ Tests.Below b u (a+b) (w+u) n) &&
  meter b u a w y r m e δ &&
  entryFee d i b u a w y r m e δ && entryFee d l b u a w y r m e δ
theorem interval_sound (h : interval b u d r n i l a w y m e δ=true)
    (hi : i≤j) (hl : j≤l) : Contact.SlopeSupply d b u n r j := by
  simp only [interval,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h₃,hd,hb⟩,hm⟩,h₁⟩,h₂⟩ := h
  change allowed d l m e at h₃
  refine ⟨_,_,_,_,_,_,hm,?_,hb⟩
  obtain ⟨p,q,hp,hg⟩ := weights hi hl
  have ha := h₃.mono (hi.trans hl)
  have hj := h₃.mono hl
  have hx := hg.limits (OnLine.fixed p q d) ha hj h₃
  have he := hx.sub hg ha.limit hj.limit h₃.limit
  have ht {k : ℕ} (hk : k≤l) : d*a≤Contact.limitAt d k m e :=
    hd.trans (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
      (Nat.add_le_add_right hk _) _)) _)
  have hr := (OnLine.fixed p q (262144*δ)).below.add
    (he.volume_hi (a-b) (w-u) (a+w-y-r) d)
  exact hr.strict (hx.volume_eq (w:=w) (a+w-y) (ht (hi.trans hl)) (ht hl) hd) hp
    (volume_sound h₁) (volume_sound h₂)
structure SlopeStep where
  a : ℕ
  w : ℕ
  m : ℕ
  e : ℕ
  y : ℕ
  edge : ℕ
  fee : ℕ
def slopeList (d b u n r : ℕ) : ℕ → ℕ → List SlopeStep → Bool
  | i,hi,[] => decide (hi < i)
  | i,hi,t::ts => interval b u d r n i t.edge t.a t.w t.y t.m t.e t.fee &&
      slopeList d b u n r (t.edge+1) hi ts
theorem slopeList_sound {ts : List SlopeStep} (h : slopeList d b u n r i l ts = true)
    (hi : i ≤ j) (hl : j ≤ l) : Contact.SlopeSupply d b u n r j := by
  induction ts generalizing i with
  | nil =>
    rw [slopeList,decide_eq_true_eq] at h
    omega
  | cons t ts ih =>
    rw [slopeList,Bool.and_eq_true] at h
    by_cases hj : j ≤ t.edge
    · exact interval_sound h.1 hi hj
    exact ih h.2 (by omega)
theorem split_grid {ts : List Step} (tall : Tests.Below b u (251+b) (109+u) n)
    (low : ∀ r j, b ≤ r → r ≤ b+u → d*b ≤ j → j ≤ l → Contact.SlopeSupply d b u n r j)
    (hi : schedule d b u n (l+1) ts = true) : Contact.GridCertificate d b u n := by
  refine ⟨tall,?_⟩
  intro j hj hj' r hr hr'
  by_cases h : j ≤ l
  · exact Or.inr (Or.inl (low r j hr hr' hj h))
  exact Or.inl (schedule_sound hi (by omega) hj')
end Aster71.Biv
end
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 50000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Biv
def Step.tight_passes(d b u n i:ℕ)(x:Step):=
 let a:=x.total
 let w:=x.width
 let m:=x.depth
 let e:=x.step
 let j:=x.high
 let δ:=x.toll
 decide (d≤178295∧e*(j+178295-d)+j≤ m*178295∧Contact.Tight d b u n a w m) &&
  endTest d i b u a w m e δ && endTest d j b u a w m e δ && meterTest b u a w m e δ
def tight_usable(d b u n L:ℕ):=
 ∃a w m e δ,Contact.Meter b u a w m e δ∧Contact.Gain d L b u a w m e δ ∧
  Contact.Tight d b u n a w m
variable{d b u n i L:ℕ}
theorem Step.tight_sound{x:Step}(h:x.tight_passes d b u n i=true)(hi:i≤L)(hl:L≤x.high):
  tight_usable d b u n L:=by
 simp only[tight_passes,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨⟨hd,he,hb⟩,h₁⟩,h₂⟩,hm⟩:=h
 exact⟨_,_,_,_,_,meter_sound hm,interpolate (end_sound h₁) (end_sound h₂) ⟨hd,he⟩ hi hl,hb⟩
def tight_schedule(d b u n:ℕ):ℕ→ List Step→Bool
 | i,[]=>decide ((b+u)*178295< i)
 | i,x::xs=>x.tight_passes d b u n i && tight_schedule d b u n (x.high+1) xs
theorem tight_schedule_sound{xs:List Step}(h:tight_schedule d b u n i xs=true)
  (hi:i≤L)(hl:L≤(b+u)*178295):tight_usable d b u n L:=by
 induction xs generalizing i with
 | nil=>
  rw[tight_schedule,decide_eq_true_eq] at h
  omega
 | cons x xs ih=>
  rw[tight_schedule,Bool.and_eq_true] at h
  by_cases hx:L≤x.high
  · exact x.tight_sound h.1 hi hx
  exact ih h.2 (by omega)
def tight_gridTest(d b u n:ℕ)(xs:List Step):=
 decide (Tests.Below b u (251+b) (109+u) n) && tight_schedule d b u n (d*b) xs
theorem tight_grid_sound{xs:List Step}(h:tight_gridTest d b u n xs=true):
  Contact.GridCertificate d b u n:=by
 rw[tight_gridTest,Bool.and_eq_true] at h
 exact⟨of_decide_eq_true h.1,fun _ hi hl _ _ _=>Or.inr (Or.inr (tight_schedule_sound h.2 hi hl))⟩
def Step.gridTightPassF18(d b u n i:ℕ)(x:Step):=
 let a:=x.total
 let w:=x.width
 let m:=x.depth
 let e:=x.step
 let j:=x.high
 let δ:=x.toll
 decide (d≤178295∧e*(j+178295-d)+j≤ m*178295∧Contact.Tight d b u n a w m) &&
  endTest d i b u a w m e δ && endTest d j b u a w m e δ && gridMeterF18 b u a w m e δ
theorem Step.gridTightPassF18_eq(d b u n i:ℕ)(x:Step):
 x.gridTightPassF18 d b u n i=x.tight_passes d b u n i:=by
 simp only[Step.gridTightPassF18,Step.tight_passes,gridMeterF18_eq]
def gridTightScheduleF18(d b u n:ℕ):ℕ→ List Step→Bool
 | i,[]=>decide ((b+u)*178295< i)
 | i,x::xs=>x.gridTightPassF18 d b u n i && gridTightScheduleF18 d b u n (x.high+1) xs
theorem gridTightScheduleF18_eq(d b u n i:ℕ)(xs:List Step):
 gridTightScheduleF18 d b u n i xs=tight_schedule d b u n i xs:=by
 induction xs generalizing i with
 | nil=>rfl
 | cons x xs ih=>rw[gridTightScheduleF18,tight_schedule,Step.gridTightPassF18_eq,ih]
def gridTightTestF18(d b u n:ℕ)(xs:List Step):=
 decide (Tests.Below b u (251+b) (109+u) n) && gridTightScheduleF18 d b u n (d*b) xs
theorem gridTightTestF18_eq(d b u n:ℕ)(xs:List Step):
 gridTightTestF18 d b u n xs=tight_gridTest d b u n xs:=by
 simp only[gridTightTestF18,tight_gridTest,gridTightScheduleF18_eq]
theorem tight_grid_sound_fast18{d b u n:ℕ}{xs:List Step}(h:gridTightTestF18 d b u n xs=true):
 Contact.GridCertificate d b u n:=by
 rw[gridTightTestF18_eq] at h
 exact tight_grid_sound h
theorem nc7V:Contact.GridCertificate 132023 15 3 (Raw.primary.price 3):=
 grid_sound_fast18 (xs:=[
  ⟨1497,956,1595,40,2084295,255080170055⟩,
  ⟨1497,956,1599,40,2187421,256704500051⟩,
  ⟨473,330,522,12,2414053,3495343328⟩,
  ⟨473,330,524,12,2640684,3528354168⟩,
  ⟨533,370,609,12,3210012,6626416827⟩]) Kq
theorem nc7W:Contact.GridCertificate 132023 16 3 (Raw.primary.price 3):=
 grid_sound_fast18 (xs:=[
  ⟨1819,1218,2003,47,2494901,690374615676⟩,
  ⟨196,132,213,4,3236797,105901209⟩,
  ⟨533,370,651,12,3388346,7823005300⟩]) Kq
theorem nc7X:Contact.GridCertificate 132023 17 3 (Raw.primary.price 3):=
 grid_sound_fast18 (xs:=[
  ⟨1415,967,1588,35,2519228,287450197414⟩,
  ⟨1415,967,1589,35,2793131,287900852388⟩,
  ⟨174,111,184,3,3566680,61188418⟩]) Kq
theorem nc7Y:Contact.GridCertificate 132023 18 3 (Raw.primary.price 3):=
 grid_sound_fast18 (xs:=[
  ⟨564,377,633,13,2712791,7263618603⟩,
  ⟨564,377,634,13,3048178,7292278828⟩,
  ⟨842,641,949,16,3745014,56849739661⟩]) Kq
theorem nc7Z:Contact.GridCertificate 132023 19 3 (Raw.primary.price 3):=
 grid_sound_fast18 (xs:=[
  ⟨295,194,323,6,3299978,536244130⟩,
  ⟨716,431,776,12,3923348,17515556500⟩]) Kq
theorem nc70:Contact.GridCertificate 132023 20 3 (Raw.primary.price 3):=
 grid_sound_fast18 (xs:=[
  ⟨214,141,233,4,3099052,155313939⟩,
  ⟨214,141,234,4,3556544,156971237⟩,
  ⟨1672,1178,1691,21,4101682,795884521294⟩]) Kq
theorem nc71:Contact.GridCertificate 132023 21 3 (Raw.primary.price 3):=
 grid_sound_fast18 (xs:=[
  ⟨274,191,303,5,3828470,506509378⟩,
  ⟨1564,841,1819,28,4280016,351182928684⟩]) Kq
theorem nc72:Contact.GridCertificate 132023 22 3 (Raw.primary.price 3):=
 grid_sound_fast18 (xs:=[
  ⟨280,192,315,5,4055436,566169923⟩,
  ⟨1587,1200,1633,17,4458350,888627924676⟩]) Kq
theorem nc73:Contact.GridCertificate 132023 23 3 (Raw.primary.price 3):=
 grid_sound_fast18 (xs:=[
  ⟨238,159,267,4,4294413,288005395⟩,
  ⟨1396,1266,1598,22,4636684,794186851248⟩]) Kq
theorem nc74:Contact.GridCertificate 132023 24 3 (Raw.primary.price 3):=
 grid_sound_fast18 (xs:=[
  ⟨248,169,279,4,3876998,369937143⟩,
  ⟨248,169,281,4,4584124,376569906⟩,
  ⟨1509,884,1261,6,4815018,402410633006⟩]) Kq
theorem nc75:Contact.GridCertificate 132023 25 3 (Raw.primary.price 3):=
 grid_sound_fast18 (xs:=[
  ⟨262,184,295,4,4851323,517179522⟩,
  ⟨746,373,660,4,4993352,17174173004⟩]) Kq
theorem nc76:Contact.GridCertificate 132023 26 3 (Raw.primary.price 3):=
 grid_sound_fast18 (xs:=[
  ⟨217,150,238,3,4267235,234195188⟩,
  ⟨217,150,240,3,5100442,239075174⟩,
  ⟨1512,666,1727,21,5171686,225081136362⟩]) Kq
theorem nc77:Contact.GridCertificate 132023 27 3 (Raw.primary.price 3):=
 grid_sound_fast18 (xs:=[
  ⟨223,152,247,3,5304685,265302095⟩,
  ⟨754,369,614,2,5350020,18048186734⟩]) Kq
theorem nc78:Contact.GridCertificate 132023 28 3 (Raw.primary.price 3):=
 grid_sound_fast18 (xs:=[
  ⟨166,112,180,2,5522890,79822875⟩,
  ⟨1129,498,1308,15,5528354,75109463592⟩]) Kq
theorem nc79:Contact.GridCertificate 132023 29 3 (Raw.primary.price 3):=
 grid_sound_fast18 (xs:=[
  ⟨172,116,186,2,5706688,93997154⟩]) Kq
theorem nc8a:Contact.GridCertificate 132023 30 3 (Raw.primary.price 3):=
 grid_sound_fast18 (xs:=[
  ⟨306,204,349,4,5885022,1006410244⟩]) Kq
theorem nc8b:Contact.GridCertificate 132023 31 3 (Raw.primary.price 3):=
 grid_sound_fast18 (xs:=[
  ⟨186,115,198,2,6063356,107916891⟩]) Kq
theorem nc8c:Contact.GridCertificate 132023 32 3 (Raw.primary.price 3):=
 grid_sound_fast18 (xs:=[
  ⟨1364,1016,1690,20,6241690,606975859762⟩]) Kq
theorem nc8d:Contact.GridCertificate 132023 33 3 (Raw.primary.price 3):=
 grid_sound_fast18 (xs:=[
  ⟨571,400,655,7,6420024,15076748367⟩]) Kq
theorem nc8e:Contact.GridCertificate 132023 34 3 (Raw.primary.price 3):=
 grid_sound_fast18 (xs:=[
  ⟨279,180,308,3,6598358,686784145⟩]) Kq
theorem nc8f:Contact.GridCertificate 132023 35 3 (Raw.primary.price 3):=
 grid_sound_fast18 (xs:=[
  ⟨216,146,225,2,6776692,258884885⟩]) Kq
theorem nc8g:Contact.GridCertificate 132023 36 3 (Raw.primary.price 3):=
 grid_sound_fast18 (xs:=[
  ⟨1395,1031,1669,17,6955026,699120239180⟩]) Kq
theorem nc8h:Contact.GridCertificate 132023 37 3 (Raw.primary.price 3):=
 grid_sound_fast18 (xs:=[
  ⟨1311,1005,1582,16,7133360,607686074389⟩]) Kq
theorem nc8i:Contact.GridCertificate 132023 38 3 (Raw.primary.price 3):=
 grid_sound_fast18 (xs:=[
  ⟨201,144,233,2,7311694,276843604⟩]) Kq
theorem nc8j:Contact.GridCertificate 132023 39 3 (Raw.primary.price 3):=
 grid_sound_fast18 (xs:=[
  ⟨409,293,458,4,7490028,4668430828⟩]) Kq
theorem nc8k:Contact.GridCertificate 132023 40 3 (Raw.primary.price 3):=
 grid_sound_fast18 (xs:=[
  ⟨1114,808,1323,12,7668362,296305526895⟩]) Kq
theorem nc8l:Contact.GridCertificate 132023 41 3 (Raw.primary.price 3):=
 grid_sound_fast18 (xs:=[
  ⟨357,251,377,3,7846696,2496092042⟩]) Kq
theorem nc8m:Contact.GridCertificate 132023 42 3 (Raw.primary.price 3):=
 grid_sound_fast18 (xs:=[
  ⟨488,354,571,5,8025030,10677164036⟩]) Kq
theorem nc8n:Contact.GridCertificate 132023 43 3 (Raw.primary.price 3):=
 grid_sound_fast18 (xs:=[
  ⟨355,250,384,3,8203364,2595834377⟩]) Kq
theorem nc8o:Contact.GridCertificate 132023 44 3 (Raw.primary.price 3):=
 grid_sound_fast18 (xs:=[
  ⟨255,169,271,2,8381698,585422971⟩]) Kq
theorem nc8p:Contact.GridCertificate 132023 45 3 (Raw.primary.price 3):=
 grid_sound_fast18 (xs:=[
  ⟨465,325,526,4,8560032,8480773636⟩]) Kq
theorem nc8q:Contact.GridCertificate 132023 18 4 (Raw.primary.price 4):=
 grid_sound_fast18 (xs:=[
  ⟨1649,1024,1754,36,2517431,437783174106⟩,
  ⟨1649,1024,1756,36,2657459,439044240251⟩,
  ⟨420,275,449,8,2962931,2277480065⟩,
  ⟨420,275,451,8,3268402,2302675783⟩,
  ⟨543,370,618,10,3923348,8340850126⟩]) Kq
theorem nc8r:Contact.GridCertificate 132023 19 4 (Raw.primary.price 4):=
 grid_sound_fast18 (xs:=[
  ⟨1331,880,1449,28,2989874,232482152085⟩,
  ⟨199,131,207,3,3462986,124347459⟩,
  ⟨199,131,208,3,3936098,125822892⟩,
  ⟨538,417,616,8,4101682,12722985867⟩]) Kq
theorem nc8s:Contact.GridCertificate 132023 20 4 (Raw.primary.price 4):=
 grid_sound_fast18 (xs:=[
  ⟨857,573,937,17,3253767,43144682326⟩,
  ⟨96,59,93,1,4280016,5690440⟩]) Kq
theorem nc8t:Contact.GridCertificate 132023 21 4 (Raw.primary.price 4):=
 grid_sound_fast18 (xs:=[
  ⟨736,496,816,14,3178841,25505051099⟩,
  ⟨736,496,818,14,3584044,25661707737⟩,
  ⟨1600,1196,1835,27,4458350,860379795424⟩]) Kq
theorem nc8u:Contact.GridCertificate 132023 22 4 (Raw.primary.price 4):=
 grid_sound_fast18 (xs:=[
  ⟨397,264,437,7,3808723,2153929051⟩,
  ⟨180,103,178,2,4636684,65734399⟩]) Kq
theorem nc8v:Contact.GridCertificate 132023 23 4 (Raw.primary.price 4):=
 grid_sound_fast18 (xs:=[
  ⟨404,276,453,7,4063129,2609476541⟩,
  ⟨832,520,936,12,4815018,45090744730⟩]) Kq
theorem nc8w:Contact.GridCertificate 132023 24 4 (Raw.primary.price 4):=
 grid_sound_fast18 (xs:=[
  ⟨419,295,474,7,4334674,3401277172⟩,
  ⟨650,377,715,9,4993352,13786566088⟩]) Kq
theorem nc8x:Contact.GridCertificate 132023 25 4 (Raw.primary.price 4):=
 grid_sound_fast18 (xs:=[
  ⟨451,303,502,7,3946307,4174435089⟩,
  ⟨451,303,504,7,4590665,4216100563⟩,
  ⟨1442,783,1666,21,5171686,316439611601⟩]) Kq
theorem nc8y:Contact.GridCertificate 132023 26 4 (Raw.primary.price 4):=
 grid_sound_fast18 (xs:=[
  ⟨344,229,381,5,4809862,1422100874⟩,
  ⟨700,358,744,8,5350020,14880893229⟩]) Kq
theorem nc8z:Contact.GridCertificate 132023 27 4 (Raw.primary.price 4):=
 grid_sound_fast18 (xs:=[
  ⟨396,287,457,6,5047734,3286813321⟩,
  ⟨1477,817,1466,13,5528354,369547594842⟩]) Kq
theorem nc8A:Contact.GridCertificate 132023 28 4 (Raw.primary.price 4):=
 grid_sound_fast18 (xs:=[
  ⟨365,245,409,5,4509556,1986008526⟩,
  ⟨365,245,410,5,5320929,1998074652⟩,
  ⟨1500,1022,1203,3,5706688,678381399375⟩]) Kq
theorem nc8B:Contact.GridCertificate 132023 29 4 (Raw.primary.price 4):=
 grid_sound_fast18 (xs:=[
  ⟨305,206,343,4,5565522,1015449752⟩,
  ⟨782,383,764,6,5885022,22897931948⟩]) Kq
theorem nc8C:Contact.GridCertificate 132023 30 4 (Raw.primary.price 4):=
 grid_sound_fast18 (xs:=[
  ⟨250,180,277,3,5803929,538244592⟩,
  ⟨727,346,728,6,6063356,16220524789⟩]) Kq
theorem nc8D:Contact.GridCertificate 132023 31 4 (Raw.primary.price 4):=
 grid_sound_fast18 (xs:=[
  ⟨191,122,203,2,6054789,134874634⟩,
  ⟨1555,684,1664,15,6241690,301238300029⟩]) Kq
theorem nc8E:Contact.GridCertificate 132023 32 4 (Raw.primary.price 4):=
 grid_sound_fast18 (xs:=[
  ⟨194,127,208,2,5281653,157304285⟩,
  ⟨194,127,210,2,6336810,161065798⟩,
  ⟨171,91,166,1,6420024,64729374⟩]) Kq
theorem nc8F:Contact.GridCertificate 132023 33 4 (Raw.primary.price 4):=
 grid_sound_fast18 (xs:=[
  ⟨203,133,217,2,6571814,194433821⟩,
  ⟨833,358,920,8,6598358,25056201766⟩]) Kq
theorem nc8G:Contact.GridCertificate 132023 34 4 (Raw.primary.price 4):=
 grid_sound_fast18 (xs:=[
  ⟨210,138,224,2,6776692,229305024⟩]) Kq
theorem nc8H:Contact.GridCertificate 132023 35 4 (Raw.primary.price 4):=
 grid_sound_fast18 (xs:=[
  ⟨364,262,415,4,6955026,2863143375⟩]) Kq
theorem nc8I:Contact.GridCertificate 132023 36 4 (Raw.primary.price 4):=
 grid_sound_fast18 (xs:=[
  ⟨381,257,429,4,7133360,2977921188⟩]) Kq
theorem nc8J:Contact.GridCertificate 132023 37 4 (Raw.primary.price 4):=
 grid_sound_fast18 (xs:=[
  ⟨449,323,530,5,7311694,7268551016⟩]) Kq
theorem nc8K:Contact.GridCertificate 132023 38 4 (Raw.primary.price 4):=
 grid_sound_fast18 (xs:=[
  ⟨463,322,540,5,7490028,7569312705⟩]) Kq
theorem nc8L:Contact.GridCertificate 132023 39 4 (Raw.primary.price 4):=
 grid_sound_fast18 (xs:=[
  ⟨402,278,461,4,7668362,4293594610⟩]) Kq
theorem nc8M:Contact.GridCertificate 132023 40 4 (Raw.primary.price 4):=
 grid_sound_fast18 (xs:=[
  ⟨617,437,697,6,7846696,25326222216⟩]) Kq
theorem nc8N:Contact.GridCertificate 132023 41 4 (Raw.primary.price 4):=
 grid_sound_fast18 (xs:=[
  ⟨634,451,718,6,8025030,29395358562⟩]) Kq
theorem nc8O:Contact.GridCertificate 132023 42 4 (Raw.primary.price 4):=
 grid_sound_fast18 (xs:=[
  ⟨321,245,376,3,8203364,2401724704⟩]) Kq
theorem nh9u:Contact.GridCertificate 132023 21 5 (Raw.primary.price 5):=
 grid_sound_fast18 (xs:=[
  ⟨1521,946,1616,28,2968407,379840694744⟩,
  ⟨1521,946,1620,28,3163177,382209799237⟩,
  ⟨275,180,286,4,3569692,486437284⟩,
  ⟨275,180,287,4,3976206,490616079⟩,
  ⟨538,372,614,8,4636684,10211372826⟩]) Kq
theorem nh9v:Contact.GridCertificate 132023 22 5 (Raw.primary.price 5):=
 grid_sound_fast18 (xs:=[
  ⟨1860,1181,2013,33,3200350,957757712133⟩,
  ⟨1860,1181,2016,33,3494984,961334625763⟩,
  ⟨169,110,172,2,4597923,71708496⟩,
  ⟨543,421,628,7,4815018,15651673257⟩]) Kq
theorem nh9w:Contact.GridCertificate 132023 23 5 (Raw.primary.price 5):=
 grid_sound_fast18 (xs:=[
  ⟨892,571,969,15,3411130,53756366219⟩,
  ⟨892,571,971,15,3784466,54034305556⟩,
  ⟨180,118,183,2,4993352,98071108⟩]) Kq
theorem nh9x:Contact.GridCertificate 132023 24 5 (Raw.primary.price 5):=
 grid_sound_fast18 (xs:=[
  ⟨576,369,621,9,3612910,9606147854⟩,
  ⟨576,369,623,9,4055948,9683411530⟩,
  ⟨667,467,744,9,5171686,25508894823⟩]) Kq
theorem nh9y:Contact.GridCertificate 132023 25 5 (Raw.primary.price 5):=
 grid_sound_fast18 (xs:=[
  ⟨475,303,511,7,4296837,4541167730⟩,
  ⟨637,388,696,8,5350020,15593787927⟩]) Kq
theorem nh9z:Contact.GridCertificate 132023 26 5 (Raw.primary.price 5):=
 grid_sound_fast18 (xs:=[
  ⟨359,238,386,5,4021710,1661604815⟩,
  ⟨359,238,388,5,4609392,1683031164⟩,
  ⟨1222,756,1362,15,5528354,237974782249⟩]) Kq
theorem nh9A:Contact.GridCertificate 132023 27 5 (Raw.primary.price 5):=
 grid_sound_fast18 (xs:=[
  ⟨308,201,328,4,4215077,884576687⟩,
  ⟨308,201,330,4,4864048,898016795⟩,
  ⟨1128,625,1264,14,5706688,135292852116⟩]) Kq
theorem nh9B:Contact.GridCertificate 132023 28 5 (Raw.primary.price 5):=
 grid_sound_fast18 (xs:=[
  ⟨626,442,711,9,5092770,20314481152⟩,
  ⟨720,368,785,8,5885022,18768909495⟩]) Kq
theorem nh9C:Contact.GridCertificate 132023 29 5 (Raw.primary.price 5):=
 grid_sound_fast18 (xs:=[
  ⟨862,611,982,12,5332420,76689886675⟩,
  ⟨727,387,718,6,6063356,20999837686⟩]) Kq
theorem nh9D:Contact.GridCertificate 132023 30 5 (Raw.primary.price 5):=
 grid_sound_fast18 (xs:=[
  ⟨681,481,772,9,4792338,30290426801⟩,
  ⟨681,481,774,9,5622337,30485601356⟩,
  ⟨1532,831,1759,18,6241690,489046166578⟩]) Kq
theorem nh9E:Contact.GridCertificate 132023 31 5 (Raw.primary.price 5):=
 grid_sound_fast18 (xs:=[
  ⟨269,174,290,3,4979708,574932677⟩,
  ⟨269,174,291,3,5864998,579877002⟩,
  ⟨539,312,561,5,6420024,7910728785⟩]) Kq
theorem nh9F:Contact.GridCertificate 132023 32 5 (Raw.primary.price 5):=
 grid_sound_fast18 (xs:=[
  ⟨202,128,212,2,5166188,172076111⟩,
  ⟨202,128,213,2,6105881,174097766⟩,
  ⟨572,270,599,5,6598358,6688539049⟩]) Kq
theorem nh9G:Contact.GridCertificate 132023 33 5 (Raw.primary.price 5):=
 grid_sound_fast18 (xs:=[
  ⟨280,192,308,3,6369774,837455708⟩,
  ⟨1199,764,1165,7,6776692,288214535226⟩]) Kq
theorem nh9H:Contact.GridCertificate 132023 34 5 (Raw.primary.price 5):=
 grid_sound_fast18 (xs:=[
  ⟨291,189,317,3,6535084,869305039⟩,
  ⟨1139,763,1012,4,6955026,269446182931⟩]) Kq
theorem nh9I:Contact.GridCertificate 132023 35 5 (Raw.primary.price 5):=
 grid_sound_fast18 (xs:=[
  ⟨298,199,327,3,6868223,1057659873⟩,
  ⟨664,397,719,6,7133360,22397236348⟩]) Kq
theorem nh9J:Contact.GridCertificate 132023 36 5 (Raw.primary.price 5):=
 grid_sound_fast18 (xs:=[
  ⟨698,521,818,8,5916640,46347188602⟩,
  ⟨698,521,820,8,7078472,46625753487⟩,
  ⟨765,477,617,1,7311694,47922838652⟩]) Kq
theorem nh9K:Contact.GridCertificate 132023 37 5 (Raw.primary.price 5):=
 grid_sound_fast18 (xs:=[
  ⟨230,148,245,2,6115862,345216120⟩,
  ⟨230,148,246,2,7344839,348722341⟩,
  ⟨1522,1086,1207,3,7490028,972497046093⟩]) Kq
theorem nh9L:Contact.GridCertificate 132023 38 5 (Raw.primary.price 5):=
 grid_sound_fast18 (xs:=[
  ⟨237,155,252,2,7562252,412061851⟩,
  ⟨534,354,601,4,7668362,14848331076⟩]) Kq
theorem nh9M:Contact.GridCertificate 132023 39 5 (Raw.primary.price 5):=
 grid_sound_fast18 (xs:=[
  ⟨244,158,259,2,7800912,461531868⟩,
  ⟨534,354,598,4,7846696,14710191463⟩]) Kq
theorem nh9N:Contact.GridCertificate 132023 40 5 (Raw.primary.price 5):=
 grid_sound_fast18 (xs:=[
  ⟨421,305,481,4,8025030,6054540872⟩]) Kq
theorem nh9O:Contact.GridCertificate 132023 23 6 (Raw.primary.price 6):=
 grid_sound_fast18 (xs:=[
  ⟨1902,1145,1955,30,3174592,933683025507⟩,
  ⟨1897,1143,1958,30,3311391,933716587813⟩,
  ⟨1116,717,1191,17,3631574,142520236078⟩,
  ⟨1116,717,1193,17,3951757,143113418859⟩,
  ⟨278,184,283,3,5171686,624605129⟩]) Kq
theorem nh9P:Contact.GridCertificate 132023 24 6 (Raw.primary.price 6):=
 grid_sound_fast18 (xs:=[
  ⟨1050,646,1099,16,3430118,96872579216⟩,
  ⟨1050,646,1102,16,3690364,97532257393⟩,
  ⟨261,166,264,3,4216471,417966180⟩,
  ⟨261,166,266,3,4742577,425766415⟩,
  ⟨247,139,237,2,5350020,280412856⟩]) Kq
theorem nh9Q:Contact.GridCertificate 132023 25 6 (Raw.primary.price 6):=
 grid_sound_fast18 (xs:=[
  ⟨822,514,868,12,3661178,39552242069⟩,
  ⟨822,514,871,12,4020406,39892855375⟩,
  ⟨267,179,280,3,5362530,571774614⟩,
  ⟨1127,758,1325,14,5528354,240796236011⟩]) Kq
theorem nh9R:Contact.GridCertificate 132023 26 6 (Raw.primary.price 6):=
 grid_sound_fast18 (xs:=[
  ⟨702,455,751,10,3867309,23862280657⟩,
  ⟨702,455,753,10,4300590,24020465999⟩,
  ⟨125,77,122,1,5706688,21214406⟩]) Kq
theorem nh9S:Contact.GridCertificate 132023 27 6 (Raw.primary.price 6):=
 grid_sound_fast18 (xs:=[
  ⟨966,641,1064,14,4067050,96586965740⟩,
  ⟨966,641,1066,14,4567995,97037479441⟩,
  ⟨443,307,482,5,5885022,5284553575⟩]) Kq
theorem nh9T:Contact.GridCertificate 132023 28 6 (Raw.primary.price 6):=
 grid_sound_fast18 (xs:=[
  ⟨453,298,491,6,4267647,4589882283⟩,
  ⟨453,298,493,6,4837111,4636256717⟩,
  ⟨510,347,571,6,6063356,9368524657⟩]) Kq
theorem nh9U:Contact.GridCertificate 132023 29 6 (Raw.primary.price 6):=
 grid_sound_fast18 (xs:=[
  ⟨401,261,433,5,4470673,2827543214⟩,
  ⟨401,261,434,5,5111084,2843812267⟩,
  ⟨165,87,148,1,6241690,45585851⟩]) Kq
theorem nh9V:Contact.GridCertificate 132023 30 6 (Raw.primary.price 6):=
 grid_sound_fast18 (xs:=[
  ⟨569,395,618,7,4659489,13777172179⟩,
  ⟨569,395,620,7,5356638,13888088962⟩,
  ⟨162,81,149,1,6420024,39458853⟩]) Kq
theorem nh9W:Contact.GridCertificate 132023 31 6 (Raw.primary.price 6):=
 grid_sound_fast18 (xs:=[
  ⟨426,284,464,5,4881625,4067746861⟩,
  ⟨426,284,466,5,5668833,4111357462⟩,
  ⟨368,225,371,3,6598358,1964823310⟩]) Kq
theorem nh9X:Contact.GridCertificate 132023 32 6 (Raw.primary.price 6):=
 grid_sound_fast18 (xs:=[
  ⟨356,237,388,4,5073149,2022224214⟩,
  ⟨356,237,390,4,5919802,2048228069⟩,
  ⟨562,291,592,5,6776692,7943598969⟩]) Kq
theorem nh9Y:Contact.GridCertificate 132023 33 6 (Raw.primary.price 6):=
 grid_sound_fast18 (xs:=[
  ⟨527,358,585,6,6147103,10782736590⟩,
  ⟨381,180,387,3,6955026,1316932726⟩]) Kq
theorem nh9Z:Contact.GridCertificate 132023 34 6 (Raw.primary.price 6):=
 grid_sound_fast18 (xs:=[
  ⟨386,251,417,4,5445640,2761302334⟩,
  ⟨386,251,419,4,6400629,2794212391⟩,
  ⟨1000,510,1093,9,7133360,85807766920⟩]) Kq
theorem nh90:Contact.GridCertificate 132023 35 6 (Raw.primary.price 6):=
 grid_sound_fast18 (xs:=[
  ⟨310,210,332,3,6600166,1271534883⟩,
  ⟨492,327,473,3,7311694,8523631562⟩]) Kq
theorem nh91:Contact.GridCertificate 132023 36 6 (Raw.primary.price 6):=
 grid_sound_fast18 (xs:=[
  ⟨316,206,340,3,5837714,1293783217⟩,
  ⟨316,206,342,3,6920620,1312703169⟩,
  ⟨1639,772,1825,15,7490028,538873920739⟩]) Kq
theorem nh92:Contact.GridCertificate 132023 37 6 (Raw.primary.price 6):=
 grid_sound_fast18 (xs:=[
  ⟨319,209,348,3,7144815,1418457376⟩,
  ⟨1430,712,1598,13,7668362,359523548017⟩]) Kq
theorem nh93:Contact.GridCertificate 132023 38 6 (Raw.primary.price 6):=
 grid_sound_fast18 (xs:=[
  ⟨329,214,358,3,7369913,1608103933⟩,
  ⟨755,405,823,6,7846696,33858399638⟩]) Kq
theorem nh95:Contact.GridCertificate 132023 26 7 (Raw.primary.price 7):=
 grid_sound_fast18 (xs:=[
  ⟨1454,831,1505,20,3653284,332326530706⟩,
  ⟨1454,831,1507,20,3872541,333423935054⟩,
  ⟨422,264,438,5,4339830,3073557338⟩,
  ⟨422,264,440,5,4807119,3108343113⟩,
  ⟨205,133,215,2,5885022,202061306⟩]) Kq
theorem nh96:Contact.GridCertificate 132023 27 7 (Raw.primary.price 7):=
 grid_sound_fast18 (xs:=[
  ⟨1049,634,1100,14,3898962,106606005111⟩,
  ⟨1049,634,1102,14,4231818,107091962914⟩,
  ⟨215,136,215,2,5543152,213342903⟩,
  ⟨323,168,340,3,6063356,836425883⟩]) Kq
theorem nh97:Contact.GridCertificate 132023 28 7 (Raw.primary.price 7):=
 grid_sound_fast18 (xs:=[
  ⟨1286,791,1372,17,4504671,264064742632⟩,
  ⟨218,140,223,2,5293701,249178945⟩,
  ⟨218,140,225,2,6082730,254681628⟩,
  ⟨118,68,85,0,6241690,14895996⟩]) Kq
theorem nh98:Contact.GridCertificate 132023 29 7 (Raw.primary.price 7):=
 grid_sound_fast18 (xs:=[
  ⟨649,397,687,8,4319712,17126663826⟩,
  ⟨649,397,689,8,4809162,17250601344⟩,
  ⟨400,275,428,4,6420024,3681520695⟩]) Kq
theorem nh99:Contact.GridCertificate 132023 30 7 (Raw.primary.price 7):=
 grid_sound_fast18 (xs:=[
  ⟨665,406,710,8,4509731,19554984410⟩,
  ⟨665,406,711,8,5057123,19623393188⟩,
  ⟨153,83,147,1,6598358,40941794⟩]) Kq
theorem nia0:Contact.GridCertificate 132023 31 7 (Raw.primary.price 7):=
 grid_sound_fast18 (xs:=[
  ⟨917,585,995,11,5343055,82104165191⟩,
  ⟨1035,718,1173,11,6776692,194901686095⟩]) Kq
theorem nia1:Contact.GridCertificate 132023 32 7 (Raw.primary.price 7):=
 grid_sound_fast18 (xs:=[
  ⟨677,452,744,8,5596064,27915332689⟩,
  ⟨1029,616,1131,10,6955026,136137126793⟩]) Kq
theorem nia2:Contact.GridCertificate 132023 33 7 (Raw.primary.price 7):=
 grid_sound_fast18 (xs:=[
  ⟨468,300,502,5,5875091,5778983569⟩,
  ⟨358,212,374,3,7133360,1792143913⟩]) Kq
theorem nia3:Contact.GridCertificate 132023 34 7 (Raw.primary.price 7):=
 grid_sound_fast18 (xs:=[
  ⟨716,481,794,8,6136708,37805160431⟩,
  ⟨342,191,372,3,7311694,1398090772⟩]) Kq
theorem nia4:Contact.GridCertificate 132023 35 7 (Raw.primary.price 7):=
 grid_sound_fast18 (xs:=[
  ⟨318,197,335,3,6362602,1155152633⟩,
  ⟨693,412,696,5,7490028,27070352424⟩]) Kq
theorem nia5:Contact.GridCertificate 132023 36 7 (Raw.primary.price 7):=
 grid_sound_fast18 (xs:=[
  ⟨329,207,346,3,6624046,1400169702⟩,
  ⟨689,369,764,6,7668362,23228930959⟩]) Kq
theorem nia6:Contact.GridCertificate 132023 28 8 (Raw.primary.price 8):=
 tight_grid_sound_fast18 (xs:=[
  ⟨1964,1136,1995,24,4055510,1224930335367⟩,
  ⟨788,457,813,9,4734625,34035652948⟩,
  ⟨713,463,742,7,5976724,32867440663⟩,
  ⟨2231,1115,2195,16,6420024,1985867807724⟩]) Kq
theorem nia7:Contact.GridCertificate 132023 29 8 (Raw.primary.price 8):=
 grid_sound_fast18 (xs:=[
  ⟨1014,576,1040,12,4129547,86633212565⟩,
  ⟨1014,576,1043,12,4428833,87256194279⟩,
  ⟨234,141,230,2,5640830,281266698⟩,
  ⟨767,416,811,7,6598358,32557255155⟩]) Kq
theorem nia8:Contact.GridCertificate 132023 30 8 (Raw.primary.price 8):=
 grid_sound_fast18 (xs:=[
  ⟨795,460,817,9,4350569,35010300210⟩,
  ⟨795,460,820,9,4738798,35330397331⟩,
  ⟨241,150,242,2,6284854,366053688⟩,
  ⟨305,222,271,1,6776692,1621473183⟩]) Kq
theorem nia9:Contact.GridCertificate 132023 31 8 (Raw.primary.price 8):=
 grid_sound_fast18 (xs:=[
  ⟨634,377,658,7,4562974,15536351506⟩,
  ⟨634,377,660,7,5031530,15654166426⟩,
  ⟨251,162,255,2,5949832,495068714⟩,
  ⟨251,162,256,2,6868134,499828345⟩,
  ⟨705,560,643,3,6955026,59411069134⟩]) Kq
theorem nib0:Contact.GridCertificate 132023 32 8 (Raw.primary.price 8):=
 grid_sound_fast18 (xs:=[
  ⟨659,391,684,7,4761331,18551186500⟩,
  ⟨659,391,686,7,5296166,18686086673⟩,
  ⟨362,242,377,3,7133360,2506423795⟩]) Kq
theorem nib1:Contact.GridCertificate 132023 33 8 (Raw.primary.price 8):=
 grid_sound_fast18 (xs:=[
  ⟨483,302,507,5,4983563,6191051336⟩,
  ⟨483,302,508,5,5608553,6221485911⟩,
  ⟨357,253,378,3,7311694,2783087827⟩]) Kq
theorem nib2:Contact.GridCertificate 132023 30 9 (Raw.primary.price 9):=
 tight_grid_sound_fast18 (xs:=[
  ⟨1521,831,1536,17,4176992,421414807031⟩,
  ⟨1521,831,1542,17,4391644,425508811189⟩,
  ⟨602,360,612,6,4830902,13327389330⟩,
  ⟨602,360,614,6,5270160,13435544090⟩,
  ⟨278,181,274,2,6955026,775761025⟩]) Kq
theorem nh9o:Contact.GridCertificate 132023 4 12 (Raw.primary.price 12):=
 tight_grid_sound_fast18 (xs:=[
  ⟨1869,654,1483,18,1029158,274061550952⟩,
  ⟨3101,1085,2515,29,1370831,2209637270729⟩,
  ⟨1246,436,1017,11,1545823,58726280046⟩,
  ⟨3004,1140,2494,29,1677043,2359322806609⟩,
  ⟨1809,687,1511,17,1811187,316333328749⟩,
  ⟨2412,916,2036,23,1931147,1024806953909⟩,
  ⟨3004,1140,2543,28,2033249,2501397361782⟩,
  ⟨3004,1140,2560,28,2129490,2542802826324⟩,
  ⟨3004,1140,2574,28,2208226,2577148595817⟩,
  ⟨2412,916,2069,22,2271549,1080949509097⟩,
  ⟨2336,957,2034,23,2323284,1106468511779⟩,
  ⟨2911,1192,2533,28,2388781,2689743652405⟩,
  ⟨2911,1192,2544,28,2462070,2718587909323⟩,
  ⟨2913,1191,2558,28,2538040,2751214878726⟩,
  ⟨2911,1192,2567,28,2574242,2779352869821⟩,
  ⟨2911,1192,2575,28,2610443,2800630484109⟩,
  ⟨2911,1192,2564,27,2678960,2811193286442⟩,
  ⟨2911,1192,2571,27,2733245,2830084425979⟩,
  ⟨2911,1192,2584,27,2824397,2865318637292⟩,
  ⟨3103,1085,2318,1,2853344,2748849475672⟩]) Kq
theorem nh9p:Contact.GridCertificate 132023 5 12 (Raw.primary.price 12):=
 tight_grid_sound_fast18 (xs:=[
  ⟨2712,954,2196,26,1295050,1292602203130⟩,
  ⟨1934,689,1586,18,1425616,353627207402⟩,
  ⟨1934,689,1590,18,1556181,355833144427⟩,
  ⟨2653,942,2194,24,1646287,1282815250259⟩,
  ⟨2653,942,2198,24,1736393,1288585542355⟩,
  ⟨2721,999,2276,25,1813048,1544398675138⟩,
  ⟨2721,999,2280,25,1889703,1551100255868⟩,
  ⟨1718,658,1452,16,1948641,269617615689⟩,
  ⟨1718,658,1454,16,2007578,270532873057⟩,
  ⟨2507,986,2141,24,2063524,1311061110439⟩,
  ⟨2507,986,2144,24,2119469,1315596707781⟩,
  ⟨2923,1116,2501,27,2173759,2334325307887⟩,
  ⟨2923,1116,2504,27,2228048,2341227963815⟩,
  ⟨2193,848,1883,20,2274495,765165579788⟩,
  ⟨2193,848,1887,20,2320942,769162701333⟩,
  ⟨2053,807,1778,19,2368630,615386954338⟩,
  ⟨2053,807,1781,19,2416318,617942189401⟩,
  ⟨2384,941,2074,22,2460396,1143553792634⟩,
  ⟨2384,941,2078,22,2504474,1148974380573⟩,
  ⟨2237,909,1963,21,2552802,950011713722⟩,
  ⟨2237,909,1966,21,2601130,953587714544⟩,
  ⟨2660,1131,2363,26,2644585,2104385339003⟩,
  ⟨2660,1131,2366,26,2688039,2110954560459⟩,
  ⟨2528,1007,2230,23,2733511,1531395295714⟩,
  ⟨2528,1007,2234,23,2778983,1538146990689⟩,
  ⟨2660,1122,2374,25,2836394,2130126786275⟩,
  ⟨2660,1122,2377,25,2893804,2136716843581⟩,
  ⟨2171,951,1962,21,2955714,1033389970201⟩,
  ⟨2171,951,1964,21,3017624,1035977377830⟩,
  ⟨1080,582,876,4,3031678,95766001443⟩]) Kq
theorem nh9q:Contact.GridCertificate 132023 6 12 (Raw.primary.price 12):=
 tight_grid_sound_fast18 (xs:=[
  ⟨1659,601,1355,16,1390759,193485547510⟩,
  ⟨2125,776,1755,20,1522533,546790616396⟩,
  ⟨2125,776,1758,20,1654307,549102959960⟩,
  ⟨2278,834,1898,21,1734727,745785816660⟩,
  ⟨2278,834,1901,21,1815146,748695172995⟩,
  ⟨2263,843,1904,21,1883278,766223423068⟩,
  ⟨2263,843,1907,21,1951409,769204185989⟩,
  ⟨1925,739,1634,18,2013310,431454968940⟩,
  ⟨1925,739,1637,18,2075210,433408299462⟩,
  ⟨2449,979,2106,24,2117100,1241605087540⟩,
  ⟨2449,979,2109,24,2158989,1245962261937⟩,
  ⟨2442,957,2100,23,2210810,1198863911708⟩,
  ⟨2442,957,2103,23,2262631,1203090366499⟩,
  ⟨2626,1058,2274,25,2309105,1712254914629⟩,
  ⟨2626,1058,2278,25,2355579,1719668832291⟩,
  ⟨1954,767,1693,18,2395535,504740928025⟩,
  ⟨1954,767,1695,18,2415513,506209410936⟩,
  ⟨1954,767,1698,18,2435491,508415935715⟩,
  ⟨2529,1030,2212,24,2478419,1542058093720⟩,
  ⟨2529,1030,2216,24,2521346,1548917865386⟩,
  ⟨2246,910,1971,21,2564770,961754909675⟩,
  ⟨2246,910,1974,21,2608193,965359921761⟩,
  ⟨2752,1137,2431,26,2654397,2282652896406⟩,
  ⟨2752,1137,2435,26,2700601,2291876961308⟩,
  ⟨2306,922,2036,21,2740438,1068765379032⟩,
  ⟨2306,922,2040,21,2780275,1073928320369⟩,
  ⟨2725,1119,2420,25,2830402,2223432903336⟩,
  ⟨2725,1119,2424,25,2880529,2232477747235⟩,
  ⟨2063,908,1863,20,2936236,847547687419⟩,
  ⟨2063,908,1866,20,2991942,850887883763⟩,
  ⟨1997,881,1810,19,3059285,760216620949⟩,
  ⟨1997,881,1812,19,3126627,762269029880⟩,
  ⟨1721,757,1544,15,3210012,421727632632⟩]) Kq
theorem nh9r:Contact.GridCertificate 132023 7 12 (Raw.primary.price 12):=
 tight_grid_sound_fast18 (xs:=[
  ⟨1811,724,1475,19,1243848,317595594288⟩,
  ⟨1873,692,1522,18,1377884,321665336052⟩,
  ⟨1873,692,1536,18,1498358,329055171301⟩,
  ⟨2450,906,2019,23,1612420,984510892248⟩,
  ⟨2450,906,2035,23,1727305,1003907243299⟩,
  ⟨2450,906,2050,23,1825981,1022290330957⟩,
  ⟨1873,692,1569,17,1905929,351986114160⟩,
  ⟨1873,692,1577,17,1976504,356421681532⟩,
  ⟨2873,1062,2427,26,2046440,2001495848258⟩,
  ⟨2873,1062,2437,26,2109866,2021846368725⟩,
  ⟨2776,1109,2388,27,2172610,2056536376052⟩,
  ⟨2776,1109,2397,27,2202387,2075700719849⟩,
  ⟨2776,1109,2397,27,2217275,2075700719849⟩,
  ⟨2777,1109,2405,27,2232163,2092831439696⟩,
  ⟨2776,1107,2392,26,2281180,2085453039324⟩,
  ⟨2776,1109,2398,26,2308273,2105564824752⟩,
  ⟨2776,1109,2399,26,2327766,2107729984540⟩,
  ⟨2776,1109,2403,26,2363185,2116401306471⟩,
  ⟨2776,1109,2411,26,2417134,2133795047020⟩,
  ⟨2776,1109,2419,26,2474250,2151256541045⟩,
  ⟨2775,1109,2426,26,2521757,2166567253420⟩,
  ⟨2776,1109,2432,26,2544458,2179774787377⟩,
  ⟨2776,1109,2432,26,2555809,2179774787377⟩,
  ⟨2777,1109,2441,26,2567159,2199647142208⟩,
  ⟨2776,1109,2439,26,2588815,2195203661175⟩,
  ⟨2776,1109,2440,26,2599643,2197411925180⟩,
  ⟨2765,1115,2433,26,2605057,2204053392710⟩,
  ⟨2765,1115,2433,26,2610471,2204053392710⟩,
  ⟨2776,1109,2445,26,2627848,2208468705007⟩,
  ⟨2776,1109,2446,26,2632193,2210683146230⟩,
  ⟨2765,1115,2439,26,2636537,2217396758874⟩,
  ⟨2765,1115,2439,26,2640881,2217396758874⟩,
  ⟨2765,1115,2439,26,2645225,2217396758874⟩,
  ⟨2775,1110,2449,26,2651706,2221083095766⟩,
  ⟨2775,1110,2450,26,2654946,2223305019901⟩,
  ⟨2765,1115,2444,26,2658186,2228544555043⟩,
  ⟨2765,1115,2444,26,2661426,2228544555043⟩,
  ⟨2765,1115,2444,26,2664666,2228544555043⟩,
  ⟨2765,1115,2444,26,2667906,2228544555043⟩,
  ⟨2765,1115,2444,26,2671146,2228544555043⟩,
  ⟨2685,1153,2386,26,2701317,2237263532956⟩,
  ⟨2685,1153,2393,26,2750511,2253466687399⟩,
  ⟨2685,1153,2400,26,2802995,2269722388629⟩,
  ⟨2290,984,2053,22,2866235,1213159022142⟩,
  ⟨2290,984,2061,22,2929989,1224782237377⟩,
  ⟨2685,1153,2410,25,2991863,2332219643581⟩,
  ⟨2685,1153,2420,25,3077924,2356078374943⟩,
  ⟨2290,984,2070,21,3179603,1263379859759⟩,
  ⟨1751,752,1593,16,3301925,437169397114⟩,
  ⟨2685,1153,2400,22,3388346,2444676421789⟩]) Kq
theorem nh94:Contact.GridCertificate 132023 25 7 66000000000000000:=
 grid_sound_fast18 (xs:=[
  ⟨6435,3538,6578,92,3466350,111879556991141⟩,
  ⟨4195,2306,4194,55,3533657,20203260020039⟩,
  ⟨4195,2306,4215,55,3612964,20457681723863⟩,
  ⟨4195,2306,4219,54,3704012,20762230790216⟩,
  ⟨4195,2306,4226,53,3806629,21121034187158⟩,
  ⟨4195,2306,4236,52,3925183,21529489996450⟩,
  ⟨4195,2306,4271,52,4056937,21975746006859⟩,
  ⟨4195,2306,4260,50,4190846,22446822295800⟩,
  ⟨4195,2306,4275,49,4342290,22975700086971⟩,
  ⟨4195,2306,4268,47,4510800,23585101361205⟩,
  ⟨4195,2306,4313,47,4696844,24209835469387⟩,
  ⟨4195,2306,4363,47,4899561,24909924795601⟩,
  ⟨4195,2306,4331,44,5117471,25689553509362⟩,
  ⟨4195,2306,4357,43,5359781,26531480888515⟩,
  ⟨6435,3538,5976,40,5533235,154187164853906⟩,
  ⟨6435,3538,5994,40,5706688,155197259617911⟩]) Kq
theorem nh9s:Contact.GridCertificate 132023 8 12 145000000000000000:=
 grid_sound_fast18 (xs:=[
  ⟨5090,2035,4170,54,1310163,20173113918130⟩,
  ⟨5273,1950,4297,51,1386217,20477305893532⟩,
  ⟨5273,1950,4319,51,1461708,20738323199356⟩,
  ⟨5273,1950,4333,50,1536118,21013791260115⟩,
  ⟨5273,1950,4354,50,1610372,21267130967392⟩,
  ⟨5273,1950,4375,50,1682885,21522036082345⟩,
  ⟨5273,1950,4396,50,1753561,21778497893847⟩,
  ⟨5273,1950,4406,49,1823392,22027813216562⟩,
  ⟨5273,1950,4436,50,1881716,22271270220487⟩,
  ⟨5090,2035,4328,51,1935326,22484656332202⟩,
  ⟨6657,2662,5671,66,1985375,66402344427383⟩,
  ⟨5273,1950,4456,48,2035731,22794094029313⟩,
  ⟨5273,1950,4470,48,2086047,22970736513058⟩,
  ⟨5273,1950,4483,48,2131556,23135371142142⟩,
  ⟨5090,2035,4373,49,2177018,23378613531260⟩,
  ⟨5090,2035,4385,49,2221737,23537357688750⟩,
  ⟨5090,2035,4398,49,2269035,23709920129876⟩,
  ⟨5090,2035,4411,49,2315195,23883092600982⟩,
  ⟨5090,2035,4411,48,2360635,24064184801596⟩,
  ⟨5090,2035,4423,48,2407555,24225756844984⟩,
  ⟨5090,2035,4436,48,2456842,24401377393230⟩,
  ⟨5090,2035,4450,48,2508548,24591182793441⟩,
  ⟨5090,2035,4464,48,2558844,24781684513444⟩,
  ⟨5090,2035,4463,47,2609803,24970224787551⟩,
  ⟨5090,2035,4492,48,2654793,25164758946486⟩,
  ⟨4921,2115,4378,48,2699207,25398483129833⟩,
  ⟨4921,2115,4391,48,2751136,25584709367855⟩,
  ⟨4921,2115,4402,48,2793721,25742766399943⟩,
  ⟨5090,2035,4507,46,2835915,25803338238441⟩,
  ⟨4921,2115,4409,47,2883954,26079364466819⟩,
  ⟨4921,2115,4422,47,2937086,26268831035719⟩,
  ⟨4921,2115,4436,47,2992699,26473552697114⟩,
  ⟨4921,2115,4451,47,3050931,26693674196413⟩,
  ⟨4921,2115,4449,46,3113463,26923017078808⟩,
  ⟨4921,2115,4466,46,3183341,27175806234706⟩,
  ⟨4921,2115,4484,46,3255479,27444576722882⟩,
  ⟨4921,2115,4485,45,3335831,27742085074485⟩,
  ⟨4762,2190,4407,46,3425789,28127827932869⟩,
  ⟨4762,2190,4332,41,3534373,28517019964592⟩,
  ⟨8088,2991,6006,1,3566680,155076769375354⟩]) Kq
theorem nh9t:Contact.GridCertificate 132023 9 12 145000000000000000:=
 grid_sound_fast18 (xs:=[
  ⟨5000,2000,4137,53,1440320,19274351251999⟩,
  ⟨5183,1917,4259,50,1512199,19531109110866⟩,
  ⟨5183,1917,4280,50,1582950,19770820159830⟩,
  ⟨5183,1917,4291,49,1654137,20003396187935⟩,
  ⟨5183,1917,4311,49,1724211,20234905317555⟩,
  ⟨5183,1917,4331,49,1792412,20467781700500⟩,
  ⟨5183,1917,4339,48,1857846,20683895525986⟩,
  ⟨5183,1917,4357,48,1922366,20896223839423⟩,
  ⟨5183,1917,4375,48,1985017,21109651109128⟩,
  ⟨5183,1917,4392,48,2042107,21312225158794⟩,
  ⟨5000,2000,4284,49,2095347,21508183675101⟩,
  ⟨5183,1917,4407,47,2141309,21632922721300⟩,
  ⟨5183,1917,4419,47,2183724,21777923971567⟩,
  ⟨5000,2000,4307,48,2222997,21951536229038⟩,
  ⟨5000,2000,4318,48,2264671,22090139414327⟩,
  ⟨5000,2000,4330,48,2309047,22241827930921⟩,
  ⟨5000,2000,4342,48,2352302,22394020241979⟩,
  ⟨5000,2000,4354,48,2394434,22546713904109⟩,
  ⟨5000,2000,4352,47,2440800,22696703108434⟩,
  ⟨5000,2000,4364,47,2487621,22850943544492⟩,
  ⟨5000,2000,4377,47,2536913,23018600916580⟩,
  ⟨5000,2000,4390,47,2584901,23186841180392⟩,
  ⟨5000,2000,4388,46,2632973,23355389604304⟩,
  ⟨5000,2000,4401,46,2684753,23526151153622⟩,
  ⟨5000,2000,4414,46,2734892,23697499981918⟩,
  ⟨4830,2076,4317,47,2781635,23868308494930⟩,
  ⟨4830,2076,4330,47,2832942,24045532628658⟩,
  ⟨6317,2715,5671,61,2883791,70915446651318⟩,
  ⟨4830,2076,4357,47,2935035,24415501684295⟩,
  ⟨4830,2076,4350,46,2982288,24546768008720⟩,
  ⟨4830,2076,4363,46,3034870,24727179848100⟩,
  ⟨4830,2076,4360,45,3091512,24931084171562⟩,
  ⟨4830,2076,4374,45,3152364,25127814302769⟩,
  ⟨4830,2076,4390,45,3219700,25353477375619⟩,
  ⟨4670,2148,4289,45,3290004,25573429672040⟩,
  ⟨4830,2076,4407,44,3369042,25864282952840⟩,
  ⟨4670,2148,4327,45,3454034,26131145124860⟩,
  ⟨4670,2148,4330,44,3552396,26471120433527⟩,
  ⟨4670,2148,4314,42,3656211,26861644503331⟩,
  ⟨7408,3184,6562,52,3745014,150168903911335⟩]) Kq
theorem nh9m:Contact.GridCertificate 132023 10 12 145000000000000000:=
 grid_sound_fast18 (xs:=[
  ⟨4913,1964,4088,51,1553721,18300558036375⟩,
  ⟨5096,1885,4209,48,1622152,18606161509973⟩,
  ⟨5096,1885,4227,48,1688140,18803737602890⟩,
  ⟨5096,1885,4246,48,1756103,19013460792745⟩,
  ⟨5096,1885,4264,48,1818793,19213249986346⟩,
  ⟨5096,1885,4271,47,1882144,19410050407217⟩,
  ⟨5096,1885,4288,47,1944860,19601100078794⟩,
  ⟨5096,1885,4305,47,2005797,19793101179760⟩,
  ⟨5096,1885,4310,46,2062423,19984798781668⟩,
  ⟨4913,1964,4213,48,2112673,20089196494788⟩,
  ⟨4913,1964,4227,48,2162863,20254568803290⟩,
  ⟨4913,1964,4240,48,2207951,20408729287372⟩,
  ⟨7536,3013,6521,73,2245502,114279454175351⟩,
  ⟨4913,1964,4246,47,2282422,20631246453757⟩,
  ⟨4913,1964,4256,47,2320460,20751244093775⟩,
  ⟨4913,1964,4267,47,2361314,20883634052435⟩,
  ⟨4913,1964,4278,47,2401120,21016433571401⟩,
  ⟨4913,1964,4275,46,2442706,21147955534931⟩,
  ⟨4913,1964,4285,46,2483704,21269830076576⟩,
  ⟨4913,1964,4296,46,2527479,21404281888139⟩,
  ⟨4913,1964,4308,46,2572898,21551814968136⟩,
  ⟨4913,1964,4320,46,2616553,21699996385075⟩,
  ⟨4913,1964,4331,46,2655173,21836254783420⟩,
  ⟨4913,1964,4326,45,2696141,21963283418479⟩,
  ⟨4913,1964,4337,45,2740772,22100874161727⟩,
  ⟨4913,1964,4348,45,2783909,22238870789516⟩,
  ⟨4743,2039,4249,46,2825818,22360229289212⟩,
  ⟨4743,2039,4261,46,2874281,22515790180490⟩,
  ⟨4743,2039,4256,45,2921507,22666495607958⟩,
  ⟨4743,2039,4269,45,2979225,22836956617257⟩,
  ⟨6202,2666,5619,60,3028254,67356617249662⟩,
  ⟨4743,2039,4293,45,3079919,23153160185730⟩,
  ⟨4583,2107,4191,45,3138490,23236717030929⟩,
  ⟨4743,2039,4303,44,3198444,23523390568760⟩,
  ⟨4743,2039,4318,44,3263204,23724494785985⟩,
  ⟨4743,2039,4335,44,3332949,23954582128330⟩,
  ⟨4583,2107,4234,44,3411500,24086154765149⟩,
  ⟨4583,2107,4254,44,3498186,24364997192927⟩,
  ⟨4583,2107,4256,43,3595392,24676583102680⟩,
  ⟨4583,2107,4280,43,3700184,25019295288289⟩,
  ⟨4386,2193,4160,43,3818970,25206824224917⟩,
  ⟨7271,3127,6535,53,3923348,142832112129908⟩]) Kq
theorem nh9n:Contact.GridCertificate 132023 11 12 145000000000000000:=
 grid_sound_fast18 (xs:=[
  ⟨6314,2525,5297,65,1680133,51149404953253⟩,
  ⟨5011,1853,4170,47,1744414,17732347722205⟩,
  ⟨5011,1853,4187,47,1806072,17911510828912⟩,
  ⟨5011,1853,4194,46,1867327,18100080121636⟩,
  ⟨5011,1853,4210,46,1929321,18270799260616⟩,
  ⟨5011,1853,4226,46,1989425,18442443535142⟩,
  ⟨5011,1853,4242,46,2047138,18615186081868⟩,
  ⟨5011,1853,4257,46,2099187,18777875676231⟩,
  ⟨5011,1853,4259,45,2146955,18933339324704⟩,
  ⟨5011,1853,4271,45,2192503,19064877672015⟩,
  ⟨6314,2525,5449,61,2235096,55989025343719⟩,
  ⟨4828,1931,4171,46,2283148,19267814408146⟩,
  ⟨6314,2525,5480,61,2322362,56779083645517⟩,
  ⟨7406,2961,6452,72,2363141,108248759152404⟩,
  ⟨4828,1931,4201,46,2400607,19611008661665⟩,
  ⟨4828,1931,4211,46,2436743,19726409720763⟩,
  ⟨6314,2525,5516,60,2468907,58049344010272⟩,
  ⟨4828,1931,4215,45,2504955,19936960992155⟩,
  ⟨4828,1931,4224,45,2541588,20042071799482⟩,
  ⟨4828,1931,4233,45,2577187,20147449945784⟩,
  ⟨4828,1931,4243,45,2615532,20264849164949⟩,
  ⟨4828,1931,4252,45,2648959,20370788558188⟩,
  ⟨6314,2525,5558,58,2681681,59923713480700⟩,
  ⟨6314,2525,5569,58,2716626,60216003749551⟩,
  ⟨6314,2525,5580,58,2750744,60508971815046⟩,
  ⟨6314,2525,5592,58,2787101,60829343532770⟩,
  ⟨6314,2525,5604,58,2822561,61150515845263⟩,
  ⟨7144,3071,6424,70,2858509,115872998726295⟩,
  ⟨4658,2002,4189,45,2899976,21023502024279⟩,
  ⟨4658,2002,4200,45,2944456,21159291230120⟩,
  ⟨4658,2002,4195,44,3000476,21305528094504⟩,
  ⟨4658,2002,4209,44,3062274,21480340322703⟩,
  ⟨4658,2002,4224,44,3126047,21668352352219⟩,
  ⟨4658,2002,4240,44,3190835,21870395700998⟩,
  ⟨4498,2068,4138,44,3259921,21920247079040⟩,
  ⟨4658,2002,4252,43,3324439,22255324148196⟩,
  ⟨4498,2068,4149,43,3395278,22311274058845⟩,
  ⟨4498,2068,4167,43,3475399,22549853907677⟩,
  ⟨4498,2068,4167,42,3563494,22819129832614⟩,
  ⟨4498,2068,4188,42,3659999,23102410521569⟩,
  ⟨4303,2151,4067,42,3768060,23199647374197⟩,
  ⟨4303,2151,4071,41,3887306,23565834001061⟩,
  ⟨4081,2244,3847,37,4032818,23560769169445⟩,
  ⟨7144,3071,5997,31,4101682,136486309990186⟩]) Kq
end Aster71.Biv
end
end
