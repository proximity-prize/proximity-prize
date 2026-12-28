import ProximityPrize.SubmissionLower.SlopeRows
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 50000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Biv
def Step.tight_passes (d b u n i : ℕ) (x : Step) :=
  let a := x.total
  let w := x.width
  let m := x.depth
  let e := x.step
  let j := x.high
  let δ := x.toll
  decide (d≤178344 ∧ e*(j+178344-d)+j ≤ m*178344 ∧ Contact.Tight d b u n a w m) &&
    endTest d i b u a w m e δ && endTest d j b u a w m e δ && meterTest b u a w m e δ

def tight_usable (d b u n L : ℕ) :=
  ∃ a w m e δ,Contact.Meter b u a w m e δ ∧ Contact.Gain d L b u a w m e δ ∧
    Contact.Tight d b u n a w m

variable {d b u n i L : ℕ}
theorem Step.tight_sound {x : Step} (h : x.tight_passes d b u n i=true) (hi : i≤L) (hl : L≤x.high) :
    tight_usable d b u n L := by
  simp only [tight_passes,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hd,he,hb⟩,h₁⟩,h₂⟩,hm⟩ := h
  exact ⟨_,_,_,_,_,meter_sound hm,interpolate (end_sound h₁) (end_sound h₂) ⟨hd,he⟩ hi hl,hb⟩

def tight_schedule (d b u n : ℕ) : ℕ → List Step → Bool
  | i,[] => decide ((b+u)*178344 < i)
  | i,x::xs => x.tight_passes d b u n i && tight_schedule d b u n (x.high+1) xs

theorem tight_schedule_sound {xs : List Step} (h : tight_schedule d b u n i xs=true)
    (hi : i≤L) (hl : L≤(b+u)*178344) : tight_usable d b u n L := by
  induction xs generalizing i with
  | nil =>
    rw [tight_schedule,decide_eq_true_eq] at h
    omega
  | cons x xs ih =>
    rw [tight_schedule,Bool.and_eq_true] at h
    by_cases hx : L≤x.high
    · exact x.tight_sound h.1 hi hx
    exact ih h.2 (by omega)

def tight_gridTest (d b u n : ℕ) (xs : List Step) :=
  decide (Tests.Below b u (247+b) (106+u) n) && tight_schedule d b u n (d*b) xs

theorem tight_grid_sound {xs : List Step} (h : tight_gridTest d b u n xs=true) :
    Contact.GridCertificate d b u n := by
  rw [tight_gridTest,Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1,fun _ hi hl _ _ _ => Or.inr (Or.inr (tight_schedule_sound h.2 hi hl))⟩


theorem box3_15 : Contact.GridCertificate 132078 15 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨1497,956,1598,40,2187421,256297935239⟩,
    ⟨473,330,523,12,2640684,3511782539⟩,
    ⟨533,370,609,12,3210192,6626416827⟩]) (by decide +kernel)

theorem box3_16 : Contact.GridCertificate 132078 16 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨1819,1218,2016,48,2494901,691233115204⟩,
    ⟨198,133,214,4,3236797,108989114⟩,
    ⟨533,370,651,12,3388536,7823005300⟩]) (by decide +kernel)

theorem box3_17 : Contact.GridCertificate 132078 17 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨1415,967,1588,35,2793131,287450197414⟩,
    ⟨174,111,184,3,3566880,61188418⟩]) (by decide +kernel)

theorem box3_18 : Contact.GridCertificate 132078 18 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨564,377,633,13,3048178,7263618603⟩,
    ⟨842,641,949,16,3745224,56849739661⟩]) (by decide +kernel)

theorem box3_19 : Contact.GridCertificate 132078 19 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨297,195,324,6,3299978,546574229⟩,
    ⟨716,431,776,12,3923568,17515556500⟩]) (by decide +kernel)

theorem box3_20 : Contact.GridCertificate 132078 20 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨214,141,233,4,3556544,155313939⟩,
    ⟨1672,1178,1691,21,4101912,795884521294⟩]) (by decide +kernel)

theorem box3_21 : Contact.GridCertificate 132078 21 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨276,192,304,5,3828470,516655112⟩,
    ⟨1564,841,1819,28,4280256,351182928684⟩]) (by decide +kernel)

theorem box3_22 : Contact.GridCertificate 132078 22 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨280,192,314,5,4055436,561706795⟩,
    ⟨1587,1200,1633,17,4458600,888627924676⟩]) (by decide +kernel)

theorem box3_23 : Contact.GridCertificate 132078 23 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨243,161,269,4,4294413,301735492⟩,
    ⟨1396,1266,1598,22,4636944,794186851248⟩]) (by decide +kernel)

theorem box3_24 : Contact.GridCertificate 132078 24 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨248,169,280,4,4584124,373249750⟩,
    ⟨1509,884,1261,6,4815288,402410633006⟩]) (by decide +kernel)

theorem box3_25 : Contact.GridCertificate 132078 25 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨262,185,295,4,4851323,523657930⟩,
    ⟨746,373,660,4,4993632,17174173004⟩]) (by decide +kernel)

theorem box3_26 : Contact.GridCertificate 132078 26 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨217,150,239,3,5100442,236628216⟩,
    ⟨1512,666,1727,21,5171976,225081136362⟩]) (by decide +kernel)

theorem box3_27 : Contact.GridCertificate 132078 27 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨228,154,249,3,5304685,278820470⟩,
    ⟨754,369,614,2,5350320,18048186734⟩]) (by decide +kernel)

theorem box3_28 : Contact.GridCertificate 132078 28 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨166,113,180,2,5522890,81467906⟩,
    ⟨1129,498,1308,15,5528664,75109463592⟩]) (by decide +kernel)

theorem box3_29 : Contact.GridCertificate 132078 29 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨172,116,186,2,5707008,93997154⟩]) (by decide +kernel)

theorem box3_30 : Contact.GridCertificate 132078 30 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨306,204,349,4,5885352,1006410244⟩]) (by decide +kernel)

theorem box3_31 : Contact.GridCertificate 132078 31 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨191,117,200,2,6063696,115077798⟩]) (by decide +kernel)

theorem box3_32 : Contact.GridCertificate 132078 32 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨1364,1016,1691,20,6242040,607869009513⟩]) (by decide +kernel)

theorem box3_33 : Contact.GridCertificate 132078 33 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨571,400,655,7,6420384,15076748367⟩]) (by decide +kernel)

theorem box3_34 : Contact.GridCertificate 132078 34 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨279,180,308,3,6598728,686784145⟩]) (by decide +kernel)

theorem box3_35 : Contact.GridCertificate 132078 35 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨216,146,225,2,6777072,258884885⟩]) (by decide +kernel)

theorem box3_36 : Contact.GridCertificate 132078 36 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨1395,1031,1669,17,6955416,699120239180⟩]) (by decide +kernel)

theorem box3_37 : Contact.GridCertificate 132078 37 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨1311,1005,1582,16,7133760,607686074389⟩]) (by decide +kernel)

theorem box3_38 : Contact.GridCertificate 132078 38 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨201,144,233,2,7312104,276843604⟩]) (by decide +kernel)

theorem box3_39 : Contact.GridCertificate 132078 39 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨409,293,458,4,7490448,4668430828⟩]) (by decide +kernel)

theorem box3_40 : Contact.GridCertificate 132078 40 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨1114,808,1323,12,7668792,296305526895⟩]) (by decide +kernel)

theorem box3_41 : Contact.GridCertificate 132078 41 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨357,251,377,3,7847136,2496092042⟩]) (by decide +kernel)

theorem box3_42 : Contact.GridCertificate 132078 42 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨488,354,571,5,8025480,10677164036⟩]) (by decide +kernel)

theorem box3_43 : Contact.GridCertificate 132078 43 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨355,250,384,3,8203824,2595834377⟩]) (by decide +kernel)

theorem box3_44 : Contact.GridCertificate 132078 44 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨255,169,271,2,8382168,585422971⟩]) (by decide +kernel)

theorem box3_45 : Contact.GridCertificate 132078 45 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨465,325,526,4,8560512,8480773636⟩]) (by decide +kernel)

theorem box4_18 : Contact.GridCertificate 132078 18 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨1649,1024,1755,36,2657459,438413476512⟩,
    ⟨420,275,450,8,3268402,2290060461⟩,
    ⟨543,370,618,10,3923568,8340850126⟩]) (by decide +kernel)

theorem box4_19 : Contact.GridCertificate 132078 19 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨1331,880,1448,28,2989874,232078978078⟩,
    ⟨199,131,207,3,3936098,124347459⟩,
    ⟨538,417,616,8,4101912,12722985867⟩]) (by decide +kernel)

theorem box4_20 : Contact.GridCertificate 132078 20 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨857,573,936,17,3253767,43029387040⟩,
    ⟨98,60,94,1,4280256,6069715⟩]) (by decide +kernel)

theorem box4_21 : Contact.GridCertificate 132078 21 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨736,496,817,14,3584044,25583315886⟩,
    ⟨1600,1196,1835,27,4458600,860379795424⟩]) (by decide +kernel)

theorem box4_22 : Contact.GridCertificate 132078 22 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨392,262,434,7,3808723,2082160095⟩,
    ⟨180,103,178,2,4636944,65734399⟩]) (by decide +kernel)

theorem box4_23 : Contact.GridCertificate 132078 23 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨399,274,450,7,4063129,2525741294⟩,
    ⟨832,520,936,12,4815288,45090744730⟩]) (by decide +kernel)

theorem box4_24 : Contact.GridCertificate 132078 24 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨414,293,471,7,4334674,3298045147⟩,
    ⟨650,377,715,9,4993632,13786566088⟩]) (by decide +kernel)

theorem box4_25 : Contact.GridCertificate 132078 25 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨451,303,503,7,4590665,4195220259⟩,
    ⟨1442,783,1666,21,5171976,316439611601⟩]) (by decide +kernel)

theorem box4_26 : Contact.GridCertificate 132078 26 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨344,229,380,5,4809862,1412882111⟩,
    ⟨700,358,744,8,5350320,14880893229⟩]) (by decide +kernel)

theorem box4_27 : Contact.GridCertificate 132078 27 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨394,286,456,6,5047734,3243802969⟩,
    ⟨1477,817,1466,13,5528664,369547594842⟩]) (by decide +kernel)

theorem box4_28 : Contact.GridCertificate 132078 28 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨365,245,409,5,5320929,1986008526⟩,
    ⟨1500,1022,1203,3,5707008,678381399375⟩]) (by decide +kernel)

theorem box4_29 : Contact.GridCertificate 132078 29 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨310,208,345,4,5565522,1052881171⟩,
    ⟨782,383,764,6,5885352,22897931948⟩]) (by decide +kernel)

theorem box4_30 : Contact.GridCertificate 132078 30 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨250,180,276,3,5803929,533498811⟩,
    ⟨727,346,728,6,6063696,16220524789⟩]) (by decide +kernel)

theorem box4_31 : Contact.GridCertificate 132078 31 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨189,121,202,2,6054789,130788960⟩,
    ⟨1555,684,1666,15,6242040,302079285468⟩]) (by decide +kernel)

theorem box4_32 : Contact.GridCertificate 132078 32 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨194,127,209,2,6336810,159183241⟩,
    ⟨171,91,166,1,6420384,64729374⟩]) (by decide +kernel)

theorem box4_33 : Contact.GridCertificate 132078 33 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨201,132,216,2,6571814,188962196⟩,
    ⟨833,358,920,8,6598728,25056201766⟩]) (by decide +kernel)

theorem box4_34 : Contact.GridCertificate 132078 34 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨210,138,224,2,6777072,229305024⟩]) (by decide +kernel)

theorem box4_35 : Contact.GridCertificate 132078 35 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨364,262,414,4,6955416,2846215643⟩]) (by decide +kernel)

theorem box4_36 : Contact.GridCertificate 132078 36 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨381,257,429,4,7133760,2977921188⟩]) (by decide +kernel)

theorem box4_37 : Contact.GridCertificate 132078 37 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨449,323,531,5,7312104,7302514938⟩]) (by decide +kernel)

theorem box4_38 : Contact.GridCertificate 132078 38 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨463,322,540,5,7490448,7569312705⟩]) (by decide +kernel)

theorem box4_39 : Contact.GridCertificate 132078 39 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨402,278,462,4,7668792,4316672161⟩]) (by decide +kernel)

theorem box4_40 : Contact.GridCertificate 132078 40 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨617,437,697,6,7847136,25326222216⟩]) (by decide +kernel)

theorem box4_41 : Contact.GridCertificate 132078 41 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨634,451,718,6,8025480,29395358562⟩]) (by decide +kernel)

theorem box4_42 : Contact.GridCertificate 132078 42 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨321,245,376,3,8203824,2401724704⟩]) (by decide +kernel)

theorem box5_21 : Contact.GridCertificate 132078 21 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨1521,946,1619,28,3163177,381616839829⟩,
    ⟨275,180,286,4,3976206,486437284⟩,
    ⟨538,372,614,8,4636944,10211372826⟩]) (by decide +kernel)

theorem box5_22 : Contact.GridCertificate 132078 22 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨1860,1181,2015,33,3494984,960141991529⟩,
    ⟨164,108,169,2,4597923,65820949⟩,
    ⟨543,421,628,7,4815288,15651673257⟩]) (by decide +kernel)

theorem box5_23 : Contact.GridCertificate 132078 23 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨892,571,970,15,3784466,53895181558⟩,
    ⟨180,118,183,2,4993632,98071108⟩]) (by decide +kernel)

theorem box5_24 : Contact.GridCertificate 132078 24 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨576,369,622,9,4055948,9644771633⟩,
    ⟨667,467,744,9,5171976,25508894823⟩]) (by decide +kernel)

theorem box5_25 : Contact.GridCertificate 132078 25 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨477,304,512,7,4296837,4596890067⟩,
    ⟨637,388,696,8,5350320,15593787927⟩]) (by decide +kernel)

theorem box5_26 : Contact.GridCertificate 132078 26 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨359,238,387,5,4609392,1672299669⟩,
    ⟨1222,756,1362,15,5528664,237974782249⟩]) (by decide +kernel)

theorem box5_27 : Contact.GridCertificate 132078 27 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨308,201,329,4,4864048,891283630⟩,
    ⟨1128,625,1264,14,5707008,135292852116⟩]) (by decide +kernel)

theorem box5_28 : Contact.GridCertificate 132078 28 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨621,440,708,9,5092770,19900667977⟩,
    ⟨720,368,785,8,5885352,18768909495⟩]) (by decide +kernel)

theorem box5_29 : Contact.GridCertificate 132078 29 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨862,611,981,12,5332420,76497242705⟩,
    ⟨727,387,718,6,6063696,20999837686⟩]) (by decide +kernel)

theorem box5_30 : Contact.GridCertificate 132078 30 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨681,481,773,9,5622337,30387817047⟩,
    ⟨1532,831,1759,18,6242040,489046166578⟩]) (by decide +kernel)

theorem box5_31 : Contact.GridCertificate 132078 31 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨269,174,290,3,5864998,574932677⟩,
    ⟨539,312,561,5,6420384,7910728785⟩]) (by decide +kernel)

theorem box5_32 : Contact.GridCertificate 132078 32 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨202,128,212,2,6105881,172076111⟩,
    ⟨572,270,599,5,6598728,6688539049⟩]) (by decide +kernel)

theorem box5_33 : Contact.GridCertificate 132078 33 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨280,192,307,3,6369774,830766817⟩,
    ⟨1199,764,1165,7,6777072,288214535226⟩]) (by decide +kernel)

theorem box5_34 : Contact.GridCertificate 132078 34 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨291,189,316,3,6535084,862535301⟩,
    ⟨1139,763,1012,4,6955416,269446182931⟩]) (by decide +kernel)

theorem box5_35 : Contact.GridCertificate 132078 35 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨296,198,326,3,6868223,1037794852⟩,
    ⟨664,397,719,6,7133760,22397236348⟩]) (by decide +kernel)

theorem box5_36 : Contact.GridCertificate 132078 36 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨698,521,819,8,7078472,46486354939⟩,
    ⟨765,477,617,1,7312104,47922838652⟩]) (by decide +kernel)

theorem box5_37 : Contact.GridCertificate 132078 37 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨230,148,245,2,7344839,345216120⟩,
    ⟨1522,1086,1207,3,7490448,972497046093⟩]) (by decide +kernel)

theorem box5_38 : Contact.GridCertificate 132078 38 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨242,157,254,2,7562252,432741012⟩,
    ⟨534,354,601,4,7668792,14848331076⟩]) (by decide +kernel)

theorem box5_39 : Contact.GridCertificate 132078 39 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨242,157,258,2,7800912,450521656⟩,
    ⟨534,354,598,4,7847136,14710191463⟩]) (by decide +kernel)

theorem box5_40 : Contact.GridCertificate 132078 40 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨421,305,481,4,8025480,6054540872⟩]) (by decide +kernel)

theorem box6_23 : Contact.GridCertificate 132078 23 6 (Raw.primary.price 6) :=
  grid_sound (xs:=[
    ⟨1897,1143,1957,30,3311391,932528823655⟩,
    ⟨1116,717,1192,17,3951757,142816678411⟩,
    ⟨278,184,283,3,5171976,624605129⟩]) (by decide +kernel)

theorem box6_24 : Contact.GridCertificate 132078 24 6 (Raw.primary.price 6) :=
  grid_sound (xs:=[
    ⟨1050,646,1101,16,3690364,97312089482⟩,
    ⟨261,166,265,3,4742577,421853732⟩,
    ⟨247,139,237,2,5350320,280412856⟩]) (by decide +kernel)

theorem box6_25 : Contact.GridCertificate 132078 25 6 (Raw.primary.price 6) :=
  grid_sound (xs:=[
    ⟨822,514,870,12,4020406,39779017679⟩,
    ⟨269,180,281,3,5362530,584291024⟩,
    ⟨1127,758,1325,14,5528664,240796236011⟩]) (by decide +kernel)

theorem box6_26 : Contact.GridCertificate 132078 26 6 (Raw.primary.price 6) :=
  grid_sound (xs:=[
    ⟨702,455,752,10,4300590,23941323385⟩,
    ⟨125,77,122,1,5707008,21214406⟩]) (by decide +kernel)

theorem box6_27 : Contact.GridCertificate 132078 27 6 (Raw.primary.price 6) :=
  grid_sound (xs:=[
    ⟨966,641,1065,14,4567995,96812090659⟩,
    ⟨443,307,482,5,5885352,5284553575⟩]) (by decide +kernel)

theorem box6_28 : Contact.GridCertificate 132078 28 6 (Raw.primary.price 6) :=
  grid_sound (xs:=[
    ⟨453,298,492,6,4837111,4613039589⟩,
    ⟨510,347,571,6,6063696,9368524657⟩]) (by decide +kernel)

theorem box6_29 : Contact.GridCertificate 132078 29 6 (Raw.primary.price 6) :=
  grid_sound (xs:=[
    ⟨401,261,433,5,5111084,2827543214⟩,
    ⟨165,87,148,1,6242040,45585851⟩]) (by decide +kernel)

theorem box6_30 : Contact.GridCertificate 132078 30 6 (Raw.primary.price 6) :=
  grid_sound (xs:=[
    ⟨569,395,619,7,5356638,13832498233⟩,
    ⟨162,81,149,1,6420384,39458853⟩]) (by decide +kernel)

theorem box6_31 : Contact.GridCertificate 132078 31 6 (Raw.primary.price 6) :=
  grid_sound (xs:=[
    ⟨426,284,465,5,5668833,4089509031⟩,
    ⟨368,225,371,3,6598728,1964823310⟩]) (by decide +kernel)

theorem box6_32 : Contact.GridCertificate 132078 32 6 (Raw.primary.price 6) :=
  grid_sound (xs:=[
    ⟨356,237,389,4,5919802,2035204876⟩,
    ⟨562,291,592,5,6777072,7943598969⟩]) (by decide +kernel)

theorem box6_33 : Contact.GridCertificate 132078 33 6 (Raw.primary.price 6) :=
  grid_sound (xs:=[
    ⟨522,356,582,6,6147103,10512311553⟩,
    ⟨381,180,387,3,6955416,1316932726⟩]) (by decide +kernel)

theorem box6_34 : Contact.GridCertificate 132078 34 6 (Raw.primary.price 6) :=
  grid_sound (xs:=[
    ⟨386,251,418,4,6400629,2777732644⟩,
    ⟨1000,510,1093,9,7133760,85807766920⟩]) (by decide +kernel)

theorem box6_35 : Contact.GridCertificate 132078 35 6 (Raw.primary.price 6) :=
  grid_sound (xs:=[
    ⟨310,210,331,3,6600166,1262098538⟩,
    ⟨492,327,473,3,7312104,8523631562⟩]) (by decide +kernel)

theorem box6_36 : Contact.GridCertificate 132078 36 6 (Raw.primary.price 6) :=
  grid_sound (xs:=[
    ⟨316,206,341,3,6920620,1303225272⟩,
    ⟨1639,772,1825,15,7490448,538873920739⟩]) (by decide +kernel)

theorem box6_37 : Contact.GridCertificate 132078 37 6 (Raw.primary.price 6) :=
  grid_sound (xs:=[
    ⟨324,211,350,3,7144815,1470181573⟩,
    ⟨1430,712,1598,13,7668792,359523548017⟩]) (by decide +kernel)

theorem box6_38 : Contact.GridCertificate 132078 38 6 (Raw.primary.price 6) :=
  grid_sound (xs:=[
    ⟨334,216,360,3,7369913,1665316032⟩,
    ⟨755,405,823,6,7847136,33858399638⟩]) (by decide +kernel)

theorem box7_25 : Contact.GridCertificate 132078 25 7 (Raw.primary.price 7) :=
  tight_grid_sound (xs:=[
    ⟨2639,1449,2675,37,3472292,3116503422790⟩,
    ⟨1620,982,1678,22,3972911,587608664987⟩,
    ⟨209,127,205,2,5029659,162749083⟩,
    ⟨1278,779,1407,15,5707008,295062972743⟩]) (by decide +kernel)

theorem box7_26 : Contact.GridCertificate 132078 26 7 (Raw.primary.price 7) :=
  grid_sound (xs:=[
    ⟨1454,831,1506,20,3872541,332875034332⟩,
    ⟨422,264,439,5,4807119,3090919723⟩,
    ⟨205,133,215,2,5885352,202061306⟩]) (by decide +kernel)

theorem box7_27 : Contact.GridCertificate 132078 27 7 (Raw.primary.price 7) :=
  grid_sound (xs:=[
    ⟨1049,634,1101,14,4231818,106848853756⟩,
    ⟨217,137,216,2,5543152,219450688⟩,
    ⟨323,168,340,3,6063696,836425883⟩]) (by decide +kernel)

theorem box7_28 : Contact.GridCertificate 132078 28 7 (Raw.primary.price 7) :=
  grid_sound (xs:=[
    ⟨1287,792,1372,17,4504671,264791945831⟩,
    ⟨218,140,224,2,6082730,251926186⟩,
    ⟨118,68,85,0,6242040,14895996⟩]) (by decide +kernel)

theorem box7_29 : Contact.GridCertificate 132078 29 7 (Raw.primary.price 7) :=
  grid_sound (xs:=[
    ⟨649,397,688,8,4809162,17188575974⟩,
    ⟨400,275,428,4,6420384,3681520695⟩]) (by decide +kernel)

theorem box7_30 : Contact.GridCertificate 132078 30 7 (Raw.primary.price 7) :=
  grid_sound (xs:=[
    ⟨665,406,710,8,5057123,19554984410⟩,
    ⟨153,83,148,1,6598728,41632240⟩]) (by decide +kernel)

theorem box7_31 : Contact.GridCertificate 132078 31 7 (Raw.primary.price 7) :=
  grid_sound (xs:=[
    ⟨919,586,996,11,5343055,82623606301⟩,
    ⟨1039,721,1177,11,6777072,198431855180⟩]) (by decide +kernel)

theorem box7_32 : Contact.GridCertificate 132078 32 7 (Raw.primary.price 7) :=
  grid_sound (xs:=[
    ⟨677,452,743,8,5596064,27822155229⟩,
    ⟨1029,616,1131,10,6955416,136137126793⟩]) (by decide +kernel)

theorem box7_33 : Contact.GridCertificate 132078 33 7 (Raw.primary.price 7) :=
  grid_sound (xs:=[
    ⟨468,300,501,5,5875091,5750380675⟩,
    ⟨358,212,374,3,7133760,1792143913⟩]) (by decide +kernel)

theorem box7_34 : Contact.GridCertificate 132078 34 7 (Raw.primary.price 7) :=
  grid_sound (xs:=[
    ⟨716,481,793,8,6136708,37687085268⟩,
    ⟨342,191,372,3,7312104,1398090772⟩]) (by decide +kernel)

theorem box7_35 : Contact.GridCertificate 132078 35 7 (Raw.primary.price 7) :=
  grid_sound (xs:=[
    ⟨323,199,337,3,6362602,1199271191⟩,
    ⟨693,412,696,5,7490448,27070352424⟩]) (by decide +kernel)

theorem box7_36 : Contact.GridCertificate 132078 36 7 (Raw.primary.price 7) :=
  grid_sound (xs:=[
    ⟨334,209,348,3,6624046,1451528239⟩,
    ⟨689,369,764,6,7668792,23228930959⟩]) (by decide +kernel)

theorem box8_28 : Contact.GridCertificate 132078 28 8 (Raw.primary.price 8) :=
  grid_sound (xs:=[
    ⟨1017,556,1018,12,4014886,76065788315⟩,
    ⟨697,424,722,8,4796812,23157408623⟩,
    ⟨240,150,243,2,6420384,369044725⟩]) (by decide +kernel)

theorem box8_29 : Contact.GridCertificate 132078 29 8 (Raw.primary.price 8) :=
  grid_sound (xs:=[
    ⟨1014,576,1042,12,4428833,87048321739⟩,
    ⟨234,140,230,2,5640830,276921945⟩,
    ⟨767,416,811,7,6598728,32557255155⟩]) (by decide +kernel)

theorem box8_30 : Contact.GridCertificate 132078 30 8 (Raw.primary.price 8) :=
  grid_sound (xs:=[
    ⟨795,460,819,9,4738798,35223558996⟩,
    ⟨241,149,242,2,6284854,360717067⟩,
    ⟨305,222,271,1,6777072,1621473183⟩]) (by decide +kernel)

theorem box8_31 : Contact.GridCertificate 132078 31 8 (Raw.primary.price 8) :=
  grid_sound (xs:=[
    ⟨634,377,659,7,5031530,15595208254⟩,
    ⟨251,162,255,2,6868134,495068714⟩,
    ⟨705,560,643,3,6955416,59411069134⟩]) (by decide +kernel)

theorem box8_32 : Contact.GridCertificate 132078 32 8 (Raw.primary.price 8) :=
  grid_sound (xs:=[
    ⟨659,391,685,7,5296166,18618567679⟩,
    ⟨362,242,377,3,7133760,2506423795⟩]) (by decide +kernel)

theorem box8_33 : Contact.GridCertificate 132078 33 8 (Raw.primary.price 8) :=
  grid_sound (xs:=[
    ⟨483,302,507,5,5608553,6191051336⟩,
    ⟨357,253,378,3,7312104,2783087827⟩]) (by decide +kernel)

theorem box9_30 : Contact.GridCertificate 132078 30 9 (Raw.primary.price 9) :=
  tight_grid_sound (xs:=[
    ⟨1521,831,1541,17,4391644,424825228191⟩,
    ⟨602,360,613,6,5270160,13381417310⟩,
    ⟨278,181,274,2,6955416,775761025⟩]) (by decide +kernel)

theorem box12_4 : Contact.GridCertificate 132078 4 12 (Raw.primary.price 12) :=
  tight_grid_sound (xs:=[
    ⟨1176,409,947,11,1191391,44107221622⟩,
    ⟨2414,875,1975,23,1483877,876559302461⟩,
    ⟨2276,852,1891,22,1679725,758391273946⟩,
    ⟨2800,1065,2350,27,1835727,1836446293388⟩,
    ⟨2845,1078,2404,27,1968533,1985917221070⟩,
    ⟨2590,1019,2211,25,2091930,1489271998086⟩,
    ⟨2040,793,1745,19,2200373,568631509208⟩,
    ⟨2729,1074,2358,26,2302549,1901161211702⟩,
    ⟨2176,895,1895,21,2397974,845036810544⟩,
    ⟨2246,902,1958,21,2494605,930463694793⟩,
    ⟨2219,910,1950,21,2598534,936267567748⟩,
    ⟨1998,835,1768,19,2693974,646890287019⟩,
    ⟨2253,976,2015,22,2803018,1139410914467⟩,
    ⟨2819,1092,2456,23,2853504,2272124816330⟩]) (by decide +kernel)

theorem box12_5 : Contact.GridCertificate 132078 5 12 (Raw.primary.price 12) :=
  tight_grid_sound (xs:=[
    ⟨2712,954,2195,26,1295050,1291145308831⟩,
    ⟨1934,689,1588,18,1556181,354729304293⟩,
    ⟨2653,942,2196,24,1736393,1285698752904⟩,
    ⟨2721,999,2278,25,1889703,1547747649671⟩,
    ⟨1718,658,1452,16,2007578,269617615689⟩,
    ⟨2507,986,2142,24,2119469,1312572135826⟩,
    ⟨2923,1116,2502,27,2228048,2336625095585⟩,
    ⟨2193,848,1885,20,2320942,767162105349⟩,
    ⟨2053,807,1779,19,2416318,616236106139⟩,
    ⟨2384,941,2076,22,2504474,1146262589727⟩,
    ⟨2237,909,1964,21,2601130,951203027291⟩,
    ⟨2660,1131,2364,26,2688039,2106574069002⟩,
    ⟨2528,1007,2232,23,2778983,1534769446947⟩,
    ⟨2660,1122,2375,25,2893804,2132322483176⟩,
    ⟨2171,951,1963,21,3017624,1034683330815⟩,
    ⟨1080,582,876,4,3031848,95766001443⟩]) (by decide +kernel)

theorem box12_6 : Contact.GridCertificate 132078 6 12 (Raw.primary.price 12) :=
  tight_grid_sound (xs:=[
    ⟨1659,601,1353,16,1390759,192779393355⟩,
    ⟨2125,776,1757,20,1654307,548331246144⟩,
    ⟨2278,834,1899,21,1815146,746754968482⟩,
    ⟨2263,843,1905,21,1951409,767216370064⟩,
    ⟨1925,739,1635,18,2075210,432105013928⟩,
    ⟨2449,979,2107,24,2158989,1243056669232⟩,
    ⟨2442,957,2101,23,2262631,1200271933664⟩,
    ⟨2626,1058,2276,25,2355579,1715959982008⟩,
    ⟨1954,767,1695,18,2435491,506209410936⟩,
    ⟨2529,1030,2214,24,2521346,1545486214059⟩,
    ⟨2246,910,1972,21,2608193,962955886126⟩,
    ⟨2752,1137,2433,26,2700601,2287262818901⟩,
    ⟨2306,922,2037,21,2780275,1070055043991⟩,
    ⟨2725,1119,2422,25,2880529,2227953252873⟩,
    ⟨2063,908,1864,20,2991942,848659359598⟩,
    ⟨1997,881,1811,19,3126627,761242534517⟩,
    ⟨1721,757,1544,15,3210192,421727632632⟩]) (by decide +kernel)

theorem box12_7 : Contact.GridCertificate 132078 7 12 (Raw.primary.price 12) :=
  tight_grid_sound (xs:=[
    ⟨1616,609,1332,16,1493891,189608187038⟩,
    ⟨2345,858,1948,22,1724672,826856253211⟩,
    ⟨2578,958,2162,24,1890017,1274893998515⟩,
    ⟨2289,856,1932,21,2017109,816970500420⟩,
    ⟨2703,1017,2300,25,2122643,1637271390528⟩,
    ⟨2800,1077,2399,26,2229308,1995380529983⟩,
    ⟨2800,1048,2398,25,2296549,1919484074933⟩,
    ⟨2320,936,2013,22,2377798,1051172278183⟩,
    ⟨1925,768,1675,18,2445109,492675554692⟩,
    ⟨2517,1032,2204,24,2508315,1533841912670⟩,
    ⟨2058,823,1801,19,2579028,659269531951⟩,
    ⟨2096,828,1835,19,2622291,698661758579⟩,
    ⟨2793,1111,2463,26,2671192,2256640703193⟩,
    ⟨2462,1060,2195,24,2739261,1596553801521⟩,
    ⟨2119,885,1888,20,2823929,834552171500⟩,
    ⟨2371,989,2117,22,2923770,1322838666628⟩,
    ⟨2341,953,2089,21,3005789,1214276916328⟩,
    ⟨2152,924,1944,20,3130851,975530832630⟩,
    ⟨2294,1036,2101,22,3276066,1419619100836⟩,
    ⟨1758,779,1583,15,3388536,475445305286⟩]) (by decide +kernel)

theorem box12_8 : Contact.GridCertificate 132078 8 12 (Raw.primary.price 12) :=
  tight_grid_sound (xs:=[
    ⟨2271,825,1876,22,1525868,703254143480⟩,
    ⟨2343,827,1938,21,1736829,773535120563⟩,
    ⟨2548,962,2141,24,1898999,1253764505275⟩,
    ⟨2279,855,1926,21,2025219,808973843757⟩,
    ⟨2224,817,1885,20,2104144,716002165776⟩,
    ⟨1946,754,1664,18,2198480,468469948408⟩,
    ⟨2236,873,1926,21,2274138,840367790245⟩,
    ⟨1985,766,1708,18,2337804,514748939888⟩,
    ⟨2539,1018,2207,24,2413408,1500183893702⟩,
    ⟨2491,981,2167,23,2478007,1357632402619⟩,
    ⟨2589,1029,2263,24,2549047,1629226999786⟩,
    ⟨2419,1001,2131,23,2610437,1352558334865⟩,
    ⟨2145,880,1891,20,2672021,829219143792⟩,
    ⟨2385,1021,2122,23,2735789,1389412485527⟩,
    ⟨2460,1013,2187,23,2814820,1475640934330⟩,
    ⟨1922,818,1717,18,2892901,590778670183⟩,
    ⟨2183,902,1952,20,2976900,940730782366⟩,
    ⟨2021,869,1825,19,3070778,755881472712⟩,
    ⟨1723,744,1562,16,3184110,407675306725⟩,
    ⟨2207,990,2025,21,3332293,1209397936485⟩,
    ⟨1630,732,1500,15,3517860,367220281495⟩,
    ⟨1551,837,1479,16,3566880,446601697861⟩]) (by decide +kernel)

end Aster71.Biv
end
