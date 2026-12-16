import ProximityPrize.SubmissionLower.MarkedBridge
import ProximityPrize.SubmissionLower.Cells2407
import ProximityPrize.SubmissionLower.Direct2407

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000
namespace Koala6980.Quick
open Koala6980.Filtration
open Koala6980.Marked
open Koala6978.Band78.CaseI2Core
abbrev Params := ℕ × ℕ × ℕ × ℕ

def ticket (c : Cell) (t : Tier) (k : Params) : Ticket :=
  let b := c.fee t
  ⟨k.2.1, c.a,c.l,c.s,t,k.2.2.1,k.2.2.2,b.f,b.e,b.v⟩

def coversCost (c : Cell) (t : Tier) (k : Params) : Bool :=
  decide (c.fee t = ⟨c.direct,0,0⟩) || (ticket c t k).valid (srcAny k.1)

def allT : List Tier := [none,some 0,some 1,some 2,some 3,some 4,some 5,some 6]

def Paid (c : Cell) : Prop :=
  2 ≤ c.a ∧ c.a ≤ 7 ∧ 1 ≤ c.s ∧ c.s ≤ 74 ∧ directCap c.a c.s = c.direct ∧
    ∀ t, ∃ k, coversCost c t k = true

theorem paid_of {c : Cell} (aux : Tier → Params)
    (hdr : 2 ≤ c.a ∧ c.a ≤ 7 ∧ 1 ≤ c.s ∧ c.s ≤ 74 ∧ directCap c.a c.s = c.direct)
    (h : allT.all (fun t => coversCost c t (aux t)) = true) : Paid c := by
  refine ⟨hdr.1,hdr.2.1,hdr.2.2.1,hdr.2.2.2.1,hdr.2.2.2.2,?_⟩
  intro t
  refine ⟨aux t,List.all_eq_true.mp h t ?_⟩
  cases t with
  | none => decide
  | some i => fin_cases i <;> decide

private theorem paid0 : Paid c0 := by
  apply paid_of (fun t => match t with
    | none => (78,730,542569558268672,1923702000)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid1 : Paid c1 := by
  apply paid_of (fun t => match t with
    | none => (68,597,608227346015505,2053253450)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid2 : Paid c2 := by
  apply paid_of (fun t => match t with
    | none => (60,556,584559440432874,1967430550)
    | (some 0) => (60,556,452402960312045,2055711340)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid3 : Paid c3 := by
  apply paid_of (fun t => match t with
    | none => (60,534,681462910094160,2236083060)
    | (some 0) => (60,534,531796965273654,2349970248)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid4 : Paid c4 := by
  apply paid_of (fun t => match t with
    | none => (60,475,736498264506427,2369079500)
    | (some 0) => (53,639,579353944931112,2491187880)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid5 : Paid c5 := by
  apply paid_of (fun t => match t with
    | none => (60,475,771288775721110,2467170505)
    | (some 0) => (53,639,607585594390062,2590664940)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid6 : Paid c6 := by
  apply paid_of (fun t => match t with
    | none => (60,443,763566267339333,2432961065)
    | (some 0) => (53,574,596883548880053,2513640850)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid7 : Paid c7 := by
  apply paid_of (fun t => match t with
    | none => (60,430,865925213846489,2714468080)
    | (some 0) => (53,546,678313594529975,2779791360)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid8 : Paid c8 := by
  apply paid_of (fun t => match t with
    | none => (53,475,861234301149854,2710893370)
    | (some 0) => (53,475,724437178118475,2894775796)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid9 : Paid c9 := by
  apply paid_of (fun t => match t with
    | none => (53,440,884845996511686,2762400455)
    | (some 0) => (53,440,747733774968509,2952759014)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid10 : Paid c10 := by
  apply paid_of (fun t => match t with
    | none => (53,440,917529802459895,2852306480)
    | (some 0) => (53,440,778226971650989,3054507584)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid11 : Paid c11 := by
  apply paid_of (fun t => match t with
    | none => (53,440,1050435204598292,3214500480)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid12 : Paid c12 := by
  apply paid_of (fun t => match t with
    | none => (53,426,913922371873441,2836933640)
    | (some 0) => (53,426,775386692742947,3036970512)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid13 : Paid c13 := by
  apply paid_of (fun t => match t with
    | none => (53,413,1043224898361801,3184405200)
    | (some 0) => (49,589,897446810149664,3410238320)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid14 : Paid c14 := by
  apply paid_of (fun t => match t with
    | none => (53,375,1100527921247205,3324148970)
    | (some 0) => (49,487,937145206111910,3471946716)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid15 : Paid c15 := by
  apply paid_of (fun t => match t with
    | none => (49,487,1079385434141406,3285994025)
    | (some 0) => (49,487,969108397183646,3569469770)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid16 : Paid c16 := by
  apply paid_of (fun t => match t with
    | none => (49,487,1305581790336028,3881667670)
    | (some 0) => (49,487,1204962015242725,4267287436)
    | (some 1) => (49,487,1153360071737797,4267287436)
    | (some 2) => (49,487,1116671128902745,4267287436)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid17 : Paid c17 := by
  apply paid_of (fun t => match t with
    | none => (49,454,1101986734039524,3333063640)
    | (some 0) => (49,454,993364073038364,3623644912)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid18 : Paid c18 := by
  apply paid_of (fun t => match t with
    | none => (49,441,1194420081566024,3572378115)
    | (some 0) => (49,441,1089184072085447,3902462142)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid19 : Paid c19 := by
  apply paid_of (fun t => match t with
    | none => (49,429,1191019540993013,3558654255)
    | (some 0) => (49,429,1086027157680344,3886154454)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid20 : Paid c20 := by
  apply paid_of (fun t => match t with
    | none => (49,401,1215395011377310,3611603800)
    | (some 0) => (49,401,1112316232805409,3947501440)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid21 : Paid c21 := by
  apply paid_of (fun t => match t with
    | none => (49,401,1280606250168067,3782243930)
    | (some 0) => (49,401,1180923413052923,4147921844)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid22 : Paid c22 := by
  apply paid_of (fun t => match t with
    | none => (49,393,1245597695350501,3687592245)
    | (some 0) => (49,393,1144211522320864,4036414546)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid23 : Paid c23 := by
  apply paid_of (fun t => match t with
    | none => (49,386,1276250642712217,3764902580)
    | (some 0) => (49,386,1176731225011867,4127102264)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid24 : Paid c24 := by
  apply paid_of (fun t => match t with
    | none => (49,380,1373657738794497,4015406000)
    | (some 0) => (49,380,1280864175184260,4422855800)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid25 : Paid c25 := by
  apply paid_of (fun t => match t with
    | none => (49,380,1508619302365675,4361908960)
    | (some 0) => (49,380,1427999443986210,4835875768)
    | (some 1) => (49,380,1373175977446480,4835875768)
    | (some 2) => (49,380,1331905065163689,4835875768)
    | (some 3) => (49,380,1299814700329445,4835875768)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid26 : Paid c26 := by
  apply paid_of (fun t => match t with
    | none => (49,364,1503711216505851,4342947280)
    | (some 0) => (49,364,1422914456748178,4812585624)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid27 : Paid c27 := by
  apply paid_of (fun t => match t with
    | none => (49,348,1706715724574923,4849907800)
    | (some 0) => (49,348,1650457078814064,5423208440)
    | (some 1) => (49,348,1592156760274452,5423208440)
    | (some 2) => (49,348,1547045058987473,5423208440)
    | (some 3) => (49,348,1511885594051277,5423208440)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid28 : Paid c28 := by
  apply paid_of (fun t => match t with
    | none => (49,331,1952526529040656,5452982330)
    | (some 0) => (49,331,1934923509209048,6160520564)
    | (some 1) => (49,331,1872347889164612,6160520564)
    | (some 2) => (49,331,1822873145364223,6160520564)
    | (some 3) => (49,331,1784247143606416,6160520564)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid29 : Paid c29 := by
  apply paid_of (fun t => match t with
    | none => (49,317,2246542383345330,6161835550)
    | (some 0) => (49,317,2286733934183597,7041827740)
    | (some 1) => (49,317,2219250446652823,7041827740)
    | (some 2) => (49,317,2164952111855658,7041827740)
    | (some 3) => (49,317,2122505809244601,7041827740)
    | (some 4) => (49,317,2090688113966913,7041827740)
    | (some 5) => (49,317,2068239203419003,7041827740)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid30 : Paid c30 := by
  apply paid_of (fun t => match t with
    | none => (49,317,2323199725649988,6345706520)
    | (some 0) => (49,317,2380373477883599,7273102016)
    | (some 1) => (49,317,2311626991934234,7273102016)
    | (some 2) => (49,317,2256148997523409,7273102016)
    | (some 3) => (49,317,2212772285509140,7273102016)
    | (some 4) => (49,317,2180257581145195,7273102016)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid31 : Paid c31 := by
  apply paid_of (fun t => match t with
    | none => (49,317,2400646443793021,6530505970)
    | (some 0) => (49,317,2475743274356840,7506541476)
    | (some 1) => (49,317,2405736852669723,7506541476)
    | (some 2) => (49,317,2349090170158745,7506541476)
    | (some 3) => (49,317,2304792325863837,7506541476)
    | (some 4) => (49,317,2271588559568174,7506541476)
    | (some 5) => (49,317,2248190909756697,7506541476)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid32 : Paid c32 := by
  apply paid_of (fun t => match t with
    | none => (78,635,641237992656981,2069227040)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid33 : Paid c33 := by
  apply paid_of (fun t => match t with
    | none => (60,607,684791709993143,2170684150)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid34 : Paid c34 := by
  apply paid_of (fun t => match t with
    | none => (60,553,756223733854308,2347153140)
    | (some 0) => (60,553,579115786731182,2410821312)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid35 : Paid c35 := by
  apply paid_of (fun t => match t with
    | none => (60,520,885095401802180,2685980250)
    | (some 0) => (60,520,678261429657151,2771279700)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid36 : Paid c36 := by
  apply paid_of (fun t => match t with
    | none => (60,475,1010907517083502,3007952070)
    | (some 0) => (53,583,773572699461199,3063505308)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid37 : Paid c37 := by
  apply paid_of (fun t => match t with
    | none => (60,436,1042686482392960,3078348910)
    | (some 0) => (53,523,796276203249609,3092285248)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid38 : Paid c38 := by
  apply paid_of (fun t => match t with
    | none => (60,425,1086991364816339,3192269500)
    | (some 0) => (53,505,828842145898082,3190490000)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid39 : Paid c39 := by
  apply paid_of (fun t => match t with
    | none => (60,425,1136466119164989,3323541255)
    | (some 0) => (53,505,866236655589189,3319113816)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid40 : Paid c40 := by
  apply paid_of (fun t => match t with
    | none => (53,488,1069585244123174,3158565255)
    | (some 0) => (53,488,862033128115885,3290622054)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid41 : Paid c41 := by
  apply paid_of (fun t => match t with
    | none => (53,472,1198499988544803,3491191680)
    | (some 0) => (53,472,973363964022961,3652316544)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid42 : Paid c42 := by
  apply paid_of (fun t => match t with
    | none => (53,431,1318014075589923,3786110220)
    | (some 0) => (49,577,1080266475672731,3942009006)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid43 : Paid c43 := by
  apply paid_of (fun t => match t with
    | none => (53,431,1411589008871753,4026988650)
    | (some 0) => (49,577,1160532963330736,4186750146)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid44 : Paid c44 := by
  apply paid_of (fun t => match t with
    | none => (53,431,1699090520452992,4755791700)
    | (some 0) => (49,577,1415107073487279,4933964670)
    | (some 1) => (49,577,1329366843804572,4933964670)
    | (some 2) => (49,577,1281817726747176,4933964670)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid45 : Paid c45 := by
  apply paid_of (fun t => match t with
    | none => (53,399,1683399651497070,4704013300)
    | (some 0) => (49,517,1394255814668843,4825286070)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid46 : Paid c46 := by
  apply paid_of (fun t => match t with
    | none => (53,382,1435520442748677,4069543200)
    | (some 0) => (49,484,1172539139099725,4145975520)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid47 : Paid c47 := by
  apply paid_of (fun t => match t with
    | none => (49,469,1454734334150412,4124274600)
    | (some 0) => (49,469,1250027478360504,4365431880)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid48 : Paid c48 := by
  apply paid_of (fun t => match t with
    | none => (49,444,1486698442505019,4195154880)
    | (some 0) => (49,444,1283641817539382,4444394904)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid49 : Paid c49 := by
  apply paid_of (fun t => match t with
    | none => (49,433,1525588220092748,4288655050)
    | (some 0) => (49,433,1322236205143077,4548638940)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid50 : Paid c50 := by
  apply paid_of (fun t => match t with
    | none => (49,423,1565157711111386,4383914225)
    | (some 0) => (49,423,1361594493517076,4655022930)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid51 : Paid c51 := by
  apply paid_of (fun t => match t with
    | none => (49,414,1740966119560863,4817117430)
    | (some 0) => (49,414,1534993100240066,5141387844)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid52 : Paid c52 := by
  apply paid_of (fun t => match t with
    | none => (49,414,1878823375962185,5155379100)
    | (some 0) => (49,414,1673413523851834,5524071480)
    | (some 1) => (49,414,1583678492077256,5524071480)
    | (some 2) => (49,414,1529608414831538,5524071480)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid53 : Paid c53 := by
  apply paid_of (fun t => match t with
    | none => (49,385,1863988061884500,5107613490)
    | (some 0) => (49,385,1661884921186344,5469581292)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid54 : Paid c54 := by
  apply paid_of (fun t => match t with
    | none => (49,369,1995556725206970,5421051225)
    | (some 0) => (44,566,1773761050478012,5656827270)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid55 : Paid c55 := by
  apply paid_of (fun t => match t with
    | none => (49,369,2090007356043671,5648739275)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid56 : Paid c56 := by
  apply paid_of (fun t => match t with
    | none => (49,369,2185483393470242,5877355805)
    | (some 0) => (44,566,1961737671242851,6132911494)
    | (some 1) => (44,566,1871544172844246,6132911494)
    | (some 2) => (44,566,1811190247108318,6132911494)
    | (some 3) => (44,566,1765054783641151,6132911494)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid57 : Paid c57 := by
  apply paid_of (fun t => match t with
    | none => (44,509,2048692100520233,5552856070)
    | (some 0) => (44,509,1936220868154539,6021953356)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid58 : Paid c58 := by
  apply paid_of (fun t => match t with
    | none => (44,482,2034305428044651,5507601235)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid59 : Paid c59 := by
  apply paid_of (fun t => match t with
    | none => (44,460,2286420897058651,6091839125)
    | (some 0) => (44,460,2206971796274195,6649046050)
    | (some 1) => (44,460,2113957566962974,6649046050)
    | (some 2) => (44,460,2048252337722364,6649046050)
    | (some 3) => (44,460,1997724260942454,6649046050)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid60 : Paid c60 := by
  apply paid_of (fun t => match t with
    | none => (44,415,2578892871967750,6748050350)
    | (some 0) => (44,415,2547271237146222,7420673780)
    | (some 1) => (44,415,2449172136936962,7420673780)
    | (some 2) => (44,415,2377294855453253,7420673780)
    | (some 3) => (44,415,2321813688497455,7420673780)
    | (some 4) => (44,415,2280755184147056,7420673780)
    | (some 5) => (44,415,2248051798545943,7420673780)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid61 : Paid c61 := by
  apply paid_of (fun t => match t with
    | none => (44,383,2840868514419277,7328053380)
    | (some 0) => (43,477,2852719291926666,8065293392)
    | (some 1) => (43,477,2751905679212874,8065293392)
    | (some 2) => (43,477,2674892430323971,8065293392)
    | (some 3) => (43,477,2615197896714174,8065293392)
    | (some 4) => (43,477,2570766352759637,8065293392)
    | (some 5) => (43,477,2536996919519749,8065293392)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid62 : Paid c62 := by
  apply paid_of (fun t => match t with
    | none => (44,383,2936130121655639,7541498950)
    | (some 0) => (43,477,2964677737767823,8314320340)
    | (some 1) => (43,477,2862244723711687,8314320340)
    | (some 2) => (43,477,2783520278148442,8314320340)
    | (some 3) => (43,477,2722465887881765,8314320340)
    | (some 4) => (43,477,2676997776241259,8314320340)
    | (some 5) => (43,477,2642617749477746,8314320340)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid63 : Paid c63 := by
  apply paid_of (fun t => match t with
    | none => (44,383,3032307538172344,7755773520)
    | (some 0) => (43,477,3078595091653027,8565203160)
    | (some 1) => (43,477,2974545739955204,8565203160)
    | (some 2) => (43,477,2894121070637127,8565203160)
    | (some 3) => (43,477,2831716101973699,8565203160)
    | (some 4) => (43,477,2785219370690844,8565203160)
    | (some 5) => (43,477,2750228750403706,8565203160)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid64 : Paid c64 := by
  apply paid_of (fun t => match t with
    | none => (60,611,701055978533095,2162993050)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid65 : Paid c65 := by
  apply paid_of (fun t => match t with
    | none => (60,534,834108337902831,2494192200)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid66 : Paid c66 := by
  apply paid_of (fun t => match t with
    | none => (60,498,994321168507149,2908576440)
    | (some 0) => (53,576,760599939196659,2944012416)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid67 : Paid c67 := by
  apply paid_of (fun t => match t with
    | none => (60,465,1159071663711698,3330680625)
    | (some 0) => (53,534,875827697298024,3322106010)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid68 : Paid c68 := by
  apply paid_of (fun t => match t with
    | none => (53,495,1264603460915622,3604926330)
    | (some 0) => (53,495,996855996912359,3709571364)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid69 : Paid c69 := by
  apply paid_of (fun t => match t with
    | none => (53,460,1357668247497005,3830952000)
    | (some 0) => (53,460,1077490023576413,3950205600)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid70 : Paid c70 := by
  apply paid_of (fun t => match t with
    | none => (53,460,1415972941540131,3980025995)
    | (some 0) => (49,581,1124225324359167,4090167634)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid71 : Paid c71 := by
  apply paid_of (fun t => match t with
    | none => (53,460,1773102967288300,4879866755)
    | (some 0) => (49,581,1410326017812034,4976607934)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid72 : Paid c72 := by
  apply paid_of (fun t => match t with
    | none => (53,439,1758893734153414,4836272540)
    | (some 0) => (49,551,1398927909321030,4909858474)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid73 : Paid c73 := by
  apply paid_of (fun t => match t with
    | none => (53,429,1513115075265820,4215105570)
    | (some 0) => (49,537,1201570615987902,4287284558)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid74 : Paid c74 := by
  apply paid_of (fun t => match t with
    | none => (53,410,1619212882364367,4475510625)
    | (some 0) => (49,510,1286379381358725,4522361500)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid75 : Paid c75 := by
  apply paid_of (fun t => match t with
    | none => (53,394,1668303115910369,4592514000)
    | (some 0) => (49,485,1325231876783021,4614844308)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid76 : Paid c76 := by
  apply paid_of (fun t => match t with
    | none => (49,473,1651055570841939,4553106535)
    | (some 0) => (49,473,1369296115721877,4736309878)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid77 : Paid c77 := by
  apply paid_of (fun t => match t with
    | none => (49,462,2096023483872901,5636221150)
    | (some 0) => (49,462,1778223686836125,5914866020)
    | (some 1) => (49,462,1667773016960144,5914866020)
    | (some 2) => (49,462,1604759220429656,5914866020)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid78 : Paid c78 := by
  apply paid_of (fun t => match t with
    | none => (49,395,2164439783562961,5773166315)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid79 : Paid c79 := by
  apply paid_of (fun t => match t with
    | none => (49,395,2281455371674369,6052347985)
    | (some 0) => (44,605,1964837905619953,6283853920)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid80 : Paid c80 := by
  apply paid_of (fun t => match t with
    | none => (49,395,2340436229192874,6192287000)
    | (some 0) => (44,605,2019487788832815,6424177200)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid81 : Paid c81 := by
  apply paid_of (fun t => match t with
    | none => (49,395,2399732462353248,6332458135)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid82 : Paid c82 := by
  apply paid_of (fun t => match t with
    | none => (49,395,2459344071155489,6472861390)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid83 : Paid c83 := by
  apply paid_of (fun t => match t with
    | none => (49,395,2640071242998394,6895463875)
    | (some 0) => (44,605,2302267395119657,7133043100)
    | (some 1) => (44,605,2184444699624587,7133043100)
    | (some 2) => (44,605,2109550251837961,7133043100)
    | (some 3) => (44,605,2053333779161201,7133043100)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid84 : Paid c84 := by
  apply paid_of (fun t => match t with
    | none => (49,383,2272797430758985,6026840125)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid85 : Paid c85 := by
  apply paid_of (fun t => match t with
    | none => (49,373,2623703707707267,6848152325)
    | (some 0) => (44,538,2266151296441103,6972312110)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid86 : Paid c86 := by
  apply paid_of (fun t => match t with
    | none => (49,368,2619983866022879,6837399700)
    | (some 0) => (44,524,2258605091635690,6938726530)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid87 : Paid c87 := by
  apply paid_of (fun t => match t with
    | none => (44,510,2475804500642314,6498933375)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid88 : Paid c88 := by
  apply paid_of (fun t => match t with
    | none => (44,498,2466876894653105,6473127075)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid89 : Paid c89 := by
  apply paid_of (fun t => match t with
    | none => (44,467,3004645204656775,7683292950)
    | (some 0) => (44,467,2828889545476727,8242625460)
    | (some 1) => (44,467,2703441817635570,8242625460)
    | (some 2) => (44,467,2616930127047928,8242625460)
    | (some 3) => (44,467,2551295518313951,8242625460)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid90 : Paid c90 := by
  apply paid_of (fun t => match t with
    | none => (44,402,3480494096099750,8705258560)
    | (some 0) => (44,402,3378165534257176,9412653248)
    | (some 1) => (44,402,3244091277343104,9412653248)
    | (some 2) => (44,402,3147298017691991,9412653248)
    | (some 3) => (44,402,3073460006899620,9412653248)
    | (some 4) => (44,402,3019730108784949,9412653248)
    | (some 5) => (44,402,2971184375875432,9412653248)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid91 : Paid c91 := by
  apply paid_of (fun t => match t with
    | none => (44,402,3540417667661064,8835677475)
    | (some 0) => (44,402,3446903870643713,9563096830)
    | (some 1) => (44,402,3311651748638280,9563096830)
    | (some 2) => (44,402,3213722416455384,9563096830)
    | (some 3) => (44,402,3138993615450181,9563096830)
    | (some 4) => (44,402,3084597352758417,9563096830)
    | (some 5) => (44,402,3035583523124993,9563096830)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid92 : Paid c92 := by
  apply paid_of (fun t => match t with
    | none => (44,367,3571834284536879,8887988690)
    | (some 0) => (41,653,3466788996202629,9430649380)
    | (some 1) => (43,441,3336793713016692,9514146900)
    | (some 2) => (43,441,3237848760021736,9514146900)
    | (some 3) => (43,441,3162086574941877,9514146900)
    | (some 4) => (41,653,3106954112923818,9430649380)
    | (some 5) => (43,441,3058564328142450,9514146900)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid93 : Paid c93 := by
  apply paid_of (fun t => match t with
    | none => (43,441,3639174488178369,9029495780)
    | (some 0) => (41,653,3599774219404808,9706483912)
    | (some 1) => (41,653,3468646796269907,9706483912)
    | (some 2) => (41,653,3367579204907268,9706483912)
    | (some 3) => (41,653,3289879862595297,9706483912)
    | (some 4) => (41,653,3232634995585602,9706483912)
    | (some 5) => (41,653,3185275686807003,9706483912)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid94 : Paid c94 := by
  apply paid_of (fun t => match t with
    | none => (43,441,3757743000125793,9283522150)
    | (some 0) => (41,653,3735001078603685,9984019660)
    | (some 1) => (41,653,3601978067555804,9984019660)
    | (some 2) => (41,653,3498678032309173,9984019660)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid95 : Paid c95 := by
  apply paid_of (fun t => match t with
    | none => (60,524,758478966175513,2253343150)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid96 : Paid c96 := by
  apply paid_of (fun t => match t with
    | none => (60,481,869989429438125,2535272785)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid97 : Paid c97 := by
  apply paid_of (fun t => match t with
    | none => (53,511,1184951014297382,3366517420)
    | (some 0) => (53,511,922412467996206,3425017936)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid98 : Paid c98 := by
  apply paid_of (fun t => match t with
    | none => (53,467,1217426491676195,3433797950)
    | (some 0) => (53,467,957639793692526,3496240460)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid99 : Paid c99 := by
  apply paid_of (fun t => match t with
    | none => (53,458,1629903500643441,4481325485)
    | (some 0) => (49,550,1259914643198606,4524914628)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid100 : Paid c100 := by
  apply paid_of (fun t => match t with
    | none => (53,458,1701332760365674,4660576200)
    | (some 0) => (49,550,1313024467753724,4697415200)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid101 : Paid c101 := by
  apply paid_of (fun t => match t with
    | none => (53,458,1918098873300207,5199870285)
    | (some 0) => (49,550,1477494329013830,5218164692)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid102 : Paid c102 := by
  apply paid_of (fun t => match t with
    | none => (49,492,1809564562229436,4918627560)
    | (some 0) => (49,492,1453036419495557,5062880248)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid103 : Paid c103 := by
  apply paid_of (fun t => match t with
    | none => (49,483,1801739618754957,4895674545)
    | (some 0) => (49,483,1449241462032425,5038784386)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid104 : Paid c104 := by
  apply paid_of (fun t => match t with
    | none => (49,458,2048704342748345,5489237810)
    | (some 0) => (49,458,1666113218422299,5670205148)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid105 : Paid c105 := by
  apply paid_of (fun t => match t with
    | none => (49,458,2533344437071662,6648487300)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid106 : Paid c106 := by
  apply paid_of (fun t => match t with
    | none => (49,458,2604076320084018,6815022850)
    | (some 0) => (49,458,2162062354060659,7092894780)
    | (some 1) => (49,458,2041406660367957,7092894780)
    | (some 2) => (49,458,1962855198226503,7092894780)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid107 : Paid c107 := by
  apply paid_of (fun t => match t with
    | none => (49,427,2575469196904180,6734420525)
    | (some 0) => (44,615,2141189063704907,6911631900)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid108 : Paid c108 := by
  apply paid_of (fun t => match t with
    | none => (49,385,2536712355922258,6625217375)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid109 : Paid c109 := by
  apply paid_of (fun t => match t with
    | none => (49,380,2817381473867576,7279387160)
    | (some 0) => (44,522,2341818633135835,7303305078)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid110 : Paid c110 := by
  apply paid_of (fun t => match t with
    | none => (44,522,3085911627052676,7885791675)
    | (some 0) => (44,522,2742054264759397,8294980590)
    | (some 1) => (44,522,2614846259954567,8294980590)
    | (some 2) => (44,522,2521880586064634,8294980590)
    | (some 3) => (44,522,2452495474988465,8294980590)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid111 : Paid c111 := by
  apply paid_of (fun t => match t with
    | none => (44,484,3049155806959703,7785413725)
    | (some 0) => (44,484,2717232999394151,8185161730)
    | (some 1) => (44,484,2591269993955528,8185161730)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid112 : Paid c112 := by
  apply paid_of (fun t => match t with
    | none => (44,440,3691695042210705,9190399625)
    | (some 0) => (44,440,3407848856067848,9741533450)
    | (some 1) => (44,440,3270061575790706,9741533450)
    | (some 2) => (44,440,3162785082978543,9741533450)
    | (some 3) => (44,440,3081992721800711,9741533450)
    | (some 4) => (44,440,3024237762041241,9741533450)
    | (some 5) => (44,440,2965261480213186,9741533450)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid113 : Paid c113 := by
  apply paid_of (fun t => match t with
    | none => (44,391,3996120156469202,9826296700)
    | (some 0) => (43,479,3750470274231558,10390388240)
    | (some 1) => (43,479,3609224037819355,10390388240)
    | (some 2) => (43,479,3494970064443764,10390388240)
    | (some 3) => (43,479,3408468651667647,10390388240)
    | (some 4) => (43,479,3346142432218470,10390388240)
    | (some 5) => (43,479,3285695458090709,10390388240)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid114 : Paid c114 := by
  apply paid_of (fun t => match t with
    | none => (44,391,4140059415673658,10134692590)
    | (some 0) => (43,479,3907515304923271,10726302364)
    | (some 1) => (43,479,3763780181972075,10726302364)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid115 : Paid c115 := by
  apply paid_of (fun t => match t with
    | none => (44,391,4285336083938458,10443917480)
    | (some 0) => (43,479,4067488810726422,11064072360)
    | (some 1) => (43,479,3921267864936892,11064072360)
    | (some 2) => (43,479,3801388758181451,11064072360)
    | (some 3) => (43,479,3710475772375013,11064072360)
    | (some 4) => (43,479,3644842741994220,11064072360)
    | (some 5) => (43,479,3582102725636958,11064072360)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid116 : Paid c116 := by
  apply paid_of (fun t => match t with
    | none => (44,391,4431950161263601,10753971370)
    | (some 0) => (43,479,4230390791641011,11403698228)
    | (some 1) => (43,479,4081687086713804,11403698228)
    | (some 2) => (43,479,3959011872647705,11403698228)
    | (some 3) => (43,479,3865907017716296,11403698228)
    | (some 4) => (43,479,3798632503935129,11403698228)
    | (some 5) => (43,479,3734745966463116,11403698228)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid117 : Paid c117 := by
  apply paid_of (fun t => match t with
    | none => (60,466,784056696209769,2278401160)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid118 : Paid c118 := by
  apply paid_of (fun t => match t with
    | none => (60,442,932152577412979,2661574020)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid119 : Paid c119 := by
  apply paid_of (fun t => match t with
    | none => (53,459,1059964124754966,2997922120)
    | (some 0) => (53,459,861767412891694,3029148896)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid120 : Paid c120 := by
  apply paid_of (fun t => match t with
    | none => (53,447,1781496146095134,4832805910)
    | (some 0) => (49,519,1356558967159131,4822599390)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid121 : Paid c121 := by
  apply paid_of (fun t => match t with
    | none => (49,459,1904171548286240,5119189100)
    | (some 0) => (49,459,1510713151944617,5231707080)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid122 : Paid c122 := by
  apply paid_of (fun t => match t with
    | none => (49,459,2377238237198992,6267386990)
    | (some 0) => (49,459,1896848093176438,6437776092)
    | (some 1) => (49,459,1785816769013245,6437776092)
    | (some 2) => (49,459,1707695160630900,6437776092)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid123 : Paid c123 := by
  apply paid_of (fun t => match t with
    | none => (49,440,2356476904422103,6209365360)
    | (some 0) => (49,440,1886704950238502,6377027088)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid124 : Paid c124 := by
  apply paid_of (fun t => match t with
    | none => (49,407,2400511877233682,6300554145)
    | (some 0) => (44,540,1925538867149317,6349028130)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid125 : Paid c125 := by
  apply paid_of (fun t => match t with
    | none => (49,407,3225284891029469,8232952695)
    | (some 0) => (44,540,2617529327952268,8200730530)
    | (some 1) => (44,540,2494466083490818,8200730530)
    | (some 2) => (44,540,2397180606351567,8200730530)
    | (some 3) => (44,540,2325572033404012,8200730530)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid126 : Paid c126 := by
  apply paid_of (fun t => match t with
    | none => (49,402,3051167692702602,7829160650)
    | (some 0) => (44,532,2466878683286308,7800249170)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid127 : Paid c127 := by
  apply paid_of (fun t => match t with
    | none => (44,475,3009260766177223,7700006000)
    | (some 0) => (44,475,2574100516744571,7985993800)
    | (some 1) => (44,475,2453184813806912,7985993800)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid128 : Paid c128 := by
  apply paid_of (fun t => match t with
    | none => (44,462,3070632319439845,7833886120)
    | (some 0) => (44,462,2638544943292993,8130120896)
    | (some 1) => (44,462,2516634938645725,8130120896)
    | (some 2) => (44,462,2417739537032745,8130120896)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid129 : Paid c129 := by
  apply paid_of (fun t => match t with
    | none => (44,462,3147332032956088,8008265235)
    | (some 0) => (44,462,2712562568187886,8317678638)
    | (some 1) => (44,462,2589229519451416,8317678638)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid130 : Paid c130 := by
  apply paid_of (fun t => match t with
    | none => (44,462,3379753486795330,8532646080)
    | (some 0) => (44,462,2939942434513658,8883251664)
    | (some 1) => (44,462,2812344849060569,8883251664)
    | (some 2) => (44,462,2706504933597146,8883251664)
    | (some 3) => (44,462,2627963410583713,8883251664)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid131 : Paid c131 := by
  apply paid_of (fun t => match t with
    | none => (44,462,3774863733641483,9410759155)
    | (some 0) => (44,462,3336665621995765,9835539374)
    | (some 1) => (44,462,3201975791896891,9835539374)
    | (some 2) => (44,462,3087516953935554,9835539374)
    | (some 3) => (44,462,3002264283254133,9835539374)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid132 : Paid c132 := by
  apply paid_of (fun t => match t with
    | none => (44,456,3450920123839595,8689108785)
    | (some 0) => (44,456,3013063268765039,9052572778)
    | (some 1) => (44,456,2884243937525602,9052572778)
    | (some 2) => (44,456,2776684987217615,9052572778)
    | (some 3) => (44,456,2696783994798499,9052572778)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid133 : Paid c133 := by
  apply paid_of (fun t => match t with
    | none => (44,450,3443838866613919,8670363375)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid134 : Paid c134 := by
  apply paid_of (fun t => match t with
    | none => (44,450,3522412141494100,8845729000)
    | (some 0) => (44,450,3086925554266491,9222261200)
    | (some 1) => (44,450,2956885241208219,9222261200)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid135 : Paid c135 := by
  apply paid_of (fun t => match t with
    | none => (44,450,3601372357411241,9021301875)
    | (some 0) => (44,450,3166123660917061,9412602750)
    | (some 1) => (44,450,3034664899321554,9412602750)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid136 : Paid c136 := by
  apply paid_of (fun t => match t with
    | none => (44,434,3821280027975049,9498944640)
    | (some 0) => (44,434,3396206797116355,9931967712)
    | (some 1) => (44,434,3261025911065989,9931967712)
    | (some 2) => (44,434,3144899284738614,9931967712)
    | (some 3) => (44,434,3058252538097064,9931967712)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid137 : Paid c137 := by
  apply paid_of (fun t => match t with
    | none => (44,419,3803190874673882,9451770240)
    | (some 0) => (44,419,3384171189207023,9880818192)
    | (some 1) => (44,419,3249485889662147,9880818192)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid138 : Paid c138 := by
  apply paid_of (fun t => match t with
    | none => (44,410,4034405785268417,9952795575)
    | (some 0) => (44,410,3626396600311229,10427242710)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid139 : Paid c139 := by
  apply paid_of (fun t => match t with
    | none => (44,410,4197719925180714,10306718475)
    | (some 0) => (44,410,3797133554365387,10814402030)
    | (some 1) => (44,410,3655676341792568,10814402030)
    | (some 2) => (44,410,3531054034911698,10814402030)
    | (some 3) => (44,410,3437715325053105,10814402030)
    | (some 4) => (44,410,3371496723147583,10814402030)
    | (some 5) => (44,410,3300468928695376,10814402030)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid140 : Paid c140 := by
  apply paid_of (fun t => match t with
    | none => (44,406,4029520257557302,9940165995)
    | (some 0) => (44,406,3623040651891053,10413486846)
    | (some 1) => (44,406,3484541003916700,10413486846)
    | (some 2) => (44,406,3363331940132525,10413486846)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid141 : Paid c141 := by
  apply paid_of (fun t => match t with
    | none => (53,447,1325658371682325,3662447430)
    | (some 0) => (53,447,1039956711914097,3698521644)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid142 : Paid c142 := by
  apply paid_of (fun t => match t with
    | none => (53,406,1368978133063081,3757350200)
    | (some 0) => (49,461,1083044542594002,3772292060)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid143 : Paid c143 := by
  apply paid_of (fun t => match t with
    | none => (49,461,1697720893167538,4596650590)
    | (some 0) => (49,461,1326108382078143,4662582372)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid144 : Paid c144 := by
  apply paid_of (fun t => match t with
    | none => (49,461,1784805086314455,4813548175)
    | (some 0) => (49,461,1389723235966401,4886508190)
    | _ => (0,0,0,0)) <;> decide +kernel
private theorem paid145 : Paid c145 := by
  apply paid_of (fun t => match t with
    | none => (53,402,1457309369056037,3981026085)
    | (some 0) => (49,456,1140110901190429,3976336064)
    | _ => (0,0,0,0)) <;> decide +kernel
def Good (xs : List Cell) : Prop := ∀ c ∈ xs, Paid c
private theorem cat {x : Cell} {xs : List Cell} (h : Paid x) (t : Good xs) : Good (x::xs) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl|h'
  · exact h
  · exact t _ h'
private theorem nil : Good [] := by simp [Good]

private theorem gb1_0 : Good b1_0 := cat paid0 (cat paid1 (cat paid32 (cat paid33 (cat paid64 (cat paid65 (cat paid95 (cat paid96 (cat paid117 (cat paid118 (nil))))))))))
private theorem gb1_1 : Good b1_1 := cat paid2 (cat paid3 (cat paid5 (cat paid7 (cat paid8 (cat paid10 (cat paid13 (cat paid34 (cat paid35 (cat paid36 (cat paid37 (cat paid39 (cat paid41 (cat paid66 (cat paid67 (cat paid68 (cat paid97 (cat paid98 (cat paid119 (nil)))))))))))))))))))
private theorem gb1_2 : Good b1_2 := cat paid16 (cat paid25 (cat paid27 (cat paid28 (cat paid29 (cat paid44 (cat paid52 (cat paid56 (cat paid59 (cat paid60 (cat paid61 (cat paid71 (cat paid77 (cat paid83 (cat paid89 (cat paid90 (cat paid101 (cat paid106 (cat paid110 (cat paid112 (cat paid113 (cat paid120 (cat paid122 (cat paid125 (cat paid128 (cat paid132 (cat paid141 (nil)))))))))))))))))))))))))))
private theorem gb2_0 : Good b2_0 := cat paid0 (cat paid1 (cat paid32 (cat paid33 (cat paid64 (cat paid65 (cat paid95 (cat paid96 (cat paid117 (cat paid118 (nil))))))))))
private theorem gb2_1 : Good b2_1 := cat paid2 (cat paid3 (cat paid5 (cat paid7 (cat paid8 (cat paid10 (cat paid13 (cat paid34 (cat paid35 (cat paid36 (cat paid37 (cat paid39 (cat paid41 (cat paid66 (cat paid67 (cat paid68 (cat paid97 (cat paid98 (cat paid119 (nil)))))))))))))))))))
private theorem gb2_2 : Good b2_2 := cat paid16 (cat paid25 (cat paid27 (cat paid28 (cat paid30 (cat paid44 (cat paid52 (cat paid56 (cat paid59 (cat paid60 (cat paid61 (cat paid71 (cat paid77 (cat paid83 (cat paid89 (cat paid91 (cat paid92 (cat paid101 (cat paid106 (cat paid110 (cat paid112 (cat paid114 (cat paid120 (cat paid122 (cat paid125 (cat paid129 (cat paid134 (cat paid141 (nil))))))))))))))))))))))))))))
private theorem gb3_0 : Good b3_0 := cat paid0 (cat paid1 (cat paid32 (cat paid33 (cat paid64 (cat paid65 (cat paid95 (cat paid96 (cat paid117 (cat paid118 (nil))))))))))
private theorem gb3_1 : Good b3_1 := cat paid2 (cat paid3 (cat paid5 (cat paid7 (cat paid8 (cat paid10 (cat paid13 (cat paid34 (cat paid35 (cat paid36 (cat paid37 (cat paid39 (cat paid41 (cat paid66 (cat paid67 (cat paid68 (cat paid97 (cat paid98 (cat paid119 (nil)))))))))))))))))))
private theorem gb3_2 : Good b3_2 := cat paid16 (cat paid25 (cat paid27 (cat paid28 (cat paid29 (cat paid44 (cat paid52 (cat paid56 (cat paid59 (cat paid60 (cat paid61 (cat paid71 (cat paid77 (cat paid83 (cat paid89 (cat paid90 (cat paid101 (cat paid106 (cat paid110 (cat paid112 (cat paid113 (cat paid120 (cat paid122 (cat paid125 (cat paid128 (cat paid132 (cat paid141 (nil)))))))))))))))))))))))))))
private theorem gb4_0 : Good b4_0 := cat paid0 (cat paid1 (cat paid32 (cat paid33 (cat paid64 (cat paid65 (cat paid95 (cat paid96 (cat paid117 (cat paid118 (nil))))))))))
private theorem gb4_1 : Good b4_1 := cat paid2 (cat paid3 (cat paid5 (cat paid7 (cat paid8 (cat paid10 (cat paid13 (cat paid34 (cat paid35 (cat paid36 (cat paid37 (cat paid39 (cat paid41 (cat paid66 (cat paid67 (cat paid68 (cat paid97 (cat paid98 (cat paid119 (nil)))))))))))))))))))
private theorem gb4_2 : Good b4_2 := cat paid16 (cat paid25 (cat paid27 (cat paid28 (cat paid31 (cat paid44 (cat paid52 (cat paid56 (cat paid59 (cat paid60 (cat paid63 (cat paid71 (cat paid77 (cat paid83 (cat paid89 (cat paid91 (cat paid93 (cat paid101 (cat paid106 (cat paid110 (cat paid112 (cat paid116 (cat paid120 (cat paid122 (cat paid125 (cat paid131 (cat paid139 (cat paid141 (cat paid143 (nil)))))))))))))))))))))))))))))
private theorem gb5_0 : Good b5_0 := cat paid0 (cat paid1 (cat paid32 (cat paid33 (cat paid64 (cat paid65 (cat paid95 (cat paid96 (cat paid117 (cat paid118 (nil))))))))))
private theorem gb5_1 : Good b5_1 := cat paid2 (cat paid3 (cat paid5 (cat paid7 (cat paid8 (cat paid11 (cat paid34 (cat paid35 (cat paid36 (cat paid37 (cat paid39 (cat paid41 (cat paid66 (cat paid67 (cat paid68 (cat paid97 (cat paid98 (cat paid119 (nil))))))))))))))))))
private theorem gb5_2 : Good b5_2 := cat paid16 (cat paid25 (cat paid27 (cat paid28 (cat paid29 (cat paid44 (cat paid52 (cat paid56 (cat paid59 (cat paid60 (cat paid61 (cat paid71 (cat paid77 (cat paid83 (cat paid89 (cat paid90 (cat paid101 (cat paid106 (cat paid110 (cat paid112 (cat paid113 (cat paid120 (cat paid122 (cat paid125 (cat paid128 (cat paid132 (cat paid141 (nil)))))))))))))))))))))))))))
private theorem gb6_0 : Good b6_0 := cat paid0 (cat paid1 (cat paid32 (cat paid33 (cat paid64 (cat paid65 (cat paid95 (cat paid96 (cat paid117 (cat paid118 (nil))))))))))
private theorem gb6_1 : Good b6_1 := cat paid2 (cat paid3 (cat paid5 (cat paid7 (cat paid8 (cat paid11 (cat paid34 (cat paid35 (cat paid36 (cat paid37 (cat paid39 (cat paid41 (cat paid66 (cat paid67 (cat paid68 (cat paid97 (cat paid98 (cat paid119 (nil))))))))))))))))))
private theorem gb6_2 : Good b6_2 := cat paid16 (cat paid25 (cat paid27 (cat paid28 (cat paid30 (cat paid44 (cat paid52 (cat paid56 (cat paid59 (cat paid60 (cat paid61 (cat paid71 (cat paid77 (cat paid83 (cat paid89 (cat paid91 (cat paid92 (cat paid101 (cat paid106 (cat paid110 (cat paid112 (cat paid114 (cat paid120 (cat paid122 (cat paid125 (cat paid129 (cat paid134 (cat paid141 (nil))))))))))))))))))))))))))))
private theorem gb7_0 : Good b7_0 := cat paid0 (cat paid1 (cat paid32 (cat paid33 (cat paid64 (cat paid65 (cat paid95 (cat paid96 (cat paid117 (cat paid118 (nil))))))))))
private theorem gb7_1 : Good b7_1 := cat paid2 (cat paid3 (cat paid5 (cat paid7 (cat paid8 (cat paid11 (cat paid34 (cat paid35 (cat paid36 (cat paid37 (cat paid39 (cat paid41 (cat paid66 (cat paid67 (cat paid68 (cat paid97 (cat paid98 (cat paid119 (nil))))))))))))))))))
private theorem gb7_2 : Good b7_2 := cat paid16 (cat paid25 (cat paid27 (cat paid28 (cat paid29 (cat paid44 (cat paid52 (cat paid56 (cat paid59 (cat paid60 (cat paid61 (cat paid71 (cat paid77 (cat paid83 (cat paid89 (cat paid90 (cat paid101 (cat paid106 (cat paid110 (cat paid112 (cat paid113 (cat paid120 (cat paid122 (cat paid125 (cat paid128 (cat paid132 (cat paid141 (nil)))))))))))))))))))))))))))
private theorem gb8_0 : Good b8_0 := cat paid0 (cat paid1 (cat paid32 (cat paid33 (cat paid64 (cat paid65 (cat paid95 (cat paid96 (cat paid117 (cat paid118 (nil))))))))))
private theorem gb8_1 : Good b8_1 := cat paid2 (cat paid3 (cat paid5 (cat paid7 (cat paid8 (cat paid10 (cat paid13 (cat paid34 (cat paid35 (cat paid36 (cat paid37 (cat paid39 (cat paid41 (cat paid66 (cat paid67 (cat paid68 (cat paid97 (cat paid98 (cat paid119 (nil)))))))))))))))))))
private theorem gb8_2 : Good b8_2 := cat paid16 (cat paid25 (cat paid27 (cat paid28 (cat paid30 (cat paid44 (cat paid52 (cat paid56 (cat paid59 (cat paid60 (cat paid62 (cat paid71 (cat paid77 (cat paid83 (cat paid89 (cat paid91 (cat paid92 (cat paid101 (cat paid106 (cat paid110 (cat paid112 (cat paid115 (cat paid120 (cat paid122 (cat paid125 (cat paid130 (cat paid136 (cat paid141 (cat paid142 (cat paid145 (nil))))))))))))))))))))))))))))))
private theorem gb9_0 : Good b9_0 := cat paid0 (cat paid1 (cat paid32 (cat paid33 (cat paid64 (cat paid65 (cat paid95 (cat paid96 (cat paid117 (cat paid118 (nil))))))))))
private theorem gb9_1 : Good b9_1 := cat paid2 (cat paid3 (cat paid5 (cat paid7 (cat paid8 (cat paid11 (cat paid34 (cat paid35 (cat paid36 (cat paid37 (cat paid39 (cat paid41 (cat paid66 (cat paid67 (cat paid68 (cat paid97 (cat paid98 (cat paid119 (nil))))))))))))))))))
private theorem gb9_2 : Good b9_2 := cat paid16 (cat paid25 (cat paid27 (cat paid28 (cat paid29 (cat paid44 (cat paid52 (cat paid56 (cat paid59 (cat paid60 (cat paid61 (cat paid71 (cat paid77 (cat paid83 (cat paid89 (cat paid90 (cat paid101 (cat paid106 (cat paid110 (cat paid112 (cat paid113 (cat paid120 (cat paid122 (cat paid125 (cat paid128 (cat paid132 (cat paid141 (nil)))))))))))))))))))))))))))
private theorem gb10_0 : Good b10_0 := cat paid0 (cat paid1 (cat paid32 (cat paid33 (cat paid64 (cat paid65 (cat paid95 (cat paid96 (cat paid117 (cat paid118 (nil))))))))))
private theorem gb10_1 : Good b10_1 := cat paid2 (cat paid3 (cat paid5 (cat paid7 (cat paid8 (cat paid11 (cat paid34 (cat paid35 (cat paid36 (cat paid37 (cat paid39 (cat paid41 (cat paid66 (cat paid67 (cat paid68 (cat paid97 (cat paid98 (cat paid119 (nil))))))))))))))))))
private theorem gb10_2 : Good b10_2 := cat paid16 (cat paid25 (cat paid27 (cat paid28 (cat paid30 (cat paid44 (cat paid52 (cat paid56 (cat paid59 (cat paid60 (cat paid61 (cat paid71 (cat paid77 (cat paid83 (cat paid89 (cat paid91 (cat paid92 (cat paid101 (cat paid106 (cat paid110 (cat paid112 (cat paid114 (cat paid120 (cat paid122 (cat paid125 (cat paid129 (cat paid134 (cat paid141 (nil))))))))))))))))))))))))))))
private theorem gb11_0 : Good b11_0 := cat paid0 (cat paid1 (cat paid32 (cat paid33 (cat paid64 (cat paid65 (cat paid95 (cat paid96 (cat paid117 (cat paid118 (nil))))))))))
private theorem gb11_1 : Good b11_1 := cat paid2 (cat paid3 (cat paid5 (cat paid7 (cat paid8 (cat paid11 (cat paid34 (cat paid35 (cat paid36 (cat paid37 (cat paid39 (cat paid41 (cat paid66 (cat paid67 (cat paid68 (cat paid97 (cat paid98 (cat paid119 (nil))))))))))))))))))
private theorem gb11_2 : Good b11_2 := cat paid16 (cat paid25 (cat paid27 (cat paid28 (cat paid29 (cat paid44 (cat paid52 (cat paid56 (cat paid59 (cat paid60 (cat paid61 (cat paid71 (cat paid77 (cat paid83 (cat paid89 (cat paid90 (cat paid101 (cat paid106 (cat paid110 (cat paid112 (cat paid113 (cat paid120 (cat paid122 (cat paid125 (cat paid128 (cat paid132 (cat paid141 (nil)))))))))))))))))))))))))))
private theorem gb12_0 : Good b12_0 := cat paid0 (cat paid1 (cat paid32 (cat paid33 (cat paid64 (cat paid65 (cat paid95 (cat paid96 (cat paid117 (cat paid118 (nil))))))))))
private theorem gb12_1 : Good b12_1 := cat paid2 (cat paid3 (cat paid5 (cat paid7 (cat paid8 (cat paid11 (cat paid34 (cat paid35 (cat paid36 (cat paid37 (cat paid39 (cat paid41 (cat paid66 (cat paid67 (cat paid68 (cat paid97 (cat paid98 (cat paid119 (nil))))))))))))))))))
private theorem gb12_2 : Good b12_2 := cat paid16 (cat paid25 (cat paid27 (cat paid28 (cat paid30 (cat paid44 (cat paid52 (cat paid56 (cat paid59 (cat paid60 (cat paid62 (cat paid71 (cat paid77 (cat paid83 (cat paid89 (cat paid91 (cat paid92 (cat paid101 (cat paid106 (cat paid110 (cat paid112 (cat paid115 (cat paid120 (cat paid122 (cat paid125 (cat paid130 (cat paid136 (cat paid141 (cat paid142 (cat paid145 (nil))))))))))))))))))))))))))))))
private theorem gb13_0 : Good b13_0 := cat paid0 (cat paid1 (cat paid32 (cat paid33 (cat paid64 (cat paid65 (cat paid95 (cat paid96 (cat paid117 (cat paid118 (nil))))))))))
private theorem gb13_1 : Good b13_1 := cat paid2 (cat paid3 (cat paid5 (cat paid7 (cat paid8 (cat paid11 (cat paid34 (cat paid35 (cat paid36 (cat paid37 (cat paid39 (cat paid41 (cat paid66 (cat paid67 (cat paid68 (cat paid97 (cat paid98 (cat paid119 (nil))))))))))))))))))
private theorem gb13_2 : Good b13_2 := cat paid16 (cat paid25 (cat paid27 (cat paid28 (cat paid29 (cat paid44 (cat paid52 (cat paid56 (cat paid59 (cat paid60 (cat paid61 (cat paid71 (cat paid77 (cat paid83 (cat paid89 (cat paid90 (cat paid101 (cat paid106 (cat paid110 (cat paid112 (cat paid113 (cat paid120 (cat paid122 (cat paid125 (cat paid128 (cat paid132 (cat paid141 (nil)))))))))))))))))))))))))))
private theorem gb14_0 : Good b14_0 := cat paid0 (cat paid1 (cat paid32 (cat paid33 (cat paid64 (cat paid65 (cat paid95 (cat paid96 (cat paid117 (cat paid118 (nil))))))))))
private theorem gb14_1 : Good b14_1 := cat paid2 (cat paid3 (cat paid5 (cat paid7 (cat paid8 (cat paid11 (cat paid34 (cat paid35 (cat paid36 (cat paid37 (cat paid39 (cat paid41 (cat paid66 (cat paid67 (cat paid68 (cat paid97 (cat paid98 (cat paid119 (nil))))))))))))))))))
private theorem gb14_2 : Good b14_2 := cat paid16 (cat paid25 (cat paid27 (cat paid28 (cat paid30 (cat paid44 (cat paid52 (cat paid56 (cat paid59 (cat paid60 (cat paid61 (cat paid71 (cat paid77 (cat paid83 (cat paid89 (cat paid91 (cat paid92 (cat paid101 (cat paid106 (cat paid110 (cat paid112 (cat paid114 (cat paid120 (cat paid122 (cat paid125 (cat paid129 (cat paid134 (cat paid141 (nil))))))))))))))))))))))))))))
private theorem gb15_0 : Good b15_0 := cat paid0 (cat paid1 (cat paid32 (cat paid33 (cat paid64 (cat paid65 (cat paid95 (cat paid96 (cat paid117 (cat paid118 (nil))))))))))
private theorem gb15_1 : Good b15_1 := cat paid2 (cat paid3 (cat paid5 (cat paid7 (cat paid8 (cat paid11 (cat paid34 (cat paid35 (cat paid36 (cat paid37 (cat paid39 (cat paid41 (cat paid66 (cat paid67 (cat paid68 (cat paid97 (cat paid98 (cat paid119 (nil))))))))))))))))))
private theorem gb15_2 : Good b15_2 := cat paid14 (cat paid17 (cat paid19 (cat paid20 (cat paid22 (cat paid23 (cat paid24 (cat paid26 (cat paid27 (cat paid28 (cat paid29 (cat paid43 (cat paid46 (cat paid47 (cat paid48 (cat paid49 (cat paid50 (cat paid51 (cat paid53 (cat paid56 (cat paid59 (cat paid60 (cat paid61 (cat paid70 (cat paid73 (cat paid74 (cat paid75 (cat paid76 (cat paid77 (cat paid82 (cat paid88 (cat paid89 (cat paid90 (cat paid99 (cat paid102 (cat paid106 (cat paid110 (cat paid112 (cat paid113 (cat paid120 (cat paid122 (cat paid125 (cat paid128 (cat paid132 (cat paid141 (nil)))))))))))))))))))))))))))))))))))))))))))))
private theorem gb16_0 : Good b16_0 := cat paid0 (cat paid1 (cat paid32 (cat paid33 (cat paid64 (cat paid65 (cat paid95 (cat paid96 (cat paid117 (cat paid118 (nil))))))))))
private theorem gb16_1 : Good b16_1 := cat paid2 (cat paid3 (cat paid4 (cat paid6 (cat paid7 (cat paid8 (cat paid9 (cat paid12 (cat paid13 (cat paid34 (cat paid35 (cat paid36 (cat paid37 (cat paid38 (cat paid40 (cat paid41 (cat paid66 (cat paid67 (cat paid68 (cat paid97 (cat paid98 (cat paid119 (nil))))))))))))))))))))))
private theorem gb16_2 : Good b16_2 := cat paid15 (cat paid18 (cat paid21 (cat paid24 (cat paid26 (cat paid27 (cat paid28 (cat paid31 (cat paid42 (cat paid45 (cat paid51 (cat paid53 (cat paid54 (cat paid57 (cat paid59 (cat paid60 (cat paid63 (cat paid69 (cat paid72 (cat paid77 (cat paid79 (cat paid85 (cat paid89 (cat paid91 (cat paid94 (cat paid100 (cat paid103 (cat paid104 (cat paid107 (cat paid109 (cat paid111 (cat paid112 (cat paid116 (cat paid120 (cat paid121 (cat paid123 (cat paid124 (cat paid126 (cat paid127 (cat paid129 (cat paid135 (cat paid137 (cat paid140 (cat paid141 (cat paid144 (nil)))))))))))))))))))))))))))))))))))))))))))))
private theorem gb17_0 : Good b17_0 := cat paid0 (cat paid1 (cat paid32 (cat paid33 (cat paid64 (cat paid65 (cat paid95 (cat paid96 (cat paid117 (cat paid118 (nil))))))))))
private theorem gb17_1 : Good b17_1 := cat paid2 (cat paid3 (cat paid5 (cat paid7 (cat paid8 (cat paid11 (cat paid34 (cat paid35 (cat paid36 (cat paid37 (cat paid39 (cat paid41 (cat paid66 (cat paid67 (cat paid68 (cat paid97 (cat paid98 (cat paid119 (nil))))))))))))))))))
private theorem gb17_2 : Good b17_2 := cat paid16 (cat paid25 (cat paid27 (cat paid28 (cat paid29 (cat paid44 (cat paid52 (cat paid56 (cat paid59 (cat paid60 (cat paid61 (cat paid71 (cat paid77 (cat paid83 (cat paid89 (cat paid90 (cat paid101 (cat paid106 (cat paid110 (cat paid112 (cat paid113 (cat paid120 (cat paid122 (cat paid125 (cat paid128 (cat paid132 (cat paid141 (nil)))))))))))))))))))))))))))
private theorem gb18_0 : Good b18_0 := cat paid0 (cat paid1 (cat paid32 (cat paid33 (cat paid64 (cat paid65 (cat paid95 (cat paid96 (cat paid117 (cat paid118 (nil))))))))))
private theorem gb18_1 : Good b18_1 := cat paid2 (cat paid3 (cat paid5 (cat paid7 (cat paid8 (cat paid11 (cat paid34 (cat paid35 (cat paid36 (cat paid37 (cat paid39 (cat paid41 (cat paid66 (cat paid67 (cat paid68 (cat paid97 (cat paid98 (cat paid119 (nil))))))))))))))))))
private theorem gb18_2 : Good b18_2 := cat paid16 (cat paid25 (cat paid27 (cat paid28 (cat paid30 (cat paid44 (cat paid52 (cat paid56 (cat paid59 (cat paid60 (cat paid61 (cat paid71 (cat paid77 (cat paid83 (cat paid89 (cat paid91 (cat paid92 (cat paid101 (cat paid106 (cat paid110 (cat paid112 (cat paid114 (cat paid120 (cat paid122 (cat paid125 (cat paid129 (cat paid134 (cat paid141 (nil))))))))))))))))))))))))))))
private theorem gb19_0 : Good b19_0 := cat paid0 (cat paid1 (cat paid32 (cat paid33 (cat paid64 (cat paid65 (cat paid95 (cat paid96 (cat paid117 (cat paid118 (nil))))))))))
private theorem gb19_1 : Good b19_1 := cat paid2 (cat paid3 (cat paid5 (cat paid7 (cat paid8 (cat paid11 (cat paid34 (cat paid35 (cat paid36 (cat paid37 (cat paid39 (cat paid41 (cat paid66 (cat paid67 (cat paid68 (cat paid97 (cat paid98 (cat paid119 (nil))))))))))))))))))
private theorem gb19_2 : Good b19_2 := cat paid16 (cat paid25 (cat paid27 (cat paid28 (cat paid29 (cat paid44 (cat paid52 (cat paid56 (cat paid59 (cat paid60 (cat paid61 (cat paid71 (cat paid77 (cat paid83 (cat paid89 (cat paid90 (cat paid101 (cat paid106 (cat paid110 (cat paid112 (cat paid113 (cat paid120 (cat paid122 (cat paid125 (cat paid128 (cat paid132 (cat paid141 (nil)))))))))))))))))))))))))))
private theorem gb20_0 : Good b20_0 := cat paid0 (cat paid1 (cat paid32 (cat paid33 (cat paid64 (cat paid65 (cat paid95 (cat paid96 (cat paid117 (cat paid118 (nil))))))))))
private theorem gb20_1 : Good b20_1 := cat paid2 (cat paid3 (cat paid5 (cat paid7 (cat paid8 (cat paid11 (cat paid34 (cat paid35 (cat paid36 (cat paid37 (cat paid39 (cat paid41 (cat paid66 (cat paid67 (cat paid68 (cat paid97 (cat paid98 (cat paid119 (nil))))))))))))))))))
private theorem gb20_2 : Good b20_2 := cat paid16 (cat paid25 (cat paid27 (cat paid28 (cat paid31 (cat paid44 (cat paid52 (cat paid56 (cat paid59 (cat paid60 (cat paid63 (cat paid71 (cat paid77 (cat paid83 (cat paid89 (cat paid91 (cat paid93 (cat paid101 (cat paid106 (cat paid110 (cat paid112 (cat paid116 (cat paid120 (cat paid122 (cat paid125 (cat paid131 (cat paid138 (cat paid141 (cat paid143 (nil)))))))))))))))))))))))))))))
private theorem gb21_0 : Good b21_0 := cat paid0 (cat paid1 (cat paid32 (cat paid33 (cat paid64 (cat paid65 (cat paid95 (cat paid96 (cat paid117 (cat paid118 (nil))))))))))
private theorem gb21_1 : Good b21_1 := cat paid2 (cat paid3 (cat paid5 (cat paid7 (cat paid8 (cat paid11 (cat paid34 (cat paid35 (cat paid36 (cat paid37 (cat paid39 (cat paid41 (cat paid66 (cat paid67 (cat paid68 (cat paid97 (cat paid98 (cat paid119 (nil))))))))))))))))))
private theorem gb21_2 : Good b21_2 := cat paid16 (cat paid25 (cat paid27 (cat paid28 (cat paid29 (cat paid44 (cat paid52 (cat paid56 (cat paid59 (cat paid60 (cat paid61 (cat paid71 (cat paid77 (cat paid83 (cat paid89 (cat paid90 (cat paid101 (cat paid106 (cat paid110 (cat paid112 (cat paid113 (cat paid120 (cat paid122 (cat paid125 (cat paid128 (cat paid132 (cat paid141 (nil)))))))))))))))))))))))))))
private theorem gb22_0 : Good b22_0 := cat paid0 (cat paid1 (cat paid32 (cat paid33 (cat paid64 (cat paid65 (cat paid95 (cat paid96 (cat paid117 (cat paid118 (nil))))))))))
private theorem gb22_1 : Good b22_1 := cat paid2 (cat paid3 (cat paid5 (cat paid7 (cat paid8 (cat paid11 (cat paid34 (cat paid35 (cat paid36 (cat paid37 (cat paid39 (cat paid41 (cat paid66 (cat paid67 (cat paid68 (cat paid97 (cat paid98 (cat paid119 (nil))))))))))))))))))
private theorem gb22_2 : Good b22_2 := cat paid16 (cat paid25 (cat paid27 (cat paid28 (cat paid30 (cat paid44 (cat paid52 (cat paid56 (cat paid59 (cat paid60 (cat paid61 (cat paid71 (cat paid77 (cat paid83 (cat paid89 (cat paid91 (cat paid92 (cat paid101 (cat paid106 (cat paid110 (cat paid112 (cat paid114 (cat paid120 (cat paid122 (cat paid125 (cat paid129 (cat paid134 (cat paid141 (nil))))))))))))))))))))))))))))
private theorem gb23_0 : Good b23_0 := cat paid0 (cat paid1 (cat paid32 (cat paid33 (cat paid64 (cat paid65 (cat paid95 (cat paid96 (cat paid117 (cat paid118 (nil))))))))))
private theorem gb23_1 : Good b23_1 := cat paid2 (cat paid3 (cat paid5 (cat paid7 (cat paid8 (cat paid11 (cat paid34 (cat paid35 (cat paid36 (cat paid37 (cat paid39 (cat paid41 (cat paid66 (cat paid67 (cat paid68 (cat paid97 (cat paid98 (cat paid119 (nil))))))))))))))))))
private theorem gb23_2 : Good b23_2 := cat paid16 (cat paid25 (cat paid27 (cat paid28 (cat paid29 (cat paid44 (cat paid52 (cat paid56 (cat paid59 (cat paid60 (cat paid61 (cat paid71 (cat paid77 (cat paid83 (cat paid89 (cat paid90 (cat paid101 (cat paid106 (cat paid110 (cat paid112 (cat paid113 (cat paid120 (cat paid122 (cat paid125 (cat paid128 (cat paid132 (cat paid141 (nil)))))))))))))))))))))))))))
private theorem gb24_0 : Good b24_0 := cat paid0 (cat paid1 (cat paid32 (cat paid33 (cat paid64 (cat paid65 (cat paid95 (cat paid96 (cat paid117 (cat paid118 (nil))))))))))
private theorem gb24_1 : Good b24_1 := cat paid2 (cat paid3 (cat paid5 (cat paid7 (cat paid8 (cat paid11 (cat paid34 (cat paid35 (cat paid36 (cat paid37 (cat paid39 (cat paid41 (cat paid66 (cat paid67 (cat paid68 (cat paid97 (cat paid98 (cat paid119 (nil))))))))))))))))))
private theorem gb24_2 : Good b24_2 := cat paid14 (cat paid17 (cat paid19 (cat paid20 (cat paid22 (cat paid23 (cat paid24 (cat paid26 (cat paid27 (cat paid28 (cat paid30 (cat paid43 (cat paid46 (cat paid47 (cat paid48 (cat paid49 (cat paid50 (cat paid51 (cat paid53 (cat paid56 (cat paid59 (cat paid60 (cat paid62 (cat paid70 (cat paid73 (cat paid74 (cat paid75 (cat paid76 (cat paid77 (cat paid80 (cat paid86 (cat paid89 (cat paid91 (cat paid92 (cat paid99 (cat paid102 (cat paid106 (cat paid110 (cat paid112 (cat paid115 (cat paid120 (cat paid122 (cat paid125 (cat paid130 (cat paid136 (cat paid141 (cat paid142 (cat paid145 (nil))))))))))))))))))))))))))))))))))))))))))))))))
private theorem gb25_0 : Good b25_0 := cat paid0 (cat paid1 (cat paid32 (cat paid33 (cat paid64 (cat paid65 (cat paid95 (cat paid96 (cat paid117 (cat paid118 (nil))))))))))
private theorem gb25_1 : Good b25_1 := cat paid2 (cat paid3 (cat paid5 (cat paid7 (cat paid8 (cat paid11 (cat paid34 (cat paid35 (cat paid36 (cat paid37 (cat paid39 (cat paid41 (cat paid66 (cat paid67 (cat paid68 (cat paid97 (cat paid98 (cat paid119 (nil))))))))))))))))))
private theorem gb25_2 : Good b25_2 := cat paid16 (cat paid25 (cat paid27 (cat paid28 (cat paid29 (cat paid44 (cat paid52 (cat paid56 (cat paid59 (cat paid60 (cat paid61 (cat paid71 (cat paid77 (cat paid83 (cat paid89 (cat paid90 (cat paid101 (cat paid106 (cat paid110 (cat paid112 (cat paid113 (cat paid120 (cat paid122 (cat paid125 (cat paid128 (cat paid132 (cat paid141 (nil)))))))))))))))))))))))))))
private theorem gb26_0 : Good b26_0 := cat paid0 (cat paid1 (cat paid32 (cat paid33 (cat paid64 (cat paid65 (cat paid95 (cat paid96 (cat paid117 (cat paid118 (nil))))))))))
private theorem gb26_1 : Good b26_1 := cat paid2 (cat paid3 (cat paid5 (cat paid7 (cat paid8 (cat paid11 (cat paid34 (cat paid35 (cat paid36 (cat paid37 (cat paid39 (cat paid41 (cat paid66 (cat paid67 (cat paid68 (cat paid97 (cat paid98 (cat paid119 (nil))))))))))))))))))
private theorem gb26_2 : Good b26_2 := cat paid16 (cat paid25 (cat paid27 (cat paid28 (cat paid30 (cat paid44 (cat paid52 (cat paid56 (cat paid59 (cat paid60 (cat paid61 (cat paid71 (cat paid77 (cat paid83 (cat paid89 (cat paid91 (cat paid92 (cat paid101 (cat paid106 (cat paid110 (cat paid112 (cat paid114 (cat paid120 (cat paid122 (cat paid125 (cat paid129 (cat paid134 (cat paid141 (nil))))))))))))))))))))))))))))
private theorem gb27_0 : Good b27_0 := cat paid0 (cat paid1 (cat paid32 (cat paid33 (cat paid64 (cat paid65 (cat paid95 (cat paid96 (cat paid117 (cat paid118 (nil))))))))))
private theorem gb27_1 : Good b27_1 := cat paid2 (cat paid3 (cat paid5 (cat paid7 (cat paid8 (cat paid11 (cat paid34 (cat paid35 (cat paid36 (cat paid37 (cat paid39 (cat paid41 (cat paid66 (cat paid67 (cat paid68 (cat paid97 (cat paid98 (cat paid119 (nil))))))))))))))))))
private theorem gb27_2 : Good b27_2 := cat paid16 (cat paid25 (cat paid27 (cat paid28 (cat paid29 (cat paid44 (cat paid52 (cat paid56 (cat paid59 (cat paid60 (cat paid61 (cat paid71 (cat paid77 (cat paid83 (cat paid89 (cat paid90 (cat paid101 (cat paid106 (cat paid110 (cat paid112 (cat paid113 (cat paid120 (cat paid122 (cat paid125 (cat paid128 (cat paid132 (cat paid141 (nil)))))))))))))))))))))))))))
private theorem gb28_0 : Good b28_0 := cat paid0 (cat paid1 (cat paid32 (cat paid33 (cat paid64 (cat paid65 (cat paid95 (cat paid96 (cat paid117 (cat paid118 (nil))))))))))
private theorem gb28_1 : Good b28_1 := cat paid2 (cat paid3 (cat paid5 (cat paid7 (cat paid8 (cat paid11 (cat paid34 (cat paid35 (cat paid36 (cat paid37 (cat paid39 (cat paid41 (cat paid66 (cat paid67 (cat paid68 (cat paid97 (cat paid98 (cat paid119 (nil))))))))))))))))))
private theorem gb28_2 : Good b28_2 := cat paid14 (cat paid17 (cat paid19 (cat paid20 (cat paid22 (cat paid23 (cat paid24 (cat paid26 (cat paid27 (cat paid28 (cat paid30 (cat paid43 (cat paid46 (cat paid47 (cat paid48 (cat paid49 (cat paid50 (cat paid51 (cat paid53 (cat paid55 (cat paid58 (cat paid59 (cat paid60 (cat paid62 (cat paid70 (cat paid73 (cat paid74 (cat paid75 (cat paid76 (cat paid77 (cat paid78 (cat paid84 (cat paid85 (cat paid89 (cat paid91 (cat paid92 (cat paid99 (cat paid102 (cat paid105 (cat paid108 (cat paid110 (cat paid112 (cat paid115 (cat paid120 (cat paid122 (cat paid125 (cat paid130 (cat paid136 (cat paid141 (cat paid142 (cat paid145 (nil)))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem gb29_0 : Good b29_0 := cat paid0 (cat paid1 (cat paid32 (cat paid33 (cat paid64 (cat paid65 (cat paid95 (cat paid96 (cat paid117 (cat paid118 (nil))))))))))
private theorem gb29_1 : Good b29_1 := cat paid2 (cat paid3 (cat paid5 (cat paid7 (cat paid8 (cat paid11 (cat paid34 (cat paid35 (cat paid36 (cat paid37 (cat paid39 (cat paid41 (cat paid66 (cat paid67 (cat paid68 (cat paid97 (cat paid98 (cat paid119 (nil))))))))))))))))))
private theorem gb29_2 : Good b29_2 := cat paid14 (cat paid17 (cat paid19 (cat paid20 (cat paid22 (cat paid23 (cat paid24 (cat paid26 (cat paid27 (cat paid28 (cat paid29 (cat paid43 (cat paid46 (cat paid47 (cat paid48 (cat paid49 (cat paid50 (cat paid51 (cat paid53 (cat paid56 (cat paid59 (cat paid60 (cat paid61 (cat paid70 (cat paid73 (cat paid74 (cat paid75 (cat paid76 (cat paid77 (cat paid80 (cat paid86 (cat paid89 (cat paid90 (cat paid99 (cat paid102 (cat paid106 (cat paid110 (cat paid112 (cat paid113 (cat paid120 (cat paid122 (cat paid125 (cat paid128 (cat paid132 (cat paid141 (nil)))))))))))))))))))))))))))))))))))))))))))))
private theorem gb30_0 : Good b30_0 := cat paid0 (cat paid1 (cat paid32 (cat paid33 (cat paid64 (cat paid65 (cat paid95 (cat paid96 (cat paid117 (cat paid118 (nil))))))))))
private theorem gb30_1 : Good b30_1 := cat paid2 (cat paid3 (cat paid5 (cat paid7 (cat paid8 (cat paid11 (cat paid34 (cat paid35 (cat paid36 (cat paid37 (cat paid39 (cat paid41 (cat paid66 (cat paid67 (cat paid68 (cat paid97 (cat paid98 (cat paid119 (nil))))))))))))))))))
private theorem gb30_2 : Good b30_2 := cat paid14 (cat paid17 (cat paid19 (cat paid20 (cat paid22 (cat paid23 (cat paid24 (cat paid26 (cat paid27 (cat paid28 (cat paid30 (cat paid43 (cat paid46 (cat paid47 (cat paid48 (cat paid49 (cat paid50 (cat paid51 (cat paid53 (cat paid56 (cat paid59 (cat paid60 (cat paid61 (cat paid70 (cat paid73 (cat paid74 (cat paid75 (cat paid76 (cat paid77 (cat paid81 (cat paid87 (cat paid89 (cat paid91 (cat paid92 (cat paid99 (cat paid102 (cat paid106 (cat paid110 (cat paid112 (cat paid114 (cat paid120 (cat paid122 (cat paid125 (cat paid129 (cat paid134 (cat paid141 (nil))))))))))))))))))))))))))))))))))))))))))))))
private theorem gb31_0 : Good b31_0 := cat paid0 (cat paid1 (cat paid32 (cat paid33 (cat paid64 (cat paid65 (cat paid95 (cat paid96 (cat paid117 (cat paid118 (nil))))))))))
private theorem gb31_1 : Good b31_1 := cat paid2 (cat paid3 (cat paid5 (cat paid7 (cat paid8 (cat paid11 (cat paid34 (cat paid35 (cat paid36 (cat paid37 (cat paid39 (cat paid41 (cat paid66 (cat paid67 (cat paid68 (cat paid97 (cat paid98 (cat paid119 (nil))))))))))))))))))
private theorem gb31_2 : Good b31_2 := cat paid14 (cat paid17 (cat paid19 (cat paid20 (cat paid22 (cat paid23 (cat paid24 (cat paid26 (cat paid27 (cat paid28 (cat paid29 (cat paid43 (cat paid46 (cat paid47 (cat paid48 (cat paid49 (cat paid50 (cat paid51 (cat paid53 (cat paid56 (cat paid59 (cat paid60 (cat paid61 (cat paid70 (cat paid73 (cat paid74 (cat paid75 (cat paid76 (cat paid77 (cat paid81 (cat paid87 (cat paid89 (cat paid90 (cat paid99 (cat paid102 (cat paid106 (cat paid110 (cat paid112 (cat paid113 (cat paid120 (cat paid122 (cat paid125 (cat paid129 (cat paid133 (cat paid141 (nil)))))))))))))))))))))))))))))))))))))))))))))
theorem band_paid (sm d : Nat) (hl : 1 ≤ sm) (hh : sm ≤ 31) (hd : d ≤ 2) : Good (band sm d) := by
  interval_cases sm <;> interval_cases d
  · exact gb1_0
  · exact gb1_1
  · exact gb1_2
  · exact gb2_0
  · exact gb2_1
  · exact gb2_2
  · exact gb3_0
  · exact gb3_1
  · exact gb3_2
  · exact gb4_0
  · exact gb4_1
  · exact gb4_2
  · exact gb5_0
  · exact gb5_1
  · exact gb5_2
  · exact gb6_0
  · exact gb6_1
  · exact gb6_2
  · exact gb7_0
  · exact gb7_1
  · exact gb7_2
  · exact gb8_0
  · exact gb8_1
  · exact gb8_2
  · exact gb9_0
  · exact gb9_1
  · exact gb9_2
  · exact gb10_0
  · exact gb10_1
  · exact gb10_2
  · exact gb11_0
  · exact gb11_1
  · exact gb11_2
  · exact gb12_0
  · exact gb12_1
  · exact gb12_2
  · exact gb13_0
  · exact gb13_1
  · exact gb13_2
  · exact gb14_0
  · exact gb14_1
  · exact gb14_2
  · exact gb15_0
  · exact gb15_1
  · exact gb15_2
  · exact gb16_0
  · exact gb16_1
  · exact gb16_2
  · exact gb17_0
  · exact gb17_1
  · exact gb17_2
  · exact gb18_0
  · exact gb18_1
  · exact gb18_2
  · exact gb19_0
  · exact gb19_1
  · exact gb19_2
  · exact gb20_0
  · exact gb20_1
  · exact gb20_2
  · exact gb21_0
  · exact gb21_1
  · exact gb21_2
  · exact gb22_0
  · exact gb22_1
  · exact gb22_2
  · exact gb23_0
  · exact gb23_1
  · exact gb23_2
  · exact gb24_0
  · exact gb24_1
  · exact gb24_2
  · exact gb25_0
  · exact gb25_1
  · exact gb25_2
  · exact gb26_0
  · exact gb26_1
  · exact gb26_2
  · exact gb27_0
  · exact gb27_1
  · exact gb27_2
  · exact gb28_0
  · exact gb28_1
  · exact gb28_2
  · exact gb29_0
  · exact gb29_1
  · exact gb29_2
  · exact gb30_0
  · exact gb30_1
  · exact gb30_2
  · exact gb31_0
  · exact gb31_1
  · exact gb31_2
#print axioms band_paid
end Koala6980.Quick
