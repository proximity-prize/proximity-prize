import ProximityPrize.SubmissionBinaryLower.G51Charge
import ProximityPrize.SubmissionBinaryLower.G51LocalPE
import ProximityPrize.SubmissionBinaryLower.PE49Aux16BigR0
import ProximityPrize.SubmissionBinaryLower.PE49High16BigR0
import ProximityPrize.SubmissionBinaryLower.PE49Flat16BigR0
import ProximityPrize.SubmissionBinaryLower.PEEnvelope49
import ProximityPrize.SubmissionBinaryLower.EDApplyFast47
import ProximityPrize.SubmissionBinaryLower.JMass47
import ProximityPrize.SubmissionBinaryLower.GroupOfG45128Mid
import ProximityPrize.SubmissionBinaryLower.GroupOfAlphaTerminalLogArithmetic6430
import ProximityPrize.SubmissionBinaryLower.PackOfJEApply45
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
open ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 90000000
set_option maxRecDepth 8000

structure PriceBookE45:Prop where
  PE50High32MidR0:ValidED47 32 3 (dSpec47 3) ⟨34190,40111,27099,16950,68045,7967,826,844,0,0,124228,131952,57651,142146,134⟩
  PE50High32BigR0:ValidED47 32 3 (dSpec47 3) ⟨318403,422698,259063,149164,741000,25615,306,0,0,0,1157992,1317741,576640,0,1762⟩
  PE50High64MidR0:ValidED47 64 2 (dSpec47 2) ⟨338821,402480,272116,154124,709664,60357,0,9000,0,0,1184587,1317841,576540,839878,1516⟩
  PE50High64BigR0:ValidED47 64 2 (dSpec47 2) ⟨34263,39870,25887,15721,74100,3886,28,814,0,0,118453,131797,57664,0,157⟩
  PE49High128MidR0:ValidED47 128 3 (dSpec47 3) ⟨33157,41004,26959,15481,74100,5621,75,146,0,0,89277,119037,32678,89310,176⟩
  PE48High128MidR2:ValidED47 128 3 (dSpec47 3) ⟨1104368,1366233,898158,517212,2433763,187071,2653,4607,0,0,2951650,5664524,3193923,2915414,5871⟩
  PE49High128MidR2:ValidED47 128 3 (dSpec47 3) ⟨110190,136911,90190,51034,247000,18522,0,429,0,0,494000,646229,323074,435265,593⟩
  PE49High128BigR0:ValidED47 128 3 (dSpec47 3) ⟨109304,137797,88412,51336,247000,15345,189,0,0,0,296385,395381,108403,0,603⟩
  PE48High128BigR0:ValidED47 128 3 (dSpec47 3) ⟨3311518,4098783,2648968,1533736,7410000,444415,0,15571,0,0,10965549,13311590,6971917,0,17705⟩
  PE49High128BigR2:ValidED47 128 3 (dSpec47 3) ⟨34345,39856,26042,15512,74100,3923,0,601,0,0,148200,193839,96873,0,164⟩
  PE50High256OneR0:ValidED47 256 3 (dSpec47 3) ⟨329470,411731,269700,153369,741000,54182,0,323,0,0,1184539,1317841,576640,882931,1816⟩
  PE50High256TwoR0:ValidED47 256 3 (dSpec47 3) ⟨32986,41147,26967,15333,74100,5416,0,50,0,0,118732,131797,57664,83111,181⟩
  PE50High256ThreeR0:ValidED47 256 3 (dSpec47 3) ⟨110046,137155,89569,51367,247000,17845,111,104,0,0,394846,439414,192213,247000,604⟩
  PE50High256FourR0:ValidED47 256 3 (dSpec47 3) ⟨1099608,1370693,895693,514529,2470000,178449,1107,1037,0,0,3948465,4392436,1922135,2470001,6038⟩
  PE49High256FiveR0:ValidED47 256 3 (dSpec47 3) ⟨329482,411619,266267,154546,741000,48903,440,104,0,0,1175837,1133764,392663,0,1816⟩
  PE49High256FiveR1:ValidED47 256 3 (dSpec47 3) ⟨3298504,4112097,2652845,1558939,7410000,488150,9412,0,0,0,8917018,16232732,7010598,0,18115⟩
  PE50High256BigR0:ValidED47 256 3 (dSpec47 3) ⟨329482,411619,266267,154546,741000,48903,440,104,0,0,1184539,1317741,576640,0,1816⟩
  PE50High512OneR0:ValidED47 (-512) 3 (dSpec47 3) ⟨331773,409528,267447,155462,741000,52800,673,791,0,0,1231003,1317941,576640,1482000,1793⟩
  PE50High512TwoR0:ValidED47 (-512) 3 (dSpec47 3) ⟨110691,136610,89149,51720,247000,17600,225,264,0,0,396893,446006,198705,494000,598⟩
  PE49High1024OneR0:ValidED47 1024 3 (dSpec47 3) ⟨110229,136804,89380,51311,247000,17309,0,143,0,0,365849,448556,185361,294407,606⟩
  PE50High512BigR0:ValidED47 0 3 (dSpec47 3) ⟨1100588,1369713,890075,512675,2470000,166888,0,971,0,0,3859975,4434581,1964280,0,6071⟩
  PE50Aux32MidR0:Valid43 32 auxSpecE45 ⟨370516,370516,87569,354652,741000,197891,29301,0,0,94992,885495,1941452,970710,1417131,15832⟩
  PE49Aux32BigR0:Valid43 32 auxSpecE45 ⟨12358,12358,2009,11720,24700,7774,601,0,0,3732,37438,42471,17100,0,622⟩
  PE49Aux64MidR0:Valid43 64 auxSpecE45 ⟨37066,37066,7759,35182,60337,23140,1858,0,0,11112,112321,127833,50998,89629,1852⟩
  PE50Aux64BigR0:Valid43 64 auxSpecE45 ⟨12358,12358,2175,11723,24700,7734,613,0,0,3714,39496,43938,19221,0,619⟩
  PE49Aux128MidR0:Valid43 128 auxSpecE45 ⟨370516,370516,71565,351976,741000,231344,18596,0,0,111048,1154962,1124033,383000,741000,18508⟩
  PE49Aux128MidR1:Valid43 128 auxSpecE45 ⟨37066,37066,7255,35209,74100,22805,1966,0,0,10950,89182,162663,84592,74317,1825⟩
  PE50Aux128MidR2:Valid43 128 auxSpecE45 ⟨12358,12358,2382,11724,24700,7724,617,0,0,3708,49400,91555,54072,34668,618⟩
  PE49Aux128BigR0:Valid43 128 auxSpecE45 ⟨37052,37052,6715,35195,74100,23162,1851,0,0,11118,115496,113574,39469,0,1853⟩
  PE50Aux128BigR1:Valid43 128 auxSpecE45 ⟨12358,12358,2175,11723,24700,7734,613,0,0,3714,49400,91558,54074,0,619⟩
  PE50Aux128BigR2:Valid43 128 auxSpecE45 ⟨12358,12358,2271,11733,24700,7609,653,0,0,3654,29516,57073,32357,0,609⟩
  PE49Aux256OneR0:Valid43 256 auxSpecE45 ⟨12365,12368,2411,11721,24700,7631,646,0,0,3666,37429,43269,17640,34641,611⟩
  PE49Aux256TwoR0:Valid43 256 auxSpecE45 ⟨12365,12368,2411,11721,24700,7631,646,0,0,3666,37622,43660,18031,34641,611⟩
  PE49Aux256ThreeR0:Valid43 256 auxSpecE45 ⟨37066,37066,7190,35218,74100,22691,2002,0,0,10896,112111,129744,51673,70163,1816⟩
  PE49Aux256FourR0:Valid43 256 auxSpecE45 ⟨12352,12352,2396,11743,24700,7563,668,0,0,3630,37933,43271,17052,23187,605⟩
  PE49Aux256FiveR0:Valid43 256 auxSpecE45 ⟨37058,37058,6982,35226,74100,22698,2000,0,0,10896,112087,129818,51162,0,1816⟩
  PE50Aux256BigR0:Valid43 256 auxSpecE45 ⟨37080,37080,6974,35201,74100,22726,1991,0,0,10914,118124,131825,57664,0,1819⟩
  PE49Aux512OneR0:Valid43 (-512) auxSpecE45 ⟨12366,12366,2390,11731,24700,7527,679,0,0,0,37429,42827,17098,49400,603⟩
  PE49Aux512TwoR0:Valid43 (-512) auxSpecE45 ⟨12366,12366,2390,11731,24700,7527,679,0,0,0,37429,43660,17830,49400,603⟩
  PE49Aux1024OneR0:Valid43 1024 auxSpecE45 ⟨12366,12366,2367,11725,24700,7604,655,0,0,3654,37429,43660,18030,34683,609⟩
  PE49Aux512BigR0:Valid43 0 auxSpecE45 ⟨37066,37066,6978,35203,74100,22877,1942,0,0,10986,110202,127414,49343,0,1831⟩
  PE49Flat32MidR0:ValidED47 32 0 (dSpec47 0) ⟨115081,131952,52060,95477,227661,8422,14236,1680,0,0,295165,647172,323570,474662,399⟩
  PE49Flat32BigR0:ValidED47 32 0 (dSpec47 0) ⟨339843,401758,190458,220977,741000,14475,16963,16781,0,0,885495,1517056,545745,0,1228⟩
  PE50Flat64MidR0:ValidED47 64 0 (dSpec47 0) ⟨11452,13253,7537,6736,24700,1334,407,752,0,0,38599,43926,19221,30414,34⟩
  PE50Flat64BigR0:ValidED47 64 0 (dSpec47 0) ⟨113288,133745,77296,61701,247000,10693,2541,8592,0,0,385997,445738,198705,0,307⟩
  PE50Flat128MidR0:ValidED47 128 0 (dSpec47 0) ⟨116446,130755,77442,64101,247000,12878,3015,8691,0,0,385997,439414,192213,313183,311⟩
  PE50Flat128BigR0:ValidED47 128 0 (dSpec47 0) ⟨116220,130789,76377,63469,247000,10721,2683,8790,0,0,385997,439222,192213,0,314⟩
  PE49Flat256OneR0:ValidED47 256 0 (dSpec47 0) ⟨350968,390633,178692,245799,741000,18959,24669,13857,0,0,1109800,1324065,544384,1482000,1261⟩
  PE50Flat256TwoR0:ValidED47 256 0 (dSpec47 0) ⟨117190,130411,59564,81733,247000,6320,8223,4619,0,0,394846,439814,192213,494000,421⟩
  PE49Flat256ThreeR0:ValidED47 256 0 (dSpec47 0) ⟨347933,393128,173921,250603,741000,16896,26482,12258,0,0,1130018,1310467,569406,960176,1285⟩
  PE49Flat256FourR0:ValidED47 256 0 (dSpec47 0) ⟨115792,131409,56601,84729,247000,5064,9342,3760,0,0,370109,436670,170854,228386,431⟩
  PE49Flat256FiveR0:ValidED47 256 0 (dSpec47 0) ⟨115792,131409,56601,84729,247000,5064,9342,3760,0,0,376801,436670,170854,228386,431⟩
  PE50Flat256BigR0:ValidED47 256 0 (dSpec47 0) ⟨346755,394546,167470,254457,741000,13602,28071,11139,0,0,1223830,1317941,576640,0,1297⟩
  PE49Flat512OneR0:ValidED47 (-512) 0 (dSpec47 0) ⟨116055,131146,55861,85446,247000,4816,9574,3664,0,0,370216,444148,182163,494001,432⟩
  PE50Flat512TwoR0:ValidED47 (-512) 0 (dSpec47 0) ⟨116055,131146,55861,85446,247000,4816,9574,3664,0,0,394846,439414,192213,494000,432⟩
  PE49Flat1024OneR0:ValidED47 1024 0 (dSpec47 0) ⟨116133,131068,56573,84456,247000,4940,9151,3872,0,0,363190,436558,176859,363191,433⟩
  PE49Flat512BigR0:ValidED47 0 0 (dSpec47 0) ⟨34803,39398,16908,25257,74100,1384,2730,1162,0,0,108957,131006,51231,0,130⟩

  Q50Flat128Mid:ValidD50 128 0 (dSpec47 0) ⟨276691,341290,96801,258761,186766,5343,36681,7931,0,0,430733,1178000,373252,0,1054⟩ 7453
  Q50Flat128Big:ValidD50 128 0 (dSpec47 0) ⟨8913,16028,0,14184,24700,0,2582,698,0,0,0,73350,4634,0,23⟩ 1388
  Q50Flat256Two:ValidD50 256 0 (dSpec47 0) ⟨114262,132979,51211,90450,247000,4667,10690,4273,0,0,297282,449203,201962,494000,417⟩ 1267
  Q50Flat512Big:ValidD50 0 0 (dSpec47 0) ⟨4375,8040,0,7091,12350,0,1287,358,0,0,0,31483,0,0,11⟩ 630
  Q50High32Mid:ValidD50 32 3 (dSpec47 3) ⟨57005,66736,44003,29571,111798,12911,1624,1834,0,0,148633,222881,96530,235299,211⟩ 587
  Q50High32Big:ValidD50 32 3 (dSpec47 3) ⟨296867,321114,207187,133818,617500,21930,0,14918,0,0,682293,1206489,540703,0,1064⟩ 3756
  Q50High64Mid:ValidD50 64 2 (dSpec47 2) ⟨282303,335438,219015,137083,596143,48184,1531,10892,0,0,742994,1238100,610341,712446,1172⟩ 2938
  Q50High64Big:ValidD50 64 2 (dSpec47 2) ⟨44143,79598,0,70583,123500,0,12139,3865,0,0,0,533793,68194,0,126⟩ 9799
  Q50High128Mid:ValidD50 128 3 (dSpec47 3) ⟨55746,67819,38707,32618,122211,7416,1376,2866,0,0,150208,191278,19506,148920,221⟩ 1798
  Q50High128Big:ValidD50 128 3 (dSpec47 3) ⟨22232,27199,14485,13830,49400,2129,776,866,0,0,36701,98830,29463,0,97⟩ 759
  Q50High256One:ValidD50 256 3 (dSpec47 3) ⟨111013,136052,76033,66310,247000,13779,2791,6049,0,0,109224,452528,104631,494000,441⟩ 3740
  Q50High256Two:ValidD50 256 3 (dSpec47 3) ⟨110991,136250,77405,64722,247000,14209,2512,5481,0,0,138760,454610,120945,305724,457⟩ 3376
  Q50High256Three:ValidD50 256 3 (dSpec47 3) ⟨55600,67965,38351,32675,123500,6771,1419,2376,0,0,78778,227144,65409,93919,237⟩ 1576
  Q50High256Four:ValidD50 256 3 (dSpec47 3) ⟨22148,27363,14432,13951,49400,2256,832,765,0,0,25049,91090,23819,36526,100⟩ 713
  Q50High256Five:ValidD50 256 3 (dSpec47 3) ⟨55788,67953,37911,32742,123500,6115,1468,2124,0,0,141432,186450,27098,0,246⟩ 1525
  Q50High256Big:ValidD50 256 3 (dSpec47 3) ⟨55552,68013,36920,33841,123500,5626,1757,1923,0,0,75511,227113,65174,0,251⟩ 1615
  Q50High512One:ValidD50 (-512) 3 (dSpec47 3) ⟨110740,136741,70849,71150,247000,10675,4512,3836,0,0,91976,453655,116796,494000,499⟩ 3606
  Q50High512Two:ValidD50 (-512) 3 (dSpec47 3) ⟨55799,67812,38613,32390,123500,6916,1332,2550,0,0,82718,223281,63757,247000,232⟩ 1513
  Q50High1024One:ValidD50 1024 3 (dSpec47 3) ⟨43911,79654,0,71677,123500,0,12658,506,0,0,0,332074,0,203122,233⟩ 6701
  Q50High512Big:ValidD50 0 3 (dSpec47 3) ⟨11055,13710,7083,7044,24700,1000,420,403,0,0,13187,44828,10773,0,50⟩ 370
  Q50Aux32Big:ValidE50 32 auxSpecE45 ⟨4989,7392,0,7014,12350,4339,456,0,0,2088,0,32566,0,0,348⟩ 641
  Q50Aux64Big:ValidE50 64 auxSpecE45 ⟨19954,29511,0,28173,49400,15913,2278,0,0,7638,0,94246,4317,0,1273⟩ 1627
  Q50Aux128Mid:ValidE50 128 auxSpecE45 ⟨9693,15072,0,14378,11858,7853,1247,0,0,3774,2656,46284,3222,0,629⟩ 776
  Q50Aux128Big:ValidE50 128 auxSpecE45 ⟨9732,14983,0,14340,24700,7849,1233,0,0,3768,0,49414,7131,0,628⟩ 757
  Q50Aux256One:ValidE50 256 auxSpecE45 ⟨3709,8656,0,7188,12350,3562,731,0,0,1710,0,25848,378,20999,285⟩ 506
  Q50Aux256Two:ValidE50 256 auxSpecE45 ⟨3709,8656,0,7188,12350,3562,731,0,0,1710,0,25470,0,20999,285⟩ 506
  Q50Aux256Five:ValidE50 256 auxSpecE45 ⟨4891,7524,0,7150,12350,3863,637,0,0,1860,0,24526,4447,4859,310⟩ 353
  Q50Aux256Big:ValidE50 256 auxSpecE45 ⟨9782,14983,0,14300,24700,7725,1266,0,0,3708,0,47054,7298,0,618⟩ 697
  Q50Aux512One:ValidE50 (-512) auxSpecE45 ⟨4868,7513,0,7170,12350,3895,629,0,0,0,0,25676,6089,24700,312⟩ 342
  Q50Aux512Two:ValidE50 (-512) auxSpecE45 ⟨4868,7513,0,7170,12350,3895,629,0,0,0,0,23831,4244,24700,312⟩ 342
  Q50Aux1024One:ValidE50 1024 auxSpecE45 ⟨4881,7500,0,7155,12350,3932,614,0,0,1890,0,23869,4655,19835,315⟩ 333

theorem rowE45_of_scores (book:PriceBookE45) (t:Window) (d:FifthJet.Branch) (k:FifthJet.Trial)
    (H dR zD dK dU dY nl no nt K c Λ xT V low jt S:ℤ)
    (db dt bk:ℤ) (dbn:0≤ db) (dtn:0≤ dt)
    (hk:2*K=dK)
    (hc:4*c≤4*zD+dY)
    (hl:Λ ≤ -H)
    (hx:4*xT≤8*zD+dY)
    (hv:V≤FifthJet.Price d zD dY)
    (hi:low≤nl)
    (hzz:0≤zD)
    (hs41:2*S≤k.price42 zD (dY-4*zD) (8*zD+2*dK-4*dU-4*dR))
    (h:Retained43 t d k→0≤(table t d (selected43 t)).score K dU (524288+zD-dR) (524288+zD) dY c Λ xT V zD
      nt low no jt S)
    (skip41:d≠.z→k=.skip→30131888256+6528*zD+29487*dY+117936*nt+129300*no≤18058*dK+62940*dU+42800*dR+258984*nl)
    (range:t.bound H) (hrange:t=.h512→H=512∨1024≤ H)
    (minY:4*zD+2*H≤ dY)
    (caps:B6444Jet.Caps47 H zD dY jt)
    (a0 S2:ℤ)
    (pair:a0=0∨(a0=(if H=64 then 2 else 3)∧S2≤ S-H))
    (cdv:H∣c)
    (hs256:H=256→dY=512→zD=0 →
      2*S≤k.price42 zD (dY-4*zD-512) (8*zD+2*dK-4*dU-4*dR))
    (allD:k=.psi → ∀ (a t':ℤ) (P:Weight) (Q:ℤ),0≤ Q→a=a0 →
      Range43 t' H→(t'= -512→zD=0)→P.V=0 →
      ValidD50 t' a (dSpec47 a) P Q→0≤ P.A∧0≤ P.B∧P.C+4*Q≤ P.B→0≤ P.score (K-2*db-dt) (dU-db-dt) (524288+zD-dR+db)
        (524288+zD) dY c Λ xT V zD nt low no jt ((14-a)*S+a*S2)+Q*bk)
    (zscore:d=.z→0≤10800*K+13902*dU-2624*(524288+zD-dR)-11649*(524288+zD)-7624*dY+4815*c+1689*Λ+505*xT-29516*nt+64715*low-32356*no)
    (all: ∀ (t':ℤ) (P:Weight) (Q:ℤ),0≤ Q→Range43 t' H→(t'= -512→zD=0)→P.V=0 →
      ValidE50 t' (specE45 k) P Q→0≤ P.A∧0≤ P.B∧P.C+4*Q≤ P.B→0≤ P.score (K-2*db-dt) (dU-db-dt) (524288+zD-dR+db) (524288+zD) dY c Λ xT V zD nt low no jt S+Q*bk):
    Erows45 dR zD dK dU dY nl no nt ∨
    PERows49 db dt bk dR zD dK dU dY nl no nt ∧ Charge51 db dt bk dR zD dK dU dY nl no nt:=by
  have hH:16≤ H:=by
    clear * - range
    cases t <;> simp only [Window.bound] at range <;> omega
  have hzeta:4*zD+32≤dY:=by linarith only [hH,minY]
  by_cases ks:k=.skip
  · by_cases z:d=.z
    · have am:29932758592+33792*zD+25176*dY+118064*nt+129424*no≤21600*dK+55608*dU+10496*dR+258860*nl:=by
        linarith only [hk,hc,hl,hx,hi,hH,zscore z]
      exact .inl (.znew (mod_cast hzeta) (mod_cast am))
    exact .inl (.skip (mod_cast hzeta) (mod_cast skip41 z ks))
  by_cases hh:H=16
  · cases k
    · rcases pair with hα | ⟨hα,hs2⟩
      · have p:=allD rfl 0 16 _ _ (by decide) hα.symm (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) validPE49Flat16BigR0.fee50 (by decide)
        simp only [Weight.score] at p
        simp only [FifthJet.Trial.price42] at hs41
        rcases le_total (8*zD+2*dK-4*dU-4*dR) 0 with cut|cut
        · rw [max_eq_left cut] at hs41
          have am:30821943552+47064*zD+22657*dY+118064*nt+129428*no≤21766*dK+55400*dU+19968*dR+258984*nl:=by linarith only [hk,hc,hl,hx,hi,p,dbn,dtn,hs41,hh]
          exact .inl (.flat16m0 (mod_cast hzeta) (mod_cast cut) (mod_cast am))
        · rw [max_eq_right cut] at hs41
          have am:30821943552+28696*zD+22657*dY+118064*nt+129428*no≤26358*dK+46216*dU+10784*dR+258984*nl:=by linarith only [hk,hc,hl,hx,hi,p,dbn,dtn,hs41,hh]
          exact .inl (.flat16m1 (mod_cast hzeta) (mod_cast cut) (mod_cast am))
      · have p:=allD rfl 3 16 _ _ (by decide) (by clear * - hh hα;split at hα <;> omega) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) validPE49High16BigR0.fee50 (by decide)
        simp only [Weight.score] at p
        simp only [FifthJet.Trial.price42] at hs41
        rcases le_total (8*zD+2*dK-4*dU-4*dR) 0 with cut|cut
        · rw [max_eq_left cut] at hs41
          have am:30530387200+39384*zD+18592*dY+118064*nt+129428*no≤22876*dK+53452*dU+32008*dR+259256*nl:=by linarith only [hs2,hk,hc,hl,hx,hi,p,dbn,dtn,hs41,hh]
          exact .inl (.high16m0 (mod_cast hzeta) (mod_cast cut) (mod_cast am))
        · rw [max_eq_right cut] at hs41
          have am:30530387200+16984*zD+18592*dY+118064*nt+129428*no≤28476*dK+42252*dU+20808*dR+259256*nl:=by linarith only [hs2,hk,hc,hl,hx,hi,p,dbn,dtn,hs41,hh]
          exact .inl (.high16m1 (mod_cast hzeta) (mod_cast cut) (mod_cast am))
    · have p:=all 16 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) validPE49Aux16BigR0.fee50 (by decide)
      simp only [Weight.score] at p
      simp only [FifthJet.Trial.price42] at hs41
      have am:30813519104+3696*zD+23719*dY+118064*nt+129428*no≤24760*dK+49520*dU+11572*dR+259096*nl:=by linarith only [hk,hc,hl,hx,hi,p,dbn,dtn,hs41,hh]
      exact .inl (.aux16m0 (mod_cast hzeta) (mod_cast am))
    · exact (ks rfl).elim
  have h32:32≤ H:=by
    clear * - range hh
    cases t <;> simp only [Window.bound] at range <;> omega
  have sizes:H=32∨H=64∨H=128∨H=256∨H=512∨1024≤ H:=by
    clear * - range h32 hrange
    cases t <;> simp [Window.bound] at range hrange <;> omega
  have high44:(H=512∨1024≤ H) →
      (H=512∧dY=1024∧zD=0∧jt≤1) ∨
      (H=512∧dY=2048∧zD=0∧jt≤256) ∨
      (H=1024∧dY=2048∧zD=0∧jt≤1)∨3072≤ dY:=by
    clear * - caps minY hzz
    rintro (hh|hh)
    · have:=caps.level512 hh
      omega
    by_cases h:H=1024
    · have:=caps.level1024 h
      omega
    have:=caps.pow (by omega)
    omega
  cases k
  · rcases pair with hα | ⟨hα,hs2⟩
    · rcases sizes with hh|hh|hh|hh|hg
      · by_cases dy:dY≤16128
        · have cm:=caps.level32E hh (by omega)
          have p0:=allD rfl 0 32 _ _ (by decide) hα.symm (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) book.PE49Flat32MidR0.fee50 (by decide)
          simp only [Weight.score] at p0
          simp only [FifthJet.Trial.price42] at hs41
          have b0:4*zD+64≤dY:=by linarith only [minY,hh]
          have b1:dY≤16128:=by exact dy
          rcases le_total (8*zD+2*dK-4*dU-4*dR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have am0:753109078784+1134110*zD+213057*dY+2951650*nt+3235700*no ≤ 575405*dK+1319520*dU+520600*dR+6471720*nl:=by
              linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
            exact .inl (.e32m0 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0))
          · rw [max_eq_right cut] at hs41
            have am0:753109078784+687230*zD+213057*dY+2951650*nt+3235700*no ≤ 687125*dK+1096080*dU+297160*dR+6471720*nl:=by
              linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
            exact .inl (.e32m1 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0))
        have dy:16128≤ dY:=le_of_not_ge dy
        have p0:=allD rfl 0 32 _ _ (by decide) hα.symm (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) book.PE49Flat32BigR0.fee50 (by decide)
        simp only [Weight.score] at p0
        simp only [FifthJet.Trial.price42] at hs41
        have b0:4*zD+64≤dY:=by linarith only [minY,hh]
        have b1:16128≤dY:=by exact dy
        rcases le_total (8*zD+2*dK-4*dU-4*dR) 0 with cut|cut
        · rw [max_eq_left cut] at hs41
          have am0:862843904384+1178520*zD+2760824*dY+3541980*nt+2182980*no≤679686*dK+1607032*dU+761832*dR+6068224*nl:=by
            linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh]
          exact .inl (.e33m0 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0))
        · rw [max_eq_right cut] at hs41
          have am0:862843904384+628376*zD+2760824*dY+3541980*nt+2182980*no≤817222*dK+1331960*dU+486760*dR+6068224*nl:=by
            linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh]
          exact .inl (.e33m1 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0))
      · by_cases dy:dY≤8320∧5*jt≤8192+3*dY
        · obtain ⟨dy,cm⟩:=dy
          have p0:=allD rfl 0 64 _ _ (by decide) hα.symm (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) book.PE50Flat64MidR0.fee50 (by decide)
          simp only [Weight.score] at p0
          simp only [FifthJet.Trial.price42] at hs41
          have b0:4*zD+128≤dY:=by linarith only [minY,hh]
          have b1:dY≤8320:=by exact dy
          rcases le_total (8*zD+2*dK-4*dU-4*dR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have am0:148667167488+190620*zD+94802*dY+771980*nt+384420*no≤114520*(dK-4*db-2*dt)+265060*(dU-db-dt)+150740*(dR-db)+878520*nl:=by
              linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
            refine .inr ⟨.pee34m0 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0),?_⟩
            rcases le_total dY 9344 with small|big
            · refine .pee34m0p0 (mod_cast b0) (mod_cast b1) (mod_cast am0)
            · refine .pep2m0p1 (mod_cast b1) (mod_cast big)
          · rw [max_eq_right cut] at hs41
            have am0:148667167488+114460*zD+94802*dY+771980*nt+384420*no≤133560*(dK-4*db-2*dt)+226980*(dU-db-dt)+112660*(dR-db)+878520*nl:=by
              linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
            refine .inr ⟨.pee34m1 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0),?_⟩
            rcases le_total dY 9344 with small|big
            · refine .pee34m1p0 (mod_cast b0) (mod_cast cut) (mod_cast am0)
            · refine .pep2m0p1 (mod_cast b1) (mod_cast big)
        have dy:65536+zD≤8*dY:=(caps.level64_47 hh).resolve_left dy
        have p0:=allD rfl 0 64 _ _ (by decide) hα.symm (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) book.PE50Flat64BigR0.fee50 (by decide)
        simp only [Weight.score] at p0
        simp only [FifthJet.Trial.price42] at hs41
        have b0:4*zD+128≤dY:=by linarith only [minY,hh]
        have b1:65536+zD≤8*dY:=by exact dy
        rcases le_total (8*zD+2*dK-4*dU-4*dR) 0 with cut|cut
        · rw [max_eq_left cut] at hs41
          have am0:291498487040+375712*zD+925735*dY+1543988*nt+794820*no≤226576*(dK-4*db-2*dt)+534980*(dU-db-dt)+309184*(dR-db)+1782952*nl:=by
            linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh]
          refine .inr ⟨.pee35m0 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0),?_⟩
          rcases le_total dY 9344 with small|big
          · refine .pee35m0p0 (mod_cast b1) (mod_cast am0)
          · refine .pee35m0p1 (mod_cast b1) (mod_cast am0) (mod_cast big)
        · rw [max_eq_right cut] at hs41
          have am0:291498487040+238176*zD+925735*dY+1543988*nt+794820*no≤260960*(dK-4*db-2*dt)+466212*(dU-db-dt)+240416*(dR-db)+1782952*nl:=by
            linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh]
          refine .inr ⟨.pee35m1 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0),?_⟩
          rcases le_total dY 9344 with small|big
          · refine .pee35m1p0 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0)
          · refine .pee35m1p1 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0) (mod_cast big)
      · rcases caps.level128_46 hh with ⟨dy,cm⟩|dy
        · have p0:=allD rfl 0 128 _ _ (by decide) hα.symm (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) book.PE50Flat128MidR0.fee50 (by decide)
          have pQ:=allD rfl 0 128 _ _ (by decide) hα.symm (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) book.Q50Flat128Mid (by decide)
          simp only [Weight.score] at p0 pQ
          simp only [FifthJet.Trial.price42] at hs41
          have b0:4*zD+256≤dY:=by linarith only [minY,hh]
          have b1:dY≤4352:=by exact dy
          have z36:=allD rfl 0 128 _ _ (by decide) hα.symm (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) validRate51_36 (by decide)
          simp only [Weight.score] at z36
          rcases le_total (8*zD+2*dK-4*dU-4*dR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have am0:29630005445600+37546800*zD+18377912*dY+154398800*nt+76885200*no≤23289200*(dK-4*db-2*dt)+52302000*(dU-db-dt)+30976800*(dR-db)+175765600*nl:=by
              linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
            have amQ:74568634009600+110133200*zD+58623000*dY+172293200*nt+149300800*no≤55338200*(dK-4*db-2*dt)+136516000*(dU-db-dt)+38720400*(dR-db)+471200000*nl+2981200*bk:=by
              linarith only [hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh,cm]
            refine .inr ⟨.pee36m0 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0) (mod_cast amQ),?_⟩
            rcases le_total dY 6400 with small|big
            · refine .pee36m0p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast am0) (mod_cast amQ) (mod_cast (show 0≤ -4114653696-14576*db-12400*dt+1464*bk+1776*dR-3496*zD+200*dK+12000*dU-10806*dY+120000*nl-57972*no-2220*nt+2116*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,z36])) (mod_cast (caps.level128G hh small))
            · refine .c5m0p1 (mod_cast b1) (mod_cast big)
          · rw [max_eq_right cut] at hs41
            have am0:29630005445600+23614000*zD+18377912*dY+154398800*nt+76885200*no≤26772400*(dK-4*db-2*dt)+45335600*(dU-db-dt)+24010400*(dR-db)+175765600*nl:=by
              linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
            have amQ:74568634009600+62914000*zD+58623000*dY+172293200*nt+149300800*no≤67143000*(dK-4*db-2*dt)+112906400*(dU-db-dt)+15110800*(dR-db)+471200000*nl+2981200*bk:=by
              linarith only [hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh,cm]
            refine .inr ⟨.pee36m1 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0) (mod_cast amQ),?_⟩
            rcases le_total dY 6400 with small|big
            · refine .pee36m1p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast cut) (mod_cast am0) (mod_cast (show 0≤ -4114653696-14576*db-12400*dt+1464*bk-16*dR+88*zD+1096*dK+10208*dU-10806*dY+120000*nl-57972*no-2220*nt+2116*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,z36])) (mod_cast (caps.level128G hh small))
            · refine .c5m0p1 (mod_cast b1) (mod_cast big)
        · have p0:=allD rfl 0 128 _ _ (by decide) hα.symm (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) book.PE50Flat128BigR0.fee50 (by decide)
          have pQ:=allD rfl 0 128 _ _ (by decide) hα.symm (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) book.Q50Flat128Big (by decide)
          simp only [Weight.score] at p0 pQ
          simp only [FifthJet.Trial.price42] at hs41
          have b0:4*zD+256≤dY:=by linarith only [minY,hh]
          have b1:4608≤dY:=by exact dy
          have z36:=allD rfl 0 128 _ _ (by decide) hα.symm (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) validRate51_36 (by decide)
          simp only [Weight.score] at z36
          rcases le_total (8*zD+2*dK-4*dU-4*dR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have am0:293279692288+375844*zD+924529*dY+1543988*nt+768852*no≤232440*(dK-4*db-2*dt)+523156*(dU-db-dt)+305508*(dR-db)+1756888*nl:=by
              linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh]
            have amQ:29747325952+46000*zD+94882*dY+0*nt+18536*no≤17826*(dK-4*db-2*dt)+64112*(dU-db-dt)+0*(dR-db)+293400*nl+5552*bk:=by
              linarith only [hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh]
            refine .inr ⟨.pee37m0 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0) (mod_cast amQ),?_⟩
            rcases le_total dY 6400 with small|big
            · refine .pee37m0p0 (m:=(jt:ℚ)) (mod_cast b1) (mod_cast am0) (mod_cast (show 0≤ -4114653696-14576*db-12400*dt+1464*bk+1776*dR-3496*zD+200*dK+12000*dU-10806*dY+120000*nl-57972*no-2220*nt+2116*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,z36])) (mod_cast (caps.level128G hh small))
            · refine .pee37m0p1 (m:=(jt:ℚ)) (mod_cast am0) (mod_cast (show 0≤ -4114653696-14576*db-12400*dt+1464*bk+1776*dR-3496*zD+200*dK+12000*dU-10806*dY+120000*nl-57972*no-2220*nt+2116*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,z36])) (mod_cast caps.mass_le) (mod_cast big)
          · rw [max_eq_right cut] at hs41
            have am0:293279692288+235172*zD+924529*dY+1543988*nt+768852*no≤267608*(dK-4*db-2*dt)+452820*(dU-db-dt)+235172*(dR-db)+1756888*nl:=by
              linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh]
            have amQ:29747325952+35696*zD+94882*dY+0*nt+18536*no≤20402*(dK-4*db-2*dt)+58960*(dU-db-dt)-5152*(dR-db)+293400*nl+5552*bk:=by
              linarith only [hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh]
            refine .inr ⟨.pee37m1 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0) (mod_cast amQ),?_⟩
            rcases le_total dY 6400 with small|big
            · refine .pee37m1p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0) (mod_cast (show 0≤ -4114653696-14576*db-12400*dt+1464*bk-16*dR+88*zD+1096*dK+10208*dU-10806*dY+120000*nl-57972*no-2220*nt+2116*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,z36])) (mod_cast (caps.level128G hh small))
            · refine .pee37m1p1 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast cut) (mod_cast am0) (mod_cast (show 0≤ -4114653696-14576*db-12400*dt+1464*bk-16*dR+88*zD+1096*dK+10208*dU-10806*dY+120000*nl-57972*no-2220*nt+2116*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,z36])) (mod_cast caps.mass_le) (mod_cast big)
      · rcases caps.level256 hh with ⟨dy,zz,cm⟩|⟨dy,zz,cm⟩|⟨dy,zz,cm⟩|⟨dy,cm⟩|⟨dy,zz,cm⟩|dy
        · have p0:=allD rfl 0 256 _ _ (by decide) hα.symm (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) book.PE49Flat256OneR0.fee50 (by decide)
          have hs41:=hs256 hh dy zz
          have hc:4*c≤4*zD+dY-512:=by
            clear * - cdv hh dy zz hc
            rw [hh] at cdv
            omega
          simp only [Weight.score] at p0
          simp only [FifthJet.Trial.price42] at hs41
          have b0:4*zD+512≤dY:=by linarith only [minY,hh]
          have b1:dY=512:=by exact dy
          have b2:zD=0:=by exact zz
          have z21:=allD rfl 0 256 _ _ (by decide) hα.symm (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) validRate51_21 (by decide)
          simp only [Weight.score] at z21
          rcases le_total (8*zD+2*dK-4*dU-4*dR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have am0:890341578176+1228808*zD+2754644*dY+4439200*nt+2177536*no≤701936*(dK-4*db-2*dt)+1562532*(dU-db-dt)+714768*(dR-db)+5296260*nl:=by
              linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
            refine .inr ⟨.pee38m0 (mod_cast b0) (mod_cast b1) (mod_cast b2) (mod_cast cut) (mod_cast am0),?_⟩
            refine .pee38m0p0 (m:=(jt:ℚ)) (mod_cast b1) (mod_cast am0) (mod_cast (show 0≤ -3990945792-13800*db-12000*dt+1924*bk+1800*dR-3304*zD+12000*dU-10426*dY+120000*nl-106940*no-12740*nt+3748*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,z21])) (mod_cast cm)
          · rw [max_eq_right cut] at hs41
            have am0:890341578176+663880*zD+2754644*dY+4439200*nt+2177536*no≤843168*(dK-4*db-2*dt)+1280068*(dU-db-dt)+432304*(dR-db)+5296260*nl:=by
              linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
            refine .inr ⟨.pee38m1 (mod_cast b0) (mod_cast b1) (mod_cast b2) (mod_cast cut) (mod_cast am0),?_⟩
            refine .pee38m1p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0) (mod_cast (show 0≤ -3990945792-13800*db-12000*dt+1924*bk+8*dR+280*zD+896*dK+10208*dU-10426*dY+120000*nl-106940*no-12740*nt+3748*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,z21])) (mod_cast cm)
        · have p0:=allD rfl 0 256 _ _ (by decide) hα.symm (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) book.PE50Flat256TwoR0.fee50 (by decide)
          have pQ:=allD rfl 0 256 _ _ (by decide) hα.symm (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) book.Q50Flat256Two (by decide)
          simp only [Weight.score] at p0 pQ
          simp only [FifthJet.Trial.price42] at hs41
          have b0:4*zD+512≤dY:=by linarith only [minY,hh]
          have b1:dY=1024:=by exact dy
          have b2:zD=0:=by exact zz
          have z21:=allD rfl 0 256 _ _ (by decide) hα.symm (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) validRate51_21 (by decide)
          simp only [Weight.score] at z21
          rcases le_total (8*zD+2*dK-4*dU-4*dR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have am0:296076778496+408652*zD+918121*dY+1579384*nt+768852*no≤234380*(dK-4*db-2*dt)+521644*(dU-db-dt)+238256*(dR-db)+1759256*nl:=by
              linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
            have amQ:296842668032+420384*zD+920680*dY+1189128*nt+807848*no≤228524*(dK-4*db-2*dt)+531916*(dU-db-dt)+204844*(dR-db)+1796812*nl+5068*bk:=by
              linarith only [hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh,cm]
            refine .inr ⟨.pee39m0 (mod_cast b0) (mod_cast b1) (mod_cast b2) (mod_cast cut) (mod_cast am0) (mod_cast amQ),?_⟩
            refine .pee39m0p0 (m:=(jt:ℚ)) (mod_cast b1) (mod_cast b2) (mod_cast am0) (mod_cast amQ) (mod_cast (show 0≤ -3990945792-13800*db-12000*dt+1924*bk+1800*dR-3304*zD+12000*dU-10426*dY+120000*nl-106940*no-12740*nt+3748*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,z21])) (mod_cast cm)
          · rw [max_eq_right cut] at hs41
            have am0:296076778496+220044*zD+918121*dY+1579384*nt+768852*no≤281532*(dK-4*db-2*dt)+427340*(dU-db-dt)+143952*(dR-db)+1759256*nl:=by
              linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
            have amQ:296842668032+233568*zD+920680*dY+1189128*nt+807848*no≤275228*(dK-4*db-2*dt)+438508*(dU-db-dt)+111436*(dR-db)+1796812*nl+5068*bk:=by
              linarith only [hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh,cm]
            refine .inr ⟨.pee39m1 (mod_cast b0) (mod_cast b1) (mod_cast b2) (mod_cast cut) (mod_cast am0) (mod_cast amQ),?_⟩
            refine .pee39m1p0 (m:=(jt:ℚ)) (mod_cast b1) (mod_cast b2) (mod_cast cut) (mod_cast am0) (mod_cast amQ) (mod_cast (show 0≤ -3990945792-13800*db-12000*dt+1924*bk+8*dR+280*zD+896*dK+10208*dU-10426*dY+120000*nl-106940*no-12740*nt+3748*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,z21])) (mod_cast cm)
        · have p0:=allD rfl 0 256 _ _ (by decide) hα.symm (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) book.PE49Flat256ThreeR0.fee50 (by decide)
          simp only [Weight.score] at p0
          simp only [FifthJet.Trial.price42] at hs41
          have b0:4*zD+512≤dY:=by linarith only [minY,hh]
          have b1:dY=1536:=by exact dy
          have b2:zD=256:=by exact zz
          have z21:=allD rfl 0 256 _ _ (by decide) hα.symm (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) validRate51_21 (by decide)
          simp only [Weight.score] at z21
          rcases le_total (8*zD+2*dK-4*dU-4*dR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have am0:888474935296+1244608*zD+2754946*dY+4520072*nt+2277624*no≤695866*(dK-4*db-2*dt)+1572512*(dU-db-dt)+695684*(dR-db)+5241868*nl:=by
              linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
            refine .inr ⟨.pee40m0 (mod_cast b0) (mod_cast b1) (mod_cast b2) (mod_cast cut) (mod_cast am0),?_⟩
            refine .pee40m0p0 (m:=(jt:ℚ)) (mod_cast b1) (mod_cast b2) (mod_cast am0) (mod_cast (show 0≤ -3990945792-13800*db-12000*dt+1924*bk+1800*dR-3304*zD+12000*dU-10426*dY+120000*nl-106940*no-12740*nt+3748*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,z21])) (mod_cast cm)
          · rw [max_eq_right cut] at hs41
            have am0:888474935296+668928*zD+2754946*dY+4520072*nt+2277624*no≤839786*(dK-4*db-2*dt)+1284672*(dU-db-dt)+407844*(dR-db)+5241868*nl:=by
              linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
            refine .inr ⟨.pee40m1 (mod_cast b0) (mod_cast b1) (mod_cast b2) (mod_cast cut) (mod_cast am0),?_⟩
            refine .pee40m1p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast b2) (mod_cast cut) (mod_cast am0) (mod_cast (show 0≤ -3990945792-13800*db-12000*dt+1924*bk+8*dR+280*zD+896*dK+10208*dU-10426*dY+120000*nl-106940*no-12740*nt+3748*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,z21])) (mod_cast cm)
        · have p0:=allD rfl 0 256 _ _ (by decide) hα.symm (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) book.PE49Flat256FourR0.fee50 (by decide)
          simp only [Weight.score] at p0
          simp only [FifthJet.Trial.price42] at hs41
          have b0:4*zD+512≤dY:=by linarith only [minY,hh]
          have b1:dY=2048:=by exact dy
          have z21:=allD rfl 0 256 _ _ (by decide) hα.symm (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) validRate51_21 (by decide)
          simp only [Weight.score] at z21
          rcases le_total (8*zD+2*dK-4*dU-4*dR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have am0:295596139648+418440*zD+918836*dY+1480436*nt+683416*no≤231584*(dK-4*db-2*dt)+525636*(dU-db-dt)+226404*(dR-db)+1746680*nl:=by
              linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
            refine .inr ⟨.pee41m0 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0),?_⟩
            refine .pee41m0p0 (m:=(jt:ℚ)) (mod_cast b1) (mod_cast am0) (mod_cast (show 0≤ -3990945792-13800*db-12000*dt+1924*bk+1800*dR-3304*zD+12000*dU-10426*dY+120000*nl-106940*no-12740*nt+3748*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,z21])) (mod_cast (caps.level256G4 hh b1))
          · rw [max_eq_right cut] at hs41
            have am0:295596139648+225352*zD+918836*dY+1480436*nt+683416*no≤279856*(dK-4*db-2*dt)+429092*(dU-db-dt)+129860*(dR-db)+1746680*nl:=by
              linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
            refine .inr ⟨.pee41m1 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0),?_⟩
            refine .pee41m1p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0) (mod_cast (show 0≤ -3990945792-13800*db-12000*dt+1924*bk+8*dR+280*zD+896*dK+10208*dU-10426*dY+120000*nl-106940*no-12740*nt+3748*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,z21])) (mod_cast (caps.level256G4 hh b1))
        · have p0:=allD rfl 0 256 _ _ (by decide) hα.symm (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) book.PE49Flat256FiveR0.fee50 (by decide)
          simp only [Weight.score] at p0
          simp only [FifthJet.Trial.price42] at hs41
          have b0:4*zD+512≤dY:=by linarith only [minY,hh]
          have b1:dY=2560:=by exact dy
          have b2:zD=512:=by exact zz
          have z21:=allD rfl 0 256 _ _ (by decide) hα.symm (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) validRate51_21 (by decide)
          simp only [Weight.score] at z21
          rcases le_total (8*zD+2*dK-4*dU-4*dR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have am0:294938387968+418440*zD+918836*dY+1507204*nt+683416*no≤231584*(dK-4*db-2*dt)+525636*(dU-db-dt)+226404*(dR-db)+1746680*nl:=by
              linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
            refine .inr ⟨.pee42m0 (mod_cast b0) (mod_cast b1) (mod_cast b2) (mod_cast cut) (mod_cast am0),?_⟩
            refine .pee42m0p0 (m:=(jt:ℚ)) (mod_cast b1) (mod_cast b2) (mod_cast am0) (mod_cast (show 0≤ -3990945792-13800*db-12000*dt+1924*bk+1800*dR-3304*zD+12000*dU-10426*dY+120000*nl-106940*no-12740*nt+3748*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,z21])) (mod_cast (caps.level256G5 hh b1))
          · rw [max_eq_right cut] at hs41
            have am0:294938387968+225352*zD+918836*dY+1507204*nt+683416*no≤279856*(dK-4*db-2*dt)+429092*(dU-db-dt)+129860*(dR-db)+1746680*nl:=by
              linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
            refine .inr ⟨.pee42m1 (mod_cast b0) (mod_cast b1) (mod_cast b2) (mod_cast cut) (mod_cast am0),?_⟩
            refine .pee42m1p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast b2) (mod_cast cut) (mod_cast am0) (mod_cast (show 0≤ -3990945792-13800*db-12000*dt+1924*bk+8*dR+280*zD+896*dK+10208*dU-10426*dY+120000*nl-106940*no-12740*nt+3748*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,z21])) (mod_cast (caps.level256G5 hh b1))
        · have p0:=allD rfl 0 256 _ _ (by decide) hα.symm (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) book.PE50Flat256BigR0.fee50 (by decide)
          simp only [Weight.score] at p0
          simp only [FifthJet.Trial.price42] at hs41
          have b0:4*zD+512≤dY:=by linarith only [minY,hh]
          have b1:3072≤dY:=by exact dy
          have z21:=allD rfl 0 256 _ _ (by decide) hα.symm (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) validRate51_21 (by decide)
          simp only [Weight.score] at z21
          rcases le_total (8*zD+2*dK-4*dU-4*dR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have am0:884873796608+1253660*zD+2757679*dY+4895320*nt+2306560*no≤693510*(dK-4*db-2*dt)+1578184*(dU-db-dt)+669880*(dR-db)+5271764*nl:=by
              linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh]
            refine .inr ⟨.pee43m0 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0),?_⟩
            refine .pee43m0p0 (m:=(jt:ℚ)) (mod_cast b1) (mod_cast am0) (mod_cast (show 0≤ -3990945792-13800*db-12000*dt+1924*bk+1800*dR-3304*zD+12000*dU-10426*dY+120000*nl-106940*no-12740*nt+3748*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,z21])) (mod_cast caps.mass_le)
          · rw [max_eq_right cut] at hs41
            have am0:884873796608+672604*zD+2757679*dY+4895320*nt+2306560*no≤838774*(dK-4*db-2*dt)+1287656*(dU-db-dt)+379352*(dR-db)+5271764*nl:=by
              linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh]
            refine .inr ⟨.pee43m1 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0),?_⟩
            refine .pee43m1p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0) (mod_cast (show 0≤ -3990945792-13800*db-12000*dt+1924*bk+8*dR+280*zD+896*dK+10208*dU-10426*dY+120000*nl-106940*no-12740*nt+3748*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,z21])) (mod_cast caps.mass_le)
      · rcases high44 hg with ⟨hh,dy,zz,cm⟩|⟨hh,dy,zz,cm⟩|⟨hh,dy,zz,cm⟩|dy
        · have p0:=allD rfl 0 (-512) _ _ (by decide) hα.symm (by simpa [Range43] using hh) (fun _=> zz) rfl book.PE49Flat512OneR0.fee50 (by decide)
          simp only [Weight.score] at p0
          simp only [FifthJet.Trial.price42] at hs41
          have b0:4*zD+1024≤dY:=by linarith only [minY,hh]
          have b1:dY=1024:=by exact dy
          have b2:zD=0:=by exact zz
          have z22:=allD rfl 0 0 _ _ (by decide) hα.symm (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) validRate51_22 (by decide)
          simp only [Weight.score] at z22
          rcases le_total (8*zD+2*dK-4*dU-4*dR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have am0:296359889212+419884*zD+919040*dY+1480864*nt+728652*no≤232110*(dK-4*db-2*dt)+524584*(dU-db-dt)+223444*(dR-db)+1776592*nl:=by
              linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
            refine .inr ⟨.pee44m0 (mod_cast b0) (mod_cast b1) (mod_cast b2) (mod_cast cut) (mod_cast am0),?_⟩
            refine .pee44m0p0 (mod_cast b0) (mod_cast b1) (mod_cast am0) (mod_cast (show 0≤ -3982606336-13892*db-12008*dt+1440*bk+1880*dR-3236*zD+2*dK+12004*dU-10408*dY+120008*nl-117896*no-4460*nt by linarith only [hk,hc,hl,hx,hi,hs41,hh,z22]))
          · rw [max_eq_right cut] at hs41
            have am0:296359889212+226348*zD+919040*dY+1480864*nt+728652*no≤280494*(dK-4*db-2*dt)+427816*(dU-db-dt)+126676*(dR-db)+1776592*nl:=by
              linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
            refine .inr ⟨.pee44m1 (mod_cast b0) (mod_cast b1) (mod_cast b2) (mod_cast cut) (mod_cast am0),?_⟩
            refine .pee44m1p0 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0) (mod_cast (show 0≤ -3982606336-13892*db-12008*dt+1440*bk+88*dR+348*zD+898*dK+10212*dU-10408*dY+120008*nl-117896*no-4460*nt by linarith only [hk,hc,hl,hx,hi,hs41,hh,z22]))
        · have p0:=allD rfl 0 (-512) _ _ (by decide) hα.symm (by simpa [Range43] using hh) (fun _=> zz) rfl book.PE50Flat512TwoR0.fee50 (by decide)
          simp only [Weight.score] at p0
          simp only [FifthJet.Trial.price42] at hs41
          have b0:4*zD+1024≤dY:=by linarith only [minY,hh]
          have b1:dY=2048:=by exact dy
          have b2:zD=0:=by exact zz
          have z22:=allD rfl 0 0 _ _ (by decide) hα.symm (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) validRate51_22 (by decide)
          simp only [Weight.score] at z22
          rcases le_total (8*zD+2*dK-4*dU-4*dR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have am0:295856009216+419884*zD+919040*dY+1579384*nt+768852*no≤232110*(dK-4*db-2*dt)+524584*(dU-db-dt)+223444*(dR-db)+1757656*nl:=by
              linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
            refine .inr ⟨.pee45m0 (mod_cast b0) (mod_cast b1) (mod_cast b2) (mod_cast cut) (mod_cast am0),?_⟩
            refine .pee45m0p0 (mod_cast b1) (mod_cast b2) (mod_cast am0) (mod_cast (show 0≤ -3982606336-13892*db-12008*dt+1440*bk+1880*dR-3236*zD+2*dK+12004*dU-10408*dY+120008*nl-117896*no-4460*nt by linarith only [hk,hc,hl,hx,hi,hs41,hh,z22]))
          · rw [max_eq_right cut] at hs41
            have am0:295856009216+226348*zD+919040*dY+1579384*nt+768852*no≤280494*(dK-4*db-2*dt)+427816*(dU-db-dt)+126676*(dR-db)+1757656*nl:=by
              linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
            refine .inr ⟨.pee45m1 (mod_cast b0) (mod_cast b1) (mod_cast b2) (mod_cast cut) (mod_cast am0),?_⟩
            refine .pee45m1p0 (mod_cast b1) (mod_cast b2) (mod_cast cut) (mod_cast am0) (mod_cast (show 0≤ -3982606336-13892*db-12008*dt+1440*bk+88*dR+348*zD+898*dK+10212*dU-10408*dY+120008*nl-117896*no-4460*nt by linarith only [hk,hc,hl,hx,hi,hs41,hh,z22]))
        · have p0:=allD rfl 0 1024 _ _ (by decide) hα.symm (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) book.PE49Flat1024OneR0.fee50 (by decide)
          simp only [Weight.score] at p0
          simp only [FifthJet.Trial.price42] at hs41
          have b0:4*zD+2048≤dY:=by linarith only [minY,hh]
          have b1:dY=2048:=by exact dy
          have b2:zD=0:=by exact zz
          have z22:=allD rfl 0 0 _ _ (by decide) hα.symm (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) validRate51_22 (by decide)
          simp only [Weight.score] at z22
          rcases le_total (8*zD+2*dK-4*dU-4*dR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have am0:295795279140+416388*zD+918568*dY+1452760*nt+707436*no≤232266*(dK-4*db-2*dt)+524272*(dU-db-dt)+226292*(dR-db)+1746232*nl:=by
              linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
            refine .inr ⟨.pee46m0 (mod_cast b0) (mod_cast b1) (mod_cast b2) (mod_cast cut) (mod_cast am0),?_⟩
            refine .pee46m0p0 (mod_cast b0) (mod_cast b1) (mod_cast am0) (mod_cast (show 0≤ -3982721024-13892*db-12008*dt+1440*bk+1880*dR-3236*zD+2*dK+12004*dU-10408*dY+120008*nl-117896*no-4460*nt by linarith only [hk,hc,hl,hx,hi,hs41,hh,z22]))
          · rw [max_eq_right cut] at hs41
            have am0:295795279140+222404*zD+918568*dY+1452760*nt+707436*no≤280762*(dK-4*db-2*dt)+427280*(dU-db-dt)+129300*(dR-db)+1746232*nl:=by
              linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
            refine .inr ⟨.pee46m1 (mod_cast b0) (mod_cast b1) (mod_cast b2) (mod_cast cut) (mod_cast am0),?_⟩
            refine .pee46m1p0 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0) (mod_cast (show 0≤ -3982721024-13892*db-12008*dt+1440*bk+88*dR+348*zD+898*dK+10212*dU-10408*dY+120008*nl-117896*no-4460*nt by linarith only [hk,hc,hl,hx,hi,hs41,hh,z22]))
        · have hh:512≤ H:=by clear * - hg;omega
          have p0:=allD rfl 0 0 _ _ (by decide) hα.symm (by simpa [Range43] using hg) (fun h=> by omega) (by rfl) book.PE49Flat512BigR0.fee50 (by decide)
          have pQ:=allD rfl 0 0 _ _ (by decide) hα.symm (by simpa [Range43] using hg) (fun h=> by omega) (by rfl) book.Q50Flat512Big (by decide)
          simp only [Weight.score] at p0 pQ
          simp only [FifthJet.Trial.price42] at hs41
          have b0:4*zD+1024≤dY:=by linarith only [minY,hh]
          have b1:3072≤dY:=by exact dy
          have z22:=allD rfl 0 0 _ _ (by decide) hα.symm (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) validRate51_22 (by decide)
          simp only [Weight.score] at z22
          rcases le_total (8*zD+2*dK-4*dU-4*dR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have am0:88432005120+124708*zD+275654*dY+435828*nt+204924*no≤69606*(dK-4*db-2*dt)+157592*(dU-db-dt)+67632*(dR-db)+524024*nl:=by
              linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh]
            have amQ:14873540608+23036*zD+47502*dY+0*nt+0*no≤8750*(dK-4*db-2*dt)+32160*(dU-db-dt)+0*(dR-db)+125932*nl+2520*bk:=by
              linarith only [hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh]
            refine .inr ⟨.pee47m0 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0) (mod_cast amQ),?_⟩
            refine .pee47m0p0 (mod_cast b1) (mod_cast am0) (mod_cast (show 0≤ -3982606336-13892*db-12008*dt+1440*bk+1880*dR-3236*zD+2*dK+12004*dU-10408*dY+120008*nl-117896*no-4460*nt by linarith only [hk,hc,hl,hx,hi,hs41,hh,z22]))
          · rw [max_eq_right cut] at hs41
            have am0:88432005120+66468*zD+275654*dY+435828*nt+204924*no≤84166*(dK-4*db-2*dt)+128472*(dU-db-dt)+38512*(dR-db)+524024*nl:=by
              linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh]
            have amQ:14873540608+18108*zD+47502*dY+0*nt+0*no≤9982*(dK-4*db-2*dt)+29696*(dU-db-dt)-2464*(dR-db)+125932*nl+2520*bk:=by
              linarith only [hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh]
            refine .inr ⟨.pee47m1 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0) (mod_cast amQ),?_⟩
            refine .pee47m1p0 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0) (mod_cast (show 0≤ -3982606336-13892*db-12008*dt+1440*bk+88*dR+348*zD+898*dK+10212*dU-10408*dY+120008*nl-117896*no-4460*nt by linarith only [hk,hc,hl,hx,hi,hs41,hh,z22]))
    · rcases sizes with hh|hh|hh|hh|hg
      · by_cases dy:dY≤15104
        · have cm:=caps.level32 hh dy
          have p0:=allD rfl 3 32 _ _ (by decide) (by clear * - hh hα;split at hα <;> omega) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) book.PE50High32MidR0.fee50 (by decide)
          have pQ:=allD rfl 3 32 _ _ (by decide) (by clear * - hh hα;split at hα <;> omega) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) book.Q50High32Mid (by decide)
          simp only [Weight.score] at p0 pQ
          simp only [FifthJet.Trial.price42] at hs41
          have b0:4*zD+64≤dY:=by linarith only [minY,hh]
          have b1:dY≤15104:=by exact dy
          have z29:=allD rfl 3 32 _ _ (by decide) (by clear * - hh hα;split at hα <;> omega) (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) validRate51_29 (by decide)
          simp only [Weight.score] at z29
          rcases le_total (8*zD+2*dK-4*dU-4*dR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have am0:267234906624+322680*zD+165243*dY+1490736*nt+691812*no≤205140*(dK-4*db-2*dt)+481332*(dU-db-dt)+325188*(dR-db)+1583424*nl:=by
              linarith only [hs2,hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
            have amQ:446504110464+542148*zD+267525*dY+1783596*nt+1158360*no≤342030*(dK-4*db-2*dt)+800832*(dU-db-dt)+528036*(dR-db)+2674572*nl+7044*bk:=by
              linarith only [hs2,hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh,cm]
            refine .inr ⟨.pee0m0 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0) (mod_cast amQ),?_⟩
            rcases le_total dY 18752 with small|big
            · refine .pee0m0p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast (show 0≤ -6945779200-40608*db-22240*dt+8128*dR-8112*zD+5120*dK+12000*dU-18912*dY+18432*nl-64*no-44416*nt+43084*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,hs2,z29])) (mod_cast caps.mass_le) (mod_cast (caps.level32G hh small))
            · refine .pep0m0p1 (mod_cast b1) (mod_cast big)
          · rw [max_eq_right cut] at hs41
            have am0:267234906624+142584*zD+165243*dY+1490736*nt+691812*no≤250164*(dK-4*db-2*dt)+391284*(dU-db-dt)+235140*(dR-db)+1583424*nl:=by
              linarith only [hs2,hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
            have amQ:446504110464+258564*zD+267525*dY+1783596*nt+1158360*no≤412926*(dK-4*db-2*dt)+659040*(dU-db-dt)+386244*(dR-db)+2674572*nl+7044*bk:=by
              linarith only [hs2,hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh,cm]
            refine .inr ⟨.pee0m1 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0) (mod_cast amQ),?_⟩
            rcases le_total dY 18752 with small|big
            · refine .pee0m1p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast amQ) (mod_cast (show 0≤ -6945779200-40608*db-22240*dt+5888*dR-3632*zD+6240*dK+9760*dU-18912*dY+18432*nl-64*no-44416*nt+43084*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,hs2,z29])) (mod_cast caps.mass_le) (mod_cast (caps.level32G hh small))
            · refine .pep0m0p1 (mod_cast b1) (mod_cast big)
        have dy:15104≤ dY:=le_of_not_ge dy
        have p0:=allD rfl 3 32 _ _ (by decide) (by clear * - hh hα;split at hα <;> omega) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) book.PE50High32BigR0.fee50 (by decide)
        have pQ:=allD rfl 3 32 _ _ (by decide) (by clear * - hh hα;split at hα <;> omega) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) book.Q50High32Big (by decide)
        simp only [Weight.score] at p0 pQ
        simp only [FifthJet.Trial.price42] at hs41
        have b0:4*zD+64≤dY:=by linarith only [minY,hh]
        have b1:15104≤dY:=by exact dy
        have z29:=allD rfl 3 32 _ _ (by decide) (by clear * - hh hα;split at hα <;> omega) (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) validRate51_29 (by decide)
        simp only [Weight.score] at z29
        rcases le_total (8*zD+2*dK-4*dU-4*dR) 0 with cut|cut
        · rw [max_eq_left cut] at hs41
          have am0:856114785280+1135760*zD+2691705*dY+4631968*nt+2306560*no≤636806*(dK-4*db-2*dt)+1690792*(dU-db-dt)+1036252*(dR-db)+5270964*nl:=by
            linarith only [hs2,hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh]
          have amQ:715139726336+918620*zD+2284192*dY+2729172*nt+2162812*no≤593734*(dK-4*db-2*dt)+1284456*(dU-db-dt)+828748*(dR-db)+4825956*nl+15024*bk:=by
            linarith only [hs2,hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh]
          refine .inr ⟨.pee1m0 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0) (mod_cast amQ),?_⟩
          rcases le_total dY 18752 with small|big
          · refine .pee1m0p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast (show 0≤ -6945779200-40608*db-22240*dt+8128*dR-8112*zD+5120*dK+12000*dU-18912*dY+18432*nl-64*no-44416*nt+43084*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,hs2,z29])) (mod_cast (caps.level32G hh small))
          · refine .pee1m0p1 (mod_cast am0) (mod_cast amQ) (mod_cast big)
        · rw [max_eq_right cut] at hs41
          have am0:856114785280+346384*zD+2691705*dY+4631968*nt+2306560*no≤834150*(dK-4*db-2*dt)+1296104*(dU-db-dt)+641564*(dR-db)+5270964*nl:=by
            linarith only [hs2,hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh]
          have amQ:715139726336+441948*zD+2284192*dY+2729172*nt+2162812*no≤712902*(dK-4*db-2*dt)+1046120*(dU-db-dt)+590412*(dR-db)+4825956*nl+15024*bk:=by
            linarith only [hs2,hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh]
          refine .inr ⟨.pee1m1 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0) (mod_cast amQ),?_⟩
          rcases le_total dY 18752 with small|big
          · refine .pee1m1p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast (show 0≤ -6945779200-40608*db-22240*dt+5888*dR-3632*zD+6240*dK+9760*dU-18912*dY+18432*nl-64*no-44416*nt+43084*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,hs2,z29])) (mod_cast (caps.level32G hh small))
          · refine .pee1m1p1 (mod_cast b0) (mod_cast cut) (mod_cast am0) (mod_cast amQ) (mod_cast big)
      · by_cases dy:dY≤8320∧5*jt≤8192+3*dY
        · obtain ⟨dy,cm⟩:=dy
          have p0:=allD rfl 2 64 _ _ (by decide) (by clear * - hh hα;split at hα <;> omega) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) book.PE50High64MidR0.fee50 (by decide)
          have pQ:=allD rfl 2 64 _ _ (by decide) (by clear * - hh hα;split at hα <;> omega) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) book.Q50High64Mid (by decide)
          simp only [Weight.score] at p0 pQ
          simp only [FifthJet.Trial.price42] at hs41
          have b0:4*zD+128≤dY:=by linarith only [minY,hh]
          have b1:dY≤8320:=by exact dy
          have z33:=allD rfl 2 64 _ _ (by decide) (by clear * - hh hα;split at hα <;> omega) (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) validRate51_33 (by decide)
          simp only [Weight.score] at z33
          rcases le_total (8*zD+2*dK-4*dU-4*dR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have am0:4441933101056+5259740*zD+2706759*dY+23691740*nt+11530800*no≤3388210*(dK-4*db-2*dt)+8049600*(dU-db-dt)+5442320*(dR-db)+26356820*nl:=by
              linarith only [hs2,hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
            have amQ:3710617693952+4409960*zD+2257728*dY+14859880*nt+12206820*no≤2823030*(dK-4*db-2*dt)+6708760*(dU-db-dt)+4380300*(dR-db)+24762000*nl+58760*bk:=by
              linarith only [hs2,hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh,cm]
            refine .inr ⟨.pee2m0 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0) (mod_cast amQ),?_⟩
            rcases le_total dY 9344 with small|big
            · refine .pee2m0p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast am0) (mod_cast (show 0≤ -6446655232-38124*db-21284*dt+112*bk+7556*dR-7608*zD+4642*dK+12000*dU-9487*dY+21560*nl-25652*nt+16048*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,hs2,z33])) (mod_cast (caps.level64G hh small))
            · refine .pep2m0p1 (mod_cast b1) (mod_cast big)
          · rw [max_eq_right cut] at hs41
            have am0:4441933101056+1863900*zD+2706759*dY+23691740*nt+11530800*no≤4237170*(dK-4*db-2*dt)+6351680*(dU-db-dt)+3744400*(dR-db)+26356820*nl:=by
              linarith only [hs2,hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
            have amQ:3710617693952+1784680*zD+2257728*dY+14859880*nt+12206820*no≤3479350*(dK-4*db-2*dt)+5396120*(dU-db-dt)+3067660*(dR-db)+24762000*nl+58760*bk:=by
              linarith only [hs2,hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh,cm]
            refine .inr ⟨.pee2m1 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0) (mod_cast amQ),?_⟩
            rcases le_total dY 9344 with small|big
            · refine .pee2m1p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0) (mod_cast (show 0≤ -6446655232-38124*db-21284*dt+112*bk+4868*dR-2232*zD+5986*dK+9312*dU-9487*dY+21560*nl-25652*nt+16048*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,hs2,z33])) (mod_cast (caps.level64G hh small))
            · refine .pep2m0p1 (mod_cast b1) (mod_cast big)
        have dy:65536+zD≤8*dY:=(caps.level64_47 hh).resolve_left dy
        have p0:=allD rfl 2 64 _ _ (by decide) (by clear * - hh hα;split at hα <;> omega) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) book.PE50High64BigR0.fee50 (by decide)
        have pQ:=allD rfl 2 64 _ _ (by decide) (by clear * - hh hα;split at hα <;> omega) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) book.Q50High64Big (by decide)
        simp only [Weight.score] at p0 pQ
        simp only [FifthJet.Trial.price42] at hs41
        have b0:4*zD+128≤dY:=by linarith only [minY,hh]
        have b1:65536+zD≤8*dY:=by exact dy
        have z33:=allD rfl 2 64 _ _ (by decide) (by clear * - hh hα;split at hα <;> omega) (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) validRate51_33 (by decide)
        simp only [Weight.score] at z33
        rcases le_total (8*zD+2*dK-4*dU-4*dR) 0 with cut|cut
        · rw [max_eq_left cut] at hs41
          have am0:87258387968+109208*zD+269720*dY+473812*nt+230656*no≤68526*(dK-4*db-2*dt)+159480*(dU-db-dt)+103548*(dR-db)+527188*nl:=by
            linarith only [hs2,hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh]
          have amQ:148026451712+223188*zD+472495*dY+0*nt+272776*no≤88286*(dK-4*db-2*dt)+318392*(dU-db-dt)+0*(dR-db)+2135172*nl+39196*bk:=by
            linarith only [hs2,hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh]
          refine .inr ⟨.pee3m0 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0) (mod_cast amQ),?_⟩
          rcases le_total dY 9344 with small|big
          · refine .pee3m0p0 (m:=(jt:ℚ)) (mod_cast b1) (mod_cast am0) (mod_cast (show 0≤ -6446655232-38124*db-21284*dt+112*bk+7556*dR-7608*zD+4642*dK+12000*dU-9487*dY+21560*nl-25652*nt+16048*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,hs2,z33])) (mod_cast (caps.level64G hh small))
          · refine .pee3m0p1 (mod_cast b0) (mod_cast b1) (mod_cast am0) (mod_cast amQ) (mod_cast big)
        · rw [max_eq_right cut] at hs41
          have am0:87258387968+38872*zD+269720*dY+473812*nt+230656*no≤86110*(dK-4*db-2*dt)+124312*(dU-db-dt)+68380*(dR-db)+527188*nl:=by
            linarith only [hs2,hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh]
          have amQ:148026451712+166740*zD+472495*dY+0*nt+272776*no≤102398*(dK-4*db-2*dt)+290168*(dU-db-dt)-28224*(dR-db)+2135172*nl+39196*bk:=by
            linarith only [hs2,hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh]
          refine .inr ⟨.pee3m1 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0) (mod_cast amQ),?_⟩
          rcases le_total dY 9344 with small|big
          · refine .pee3m1p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0) (mod_cast (show 0≤ -6446655232-38124*db-21284*dt+112*bk+4868*dR-2232*zD+5986*dK+9312*dU-9487*dY+21560*nl-25652*nt+16048*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,hs2,z33])) (mod_cast (caps.level64G hh small))
          · refine .pee3m1p1 (mod_cast b0) (mod_cast cut) (mod_cast am0) (mod_cast big)
      · rcases caps.level128_46 hh with ⟨dy,cm⟩|dy
        · have p0:=allD rfl 3 128 _ _ (by decide) (by clear * - hh hα;split at hα <;> omega) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) book.PE49High128MidR0.fee50 (by decide)
          have pQ:=allD rfl 3 128 _ _ (by decide) (by clear * - hh hα;split at hα <;> omega) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) book.Q50High128Mid (by decide)
          have p1:=allD rfl 3 128 _ _ (by decide) (by clear * - hh hα;split at hα <;> omega) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) book.PE48High128MidR2.fee50 (by decide)
          have p2:=allD rfl 3 128 _ _ (by decide) (by clear * - hh hα;split at hα <;> omega) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) book.PE49High128MidR2.fee50 (by decide)
          simp only [Weight.score] at p0 p1 p2 pQ
          simp only [FifthJet.Trial.price42] at hs41
          have b0:4*zD+256≤dY:=by linarith only [minY,hh]
          have b1:dY≤4352:=by exact dy
          have z37:=allD rfl 3 128 _ _ (by decide) (by clear * - hh hα;split at hα <;> omega) (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) validRate51_37 (by decide)
          simp only [Weight.score] at z37
          rcases le_total (8*zD+2*dK-4*dU-4*dR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have am0:8884982641600+10668400*zD+5522140*dY+35710800*nt+13071200*no≤6631400*(dK-4*db-2*dt)+16401600*(dU-db-dt)+10783600*(dR-db)+47614800*nl:=by
              linarith only [hs2,hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
            have am1:296324189035200+356123600*zD+184105696*dY+1180660000*nt+1277569200*no≤220873600*(dK-4*db-2*dt)+546493200*(dU-db-dt)+359263200*(dR-db)+2265809600*nl:=by
              linarith only [hs2,hk,hc,hl,hx,hi,p1,dbn,dtn,hs41,hh,cm]
            have am2:29542044909600+35454400*zD-14119640*dY+197600000*nt+129229600*no≤22038000*(dK-4*db-2*dt)+54764400*(dU-db-dt)+36076000*(dR-db)+258491600*nl:=by
              linarith only [hs2,hk,hc,hl,hx,hi,p2,dbn,dtn,hs41,hh,cm]
            have amQ:14932426796800+18320400*zD+9617080*dY+60083200*nt+7802400*no≤11149200*(dK-4*db-2*dt)+27127600*(dU-db-dt)+15482800*(dR-db)+76511200*nl+719200*bk:=by
              linarith only [hs2,hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh,cm]
            refine .inr ⟨.pee4m0 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0) (mod_cast am1) (mod_cast am2) (mod_cast amQ),?_⟩
            rcases le_total dY 6400 with small|big
            · refine .pee4m0p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast am0) (mod_cast am1) (mod_cast am2) (mod_cast (show 0≤ -3990898688-15164*db-12092*dt+1464*bk+2980*dR-2936*zD+46*dK+12000*dU-9965*dY+120000*nl-54248*no-18648*nt+18520*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,hs2,z37])) (mod_cast (caps.level128G hh small))
            · refine .c5m0p1 (mod_cast b1) (mod_cast big)
          · rw [max_eq_right cut] at hs41
            have am0:8884982641600+2783600*zD+5522140*dY+35710800*nt+13071200*no≤8602600*(dK-4*db-2*dt)+12459200*(dU-db-dt)+6841200*(dR-db)+47614800*nl:=by
              linarith only [hs2,hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
            have am1:296324189035200+93102800*zD+184105696*dY+1180660000*nt+1277569200*no≤286628800*(dK-4*db-2*dt)+414982800*(dU-db-dt)+227752800*(dR-db)+2265809600*nl:=by
              linarith only [hs2,hk,hc,hl,hx,hi,p1,dbn,dtn,hs41,hh,cm]
            have am2:29542044909600+8888000*zD-14119640*dY+197600000*nt+129229600*no≤28679600*(dK-4*db-2*dt)+41481200*(dU-db-dt)+22792800*(dR-db)+258491600*nl:=by
              linarith only [hs2,hk,hc,hl,hx,hi,p2,dbn,dtn,hs41,hh,cm]
            have amQ:14932426796800+8419600*zD+9617080*dY+60083200*nt+7802400*no≤13624400*(dK-4*db-2*dt)+22177200*(dU-db-dt)+10532400*(dR-db)+76511200*nl+719200*bk:=by
              linarith only [hs2,hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh,cm]
            refine .inr ⟨.pee4m1 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0) (mod_cast am1) (mod_cast am2) (mod_cast amQ),?_⟩
            rcases le_total dY 6400 with small|big
            · refine .pee4m1p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0) (mod_cast am1) (mod_cast am2) (mod_cast amQ) (mod_cast (show 0≤ -3990898688-15164*db-12092*dt+1464*bk+292*dR+2440*zD+1390*dK+9312*dU-9965*dY+120000*nl-54248*no-18648*nt+18520*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,hs2,z37])) (mod_cast (caps.level128G hh small))
            · refine .c5m0p1 (mod_cast b1) (mod_cast big)
        · have p0:=allD rfl 3 128 _ _ (by decide) (by clear * - hh hα;split at hα <;> omega) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) book.PE49High128BigR0.fee50 (by decide)
          have pQ:=allD rfl 3 128 _ _ (by decide) (by clear * - hh hα;split at hα <;> omega) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) book.Q50High128Big (by decide)
          have p1:=allD rfl 3 128 _ _ (by decide) (by clear * - hh hα;split at hα <;> omega) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) book.PE48High128BigR0.fee50 (by decide)
          have p2:=allD rfl 3 128 _ _ (by decide) (by clear * - hh hα;split at hα <;> omega) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) book.PE49High128BigR2.fee50 (by decide)
          simp only [Weight.score] at p0 p1 p2 pQ
          simp only [FifthJet.Trial.price42] at hs41
          have b0:4*zD+256≤dY:=by linarith only [minY,hh]
          have b1:4608≤dY:=by exact dy
          have z37:=allD rfl 3 128 _ _ (by decide) (by clear * - hh hα;split at hα <;> omega) (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) validRate51_37 (by decide)
          simp only [Weight.score] at z37
          rcases le_total (8*zD+2*dK-4*dU-4*dR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have am0:293073820672+362540*zD+888235*dY+1185540*nt+433612*no≤218608*(dK-4*db-2*dt)+551188*(dU-db-dt)+353648*(dR-db)+1581524*nl:=by
              linarith only [hs2,hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh]
            have am1:8771793253888+10862668*zD+26701314*dY+43862196*nt+27887668*no≤6623036*(dK-4*db-2*dt)+16395132*(dU-db-dt)+10595872*(dR-db)+53246360*nl:=by
              linarith only [hs2,hk,hc,hl,hx,hi,p1,dbn,dtn,hs41,hh]
            have am2:87145306112+108980*zD+268916*dY+592800*nt+387492*no≤68690*(dK-4*db-2*dt)+159424*(dU-db-dt)+104168*(dR-db)+775356*nl:=by
              linarith only [hs2,hk,hc,hl,hx,hi,p2,dbn,dtn,hs41,hh]
            have amQ:59381405184+76088*zD+181025*dY+146804*nt+117852*no≤44464*(dK-4*db-2*dt)+108796*(dU-db-dt)+57940*(dR-db)+395320*nl+3036*bk:=by
              linarith only [hs2,hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh]
            refine .inr ⟨.pee5m0 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0) (mod_cast am1) (mod_cast am2) (mod_cast amQ),?_⟩
            rcases le_total dY 6400 with small|big
            · refine .pee5m0p0 (m:=(jt:ℚ)) (mod_cast b1) (mod_cast am0) (mod_cast am1) (mod_cast am2) (mod_cast amQ) (mod_cast (show 0≤ -3990898688-15164*db-12092*dt+1464*bk+2980*dR-2936*zD+46*dK+12000*dU-9965*dY+120000*nl-54248*no-18648*nt+18520*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,hs2,z37])) (mod_cast (caps.level128G hh small))
            · refine .pee5m0p1 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast am0) (mod_cast am1) (mod_cast am2) (mod_cast amQ) (mod_cast (show 0≤ -3990898688-15164*db-12092*dt+1464*bk+2980*dR-2936*zD+46*dK+12000*dU-9965*dY+120000*nl-54248*no-18648*nt+18520*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,hs2,z37])) (mod_cast caps.mass_le) (mod_cast big)
          · rw [max_eq_right cut] at hs41
            have am0:293073820672+92396*zD+888235*dY+1185540*nt+433612*no≤286144*(dK-4*db-2*dt)+416116*(dU-db-dt)+218576*(dR-db)+1581524*nl:=by
              linarith only [hs2,hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh]
            have am1:8771793253888+2930828*zD+26701314*dY+43862196*nt+27887668*no≤8605996*(dK-4*db-2*dt)+12429212*(dU-db-dt)+6629952*(dR-db)+53246360*nl:=by
              linarith only [hs2,hk,hc,hl,hx,hi,p1,dbn,dtn,hs41,hh]
            have am2:87145306112+35508*zD+268916*dY+592800*nt+387492*no≤87058*(dK-4*db-2*dt)+122688*(dU-db-dt)+67432*(dR-db)+775356*nl:=by
              linarith only [hs2,hk,hc,hl,hx,hi,p2,dbn,dtn,hs41,hh]
            have amQ:59381405184+32632*zD+181025*dY+146804*nt+117852*no≤55328*(dK-4*db-2*dt)+87068*(dU-db-dt)+36212*(dR-db)+395320*nl+3036*bk:=by
              linarith only [hs2,hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh]
            refine .inr ⟨.pee5m1 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0) (mod_cast am1) (mod_cast am2) (mod_cast amQ),?_⟩
            rcases le_total dY 6400 with small|big
            · refine .pee5m1p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0) (mod_cast am1) (mod_cast am2) (mod_cast amQ) (mod_cast (show 0≤ -3990898688-15164*db-12092*dt+1464*bk+292*dR+2440*zD+1390*dK+9312*dU-9965*dY+120000*nl-54248*no-18648*nt+18520*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,hs2,z37])) (mod_cast (caps.level128G hh small))
            · refine .pee5m1p1 (mod_cast b0) (mod_cast cut) (mod_cast am0) (mod_cast am1) (mod_cast amQ) (mod_cast big)
      · rcases caps.level256 hh with ⟨dy,zz,cm⟩|⟨dy,zz,cm⟩|⟨dy,zz,cm⟩|⟨dy,cm⟩|⟨dy,zz,cm⟩|dy
        · have p0:=allD rfl 3 256 _ _ (by decide) (by clear * - hh hα;split at hα <;> omega) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) book.PE50High256OneR0.fee50 (by decide)
          have pQ:=allD rfl 3 256 _ _ (by decide) (by clear * - hh hα;split at hα <;> omega) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) book.Q50High256One (by decide)
          have hs41:=hs256 hh dy zz
          have hc:4*c≤4*zD+dY-512:=by
            clear * - cdv hh dy zz hc
            rw [hh] at cdv
            omega
          simp only [Weight.score] at p0 pQ
          simp only [FifthJet.Trial.price42] at hs41
          have b0:4*zD+512≤dY:=by linarith only [minY,hh]
          have b1:dY=512:=by exact dy
          have b2:zD=0:=by exact zz
          have z23:=allD rfl 3 256 _ _ (by decide) (by clear * - hh hα;split at hα <;> omega) (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) validRate51_23 (by decide)
          simp only [Weight.score] at z23
          rcases le_total (8*zD+2*dK-4*dU-4*dR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have am0:887399958580+1066180*zD+2655255*dY+4738156*nt+2306560*no≤658940*(dK-4*db-2*dt)+1646924*(dU-db-dt)+1078800*(dR-db)+5271364*nl:=by
              linarith only [hs2,hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
            have amQ:298555809600+367080*zD+906432*dY+436896*nt+418524*no≤222026*(dK-4*db-2*dt)+544208*(dU-db-dt)+304132*(dR-db)+1810112*nl+14960*bk:=by
              linarith only [hs2,hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh,cm]
            refine .inr ⟨.pee6m0 (mod_cast b0) (mod_cast b1) (mod_cast b2) (mod_cast cut) (mod_cast am0) (mod_cast amQ),?_⟩
            refine .pee6m0p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast am0) (mod_cast (show 0≤ -3942696960-14904*db-12000*dt+1392*bk+2904*dR-3088*zD+12000*dU-9806*dY+120000*nl-100024*no-6320*nt+4104*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,hs2,z23])) (mod_cast cm)
          · rw [max_eq_right cut] at hs41
            have am0:887399958580+252612*zD+2655255*dY+4738156*nt+2306560*no≤862332*(dK-4*db-2*dt)+1240140*(dU-db-dt)+672016*(dR-db)+5271364*nl:=by
              linarith only [hs2,hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
            have amQ:298555809600+169512*zD+906432*dY+436896*nt+418524*no≤271418*(dK-4*db-2*dt)+445424*(dU-db-dt)+205348*(dR-db)+1810112*nl+14960*bk:=by
              linarith only [hs2,hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh,cm]
            refine .inr ⟨.pee6m1 (mod_cast b0) (mod_cast b1) (mod_cast b2) (mod_cast cut) (mod_cast am0) (mod_cast amQ),?_⟩
            refine .pee6m1p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0) (mod_cast (show 0≤ -3942696960-14904*db-12000*dt+1392*bk-8*dR+2736*zD+1456*dK+9088*dU-9806*dY+120000*nl-100024*no-6320*nt+4104*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,hs2,z23])) (mod_cast cm)
        · have p0:=allD rfl 3 256 _ _ (by decide) (by clear * - hh hα;split at hα <;> omega) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) book.PE50High256TwoR0.fee50 (by decide)
          have pQ:=allD rfl 3 256 _ _ (by decide) (by clear * - hh hα;split at hα <;> omega) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) book.Q50High256Two (by decide)
          simp only [Weight.score] at p0 pQ
          simp only [FifthJet.Trial.price42] at hs41
          have b0:4*zD+512≤dY:=by linarith only [minY,hh]
          have b1:dY=1024:=by exact dy
          have b2:zD=0:=by exact zz
          have z23:=allD rfl 3 256 _ _ (by decide) (by clear * - hh hα;split at hα <;> omega) (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) validRate51_23 (by decide)
          simp only [Weight.score] at z23
          rcases le_total (8*zD+2*dK-4*dU-4*dR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have am0:88667532800+106592*zD+265594*dY+474928*nt+230656*no≤65972*(dK-4*db-2*dt)+164588*(dU-db-dt)+107868*(dR-db)+527188*nl:=by
              linarith only [hs2,hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
            have amQ:297909367808+365456*zD+904330*dY+555040*nt+483780*no≤221982*(dK-4*db-2*dt)+545000*(dU-db-dt)+309620*(dR-db)+1818440*nl+13504*bk:=by
              linarith only [hs2,hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh,cm]
            refine .inr ⟨.pee7m0 (mod_cast b0) (mod_cast b1) (mod_cast b2) (mod_cast cut) (mod_cast am0) (mod_cast amQ),?_⟩
            refine .pee7m0p0 (m:=(jt:ℚ)) (mod_cast b1) (mod_cast b2) (mod_cast am0) (mod_cast (show 0≤ -3942696960-14904*db-12000*dt+1392*bk+2904*dR-3088*zD+12000*dU-9806*dY+120000*nl-100024*no-6320*nt+4104*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,hs2,z23])) (mod_cast cm)
          · rw [max_eq_right cut] at hs41
            have am0:88667532800+25504*zD+265594*dY+474928*nt+230656*no≤86244*(dK-4*db-2*dt)+124044*(dU-db-dt)+67324*(dR-db)+527188*nl:=by
              linarith only [hs2,hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
            have amQ:297909367808+160720*zD+904330*dY+555040*nt+483780*no≤273166*(dK-4*db-2*dt)+442632*(dU-db-dt)+207252*(dR-db)+1818440*nl+13504*bk:=by
              linarith only [hs2,hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh,cm]
            refine .inr ⟨.pee7m1 (mod_cast b0) (mod_cast b1) (mod_cast b2) (mod_cast cut) (mod_cast am0) (mod_cast amQ),?_⟩
            refine .pee7m1p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast b2) (mod_cast cut) (mod_cast am0) (mod_cast (show 0≤ -3942696960-14904*db-12000*dt+1392*bk-8*dR+2736*zD+1456*dK+9088*dU-9806*dY+120000*nl-100024*no-6320*nt+4104*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,hs2,z23])) (mod_cast cm)
        · have p0:=allD rfl 3 256 _ _ (by decide) (by clear * - hh hα;split at hα <;> omega) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) book.PE50High256ThreeR0.fee50 (by decide)
          have pQ:=allD rfl 3 256 _ _ (by decide) (by clear * - hh hα;split at hα <;> omega) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) book.Q50High256Three (by decide)
          simp only [Weight.score] at p0 pQ
          simp only [FifthJet.Trial.price42] at hs41
          have b0:4*zD+512≤dY:=by linarith only [minY,hh]
          have b1:dY=1536:=by exact dy
          have b2:zD=256:=by exact zz
          have z23:=allD rfl 3 256 _ _ (by decide) (by clear * - hh hα;split at hα <;> omega) (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) validRate51_23 (by decide)
          simp only [Weight.score] at z23
          rcases le_total (8*zD+2*dK-4*dU-4*dR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have am0:295091943424+356236*zD+885491*dY+1579384*nt+768852*no≤220092*(dK-4*db-2*dt)+548620*(dU-db-dt)+358276*(dR-db)+1757656*nl:=by
              linarith only [hs2,hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
            have amQ:148774174592+184924*zD+451673*dY+315112*nt+261636*no≤111200*(dK-4*db-2*dt)+271860*(dU-db-dt)+153404*(dR-db)+908576*nl+6304*bk:=by
              linarith only [hs2,hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh,cm]
            refine .inr ⟨.pee8m0 (mod_cast b0) (mod_cast b1) (mod_cast b2) (mod_cast cut) (mod_cast am0) (mod_cast amQ),?_⟩
            refine .pee8m0p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast b2) (mod_cast am0) (mod_cast amQ) (mod_cast (show 0≤ -3942696960-14904*db-12000*dt+1392*bk+2904*dR-3088*zD+12000*dU-9806*dY+120000*nl-100024*no-6320*nt+4104*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,hs2,z23])) (mod_cast cm)
          · rw [max_eq_right cut] at hs41
            have am0:295091943424+85644*zD+885491*dY+1579384*nt+768852*no≤287740*(dK-4*db-2*dt)+413324*(dU-db-dt)+222980*(dR-db)+1757656*nl:=by
              linarith only [hs2,hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
            have amQ:148774174592+78748*zD+451673*dY+315112*nt+261636*no≤137744*(dK-4*db-2*dt)+218772*(dU-db-dt)+100316*(dR-db)+908576*nl+6304*bk:=by
              linarith only [hs2,hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh,cm]
            refine .inr ⟨.pee8m1 (mod_cast b0) (mod_cast b1) (mod_cast b2) (mod_cast cut) (mod_cast am0) (mod_cast amQ),?_⟩
            refine .pee8m1p0 (m:=(jt:ℚ)) (mod_cast b1) (mod_cast b2) (mod_cast cut) (mod_cast am0) (mod_cast (show 0≤ -3942696960-14904*db-12000*dt+1392*bk-8*dR+2736*zD+1456*dK+9088*dU-9806*dY+120000*nl-100024*no-6320*nt+4104*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,hs2,z23])) (mod_cast cm)
        · have p0:=allD rfl 3 256 _ _ (by decide) (by clear * - hh hα;split at hα <;> omega) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) book.PE50High256FourR0.fee50 (by decide)
          have pQ:=allD rfl 3 256 _ _ (by decide) (by clear * - hh hα;split at hα <;> omega) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) book.Q50High256Four (by decide)
          simp only [Weight.score] at p0 pQ
          simp only [FifthJet.Trial.price42] at hs41
          have b0:4*zD+512≤dY:=by linarith only [minY,hh]
          have b1:dY=2048:=by exact dy
          have z23:=allD rfl 3 256 _ _ (by decide) (by clear * - hh hα;split at hα <;> omega) (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) validRate51_23 (by decide)
          simp only [Weight.score] at z23
          rcases le_total (8*zD+2*dK-4*dU-4*dR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have am0:2948775166528+3566284*zD+8855194*dY+15793860*nt+7688540*no≤2199216*(dK-4*db-2*dt)+5482772*(dU-db-dt)+3582772*(dR-db)+17569744*nl:=by
              linarith only [hs2,hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
            have amQ:59396052864+75988*zD+180579*dY+100196*nt+95276*no≤44296*(dK-4*db-2*dt)+109452*(dU-db-dt)+57728*(dR-db)+364360*nl+2852*bk:=by
              linarith only [hs2,hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh,cm]
            refine .inr ⟨.pee9m0 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0) (mod_cast amQ),?_⟩
            refine .pee9m0p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast am0) (mod_cast (show 0≤ -3942696960-14904*db-12000*dt+1392*bk+2904*dR-3088*zD+12000*dU-9806*dY+120000*nl-100024*no-6320*nt+4104*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,hs2,z23])) (mod_cast (caps.level256G4 hh b1))
          · rw [max_eq_right cut] at hs41
            have am0:2948775166528+861260*zD+8855194*dY+15793860*nt+7688540*no≤2875472*(dK-4*db-2*dt)+4130260*(dU-db-dt)+2230260*(dR-db)+17569744*nl:=by
              linarith only [hs2,hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
            have amQ:59396052864+31188*zD+180579*dY+100196*nt+95276*no≤55496*(dK-4*db-2*dt)+87052*(dU-db-dt)+35328*(dR-db)+364360*nl+2852*bk:=by
              linarith only [hs2,hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh,cm]
            refine .inr ⟨.pee9m1 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0) (mod_cast amQ),?_⟩
            refine .pee9m1p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0) (mod_cast (show 0≤ -3942696960-14904*db-12000*dt+1392*bk-8*dR+2736*zD+1456*dK+9088*dU-9806*dY+120000*nl-100024*no-6320*nt+4104*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,hs2,z23])) (mod_cast (caps.level256G4 hh b1))
        · have p0:=allD rfl 3 256 _ _ (by decide) (by clear * - hh hα;split at hα <;> omega) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) book.PE49High256FiveR0.fee50 (by decide)
          have pQ:=allD rfl 3 256 _ _ (by decide) (by clear * - hh hα;split at hα <;> omega) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) book.Q50High256Five (by decide)
          have p1:=allD rfl 3 256 _ _ (by decide) (by clear * - hh hα;split at hα <;> omega) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) book.PE49High256FiveR1.fee50 (by decide)
          simp only [Weight.score] at p0 p1 pQ
          simp only [FifthJet.Trial.price42] at hs41
          have b0:4*zD+512≤dY:=by linarith only [minY,hh]
          have b1:dY=2560:=by exact dy
          have b2:zD=512:=by exact zz
          have z23:=allD rfl 3 256 _ _ (by decide) (by clear * - hh hα;split at hα <;> omega) (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) validRate51_23 (by decide)
          simp only [Weight.score] at z23
          rcases le_total (8*zD+2*dK-4*dU-4*dR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have am0:882514853888+1080024*zD+2660753*dY+4703348*nt+1570652*no≤658964*(dK-4*db-2*dt)+1646476*(dU-db-dt)+1065068*(dR-db)+4535056*nl:=by
              linarith only [hs2,hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
            have am1:8832816526336+10836776*zD+26615750*dY+35668072*nt+28042392*no≤6597008*(dK-4*db-2*dt)+16448388*(dU-db-dt)+10611380*(dR-db)+64930928*nl:=by
              linarith only [hs2,hk,hc,hl,hx,hi,p1,dbn,dtn,hs41,hh,cm]
            have amQ:148172339200+186056*zD+451321*dY+565728*nt+108392*no≤111576*(dK-4*db-2*dt)+271812*(dU-db-dt)+151644*(dR-db)+745800*nl+6100*bk:=by
              linarith only [hs2,hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh,cm]
            refine .inr ⟨.pee10m0 (mod_cast b0) (mod_cast b1) (mod_cast b2) (mod_cast cut) (mod_cast am0) (mod_cast am1) (mod_cast amQ),?_⟩
            refine .pee10m0p0 (m:=(jt:ℚ)) (mod_cast b1) (mod_cast b2) (mod_cast am0) (mod_cast am1) (mod_cast (show 0≤ -3942696960-14904*db-12000*dt+1392*bk+2904*dR-3088*zD+12000*dU-9806*dY+120000*nl-100024*no-6320*nt+4104*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,hs2,z23])) (mod_cast (caps.level256G5 hh b1))
          · rw [max_eq_right cut] at hs41
            have am0:882514853888+266456*zD+2660753*dY+4703348*nt+1570652*no≤862356*(dK-4*db-2*dt)+1239692*(dU-db-dt)+658284*(dR-db)+4535056*nl:=by
              linarith only [hs2,hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
            have am1:8832816526336+2721256*zD+26615750*dY+35668072*nt+28042392*no≤8625888*(dK-4*db-2*dt)+12390628*(dU-db-dt)+6553620*(dR-db)+64930928*nl:=by
              linarith only [hs2,hk,hc,hl,hx,hi,p1,dbn,dtn,hs41,hh,cm]
            have amQ:148172339200+75848*zD+451321*dY+565728*nt+108392*no≤139128*(dK-4*db-2*dt)+216708*(dU-db-dt)+96540*(dR-db)+745800*nl+6100*bk:=by
              linarith only [hs2,hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh,cm]
            refine .inr ⟨.pee10m1 (mod_cast b0) (mod_cast b1) (mod_cast b2) (mod_cast cut) (mod_cast am0) (mod_cast am1) (mod_cast amQ),?_⟩
            refine .pee10m1p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast b2) (mod_cast cut) (mod_cast am0) (mod_cast am1) (mod_cast (show 0≤ -3942696960-14904*db-12000*dt+1392*bk-8*dR+2736*zD+1456*dK+9088*dU-9806*dY+120000*nl-100024*no-6320*nt+4104*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,hs2,z23])) (mod_cast (caps.level256G5 hh b1))
        · have p0:=allD rfl 3 256 _ _ (by decide) (by clear * - hh hα;split at hα <;> omega) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) book.PE50High256BigR0.fee50 (by decide)
          have pQ:=allD rfl 3 256 _ _ (by decide) (by clear * - hh hα;split at hα <;> omega) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) book.Q50High256Big (by decide)
          simp only [Weight.score] at p0 pQ
          simp only [FifthJet.Trial.price42] at hs41
          have b0:4*zD+512≤dY:=by linarith only [minY,hh]
          have b1:3072≤dY:=by exact dy
          have z23:=allD rfl 3 256 _ _ (by decide) (by clear * - hh hα;split at hα <;> omega) (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) validRate51_23 (by decide)
          simp only [Weight.score] at z23
          rcases le_total (8*zD+2*dK-4*dU-4*dR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have am0:882514853888+1080024*zD+2660753*dY+4738156*nt+2306560*no≤658964*(dK-4*db-2*dt)+1646476*(dU-db-dt)+1065068*(dR-db)+5270964*nl:=by
              linarith only [hs2,hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh]
            have amQ:148399142912+188932*zD+451311*dY+302044*nt+260696*no≤111104*(dK-4*db-2*dt)+272052*(dU-db-dt)+147680*(dR-db)+908452*nl+6460*bk:=by
              linarith only [hs2,hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh]
            refine .inr ⟨.pee11m0 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0) (mod_cast amQ),?_⟩
            refine .pee11m0p0 (m:=(jt:ℚ)) (mod_cast b1) (mod_cast am0) (mod_cast (show 0≤ -3942696960-14904*db-12000*dt+1392*bk+2904*dR-3088*zD+12000*dU-9806*dY+120000*nl-100024*no-6320*nt+4104*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,hs2,z23])) (mod_cast caps.mass_le)
          · rw [max_eq_right cut] at hs41
            have am0:882514853888+266456*zD+2660753*dY+4738156*nt+2306560*no≤862356*(dK-4*db-2*dt)+1239692*(dU-db-dt)+658284*(dR-db)+5270964*nl:=by
              linarith only [hs2,hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh]
            have amQ:148399142912+76484*zD+451311*dY+302044*nt+260696*no≤139216*(dK-4*db-2*dt)+215828*(dU-db-dt)+91456*(dR-db)+908452*nl+6460*bk:=by
              linarith only [hs2,hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh]
            refine .inr ⟨.pee11m1 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0) (mod_cast amQ),?_⟩
            refine .pee11m1p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0) (mod_cast (show 0≤ -3942696960-14904*db-12000*dt+1392*bk-8*dR+2736*zD+1456*dK+9088*dU-9806*dY+120000*nl-100024*no-6320*nt+4104*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,hs2,z23])) (mod_cast caps.mass_le)
      · rcases high44 hg with ⟨hh,dy,zz,cm⟩|⟨hh,dy,zz,cm⟩|⟨hh,dy,zz,cm⟩|dy
        · have p0:=allD rfl 3 (-512) _ _ (by decide) (by clear * - hh hα;split at hα <;> omega) (by simpa [Range43] using hh) (fun _=> zz) rfl book.PE50High512OneR0.fee50 (by decide)
          have pQ:=allD rfl 3 (-512) _ _ (by decide) (by clear * - hh hα;split at hα <;> omega) (by simpa [Range43] using hh) (fun _=> zz) rfl book.Q50High512One (by decide)
          simp only [Weight.score] at p0 pQ
          simp only [FifthJet.Trial.price42] at hs41
          have b0:4*zD+1024≤dY:=by linarith only [minY,hh]
          have b1:dY=1024:=by exact dy
          have b2:zD=0:=by exact zz
          have z18:=allD rfl 3 0 _ _ (by decide) (by clear * - hh hα;split at hα <;> omega) (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) validRate51_18 (by decide)
          simp only [Weight.score] at z18
          rcases le_total (8*zD+2*dK-4*dU-4*dR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have am0:886910921664+1072476*zD+2659389*dY+4924012*nt+2306560*no≤663546*(dK-4*db-2*dt)+1638112*(dU-db-dt)+1069788*(dR-db)+5271764*nl:=by
              linarith only [hs2,hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
            have amQ:297803817280+382832*zD+903629*dY+367904*nt+467184*no≤221480*(dK-4*db-2*dt)+546964*(dU-db-dt)+283396*(dR-db)+1814620*nl+14424*bk:=by
              linarith only [hs2,hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh,cm]
            refine .inr ⟨.pee12m0 (mod_cast b0) (mod_cast b1) (mod_cast b2) (mod_cast cut) (mod_cast am0) (mod_cast amQ),?_⟩
            refine .pee12m0p0 (m:=(jt:ℚ)) (mod_cast b1) (mod_cast am0) (mod_cast (show 0≤ -3930150912-14956*db-12024*dt+1332*bk+2920*dR-3004*zD+6*dK+12012*dU-9774*dY+120024*nl-118964*no-13076*nt+13948*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,hs2,z18])) (mod_cast cm)
          · rw [max_eq_right cut] at hs41
            have am0:886910921664+269212*zD+2659389*dY+4924012*nt+2306560*no≤864362*(dK-4*db-2*dt)+1236480*(dU-db-dt)+668156*(dR-db)+5271764*nl:=by
              linarith only [hs2,hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
            have amQ:297803817280+159280*zD+903629*dY+367904*nt+467184*no≤277368*(dK-4*db-2*dt)+435188*(dU-db-dt)+171620*(dR-db)+1814620*nl+14424*bk:=by
              linarith only [hs2,hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh,cm]
            refine .inr ⟨.pee12m1 (mod_cast b0) (mod_cast b1) (mod_cast b2) (mod_cast cut) (mod_cast am0) (mod_cast amQ),?_⟩
            refine .pee12m1p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0) (mod_cast (show 0≤ -3930150912-14956*db-12024*dt+1332*bk+8*dR+2820*zD+1462*dK+9100*dU-9774*dY+120024*nl-118964*no-13076*nt+13948*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,hs2,z18])) (mod_cast cm)
        · have p0:=allD rfl 3 (-512) _ _ (by decide) (by clear * - hh hα;split at hα <;> omega) (by simpa [Range43] using hh) (fun _=> zz) rfl book.PE50High512TwoR0.fee50 (by decide)
          have pQ:=allD rfl 3 (-512) _ _ (by decide) (by clear * - hh hα;split at hα <;> omega) (by simpa [Range43] using hh) (fun _=> zz) rfl book.Q50High512Two (by decide)
          simp only [Weight.score] at p0 pQ
          simp only [FifthJet.Trial.price42] at hs41
          have b0:4*zD+1024≤dY:=by linarith only [minY,hh]
          have b1:dY=2048:=by exact dy
          have b2:zD=0:=by exact zz
          have z18:=allD rfl 3 0 _ _ (by decide) (by clear * - hh hα;split at hα <;> omega) (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) validRate51_18 (by decide)
          simp only [Weight.score] at z18
          rcases le_total (8*zD+2*dK-4*dU-4*dR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have am0:294921984000+357012*zD+886416*dY+1587572*nt+794820*no≤221382*(dK-4*db-2*dt)+546440*(dU-db-dt)+356596*(dR-db)+1784024*nl:=by
              linarith only [hs2,hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
            have amQ:148655308800+183980*zD+452054*dY+330872*nt+255028*no≤111598*(dK-4*db-2*dt)+271248*(dU-db-dt)+154452*(dR-db)+893124*nl+6052*bk:=by
              linarith only [hs2,hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh,cm]
            refine .inr ⟨.pee13m0 (mod_cast b0) (mod_cast b1) (mod_cast b2) (mod_cast cut) (mod_cast am0) (mod_cast amQ),?_⟩
            refine .pee13m0p0 (m:=(jt:ℚ)) (mod_cast b1) (mod_cast b2) (mod_cast am0) (mod_cast amQ) (mod_cast (show 0≤ -3930150912-14956*db-12024*dt+1332*bk+2920*dR-3004*zD+6*dK+12012*dU-9774*dY+120024*nl-118964*no-13076*nt+13948*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,hs2,z18])) (mod_cast cm)
          · rw [max_eq_right cut] at hs41
            have am0:294921984000+89108*zD+886416*dY+1587572*nt+794820*no≤288358*(dK-4*db-2*dt)+412488*(dU-db-dt)+222644*(dR-db)+1784024*nl:=by
              linarith only [hs2,hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
            have amQ:148655308800+80044*zD+452054*dY+330872*nt+255028*no≤137582*(dK-4*db-2*dt)+219280*(dU-db-dt)+102484*(dR-db)+893124*nl+6052*bk:=by
              linarith only [hs2,hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh,cm]
            refine .inr ⟨.pee13m1 (mod_cast b0) (mod_cast b1) (mod_cast b2) (mod_cast cut) (mod_cast am0) (mod_cast amQ),?_⟩
            refine .pee13m1p0 (m:=(jt:ℚ)) (mod_cast b1) (mod_cast b2) (mod_cast cut) (mod_cast am0) (mod_cast (show 0≤ -3930150912-14956*db-12024*dt+1332*bk+8*dR+2820*zD+1462*dK+9100*dU-9774*dY+120024*nl-118964*no-13076*nt+13948*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,hs2,z18])) (mod_cast cm)
        · have p0:=allD rfl 3 1024 _ _ (by decide) (by clear * - hh hα;split at hα <;> omega) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) book.PE49High1024OneR0.fee50 (by decide)
          have pQ:=allD rfl 3 1024 _ _ (by decide) (by clear * - hh hα;split at hα <;> omega) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) book.Q50High1024One (by decide)
          simp only [Weight.score] at p0 pQ
          simp only [FifthJet.Trial.price42] at hs41
          have b0:4*zD+2048≤dY:=by linarith only [minY,hh]
          have b1:dY=2048:=by exact dy
          have b2:zD=0:=by exact zz
          have z18:=allD rfl 3 0 _ _ (by decide) (by clear * - hh hα;split at hα <;> omega) (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) validRate51_18 (by decide)
          simp only [Weight.score] at z18
          rcases le_total (8*zD+2*dK-4*dU-4*dR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have am0:295056680932+356640*zD+885708*dY+1463396*nt+741444*no≤220458*(dK-4*db-2*dt)+547216*(dU-db-dt)+357520*(dR-db)+1794224*nl:=by
              linarith only [hs2,hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
            have amQ:150371461688+230468*zD+460874*dY+0*nt+0*no≤87822*(dK-4*db-2*dt)+318616*(dU-db-dt)+0*(dR-db)+1328296*nl+26804*bk:=by
              linarith only [hs2,hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh,cm]
            refine .inr ⟨.pee14m0 (mod_cast b0) (mod_cast b1) (mod_cast b2) (mod_cast cut) (mod_cast am0) (mod_cast amQ),?_⟩
            refine .pee14m0p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast am0) (mod_cast amQ) (mod_cast (show 0≤ -3930238976-14956*db-12024*dt+1332*bk+2920*dR-3004*zD+6*dK+12012*dU-9774*dY+120024*nl-118964*no-13076*nt+13948*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,hs2,z18])) (mod_cast cm)
          · rw [max_eq_right cut] at hs41
            have am0:295056680932+85152*zD+885708*dY+1463396*nt+741444*no≤288330*(dK-4*db-2*dt)+411472*(dU-db-dt)+221776*(dR-db)+1794224*nl:=by
              linarith only [hs2,hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
            have amQ:150371461688+126084*zD+460874*dY+0*nt+0*no≤113918*(dK-4*db-2*dt)+266424*(dU-db-dt)-52192*(dR-db)+1328296*nl+26804*bk:=by
              linarith only [hs2,hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh,cm]
            refine .inr ⟨.pee14m1 (mod_cast b0) (mod_cast b1) (mod_cast b2) (mod_cast cut) (mod_cast am0) (mod_cast amQ),?_⟩
            refine .pee14m1p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0) (mod_cast (show 0≤ -3930238976-14956*db-12024*dt+1332*bk+8*dR+2820*zD+1462*dK+9100*dU-9774*dY+120024*nl-118964*no-13076*nt+13948*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,hs2,z18])) (mod_cast cm)
        · have hh:512≤ H:=by clear * - hg;omega
          have p0:=allD rfl 3 0 _ _ (by decide) (by clear * - hh hα;split at hα <;> omega) (by simpa [Range43] using hg) (fun h=> by omega) (by rfl) book.PE50High512BigR0.fee50 (by decide)
          have pQ:=allD rfl 3 0 _ _ (by decide) (by clear * - hh hα;split at hα <;> omega) (by simpa [Range43] using hg) (fun h=> by omega) (by rfl) book.Q50High512Big (by decide)
          simp only [Weight.score] at p0 pQ
          simp only [FifthJet.Trial.price42] at hs41
          have b0:4*zD+1024≤dY:=by linarith only [minY,hh]
          have b1:3072≤dY:=by exact dy
          have z18:=allD rfl 3 0 _ _ (by decide) (by clear * - hh hα;split at hα <;> omega) (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) validRate51_18 (by decide)
          simp only [Weight.score] at z18
          rcases le_total (8*zD+2*dK-4*dU-4*dR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have am0:2941817268224+3575776*zD+8862201*dY+15439900*nt+7857120*no≤2201176*(dK-4*db-2*dt)+5478852*(dU-db-dt)+3560300*(dR-db)+17738324*nl:=by
              linarith only [hs2,hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh]
            have amQ:29627633664+38084*zD+90397*dY+52748*nt+43092*no≤22110*(dK-4*db-2*dt)+54840*(dU-db-dt)+28332*(dR-db)+179312*nl+1480*bk:=by
              linarith only [hs2,hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh]
            refine .inr ⟨.pee15m0 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0) (mod_cast amQ),?_⟩
            refine .pee15m0p0 (m:=(jt:ℚ)) (mod_cast b1) (mod_cast am0) (mod_cast (show 0≤ -3930150912-14956*db-12024*dt+1332*bk+2920*dR-3004*zD+6*dK+12012*dU-9774*dY+120024*nl-118964*no-13076*nt+13948*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,hs2,z18])) (mod_cast caps.mass_le)
          · rw [max_eq_right cut] at hs41
            have am0:2941817268224+855968*zD+8862201*dY+15439900*nt+7857120*no≤2881128*(dK-4*db-2*dt)+4118948*(dU-db-dt)+2200396*(dR-db)+17738324*nl:=by
              linarith only [hs2,hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh]
            have amQ:29627633664+15684*zD+90397*dY+52748*nt+43092*no≤27710*(dK-4*db-2*dt)+43640*(dU-db-dt)+17132*(dR-db)+179312*nl+1480*bk:=by
              linarith only [hs2,hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh]
            refine .inr ⟨.pee15m1 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0) (mod_cast amQ),?_⟩
            refine .pee15m1p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0) (mod_cast (show 0≤ -3930150912-14956*db-12024*dt+1332*bk+8*dR+2820*zD+1462*dK+9100*dU-9774*dY+120024*nl-118964*no-13076*nt+13948*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,hs2,z18])) (mod_cast caps.mass_le)
  · rcases sizes with hh|hh|hh|hh|hg
    · by_cases dy:dY≤15104
      · have cm:=caps.level32E hh (by omega)
        have p0:=all 32 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) book.PE50Aux32MidR0.fee50 (by decide)
        simp only [Weight.score] at p0
        simp only [FifthJet.Trial.price42] at hs41
        have b0:4*zD+64≤dY:=by linarith only [minY,hh]
        have b1:dY≤15104:=by exact dy
        have am0:4515146085504+453640*zD+1701897*dY+17709900*nt+19414200*no ≤ 3705160*dK+7410320*dU+1751380*dR+38829040*nl:=by
          linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
        exact .inl (.e16m0 (mod_cast b0) (mod_cast b1)  (mod_cast am0))
      have dy:15104≤ dY:=le_of_not_ge dy
      have p0:=all 32 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) book.PE49Aux32BigR0.fee50 (by decide)
      have pQ:=all 32 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) book.Q50Aux32Big (by decide)
      simp only [Weight.score] at p0 pQ
      simp only [FifthJet.Trial.price42] at hs41
      have b0:4*zD+64≤dY:=by linarith only [minY,hh]
      have b1:15104≤dY:=by exact dy
      have am0:28791876736-11012*zD+84806*dY+149752*nt+68400*no≤24716*(dK-4*db-2*dt)+49432*(dU-db-dt)+8036*(dR-db)+169884*nl:=by
        linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh]
      have amQ:14709482496-8788*zD+41581*dY+0*nt+0*no≤9978*(dK-4*db-2*dt)+29568*(dU-db-dt)+0*(dR-db)+130264*nl+2564*bk:=by
        linarith only [hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh]
      have z30:=all 32 _ _ (by decide) (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) validRate51_30 (by decide)
      simp only [Weight.score] at z30
      refine .inr ⟨.pee17m0 (mod_cast b0) (mod_cast b1)  (mod_cast am0) (mod_cast amQ),?_⟩
      rcases le_total dY 18752 with small|big
      · refine .pee17m0p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast amQ) (mod_cast (show 0≤ -7384096000-38656*db-24004*dt+2648*dR+864*zD+6002*dK+12000*dU-20831*dY+41832*nl-26820*no-36716*nt+32992*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,z30])) (mod_cast (caps.level32G hh small))
      · refine .pee17m0p1 (mod_cast b0) (mod_cast am0) (mod_cast big)
    · by_cases dy:dY≤8320∧3*jt≤8448+dY
      · obtain ⟨dy,cm⟩:=dy
        have p0:=all 64 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) book.PE49Aux64MidR0.fee50 (by decide)
        simp only [Weight.score] at p0
        simp only [FifthJet.Trial.price42] at hs41
        have b0:4*zD+128≤dY:=by linarith only [minY,hh]
        have b1:dY≤8320:=by exact dy
        have am0:267134095872-73524*zD+240548*dY+1347852*nt+611976*no≤222396*(dK-4*db-2*dt)+444792*(dU-db-dt)+93108*(dR-db)+1533996*nl:=by
          linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
        have z31:=all 64 _ _ (by decide) (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) validRate51_31 (by decide)
        simp only [Weight.score] at z31
        refine .inr ⟨.pee18m0 (mod_cast b0) (mod_cast b1)  (mod_cast am0),?_⟩
        rcases le_total dY 9344 with small|big
        · refine .pee18m0p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast am0) (mod_cast (show 0≤ -4055918592-12064*db-12032*dt+3000*bk-64*zD+16*dK+12000*dU-10559*dY+117400*nl+120000*nt+23648*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,z31])) (mod_cast (caps.level64G hh small))
        · refine .pep2m0p1 (mod_cast b1) (mod_cast big)
      have dy:65536+zD≤8*dY:=(caps.level64_46 hh).resolve_left dy
      have p0:=all 64 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) book.PE50Aux64BigR0.fee50 (by decide)
      have pQ:=all 64 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) book.Q50Aux64Big (by decide)
      simp only [Weight.score] at p0 pQ
      simp only [FifthJet.Trial.price42] at hs41
      have b0:4*zD+128≤dY:=by linarith only [minY,hh]
      have b1:65536+zD≤8*dY:=by exact dy
      have am0:29146375424-10008*zD+84876*dY+157984*nt+76884*no≤24716*(dK-4*db-2*dt)+49432*(dU-db-dt)+8700*(dR-db)+175752*nl:=by
        linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh]
      have amQ:59083646464-22248*zD+168957*dY+0*nt+17268*no≤39908*(dK-4*db-2*dt)+118044*(dU-db-dt)+0*(dR-db)+376984*nl+6508*bk:=by
        linarith only [hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh]
      have z32:=all 64 _ _ (by decide) (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) validRate51_32 (by decide)
      simp only [Weight.score] at z32
      refine .inr ⟨.pee19m0 (mod_cast b0) (mod_cast b1)  (mod_cast am0) (mod_cast amQ),?_⟩
      rcases le_total dY 9344 with small|big
      · refine .pee19m0p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast am0) (mod_cast (show 0≤ -5985313280-26204*db-19100*dt+836*bk+4*dR+4168*zD+3550*dK+12000*dU-15792*dY+42868*nl+1660*nt+28336*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,z32])) (mod_cast (caps.level64G hh small))
      · refine .pee19m0p1 (mod_cast b0) (mod_cast am0) (mod_cast amQ) (mod_cast big)
    · rcases caps.level128_46 hh with ⟨dy,cm⟩|dy
      · have p0:=all 128 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) book.PE49Aux128MidR0.fee50 (by decide)
        have pQ:=all 128 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) book.Q50Aux128Mid (by decide)
        have p1:=all 128 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) book.PE49Aux128MidR1.fee50 (by decide)
        have p2:=all 128 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) book.PE50Aux128MidR2.fee50 (by decide)
        simp only [Weight.score] at p0 p1 p2 pQ
        simp only [FifthJet.Trial.price42] at hs41
        have b0:4*zD+256≤dY:=by linarith only [minY,hh]
        have b1:dY≤4352:=by exact dy
        have am0:88696485638400-26766000*zD+79881600*dY+461984800*nt+153200000*no≤74103200*(dK-4*db-2*dt)+148206400*(dU-db-dt)+28626000*(dR-db)+449613200*nl:=by
          linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
        have am1:8892664388000-2356400*zD+7995688*dY+35672800*nt+33836800*no≤7413200*(dK-4*db-2*dt)+14826400*(dU-db-dt)+2902000*(dR-db)+65065200*nl:=by
          linarith only [hk,hc,hl,hx,hi,p1,dbn,dtn,hs41,hh,cm]
        have am2:2952311305600-908000*zD+307952*dY+19760000*nt+21628800*no≤2471600*(dK-4*db-2*dt)+4943200*(dU-db-dt)+952800*(dR-db)+36622000*nl:=by
          linarith only [hk,hc,hl,hx,hi,p2,dbn,dtn,hs41,hh,cm]
        have amQ:3015348992000-912400*zD+3328900*dY+1062400*nt+1288800*no≤1938600*(dK-4*db-2*dt)+6028800*(dU-db-dt)+0*(dR-db)+18513600*nl+310400*bk:=by
          linarith only [hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh,cm]
        have z34:=all 128 _ _ (by decide) (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) validRate51_34 (by decide)
        simp only [Weight.score] at z34
        refine .inr ⟨.pee20m0 (mod_cast b0) (mod_cast b1)  (mod_cast am0) (mod_cast am1) (mod_cast am2) (mod_cast amQ),?_⟩
        rcases le_total dY 6400 with small|big
        · refine .pee20m0p0 (mod_cast b0) (mod_cast b1) (mod_cast am0) (mod_cast am1) (mod_cast (show 0≤ -5970683392-26644*db-19320*dt+668*bk+4*dR+3680*zD+3660*dK+12000*dU-4005*dY+39208*nl-12128*nt by linarith only [hk,hc,hl,hx,hi,hs41,hh,z34]))
        · refine .c5m0p1 (mod_cast b1) (mod_cast big)
      · have p0:=all 128 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) book.PE49Aux128BigR0.fee50 (by decide)
        have pQ:=all 128 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) book.Q50Aux128Big (by decide)
        have p1:=all 128 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) book.PE50Aux128BigR1.fee50 (by decide)
        have p2:=all 128 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) book.PE50Aux128BigR2.fee50 (by decide)
        simp only [Weight.score] at p0 p1 p2 pQ
        simp only [FifthJet.Trial.price42] at hs41
        have b0:4*zD+256≤dY:=by linarith only [minY,hh]
        have b1:4608≤dY:=by exact dy
        have am0:87892588032-28776*zD+254708*dY+461984*nt+157876*no≤74104*(dK-4*db-2*dt)+148208*(dU-db-dt)+26860*(dR-db)+454296*nl:=by
          linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh]
        have am1:29146532352-10008*zD+84876*dY+197600*nt+216296*no≤24716*(dK-4*db-2*dt)+49432*(dU-db-dt)+8700*(dR-db)+366232*nl:=by
          linarith only [hk,hc,hl,hx,hi,p1,dbn,dtn,hs41,hh]
        have am2:29368850944-8524*zD+85101*dY+118064*nt+129428*no≤24716*(dK-4*db-2*dt)+49432*(dU-db-dt)+9084*(dR-db)+228292*nl:=by
          linarith only [hk,hc,hl,hx,hi,p2,dbn,dtn,hs41,hh]
        have amQ:30073790976-9204*zD+84671*dY+0*nt+28524*no≤19464*(dK-4*db-2*dt)+59932*(dU-db-dt)+0*(dR-db)+197656*nl+3028*bk:=by
          linarith only [hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh]
        have z35:=all 128 _ _ (by decide) (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) validRate51_35 (by decide)
        simp only [Weight.score] at z35
        refine .inr ⟨.pee21m0 (mod_cast b0) (mod_cast b1)  (mod_cast am0) (mod_cast am1) (mod_cast am2) (mod_cast amQ),?_⟩
        rcases le_total dY 6400 with small|big
        · refine .pee21m0p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast am0) (mod_cast am2) (mod_cast (show 0≤ -5979066880-26648*db-19324*dt+672*bk+3968*zD+3662*dK+12000*dU-16061*dY+120000*nl-65224*no-7324*nt+6828*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,z35])) (mod_cast (caps.level128G hh small))
        · refine .pee21m0p1 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast am0) (mod_cast am2) (mod_cast amQ) (mod_cast (show 0≤ -5979066880-26648*db-19324*dt+672*bk+3968*zD+3662*dK+12000*dU-16061*dY+120000*nl-65224*no-7324*nt+6828*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,z35])) (mod_cast caps.mass_le) (mod_cast big)
    · rcases caps.level256 hh with ⟨dy,zz,cm⟩|⟨dy,zz,cm⟩|⟨dy,zz,cm⟩|⟨dy,cm⟩|⟨dy,zz,cm⟩|dy
      · have p0:=all 256 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) book.PE49Aux256OneR0.fee50 (by decide)
        have pQ:=all 256 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) book.Q50Aux256One (by decide)
        simp only [Weight.score] at p0 pQ
        simp only [FifthJet.Trial.price42] at hs41
        have b0:4*zD+512≤dY:=by linarith only [minY,hh]
        have b1:dY=512:=by exact dy
        have b2:zD=0:=by exact zz
        have am0:29637475004-8212*zD+85059*dY+149716*nt+70560*no≤24730*(dK-4*db-2*dt)+49472*(dU-db-dt)+9644*(dR-db)+173076*nl:=by
          linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
        have amQ:15074993124-1456*zD+42988*dY+0*nt+1512*no≤7418*(dK-4*db-2*dt)+34624*(dU-db-dt)+0*(dR-db)+103392*nl+2024*bk:=by
          linarith only [hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh,cm]
        have z19:=all 256 _ _ (by decide) (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) validRate51_19 (by decide)
        simp only [Weight.score] at z19
        refine .inr ⟨.pee22m0 (mod_cast b0) (mod_cast b1) (mod_cast b2)  (mod_cast am0) (mod_cast amQ),?_⟩
        refine .pee22m0p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast am0) (mod_cast (show 0≤ -3932336128-12188*db-12100*dt+1652*bk-2380*zD+44*dK+12012*dU-11133*dY+120024*nl-75412*no+52396*nt+39988*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,z19])) (mod_cast cm)
      · have p0:=all 256 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) book.PE49Aux256TwoR0.fee50 (by decide)
        have pQ:=all 256 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) book.Q50Aux256Two (by decide)
        simp only [Weight.score] at p0 pQ
        simp only [FifthJet.Trial.price42] at hs41
        have b0:4*zD+512≤dY:=by linarith only [minY,hh]
        have b1:dY=1024:=by exact dy
        have b2:zD=0:=by exact zz
        have am0:29619877376-8212*zD+85059*dY+150488*nt+72124*no≤24730*(dK-4*db-2*dt)+49472*(dU-db-dt)+9644*(dR-db)+174640*nl:=by
          linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
        have amQ:15064325632-1456*zD+42988*dY+0*nt+0*no≤7418*(dK-4*db-2*dt)+34624*(dU-db-dt)+0*(dR-db)+101880*nl+2024*bk:=by
          linarith only [hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh,cm]
        have z19:=all 256 _ _ (by decide) (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) validRate51_19 (by decide)
        simp only [Weight.score] at z19
        refine .inr ⟨.pee23m0 (mod_cast b0) (mod_cast b1) (mod_cast b2)  (mod_cast am0) (mod_cast amQ),?_⟩
        refine .pee23m0p0 (m:=(jt:ℚ)) (mod_cast b1) (mod_cast b2) (mod_cast am0) (mod_cast (show 0≤ -3932336128-12188*db-12100*dt+1652*bk-2380*zD+44*dK+12012*dU-11133*dY+120024*nl-75412*no+52396*nt+39988*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,z19])) (mod_cast cm)
      · have p0:=all 256 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) book.PE49Aux256ThreeR0.fee50 (by decide)
        simp only [Weight.score] at p0
        simp only [FifthJet.Trial.price42] at hs41
        have b0:4*zD+512≤dY:=by linarith only [minY,hh]
        have b1:dY=1536:=by exact dy
        have b2:zD=256:=by exact zz
        have am0:88803359104-22828*zD+255549*dY+448444*nt+206692*no≤74132*(dK-4*db-2*dt)+148264*(dU-db-dt)+28760*(dR-db)+518976*nl:=by
          linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
        have z19:=all 256 _ _ (by decide) (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) validRate51_19 (by decide)
        simp only [Weight.score] at z19
        refine .inr ⟨.pee24m0 (mod_cast b0) (mod_cast b1) (mod_cast b2)  (mod_cast am0),?_⟩
        refine .pee24m0p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast b2) (mod_cast am0) (mod_cast (show 0≤ -3932336128-12188*db-12100*dt+1652*bk-2380*zD+44*dK+12012*dU-11133*dY+120024*nl-75412*no+52396*nt+39988*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,z19])) (mod_cast cm)
      · have p0:=all 256 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) book.PE49Aux256FourR0.fee50 (by decide)
        simp only [Weight.score] at p0
        simp only [FifthJet.Trial.price42] at hs41
        have b0:4*zD+512≤dY:=by linarith only [minY,hh]
        have b1:dY=2048:=by exact dy
        have am0:29570697920-7576*zD+85187*dY+151732*nt+68208*no≤24704*(dK-4*db-2*dt)+49408*(dU-db-dt)+9584*(dR-db)+173084*nl:=by
          linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
        have z19:=all 256 _ _ (by decide) (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) validRate51_19 (by decide)
        simp only [Weight.score] at z19
        refine .inr ⟨.pee25m0 (mod_cast b0) (mod_cast b1)  (mod_cast am0),?_⟩
        refine .pee25m0p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast am0) (mod_cast (show 0≤ -3932336128-12188*db-12100*dt+1652*bk-2380*zD+44*dK+12012*dU-11133*dY+120024*nl-75412*no+52396*nt+39988*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,z19])) (mod_cast (caps.level256G4 hh b1))
      · have p0:=all 256 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) book.PE49Aux256FiveR0.fee50 (by decide)
        have pQ:=all 256 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) book.Q50Aux256Five (by decide)
        simp only [Weight.score] at p0 pQ
        simp only [FifthJet.Trial.price42] at hs41
        have b0:4*zD+512≤dY:=by linarith only [minY,hh]
        have b1:dY=2560:=by exact dy
        have b2:zD=512:=by exact zz
        have am0:88518639616-23656*zD+255542*dY+448348*nt+204648*no≤74116*(dK-4*db-2*dt)+148232*(dU-db-dt)+27928*(dR-db)+519272*nl:=by
          linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
        have amQ:14964191488-4212*zD+42437*dY+0*nt+17788*no≤9782*(dK-4*db-2*dt)+30096*(dU-db-dt)+0*(dR-db)+98104*nl+1412*bk:=by
          linarith only [hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh,cm]
        have z19:=all 256 _ _ (by decide) (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) validRate51_19 (by decide)
        simp only [Weight.score] at z19
        refine .inr ⟨.pee26m0 (mod_cast b0) (mod_cast b1) (mod_cast b2)  (mod_cast am0) (mod_cast amQ),?_⟩
        refine .pee26m0p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast b2) (mod_cast am0) (mod_cast (show 0≤ -3932336128-12188*db-12100*dt+1652*bk-2380*zD+44*dK+12012*dU-11133*dY+120024*nl-75412*no+52396*nt+39988*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,z19])) (mod_cast (caps.level256G5 hh b1))
      · have p0:=all 256 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) book.PE50Aux256BigR0.fee50 (by decide)
        have pQ:=all 256 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) book.Q50Aux256Big (by decide)
        simp only [Weight.score] at p0 pQ
        simp only [FifthJet.Trial.price42] at hs41
        have b0:4*zD+512≤dY:=by linarith only [minY,hh]
        have b1:3072≤dY:=by exact dy
        have am0:88449424384-24068*zD+255484*dY+472496*nt+230656*no≤74160*(dK-4*db-2*dt)+148320*(dU-db-dt)+27896*(dR-db)+527300*nl:=by
          linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh]
        have amQ:29990569984-8308*zD+84895*dY+0*nt+29192*no≤19564*(dK-4*db-2*dt)+59932*(dU-db-dt)+0*(dR-db)+188216*nl+2788*bk:=by
          linarith only [hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh]
        refine .inr ⟨.pee27m0 (mod_cast b0) (mod_cast b1)  (mod_cast am0) (mod_cast amQ),?_⟩
        refine .pee27m0p0 (mod_cast b0) (mod_cast b1) (mod_cast am0) (mod_cast amQ)
    · rcases high44 hg with ⟨hh,dy,zz,cm⟩|⟨hh,dy,zz,cm⟩|⟨hh,dy,zz,cm⟩|dy
      · have p0:=all (-512) _ _ (by decide) (by simpa [Range43] using hh) (fun _=> zz) rfl book.PE49Aux512OneR0.fee50 (by decide)
        have pQ:=all (-512) _ _ (by decide) (by simpa [Range43] using hh) (fun _=> zz) rfl book.Q50Aux512One (by decide)
        simp only [Weight.score] at p0 pQ
        simp only [FifthJet.Trial.price42] at hs41
        have b0:4*zD+1024≤dY:=by linarith only [minY,hh]
        have b1:dY=1024:=by exact dy
        have b2:zD=0:=by exact zz
        have am0:29615076384+7080*zD+85243*dY+149716*nt+68392*no≤24732*(dK-4*db-2*dt)+49464*(dU-db-dt)+9560*(dR-db)+171308*nl:=by
          linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
        have amQ:15037769232+3116*zD+42385*dY+0*nt+24356*no≤9736*(dK-4*db-2*dt)+30052*(dU-db-dt)+0*(dR-db)+102704*nl+1368*bk:=by
          linarith only [hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh,cm]
        have z20:=all 0 _ _ (by decide) (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) validRate51_20 (by decide)
        simp only [Weight.score] at z20
        refine .inr ⟨.pee28m0 (mod_cast b0) (mod_cast b1) (mod_cast b2)  (mod_cast am0) (mod_cast amQ),?_⟩
        refine .pee28m0p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast am0) (mod_cast amQ) (mod_cast (show 0≤ -3900846080-14248*db-12004*dt+2440*bk+2240*dR-3640*zD+2*dK+12000*dU-11390*dY+120000*nl-106864*no+120000*nt+268*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,z20])) (mod_cast cm)
      · have p0:=all (-512) _ _ (by decide) (by simpa [Range43] using hh) (fun _=> zz) rfl book.PE49Aux512TwoR0.fee50 (by decide)
        have pQ:=all (-512) _ _ (by decide) (by simpa [Range43] using hh) (fun _=> zz) rfl book.Q50Aux512Two (by decide)
        simp only [Weight.score] at p0 pQ
        simp only [FifthJet.Trial.price42] at hs41
        have b0:4*zD+1024≤dY:=by linarith only [minY,hh]
        have b1:dY=2048:=by exact dy
        have b2:zD=0:=by exact zz
        have am0:29564688384+7080*zD+85243*dY+149716*nt+71320*no≤24732*(dK-4*db-2*dt)+49464*(dU-db-dt)+9560*(dR-db)+174640*nl:=by
          linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
        have amQ:15012575232+3116*zD+42385*dY+0*nt+16976*no≤9736*(dK-4*db-2*dt)+30052*(dU-db-dt)+0*(dR-db)+95324*nl+1368*bk:=by
          linarith only [hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh,cm]
        have z20:=all 0 _ _ (by decide) (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) validRate51_20 (by decide)
        simp only [Weight.score] at z20
        refine .inr ⟨.pee29m0 (mod_cast b0) (mod_cast b1) (mod_cast b2)  (mod_cast am0) (mod_cast amQ),?_⟩
        refine .pee29m0p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast b2) (mod_cast am0) (mod_cast amQ) (mod_cast (show 0≤ -3900846080-14248*db-12004*dt+2440*bk+2240*dR-3640*zD+2*dK+12000*dU-11390*dY+120000*nl-106864*no+120000*nt+268*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,z20])) (mod_cast cm)
      · have p0:=all 1024 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) book.PE49Aux1024OneR0.fee50 (by decide)
        have pQ:=all 1024 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) book.Q50Aux1024One (by decide)
        simp only [Weight.score] at p0 pQ
        simp only [FifthJet.Trial.price42] at hs41
        have b0:4*zD+2048≤dY:=by linarith only [minY,hh]
        have b1:dY=2048:=by exact dy
        have b2:zD=0:=by exact zz
        have am0:29555610132-8152*zD+85106*dY+149716*nt+72120*no≤24732*(dK-4*db-2*dt)+49464*(dU-db-dt)+9468*(dR-db)+174640*nl:=by
          linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
        have amQ:15007558164-4748*zD+42318*dY+0*nt+18620*no≤9762*(dK-4*db-2*dt)+30000*(dU-db-dt)+0*(dR-db)+95476*nl+1332*bk:=by
          linarith only [hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh,cm]
        have z20:=all 0 _ _ (by decide) (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) validRate51_20 (by decide)
        simp only [Weight.score] at z20
        refine .inr ⟨.pee30m0 (mod_cast b0) (mod_cast b1) (mod_cast b2)  (mod_cast am0) (mod_cast amQ),?_⟩
        refine .pee30m0p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast am0) (mod_cast amQ) (mod_cast (show 0≤ -3900989440-14248*db-12004*dt+2440*bk+2240*dR-3640*zD+2*dK+12000*dU-11390*dY+120000*nl-106864*no+120000*nt+268*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,z20])) (mod_cast cm)
      · have hh:512≤ H:=by clear * - hg;omega
        have p0:=all 0 _ _ (by decide) (by simpa [Range43] using hg) (fun h=> by omega) (by rfl) book.PE49Aux512BigR0.fee50 (by decide)
        simp only [Weight.score] at p0
        simp only [FifthJet.Trial.price42] at hs41
        have b0:4*zD+1024≤dY:=by linarith only [minY,hh]
        have b1:3072≤dY:=by exact dy
        have am0:88463945728-25320*zD+255213*dY+440808*nt+197372*no≤74132*(dK-4*db-2*dt)+148264*(dU-db-dt)+27912*(dR-db)+509656*nl:=by
          linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh]
        have z20:=all 0 _ _ (by decide) (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) validRate51_20 (by decide)
        simp only [Weight.score] at z20
        refine .inr ⟨.pee31m0 (mod_cast b0) (mod_cast b1)  (mod_cast am0),?_⟩
        refine .pee31m0p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast am0) (mod_cast (show 0≤ -3900846080-14248*db-12004*dt+2440*bk+2240*dR-3640*zD+2*dK+12000*dU-11390*dY+120000*nl-106864*no+120000*nt+268*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,z20])) (mod_cast caps.mass_le)
  · exact (ks rfl).elim

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
