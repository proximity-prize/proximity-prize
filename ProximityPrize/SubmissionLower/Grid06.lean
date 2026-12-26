import ProximityPrize.SubmissionLower.Arc037
set_option linter.all false
set_option Elab.async true
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Biv
theorem box3_20 : Contact.GridCertificate 132038 20 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨1204,906,1388,26,3498119,224316567907⟩,
    ⟨1204,906,1378,22,4102786,250433533108⟩]) (by decide +kernel)
theorem box3_25 : Contact.GridCertificate 132038 25 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨635,478,711,10,4638081,20774244824⟩,
    ⟨635,478,710,9,4994696,22491308498⟩]) (by decide +kernel)
theorem box3_35 : Contact.GridCertificate 132038 35 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨875,658,996,10,6778516,103654520494⟩]) (by decide +kernel)
theorem box4_20 : Contact.GridCertificate 132038 20 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨948,624,1045,19,3306280,63265835621⟩,
    ⟨4624,3477,5406,86,4181719,59314817155484⟩,
    ⟨4624,3477,5176,73,4281168,60687605342505⟩]) (by decide +kernel)
theorem box4_22 : Contact.GridCertificate 132038 22 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨726,478,796,13,3719241,23335565891⟩,
    ⟨726,478,806,11,4637932,27260011823⟩]) (by decide +kernel)
theorem box4_32 : Contact.GridCertificate 132038 32 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨746,561,834,9,6074138,50944188704⟩,
    ⟨746,561,832,8,6421752,55521876822⟩]) (by decide +kernel)
theorem box5_23 : Contact.GridCertificate 132038 23 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨726,478,788,12,3864429,25266381417⟩,
    ⟨726,478,798,10,4994696,29691498800⟩]) (by decide +kernel)
theorem box5_33 : Contact.GridCertificate 132038 33 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨1577,1186,1770,19,5978069,1076815121163⟩,
    ⟨688,453,750,7,6778516,29828651722⟩]) (by decide +kernel)
theorem box6_29 : Contact.GridCertificate 132038 29 6 (Raw.primary.price 6) :=
  grid_sound (xs:=[
    ⟨766,504,837,10,5066757,39417652951⟩,
    ⟨766,504,826,8,6243370,44825572573⟩]) (by decide +kernel)
theorem box7_28 : Contact.GridCertificate 132038 28 7 (Raw.primary.price 7) :=
  grid_sound (xs:=[
    ⟨766,504,815,10,4567587,38148565228⟩,
    ⟨707,532,772,8,5928750,43576529850⟩,
    ⟨707,532,764,7,6243370,46796781165⟩]) (by decide +kernel)
theorem box7_30 : Contact.GridCertificate 132038 30 7 (Raw.primary.price 7) :=
  grid_sound (xs:=[
    ⟨808,532,877,10,5174458,51735929732⟩,
    ⟨808,532,871,8,6600134,59474351302⟩]) (by decide +kernel)
theorem box11_4 : Contact.GridCertificate 132038 4 11 (Raw.primary.price 11) :=
  grid_sound (xs:=[
    ⟨1410,478,1134,14,1148596,80448523307⟩,
    ⟨1976,732,1626,21,1397798,378215449771⟩,
    ⟨1976,732,1635,20,1560636,388103732003⟩,
    ⟨1976,732,1653,20,1709782,398722957745⟩,
    ⟨1514,561,1274,15,1819810,139954961658⟩,
    ⟨1436,532,1214,14,1909736,115004111155⟩,
    ⟨1948,772,1667,20,2001164,448810482884⟩,
    ⟨1948,772,1678,20,2098858,456143503994⟩,
    ⟨1948,772,1689,20,2189189,463532901731⟩,
    ⟨1462,592,1275,15,2268601,154811831824⟩,
    ⟨1462,592,1281,15,2326188,156609561597⟩,
    ⟨1808,732,1581,18,2386609,369688158789⟩,
    ⟨1808,732,1589,18,2476491,374290525342⟩,
    ⟨1808,732,1599,18,2578113,380079811870⟩,
    ⟨1714,694,1525,17,2672867,311844207086⟩,
    ⟨1714,694,1270,0,2675730,311844207086⟩]) (by decide +kernel)
theorem box12_7 : Contact.GridCertificate 132038 7 12 (Raw.primary.price 12) :=
  grid_sound (xs:=[
    ⟨1360,504,1123,13,1622583,93321611013⟩,
    ⟨1436,532,1196,13,1880984,120151895846⟩,
    ⟨1436,532,1213,13,2077783,124403572322⟩,
    ⟨1360,504,1156,12,2235662,102380192622⟩,
    ⟨1180,478,1020,11,2386918,69941086229⟩,
    ⟨1314,532,1142,12,2538647,109939361105⟩,
    ⟨1314,532,1153,12,2694283,112562785294⟩,
    ⟨1118,453,987,10,2847563,60225813202⟩,
    ⟨1244,504,1106,11,3018699,94573924326⟩,
    ⟨1399,624,1266,13,3204452,187227613662⟩,
    ⟨1399,624,1281,13,3389258,192698373817⟩]) (by decide +kernel)
end Aster71.Biv
end
