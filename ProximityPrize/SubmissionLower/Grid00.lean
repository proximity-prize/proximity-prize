import ProximityPrize.SubmissionLower.Arc037
set_option linter.all false
set_option Elab.async true
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Biv
theorem box3_29 : Contact.GridCertificate 132038 29 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨787,592,900,11,5552373,57506078005⟩,
    ⟨787,592,869,9,5708224,62057126796⟩]) (by decide +kernel)
theorem box3_41 : Contact.GridCertificate 132038 41 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨1416,1065,1615,14,7848808,823890512075⟩]) (by decide +kernel)
theorem box4_26 : Contact.GridCertificate 132038 26 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨3531,2655,4019,56,4594493,21731425354669⟩,
    ⟨787,592,895,11,5351460,58020112054⟩]) (by decide +kernel)
theorem box4_36 : Contact.GridCertificate 132038 36 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨829,624,929,9,6834122,86003617231⟩,
    ⟨829,624,928,8,7135280,94153160517⟩]) (by decide +kernel)
theorem box5_27 : Contact.GridCertificate 132038 27 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨766,504,846,11,4775195,36370331232⟩,
    ⟨766,504,829,9,5708224,40134938182⟩]) (by decide +kernel)
theorem box5_37 : Contact.GridCertificate 132038 37 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨602,453,652,6,6791001,23748004129⟩,
    ⟨602,453,642,5,7492044,26278139826⟩]) (by decide +kernel)
theorem box6_24 : Contact.GridCertificate 132038 24 6 (Raw.primary.price 6) :=
  grid_sound (xs:=[
    ⟨1533,1009,1620,24,3670818,515261080529⟩,
    ⟨688,453,727,9,4641752,23353667728⟩,
    ⟨688,453,736,8,5351460,26204605043⟩]) (by decide +kernel)
theorem box6_33 : Contact.GridCertificate 132038 33 6 (Raw.primary.price 6) :=
  grid_sound (xs:=[
    ⟨766,504,859,9,6116164,45578213136⟩,
    ⟨766,504,811,7,6956898,47591342732⟩]) (by decide +kernel)
theorem box7_34 : Contact.GridCertificate 132038 34 7 (Raw.primary.price 7) :=
  grid_sound (xs:=[
    ⟨883,624,978,10,6066808,97358607531⟩,
    ⟨808,532,859,7,7313662,63692580479⟩]) (by decide +kernel)
theorem box8_27 : Contact.GridCertificate 132038 27 8 (Raw.primary.price 8) :=
  grid_sound (xs:=[
    ⟨1175,618,1168,14,3865333,122166441369⟩,
    ⟨1109,624,1139,13,4519414,122660512120⟩,
    ⟨688,453,713,7,5675632,28287313815⟩,
    ⟨829,624,884,8,6243370,89787798239⟩]) (by decide +kernel)
theorem box8_31 : Contact.GridCertificate 132038 31 8 (Raw.primary.price 8) :=
  grid_sound (xs:=[
    ⟨766,504,811,9,4965784,41949005810⟩,
    ⟨726,478,773,7,6548308,39156369578⟩,
    ⟨726,478,763,6,6956898,42354519502⟩]) (by decide +kernel)
theorem box9_27 : Contact.GridCertificate 132038 27 9 (Raw.millionBillion 135) :=
  grid_sound (xs:=[
    ⟨5434,2787,5391,64,3797581,56253534570127⟩,
    ⟨5434,2787,5456,62,4140875,59063154646613⟩,
    ⟨1093,625,1121,12,4797210,128977485325⟩,
    ⟨688,453,732,7,6052097,30975362843⟩,
    ⟨4698,3705,5147,47,6421752,112859956994792⟩]) (by decide +kernel)
theorem box11_6 : Contact.GridCertificate 132038 6 11 (Raw.primary.price 11) :=
  grid_sound (xs:=[
    ⟨1598,592,1315,17,1381457,161514222175⟩,
    ⟨1873,694,1551,19,1566773,313705736555⟩,
    ⟨1598,592,1336,16,1718299,170470147791⟩,
    ⟨1598,592,1348,16,1823695,174269855556⟩,
    ⟨1436,532,1214,14,1906015,115008344335⟩,
    ⟨1884,732,1608,19,1997656,378184723194⟩,
    ⟨1884,732,1618,19,2087536,384006736801⟩,
    ⟨1884,732,1627,19,2161740,389283415829⟩,
    ⟨1462,592,1272,15,2227331,153932277829⟩,
    ⟨1462,592,1277,15,2277745,155425379141⟩,
    ⟨1462,592,1281,15,2309390,156626224097⟩,
    ⟨1462,592,1282,15,2313608,156927110160⟩,
    ⟨1864,742,1635,19,2354914,404023606202⟩,
    ⟨1808,732,1584,18,2412477,371444975637⟩,
    ⟨1808,732,1591,18,2489687,375483312747⟩,
    ⟨1808,732,1600,18,2579912,380704974607⟩,
    ⟨1714,694,1524,17,2655893,311373020100⟩,
    ⟨1541,624,1372,15,2728645,205369692999⟩,
    ⟨1752,772,1583,18,2838568,410800847220⟩,
    ⟨1752,772,1597,18,2988349,419731777250⟩,
    ⟨1719,814,1275,0,3032494,454114848561⟩]) (by decide +kernel)
end Aster71.Biv
end
