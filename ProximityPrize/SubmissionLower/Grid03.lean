import ProximityPrize.SubmissionLower.Arc037
set_option linter.all false
set_option Elab.async true
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Biv
theorem box3_17 : Contact.GridCertificate 132038 17 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨948,624,1049,23,2757736,52043301271⟩,
    ⟨6748,5074,7890,151,3450407,220679267872651⟩,
    ⟨6748,5074,7642,132,3567640,227262137750568⟩]) (by decide +kernel)
theorem box3_33 : Contact.GridCertificate 132038 33 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨829,624,927,10,6124503,76266984605⟩,
    ⟨829,624,932,9,6421752,84191547489⟩]) (by decide +kernel)
theorem box3_43 : Contact.GridCertificate 132038 43 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨1577,1186,1804,15,8205572,1326010113606⟩]) (by decide +kernel)
theorem box4_28 : Contact.GridCertificate 132038 28 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨635,478,721,9,5303943,24293167302⟩,
    ⟨635,478,715,8,5708224,26003194553⟩]) (by decide +kernel)
theorem box4_38 : Contact.GridCertificate 132038 38 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨602,453,673,6,7491202,25164349337⟩,
    ⟨602,453,452,0,7492044,27847337676⟩]) (by decide +kernel)
theorem box5_29 : Contact.GridCertificate 132038 29 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨688,453,751,9,5153214,24648129461⟩,
    ⟨688,453,765,8,6064988,28160301661⟩]) (by decide +kernel)
theorem box5_39 : Contact.GridCertificate 132038 39 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨635,478,689,6,7235514,30955667447⟩,
    ⟨635,478,679,5,7848808,34360850413⟩]) (by decide +kernel)
theorem box6_26 : Contact.GridCertificate 132038 26 6 (Raw.primary.price 6) :=
  grid_sound (xs:=[
    ⟨899,592,970,13,4330606,67556646700⟩,
    ⟨1416,1065,1627,19,5666034,690846024582⟩,
    ⟨1416,1065,1054,0,5708224,716834695784⟩]) (by decide +kernel)
theorem box6_35 : Contact.GridCertificate 132038 35 6 (Raw.primary.price 6) :=
  grid_sound (xs:=[
    ⟨1000,658,1114,11,6474090,138038336343⟩,
    ⟨1000,658,1090,9,7313662,152279609827⟩]) (by decide +kernel)
theorem box7_36 : Contact.GridCertificate 132038 36 7 (Raw.primary.price 7) :=
  grid_sound (xs:=[
    ⟨808,532,861,8,6386063,58182466384⟩,
    ⟨808,532,874,7,7670426,66585592691⟩]) (by decide +kernel)
theorem box8_33 : Contact.GridCertificate 132038 33 8 (Raw.primary.price 8) :=
  grid_sound (xs:=[
    ⟨766,504,797,8,5475491,43528276418⟩,
    ⟨726,478,751,6,7172585,40795027370⟩,
    ⟨766,504,814,6,7313662,56273313820⟩]) (by decide +kernel)
theorem box9_30 : Contact.GridCertificate 132038 30 9 (Raw.primary.price 9) :=
  grid_sound (xs:=[
    ⟨944,453,931,10,3987848,45681513484⟩,
    ⟨882,420,868,9,4310334,34737624094⟩,
    ⟨944,453,929,9,4737912,48378498928⟩,
    ⟨944,453,958,9,5291536,52168168358⟩,
    ⟨944,453,953,8,6010244,55527830298⟩,
    ⟨944,453,948,7,6873449,60001461496⟩,
    ⟨944,453,970,7,6956898,63463077876⟩]) (by decide +kernel)
theorem box11_15 : Contact.GridCertificate 132038 15 11 (Raw.millionBillion 135) :=
  grid_sound (xs:=[
    ⟨7466,3023,6539,79,2244109,106511047040679⟩,
    ⟨8099,3279,7124,85,2331357,149518725967383⟩,
    ⟨7466,3023,6581,77,2413488,109249874543511⟩,
    ⟨7170,2903,6349,74,2477404,93932146515896⟩,
    ⟨8099,3279,7177,82,2543953,154421376911870⟩,
    ⟨8099,3279,7207,82,2608277,156016096105988⟩,
    ⟨8099,3279,7233,82,2661816,157406973172520⟩,
    ⟨6345,2569,5666,63,2719773,59718203921037⟩,
    ⟨6345,2569,5687,63,2778691,60263398159270⟩,
    ⟨8436,3557,7625,86,2837415,205957586434160⟩,
    ⟨8436,3557,7641,85,2909937,208090851180387⟩,
    ⟨8436,3557,7676,85,2983506,210446931876577⟩,
    ⟨3731,1644,3416,38,3058353,8840443518362⟩,
    ⟨3731,1644,3435,38,3152123,8961577244337⟩,
    ⟨3731,1644,3437,37,3259307,9090470396453⟩,
    ⟨1736,765,1607,17,3389128,430126030105⟩,
    ⟨1362,600,1265,13,3547512,165500227268⟩,
    ⟨1029,490,971,10,3798039,64618070813⟩,
    ⟨918,471,884,9,4177684,49710004688⟩,
    ⟨918,471,877,8,4637932,52172281653⟩]) (by decide +kernel)
end Aster71.Biv
end
