import ProximityPrize.SubmissionLower.Arc037
set_option linter.all false
set_option Elab.async true
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Biv
theorem box3_22 : Contact.GridCertificate 132038 22 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨602,453,680,11,4033204,15127127565⟩,
    ⟨602,453,654,9,4459550,16083582090⟩]) (by decide +kernel)
theorem box3_30 : Contact.GridCertificate 132038 30 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨602,453,689,8,5886606,20450697824⟩]) (by decide +kernel)
theorem box3_37 : Contact.GridCertificate 132038 37 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨1026,772,1148,11,6920671,199773630094⟩,
    ⟨1026,772,1155,10,7135280,219433438377⟩]) (by decide +kernel)
theorem box3_44 : Contact.GridCertificate 132038 44 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨1416,1065,1608,13,8383954,871339484084⟩]) (by decide +kernel)
theorem box4_29 : Contact.GridCertificate 132038 29 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨3170,2384,3633,45,5278749,15777855122734⟩,
    ⟨670,504,740,8,5886606,32130871645⟩]) (by decide +kernel)
theorem box4_39 : Contact.GridCertificate 132038 39 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨973,732,1101,10,7403415,176206470070⟩,
    ⟨973,732,1102,9,7670426,192060120480⟩]) (by decide +kernel)
theorem box5_20 : Contact.GridCertificate 132038 20 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨3550,2029,3647,65,2790860,8670534601757⟩,
    ⟨808,532,838,14,3159313,33365130625⟩,
    ⟨808,532,865,13,3870526,38023196276⟩,
    ⟨2698,2029,3022,42,4459550,7355540054292⟩]) (by decide +kernel)
theorem box5_21 : Contact.GridCertificate 132038 21 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨2357,1551,2533,44,3216322,2532066989359⟩,
    ⟨688,453,747,11,4068768,20760623071⟩,
    ⟨688,453,730,9,4637932,22728792952⟩]) (by decide +kernel)
theorem box5_30 : Contact.GridCertificate 132038 30 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨766,504,855,10,5468941,40225535838⟩,
    ⟨766,504,831,8,6243370,44369126763⟩]) (by decide +kernel)
theorem box5_40 : Contact.GridCertificate 132038 40 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨635,478,706,6,7719331,32923729861⟩,
    ⟨1208,1009,1338,10,8027190,620057428611⟩]) (by decide +kernel)
theorem box6_36 : Contact.GridCertificate 132038 36 6 (Raw.primary.price 6) :=
  grid_sound (xs:=[
    ⟨1130,772,1251,12,6615106,248769607139⟩,
    ⟨923,694,1001,8,7492044,151972894845⟩]) (by decide +kernel)
theorem box7_25 : Contact.GridCertificate 132038 25 7 (Raw.primary.price 7) :=
  grid_sound (xs:=[
    ⟨1351,772,1387,19,3667935,238745833559⟩,
    ⟨1312,859,1403,18,4408047,320109201141⟩,
    ⟨852,561,923,10,5581771,65609209949⟩,
    ⟨1312,859,1418,14,5708224,392887186847⟩]) (by decide +kernel)
theorem box8_28 : Contact.GridCertificate 132038 28 8 (Raw.primary.price 8) :=
  grid_sound (xs:=[
    ⟨836,478,849,10,4212052,39117378364⟩,
    ⟨726,478,755,8,5177839,33609594021⟩,
    ⟨726,478,771,7,6421752,38792023476⟩]) (by decide +kernel)
theorem box11_17 : Contact.GridCertificate 132038 17 11 (Raw.millionBillion 135) :=
  grid_sound (xs:=[
    ⟨7466,3023,6614,77,2476398,110622288385681⟩,
    ⟨6345,2569,5618,64,2535520,58105711555740⟩,
    ⟨6345,2569,5639,64,2592736,58643437899079⟩,
    ⟨7466,3023,6650,75,2636984,113305892288368⟩,
    ⟨7466,3023,6652,74,2681955,114021742956544⟩,
    ⟨7466,3023,6672,74,2730722,114868894607964⟩,
    ⟨7466,3023,6693,74,2780429,115761712460028⟩,
    ⟨7549,3148,6805,76,2825603,129071025976792⟩,
    ⟨7549,3148,6826,76,2875294,130053545904395⟩,
    ⟨7549,3148,6832,75,2933131,131102000050204⟩,
    ⟨7549,3148,6858,75,2995462,132333684980685⟩,
    ⟨7549,3148,6867,74,3062513,133570856327884⟩,
    ⟨6074,2676,5595,62,3143996,63133757630273⟩,
    ⟨2928,1290,2694,29,3235011,3432490808851⟩,
    ⟨2928,1290,2712,29,3352906,3489034227596⟩,
    ⟨2928,1290,2732,29,3473470,3552646555001⟩,
    ⟨1312,625,1235,13,3653131,169292730945⟩,
    ⟨951,453,898,9,3927535,47809975830⟩,
    ⟨955,490,917,9,4328174,59223848765⟩,
    ⟨1311,863,1343,14,4947311,385803677535⟩,
    ⟨1311,863,1340,13,4994696,402597341149⟩]) (by decide +kernel)
end Aster71.Biv
end
