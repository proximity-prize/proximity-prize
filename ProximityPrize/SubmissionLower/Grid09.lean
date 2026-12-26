import ProximityPrize.SubmissionLower.Arc037
set_option linter.all false
set_option Elab.async true
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Biv
theorem box3_16 : Contact.GridCertificate 132038 16 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨7600,5074,8397,198,2485244,209729032107560⟩,
    ⟨635,478,728,15,3175925,15660293231⟩,
    ⟨635,478,693,12,3389258,16488038975⟩]) (by decide +kernel)
theorem box3_28 : Contact.GridCertificate 132038 28 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨635,478,717,9,5316602,23218410819⟩,
    ⟨635,478,715,8,5529842,25307569761⟩]) (by decide +kernel)
theorem box3_40 : Contact.GridCertificate 132038 40 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨1204,906,1363,12,7670426,418131985719⟩]) (by decide +kernel)
theorem box4_25 : Contact.GridCertificate 132038 25 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨635,478,705,10,4441291,21080850360⟩,
    ⟨635,478,685,8,5173078,23287919949⟩]) (by decide +kernel)
theorem box4_35 : Contact.GridCertificate 132038 35 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨707,532,802,8,6756451,45038190464⟩,
    ⟨707,532,796,7,6956898,49040865007⟩]) (by decide +kernel)
theorem box5_26 : Contact.GridCertificate 132038 26 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨2062,1551,2339,33,4482410,2578218053107⟩,
    ⟨688,453,737,8,5529842,25588199687⟩]) (by decide +kernel)
theorem box5_36 : Contact.GridCertificate 132038 36 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨829,624,922,9,6611814,86483706925⟩,
    ⟨829,624,920,8,7313662,94117577784⟩]) (by decide +kernel)
theorem box6_23 : Contact.GridCertificate 132038 23 6 (Raw.primary.price 6) :=
  grid_sound (xs:=[
    ⟨1585,906,1648,25,3420864,413640614764⟩,
    ⟨688,453,736,10,4241773,22342962168⟩,
    ⟨688,453,723,8,5173078,25059787888⟩]) (by decide +kernel)
theorem box6_32 : Contact.GridCertificate 132038 32 6 (Raw.primary.price 6) :=
  grid_sound (xs:=[
    ⟨688,453,744,8,5635957,27196148919⟩,
    ⟨688,453,755,7,6778516,31072726416⟩]) (by decide +kernel)
theorem box7_33 : Contact.GridCertificate 132038 33 7 (Raw.primary.price 7) :=
  grid_sound (xs:=[
    ⟨808,532,873,9,5793381,55209304104⟩,
    ⟨808,532,853,7,7135280,62554772071⟩]) (by decide +kernel)
theorem box8_30 : Contact.GridCertificate 132038 30 8 (Raw.primary.price 8) :=
  grid_sound (xs:=[
    ⟨965,561,1003,11,4865692,79069658275⟩,
    ⟨726,478,761,7,6251639,37644192266⟩,
    ⟨726,478,752,6,6778516,40844392190⟩]) (by decide +kernel)
theorem box12_9 : Contact.GridCertificate 132038 9 12 (Raw.primary.price 12) :=
  grid_sound (xs:=[
    ⟨1290,478,1074,12,1796617,77517540863⟩,
    ⟨1436,532,1210,13,2043331,123653302461⟩,
    ⟨1244,504,1068,12,2178120,84090692759⟩,
    ⟨1431,561,1228,13,2343557,141496843409⟩,
    ⟨1431,561,1240,13,2494477,144925144067⟩,
    ⟨1431,561,1251,13,2612262,148105457411⟩,
    ⟨1118,453,981,10,2742855,59336811358⟩,
    ⟨1244,504,1098,11,2889008,92916177838⟩,
    ⟨1244,504,1108,11,3039964,95001099307⟩,
    ⟨1085,478,982,10,3210347,65977594079⟩,
    ⟨1207,532,1102,11,3426294,104133959509⟩,
    ⟨1178,561,1096,11,3712118,114063080764⟩,
    ⟨1178,561,875,0,3746022,116619262486⟩]) (by decide +kernel)
theorem box12_10 : Contact.GridCertificate 132038 10 12 (Raw.primary.price 12) :=
  grid_sound (xs:=[
    ⟨1290,478,1085,12,1893165,79493185829⟩,
    ⟨1360,504,1145,12,2091094,100008693167⟩,
    ⟨1360,504,1157,12,2242500,102604401749⟩,
    ⟨1382,561,1196,13,2380549,132490786999⟩,
    ⟨1314,532,1141,12,2515603,109713479493⟩,
    ⟨1314,532,1151,12,2658073,112097794215⟩,
    ⟨1118,453,984,10,2788760,59785268054⟩,
    ⟨1244,504,1101,11,2932962,93543135977⟩,
    ⟨1244,504,1110,11,3062509,95426133627⟩,
    ⟨1207,532,1091,11,3236137,101613841122⟩,
    ⟨1207,532,1104,11,3452851,104606318871⟩,
    ⟨1028,453,945,9,3714485,56485909541⟩,
    ⟨1028,453,958,9,3924404,58399420415⟩]) (by decide +kernel)
end Aster71.Biv
end
