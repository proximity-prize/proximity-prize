import ProximityPrize.SubmissionLower.Arc037
set_option linter.all false
set_option Elab.async true
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Biv
theorem box3_31 : Contact.GridCertificate 132038 31 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨635,478,710,8,5887320,25046151905⟩,
    ⟨635,478,707,7,6064988,27579684664⟩]) (by decide +kernel)
theorem box3_42 : Contact.GridCertificate 132038 42 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨1271,956,1433,12,8027190,539694484950⟩]) (by decide +kernel)
theorem box4_27 : Contact.GridCertificate 132038 27 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨602,453,680,9,4922553,18535634112⟩,
    ⟨602,453,652,7,5529842,20244074670⟩]) (by decide +kernel)
theorem box4_37 : Contact.GridCertificate 132038 37 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨923,694,1055,10,7190110,139374513907⟩,
    ⟨923,694,1013,8,7313662,150830066660⟩]) (by decide +kernel)
theorem box5_28 : Contact.GridCertificate 132038 28 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨726,478,801,10,4997407,30225745291⟩,
    ⟨726,478,782,8,5886606,33653546742⟩]) (by decide +kernel)
theorem box5_38 : Contact.GridCertificate 132038 38 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨787,592,887,8,7374661,76321127113⟩,
    ⟨787,592,880,7,7670426,82914281556⟩]) (by decide +kernel)
theorem box6_22 : Contact.GridCertificate 132038 22 6 (Raw.primary.price 6) :=
  grid_sound (xs:=[
    ⟨2112,1207,2141,34,3028251,1208489746585⟩,
    ⟨1718,982,1780,27,3405216,567043091898⟩,
    ⟨753,496,803,11,4188513,31742843082⟩,
    ⟨1977,1293,2162,26,4994696,1731496403149⟩]) (by decide +kernel)
theorem box6_25 : Contact.GridCertificate 132038 25 6 (Raw.primary.price 6) :=
  grid_sound (xs:=[
    ⟨1809,1124,1942,27,4079318,949539929282⟩,
    ⟨635,478,688,8,5220274,24865432119⟩,
    ⟨635,478,682,7,5529842,26849632692⟩]) (by decide +kernel)
theorem box6_34 : Contact.GridCertificate 132038 34 6 (Raw.primary.price 6) :=
  grid_sound (xs:=[
    ⟨726,478,800,8,6304938,36900298779⟩,
    ⟨726,478,790,7,7135280,39453163929⟩]) (by decide +kernel)
theorem box7_35 : Contact.GridCertificate 132038 35 7 (Raw.primary.price 7) :=
  grid_sound (xs:=[
    ⟨808,532,896,9,6180519,59093868585⟩,
    ⟨808,532,863,7,7492044,64478787151⟩]) (by decide +kernel)
theorem box8_32 : Contact.GridCertificate 132038 32 8 (Raw.primary.price 8) :=
  grid_sound (xs:=[
    ⟨726,478,768,8,5398395,35248325761⟩,
    ⟨726,478,793,7,7022680,41737577761⟩,
    ⟨766,504,809,6,7135280,55383139007⟩]) (by decide +kernel)
theorem box9_29 : Contact.GridCertificate 132038 29 9 (Raw.primary.price 9) :=
  grid_sound (xs:=[
    ⟨951,453,928,10,4001382,45307244406⟩,
    ⟨888,478,868,9,4343878,45851704133⟩,
    ⟨888,478,900,9,5031978,50157667683⟩,
    ⟨951,453,940,8,5585844,53691253082⟩,
    ⟨628,504,682,6,6778516,36155114667⟩]) (by decide +kernel)
theorem box11_16 : Contact.GridCertificate 132038 16 11 (Raw.millionBillion 135) :=
  grid_sound (xs:=[
    ⟨8099,3279,7134,85,2341489,150048886906475⟩,
    ⟨7466,3023,6591,77,2432581,109667909413534⟩,
    ⟨8099,3279,7171,83,2492062,153375249707380⟩,
    ⟨8099,3279,7185,82,2558744,154856085324697⟩,
    ⟨8099,3279,7215,82,2622531,156452766103092⟩,
    ⟨8099,3279,7222,81,2671003,157631568728345⟩,
    ⟨5851,2369,5226,58,2725380,43222947189527⟩,
    ⟨6345,2569,5689,63,2781542,60318946686099⟩,
    ⟨7775,3148,6990,77,2829969,137161877211991⟩,
    ⟨7775,3148,6995,76,2883254,138176978410511⟩,
    ⟨7775,3148,7019,76,2939845,139341501802396⟩,
    ⟨5600,2467,5128,58,2998109,44623785613793⟩,
    ⟨5600,2467,5132,57,3072510,45075551750246⟩,
    ⟨5600,2467,5160,57,3163625,45683404304568⟩,
    ⟨1736,765,1596,17,3260555,422989672724⟩,
    ⟨1736,765,1607,17,3383364,430169062255⟩,
    ⟨1209,576,1131,12,3531736,119894306954⟩,
    ⟨1209,576,1144,12,3740720,123304167681⟩,
    ⟨951,453,904,9,4056275,48590154581⟩,
    ⟨792,453,784,8,4585839,36038814387⟩,
    ⟨5310,4186,5620,63,4816314,154170787190601⟩]) (by decide +kernel)
end Aster71.Biv
end
