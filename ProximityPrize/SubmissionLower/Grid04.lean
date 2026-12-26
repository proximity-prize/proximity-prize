import ProximityPrize.SubmissionLower.Arc037
set_option linter.all false
set_option Elab.async true
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Biv
theorem box3_18 : Contact.GridCertificate 132038 18 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨7600,5074,8683,182,2997488,244489862304562⟩,
    ⟨1000,658,1143,20,3746022,81035749371⟩]) (by decide +kernel)
theorem box3_23 : Contact.GridCertificate 132038 23 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨635,478,704,11,4057230,18723210300⟩,
    ⟨635,478,720,10,4637932,21299604813⟩]) (by decide +kernel)
theorem box3_32 : Contact.GridCertificate 132038 32 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨635,478,728,8,6243370,26706505860⟩]) (by decide +kernel)
theorem box3_38 : Contact.GridCertificate 132038 38 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨1142,859,1278,12,7047543,313043213338⟩,
    ⟨1142,859,1290,11,7313662,344412552136⟩]) (by decide +kernel)
theorem box3_45 : Contact.GridCertificate 132038 45 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨1663,1251,1893,15,8562336,1702057984029⟩]) (by decide +kernel)
theorem box4_18 : Contact.GridCertificate 132038 18 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨3433,2259,3692,76,2702681,9531219959934⟩,
    ⟨688,453,741,13,3350589,17152540580⟩,
    ⟨688,453,762,12,3924404,19490174421⟩]) (by decide +kernel)
theorem box4_30 : Contact.GridCertificate 132038 30 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨602,453,687,8,5762699,20910931034⟩,
    ⟨602,453,679,7,6064988,22468392372⟩]) (by decide +kernel)
theorem box4_40 : Contact.GridCertificate 132038 40 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨923,694,1033,9,7629483,144601701646⟩,
    ⟨923,694,1033,8,7848808,158943502148⟩]) (by decide +kernel)
theorem box5_31 : Contact.GridCertificate 132038 31 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨635,478,717,8,5847857,27138063675⟩,
    ⟨635,478,707,7,6421752,28913021233⟩]) (by decide +kernel)
theorem box6_27 : Contact.GridCertificate 132038 27 6 (Raw.primary.price 6) :=
  grid_sound (xs:=[
    ⟨726,478,782,10,4570382,29478274177⟩,
    ⟨726,478,779,8,5886606,34238416862⟩]) (by decide +kernel)
theorem box6_37 : Contact.GridCertificate 132038 37 6 (Raw.primary.price 6) :=
  grid_sound (xs:=[
    ⟨923,694,1042,10,6782118,141963304423⟩,
    ⟨923,694,994,8,7670426,149607954856⟩]) (by decide +kernel)
theorem box7_26 : Contact.GridCertificate 132038 26 7 (Raw.primary.price 7) :=
  grid_sound (xs:=[
    ⟨1387,814,1449,19,4040005,298823822452⟩,
    ⟨726,478,782,9,5121054,32725931071⟩,
    ⟨726,478,752,7,5886606,35548362992⟩]) (by decide +kernel)
theorem box11_5 : Contact.GridCertificate 132038 5 11 (Raw.primary.price 11) :=
  grid_sound (xs:=[
    ⟨1684,624,1366,18,1216539,192185812961⟩,
    ⟨1436,532,1184,15,1445699,106156127957⟩,
    ⟨1953,732,1624,20,1609749,381627601782⟩,
    ⟨1953,732,1642,20,1753913,392143514299⟩,
    ⟨1436,532,1209,14,1854285,113844446669⟩,
    ⟨1436,532,1216,14,1927632,115472534519⟩,
    ⟨1714,694,1473,18,2009764,280313435388⟩,
    ⟨1714,694,1482,18,2093381,284560815008⟩,
    ⟨1462,592,1266,15,2161959,152146564471⟩,
    ⟨1462,592,1272,15,2233041,153923429042⟩,
    ⟨1462,592,1278,15,2293134,155717262473⟩,
    ⟨1385,561,1212,14,2343164,126417794433⟩,
    ⟨1876,772,1647,19,2409069,443682064500⟩,
    ⟨1876,772,1656,19,2501202,449653401814⟩,
    ⟨1876,772,1667,19,2604538,457000727020⟩,
    ⟨1714,694,1527,17,2686686,312862444614⟩,
    ⟨1343,592,1214,14,2786502,140569424616⟩,
    ⟨1343,592,1220,14,2854112,142269758911⟩]) (by decide +kernel)
theorem box12_4 : Contact.GridCertificate 132038 4 12 (Raw.primary.price 12) :=
  grid_sound (xs:=[
    ⟨1223,453,988,12,1287115,57381266959⟩,
    ⟨1619,592,1327,15,1599069,181430644124⟩,
    ⟨1223,453,1015,11,1840918,62589837887⟩,
    ⟨1223,453,1029,11,2034572,64738213698⟩,
    ⟨1561,624,1340,15,2213650,204278411300⟩,
    ⟨1180,478,1019,11,2381045,69762973900⟩,
    ⟨1314,532,1142,12,2545455,109928734725⟩,
    ⟨1561,624,1366,14,2717384,219512905201⟩,
    ⟨1561,624,1379,14,2854112,224675885957⟩]) (by decide +kernel)
end Aster71.Biv
end
