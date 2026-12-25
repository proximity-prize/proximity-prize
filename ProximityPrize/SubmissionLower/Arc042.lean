import ProximityPrize.SubmissionLower.Arc037
set_option Elab.async true
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Biv
theorem box7_23 : Contact.GridCertificate 131950 23 7 (Raw.primary.price 7) :=
  grid_sound (xs:=[
    ⟨1826,913,1835,26,3313708,564586443026⟩,
    ⟨1608,932,1678,23,3860191,508956305627⟩,
    ⟨1436,947,1577,20,4741265,491972111428⟩,
    ⟨1710,923,1851,20,5353800,699372696228⟩]) (by decide +kernel)
theorem box7_24 : Contact.GridCertificate 131950 24 7 (Raw.primary.price 7) :=
  grid_sound (xs:=[
    ⟨1585,865,1617,22,3670398,407255692217⟩,
    ⟨1336,908,1451,19,4463665,377822757559⟩,
    ⟨1302,911,1410,15,5532260,417837004138⟩]) (by decide +kernel)
theorem box7_25 : Contact.GridCertificate 131950 25 7 (Raw.primary.price 7) :=
  grid_sound (xs:=[
    ⟨1388,848,1467,20,3980471,325206199394⟩,
    ⟨1279,870,1373,16,5026534,337750907569⟩,
    ⟨1620,842,1754,18,5710720,537545416987⟩]) (by decide +kernel)
theorem box7_26 : Contact.GridCertificate 131950 26 7 (Raw.primary.price 7) :=
  grid_sound (xs:=[
    ⟨1295,825,1377,18,4257706,280385738325⟩,
    ⟨1260,831,1365,15,5467571,315314381785⟩,
    ⟨1609,804,1642,14,5889180,494159256262⟩]) (by decide +kernel)
theorem box7_27 : Contact.GridCertificate 131950 27 7 (Raw.primary.price 7) :=
  grid_sound (xs:=[
    ⟨1210,775,1286,16,4522647,223294545538⟩,
    ⟨1091,789,1218,13,5970256,232853921738⟩,
    ⟨1799,755,1835,15,6067640,534570498260⟩]) (by decide +kernel)
theorem box7_28 : Contact.GridCertificate 131950 28 7 (Raw.primary.price 7) :=
  grid_sound (xs:=[
    ⟨1197,745,1264,15,4717855,205251144425⟩,
    ⟨1049,744,1172,12,6246100,196870450773⟩]) (by decide +kernel)
theorem box8_24 : Contact.GridCertificate 131950 24 8 (Raw.primary.price 8) :=
  grid_sound (xs:=[
    ⟨1496,685,1441,18,3325308,220409703081⟩,
    ⟨1352,703,1351,17,3745596,205044914393⟩,
    ⟨1134,726,1196,15,4346162,174210956455⟩,
    ⟨1000,679,1052,11,5451850,134025593266⟩,
    ⟨1551,682,1583,14,5710720,321773453980⟩]) (by decide +kernel)
theorem box8_25 : Contact.GridCertificate 131950 25 8 (Raw.primary.price 8) :=
  grid_sound (xs:=[
    ⟨1296,659,1291,16,3768120,165606390120⟩,
    ⟨1086,695,1143,14,4450258,148178645027⟩,
    ⟨1030,681,1083,11,5622139,145471949449⟩,
    ⟨1488,654,1518,13,5889180,277883659695⟩]) (by decide +kernel)
end Aster71.Biv
end
