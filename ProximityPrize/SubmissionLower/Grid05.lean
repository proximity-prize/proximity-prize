import ProximityPrize.SubmissionLower.Arc037
set_option linter.all false
set_option Elab.async true
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Biv
theorem box3_19 : Contact.GridCertificate 132038 19 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨1204,906,1393,28,3246582,213355651091⟩,
    ⟨1204,906,1380,23,3924404,241836404551⟩]) (by decide +kernel)
theorem box3_24 : Contact.GridCertificate 132038 24 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨602,453,678,10,4445288,16257562743⟩,
    ⟨602,453,676,9,4816314,17514952863⟩]) (by decide +kernel)
theorem box3_34 : Contact.GridCertificate 132038 34 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨923,694,1058,11,6600134,126106473815⟩]) (by decide +kernel)
theorem box4_19 : Contact.GridCertificate 132038 19 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨1377,906,1510,29,3065886,268150958443⟩,
    ⟨602,453,676,11,3932893,15361583712⟩,
    ⟨602,453,650,9,4102786,16256717861⟩]) (by decide +kernel)
theorem box4_21 : Contact.GridCertificate 132038 21 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨688,453,762,13,3596841,18514848387⟩,
    ⟨688,453,769,11,4459550,21399260981⟩]) (by decide +kernel)
theorem box4_31 : Contact.GridCertificate 132038 31 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨787,592,888,10,5873169,62016404525⟩,
    ⟨787,592,886,9,6243370,66923786479⟩]) (by decide +kernel)
theorem box4_41 : Contact.GridCertificate 132038 41 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨923,694,1055,9,8027190,152587975583⟩]) (by decide +kernel)
theorem box4_42 : Contact.GridCertificate 132038 42 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨923,694,1061,9,8150415,155050583796⟩,
    ⟨923,694,1011,7,8205572,168358844732⟩]) (by decide +kernel)
theorem box5_32 : Contact.GridCertificate 132038 32 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨670,504,737,8,5794567,32881956460⟩,
    ⟨670,504,730,7,6600134,35503382163⟩]) (by decide +kernel)
theorem box6_28 : Contact.GridCertificate 132038 28 6 (Raw.primary.price 6) :=
  grid_sound (xs:=[
    ⟨808,532,884,11,4837210,47609784872⟩,
    ⟨808,532,879,9,6064988,54179531435⟩]) (by decide +kernel)
theorem box6_38 : Contact.GridCertificate 132038 38 6 (Raw.primary.price 6) :=
  grid_sound (xs:=[
    ⟨923,694,1047,10,6844961,144012324113⟩,
    ⟨923,694,1017,8,7848808,158355568060⟩]) (by decide +kernel)
theorem box7_27 : Contact.GridCertificate 132038 27 7 (Raw.primary.price 7) :=
  grid_sound (xs:=[
    ⟨1281,732,1344,17,4243495,211709725068⟩,
    ⟨688,453,739,8,5487933,27375819836⟩,
    ⟨688,453,730,7,6064988,29194434071⟩]) (by decide +kernel)
theorem box12_5 : Contact.GridCertificate 132038 5 12 (Raw.primary.price 12) :=
  grid_sound (xs:=[
    ⟨1223,453,996,12,1373160,58543268579⟩,
    ⟨1567,592,1297,15,1681925,171370784052⟩,
    ⟨1436,532,1199,13,1919574,120893005227⟩,
    ⟨1360,504,1146,12,2109826,100215693804⟩,
    ⟨1360,504,1159,12,2273780,103028594720⟩,
    ⟨1385,561,1202,13,2447658,134103732622⟩,
    ⟨1314,532,1147,12,2616583,111120118775⟩,
    ⟨1507,624,1333,14,2796947,206498546680⟩,
    ⟨1507,624,1347,14,2957911,211845325606⟩,
    ⟨1443,658,1308,14,3032494,217999454126⟩]) (by decide +kernel)
theorem box12_13 : Contact.GridCertificate 132038 13 12 (Raw.primary.price 12) :=
  grid_sound (xs:=[
    ⟨1223,453,1039,11,2112916,66310999340⟩,
    ⟨1360,504,1161,12,2278169,103485281484⟩,
    ⟨1180,478,1021,11,2372541,70132391700⟩,
    ⟨1310,532,1136,12,2468351,108540590910⟩,
    ⟨1310,532,1144,12,2591375,110432263079⟩,
    ⟨1310,532,1152,12,2694884,112345321165⟩,
    ⟨1118,453,985,10,2786129,59943800948⟩,
    ⟨1244,504,1100,11,2903180,93348468603⟩,
    ⟨1244,504,1107,11,3006418,94810362326⟩,
    ⟨1244,504,1113,11,3081613,96073087797⟩,
    ⟨1207,532,1091,11,3215784,101640109947⟩,
    ⟨1207,532,1101,11,3390514,103937008965⟩,
    ⟨1178,561,1090,11,3574605,112609310129⟩,
    ⟨1178,561,1105,11,3838086,116435324102⟩,
    ⟨1178,561,1122,11,4096842,120858632454⟩,
    ⟨988,658,1000,11,4396819,122804506437⟩,
    ⟨1180,478,1098,9,4459550,91357086745⟩]) (by decide +kernel)
end Aster71.Biv
end
