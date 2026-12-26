import ProximityPrize.SubmissionLower.Arc037
set_option linter.all false
set_option Elab.async true
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Biv
theorem box3_15 : Contact.GridCertificate 132038 15 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨7600,5074,8286,209,2249772,194329707423506⟩,
    ⟨602,453,667,15,2711988,11132725768⟩,
    ⟨602,453,670,13,3210876,12521337746⟩]) (by decide +kernel)
theorem box3_27 : Contact.GridCertificate 132038 27 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨602,453,685,9,5117989,18248392697⟩,
    ⟨602,453,682,8,5351460,19789939429⟩]) (by decide +kernel)
theorem box3_39 : Contact.GridCertificate 132038 39 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨1142,859,1310,12,7492044,333392075704⟩]) (by decide +kernel)
theorem box4_24 : Contact.GridCertificate 132038 24 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨3932,2957,4510,69,4206079,31367254491589⟩,
    ⟨602,453,650,8,4994696,18001031618⟩]) (by decide +kernel)
theorem box4_34 : Contact.GridCertificate 132038 34 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨707,532,791,8,6531345,43435494023⟩,
    ⟨707,532,787,7,6778516,47620564679⟩]) (by decide +kernel)
theorem box5_22 : Contact.GridCertificate 132038 22 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨1237,814,1336,22,3473770,200675487160⟩,
    ⟨602,453,655,9,4421966,17234102818⟩,
    ⟨602,453,654,8,4816314,18722540229⟩]) (by decide +kernel)
theorem box5_25 : Contact.GridCertificate 132038 25 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨766,504,849,12,4356721,34365323208⟩,
    ⟨766,504,848,10,5351460,39087800036⟩]) (by decide +kernel)
theorem box5_35 : Contact.GridCertificate 132038 35 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨808,532,904,9,6564749,56980487225⟩,
    ⟨808,532,898,8,7135280,61336801524⟩]) (by decide +kernel)
theorem box6_31 : Contact.GridCertificate 132038 31 6 (Raw.primary.price 6) :=
  grid_sound (xs:=[
    ⟨808,532,898,10,5638519,53175710553⟩,
    ⟨808,532,875,8,6600134,58721349860⟩]) (by decide +kernel)
theorem box7_32 : Contact.GridCertificate 132038 32 7 (Raw.primary.price 7) :=
  grid_sound (xs:=[
    ⟨766,504,840,9,5653744,44406617439⟩,
    ⟨766,504,818,7,6956898,49699993924⟩]) (by decide +kernel)
theorem box8_29 : Contact.GridCertificate 132038 29 8 (Raw.primary.price 8) :=
  grid_sound (xs:=[
    ⟨931,532,958,11,4481122,62801452241⟩,
    ⟨873,592,950,10,5664704,82250314386⟩,
    ⟨688,453,715,6,6600134,31820070040⟩]) (by decide +kernel)
theorem box12_8 : Contact.GridCertificate 132038 8 12 (Raw.primary.price 12) :=
  grid_sound (xs:=[
    ⟨1360,504,1136,13,1718323,96018334093⟩,
    ⟨1436,532,1204,13,1976974,122145697092⟩,
    ⟨1360,504,1150,12,2159692,101082390763⟩,
    ⟨1480,561,1261,13,2295951,151124506471⟩,
    ⟨1480,561,1272,13,2440134,154386026203⟩,
    ⟨1314,532,1146,12,2594762,110894061385⟩,
    ⟨1314,532,1157,12,2742660,113529215610⟩,
    ⟨1413,592,1256,13,2903660,165719078372⟩,
    ⟨1413,592,1269,13,3071172,169949193671⟩,
    ⟨1085,478,985,10,3268030,66467801707⟩,
    ⟨1207,532,1107,11,3507674,105286106435⟩,
    ⟨1273,658,1206,13,3567640,183292693550⟩]) (by decide +kernel)
theorem box12_11 : Contact.GridCertificate 132038 11 12 (Raw.primary.price 12) :=
  grid_sound (xs:=[
    ⟨1223,453,1020,11,1907990,63359681068⟩,
    ⟨1360,504,1147,12,2116838,100440788999⟩,
    ⟨1360,504,1159,12,2262654,103042797837⟩,
    ⟨1180,478,1021,11,2384514,70124484850⟩,
    ⟨1314,532,1141,12,2512640,109717385276⟩,
    ⟨1314,532,1150,12,2641116,111863083216⟩,
    ⟨1314,532,1159,12,2753995,114028776749⟩,
    ⟨1244,504,1098,11,2880863,92924276978⟩,
    ⟨1333,561,1189,12,3025829,134624256670⟩,
    ⟨1333,561,1200,12,3191242,137694968162⟩,
    ⟨1207,532,1100,11,3385835,103687068481⟩,
    ⟨1178,561,1091,11,3609208,112829863419⟩,
    ⟨1178,561,1109,11,3915584,117428588289⟩,
    ⟨1102,658,1066,11,4102786,146151725776⟩]) (by decide +kernel)
end Aster71.Biv
end
