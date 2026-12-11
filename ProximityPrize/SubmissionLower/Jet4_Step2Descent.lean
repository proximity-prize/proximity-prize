import ProximityPrize.SubmissionLower.Bundle6970_615e81449197b637
import ProximityPrize.SubmissionLower.Bundle6970_b40f827c7a689676
import ProximityPrize.SubmissionLower.Bundle6970_dc5ee4516d21157a
import ProximityPrize.SubmissionLower.Fast068
import ProximityPrize.SubmissionLower.Fast074
import ProximityPrize.SubmissionLower.Jet4_Anchor70
import ProximityPrize.SubmissionLower.Jet4_Bezout5D
import ProximityPrize.SubmissionLower.Jet4_HasseOrder
import ProximityPrize.SubmissionLower.Jet4_PrimaryBank
import ProximityPrize.SubmissionLower.Jet4_SymbolicPower
import ProximityPrize.SubmissionLower.Jet4_TaylorChart5
import ProximityPrize.SubmissionLower.Z6970H2307SlopeShape
import ProximityPrize.SubmissionLower.Z6970PlateauFastPath

set_option Elab.async true
-- merged module: Z6970PlateauChunkedBatch500
section
set_option Elab.async true

-- merged module Bundle6970_4f8f215cdc98af46
section Merged_Bundle6970_4f8f215cdc98af46

section Pack_Z6970PlateauChunkedBatch180

set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem range180To182 : chunk 180 2 = 1393050097538 :=
  join_chunk (f := 180) (a := 1) (b := 1) (u := 697979259998) (v := 695070837540) oneChunk180 oneChunk181

theorem range183To185 : chunk 183 2 = 1375631704610 :=
  join_chunk (f := 183) (a := 1) (b := 1) (u := 689264710234) (v := 686366994376) oneChunk183 oneChunk184

theorem range182To185 : chunk 182 3 = 2067796842060 :=
  join_chunk (f := 182) (a := 1) (b := 2) (u := 692165137450) (v := 1375631704610) oneChunk182 range183To185

theorem range180To185 : chunk 180 5 = 3460846939598 :=
  join_chunk (f := 180) (a := 2) (b := 3) (u := 1393050097538) (v := 2067796842060) range180To182 range182To185

theorem range185To187 : chunk 185 2 = 1364059337590 :=
  join_chunk (f := 185) (a := 1) (b := 1) (u := 683474543620) (v := 680584793970) oneChunk185 oneChunk186

theorem range188To190 : chunk 188 2 = 1346760456978 :=
  join_chunk (f := 188) (a := 1) (b := 1) (u := 674818502502) (v := 671941954476) oneChunk188 oneChunk189

theorem range187To190 : chunk 187 3 = 2024460759410 :=
  join_chunk (f := 187) (a := 1) (b := 2) (u := 677700302432) (v := 1346760456978) oneChunk187 range188To190

theorem range185To190 : chunk 185 5 = 3388520097000 :=
  join_chunk (f := 185) (a := 2) (b := 3) (u := 1364059337590) (v := 2024460759410) range185To187 range187To190

theorem range180To190 : chunk 180 10 = 6849367036598 :=
  join_chunk (f := 180) (a := 5) (b := 5) (u := 3460846939598) (v := 3388520097000) range180To185 range185To190

theorem range190To192 : chunk 190 2 = 1335267559956 :=
  join_chunk (f := 190) (a := 1) (b := 1) (u := 669068089318) (v := 666199470638) oneChunk190 oneChunk191

theorem range193To195 : chunk 193 2 = 1318087615450 :=
  join_chunk (f := 193) (a := 1) (b := 1) (u := 660472824878) (v := 657614790572) oneChunk193 oneChunk194

theorem range192To195 : chunk 192 3 = 1981421142292 :=
  join_chunk (f := 192) (a := 1) (b := 2) (u := 663333526842) (v := 1318087615450) oneChunk192 range193To195

theorem range190To195 : chunk 190 5 = 3316688702248 :=
  join_chunk (f := 190) (a := 2) (b := 3) (u := 1335267559956) (v := 1981421142292) range190To192 range192To195

theorem range195To197 : chunk 195 2 = 1306673853318 :=
  join_chunk (f := 195) (a := 1) (b := 1) (u := 654761994234) (v := 651911859084) oneChunk195 oneChunk196

theorem range198To200 : chunk 198 2 = 1289612415856 :=
  join_chunk (f := 198) (a := 1) (b := 1) (u := 646224714030) (v := 643387701826) oneChunk198 oneChunk199

theorem range197To200 : chunk 197 3 = 1938679374676 :=
  join_chunk (f := 197) (a := 1) (b := 2) (u := 649066958820) (v := 1289612415856) oneChunk197 range198To200

theorem range195To200 : chunk 195 5 = 3245353227994 :=
  join_chunk (f := 195) (a := 2) (b := 3) (u := 1306673853318) (v := 1938679374676) range195To197 range197To200

theorem range190To200 : chunk 190 10 = 6562041930242 :=
  join_chunk (f := 190) (a := 5) (b := 5) (u := 3316688702248) (v := 3245353227994) range190To195 range195To200

theorem range180To200 : chunk 180 20 = 13411408966840 :=
  join_chunk (f := 180) (a := 10) (b := 10) (u := 6849367036598) (v := 6562041930242) range180To190 range190To200

end ExpandedPlateauSum6970
end Pack_Z6970PlateauChunkedBatch180

section Pack_Z6970PlateauChunkedBatch200

set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem range200To202 : chunk 200 2 = 1278277549656 :=
  join_chunk (f := 200) (a := 1) (b := 1) (u := 640553340138) (v := 637724209518) oneChunk200 oneChunk201

theorem range203To205 : chunk 203 2 = 1261334331378 :=
  join_chunk (f := 203) (a := 1) (b := 1) (u := 632076471240) (v := 629257860138) oneChunk203 oneChunk204

theorem range202To205 : chunk 202 3 = 1896232056592 :=
  join_chunk (f := 202) (a := 1) (b := 2) (u := 634897725214) (v := 1261334331378) oneChunk202 range203To205

theorem range200To205 : chunk 200 5 = 3174509606248 :=
  join_chunk (f := 200) (a := 2) (b := 3) (u := 1278277549656) (v := 1896232056592) range200To202 range202To205

theorem range205To207 : chunk 205 2 = 1250078218278 :=
  join_chunk (f := 205) (a := 1) (b := 1) (u := 626444479410) (v := 623633738868) oneChunk205 oneChunk206

theorem range208To210 : chunk 208 2 = 1233253078596 :=
  join_chunk (f := 208) (a := 1) (b := 1) (u := 618025358438) (v := 615227720158) oneChunk208 oneChunk209

theorem range207To210 : chunk 207 3 = 1854081308122 :=
  join_chunk (f := 207) (a := 1) (b := 2) (u := 620828229526) (v := 1233253078596) oneChunk207 range208To210

theorem range205To210 : chunk 205 5 = 3104159526400 :=
  join_chunk (f := 205) (a := 2) (b := 3) (u := 1250078218278) (v := 1854081308122) range205To207 range207To210

theorem range200To210 : chunk 200 10 = 6278669132648 :=
  join_chunk (f := 200) (a := 5) (b := 5) (u := 3174509606248) (v := 3104159526400) range200To205 range205To210

theorem range210To212 : chunk 210 2 = 1222075671914 :=
  join_chunk (f := 210) (a := 1) (b := 1) (u := 612432718958) (v := 609642952956) oneChunk210 oneChunk211

theorem range213To215 : chunk 213 2 = 1205368611318 :=
  join_chunk (f := 213) (a := 1) (b := 1) (u := 604073932644) (v := 601294678674) oneChunk213 oneChunk214

theorem range212To215 : chunk 212 3 = 1812224434934 :=
  join_chunk (f := 212) (a := 1) (b := 2) (u := 606855823616) (v := 1205368611318) oneChunk212 range213To215

theorem range210To215 : chunk 210 5 = 3034300106848 :=
  join_chunk (f := 210) (a := 2) (b := 3) (u := 1222075671914) (v := 1812224434934) range210To212 range212To215

theorem range215To217 : chunk 215 2 = 1194269960496 :=
  join_chunk (f := 215) (a := 1) (b := 1) (u := 598520667024) (v := 595749293472) oneChunk215 oneChunk216

theorem range218To220 : chunk 218 2 = 1177681126874 :=
  join_chunk (f := 218) (a := 1) (b := 1) (u := 590219680426) (v := 587461446448) oneChunk218 oneChunk219

theorem range217To220 : chunk 217 3 = 1770664293848 :=
  join_chunk (f := 217) (a := 1) (b := 2) (u := 592983166974) (v := 1177681126874) oneChunk217 range218To220

theorem range215To220 : chunk 215 5 = 2964934254344 :=
  join_chunk (f := 215) (a := 2) (b := 3) (u := 1194269960496) (v := 1770664293848) range215To217 range217To220

theorem range210To220 : chunk 210 10 = 5999234361192 :=
  join_chunk (f := 210) (a := 5) (b := 5) (u := 3034300106848) (v := 2964934254344) range210To215 range215To220

theorem range200To220 : chunk 200 20 = 12277903493840 :=
  join_chunk (f := 200) (a := 10) (b := 10) (u := 6278669132648) (v := 5999234361192) range200To210 range210To220

end ExpandedPlateauSum6970
end Pack_Z6970PlateauChunkedBatch200

section Pack_Z6970PlateauChunkedBatch220

set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem range220To222 : chunk 220 2 = 1166661377504 :=
  join_chunk (f := 220) (a := 1) (b := 1) (u := 584705855028) (v := 581955522476) oneChunk220 oneChunk221

theorem range223To225 : chunk 223 2 = 1150191059696 :=
  join_chunk (f := 223) (a := 1) (b := 1) (u := 576465415166) (v := 573725644530) oneChunk223 oneChunk224

theorem range222To225 : chunk 222 3 = 1729398895544 :=
  join_chunk (f := 222) (a := 1) (b := 2) (u := 579207835848) (v := 1150191059696) oneChunk222 range223To225

theorem range220To225 : chunk 220 5 = 2896060273048 :=
  join_chunk (f := 220) (a := 2) (b := 3) (u := 1166661377504) (v := 1729398895544) range220To222 range222To225

theorem range225To227 : chunk 225 2 = 1139250453496 :=
  join_chunk (f := 225) (a := 1) (b := 1) (u := 570991147700) (v := 568259305796) oneChunk225 oneChunk226

theorem range228To230 : chunk 228 2 = 1122899087864 :=
  join_chunk (f := 228) (a := 1) (b := 1) (u := 562808847444) (v := 560090240420) oneChunk228 oneChunk229

theorem range227To230 : chunk 227 3 = 1688431834204 :=
  join_chunk (f := 227) (a := 1) (b := 2) (u := 565532746340) (v := 1122899087864) oneChunk227 range228To230

theorem range225To230 : chunk 225 5 = 2827682287700 :=
  join_chunk (f := 225) (a := 2) (b := 3) (u := 1139250453496) (v := 1688431834204) range225To227 range227To230

theorem range220To230 : chunk 220 10 = 5723742560748 :=
  join_chunk (f := 220) (a := 5) (b := 5) (u := 2896060273048) (v := 2827682287700) range220To225 range225To230

theorem range230To232 : chunk 230 2 = 1112037962702 :=
  join_chunk (f := 230) (a := 1) (b := 1) (u := 557374300348) (v := 554663662354) oneChunk230 oneChunk231

theorem range233To235 : chunk 233 2 = 1095806126436 :=
  join_chunk (f := 233) (a := 1) (b := 1) (u := 549253047630) (v := 546553078806) oneChunk233 oneChunk234

theorem range232To235 : chunk 232 3 = 1647761824896 :=
  join_chunk (f := 232) (a := 1) (b := 2) (u := 551955698460) (v := 1095806126436) oneChunk232 range233To235

theorem range230To235 : chunk 230 5 = 2759799787598 :=
  join_chunk (f := 230) (a := 2) (b := 3) (u := 1112037962702) (v := 1647761824896) range230To232 range232To235

theorem range235To237 : chunk 235 2 = 1085024916304 :=
  join_chunk (f := 235) (a := 1) (b := 1) (u := 543858434814) (v := 541166481490) oneChunk235 oneChunk236

theorem range238To240 : chunk 238 2 = 1068913334242 :=
  join_chunk (f := 238) (a := 1) (b := 1) (u := 535795949692) (v := 533117384550) oneChunk238 oneChunk239

theorem range237To240 : chunk 237 3 = 1607393199790 :=
  join_chunk (f := 237) (a := 1) (b := 2) (u := 538479865548) (v := 1068913334242) oneChunk237 range238To240

theorem range235To240 : chunk 235 5 = 2692418116094 :=
  join_chunk (f := 235) (a := 2) (b := 3) (u := 1085024916304) (v := 1607393199790) range235To237 range237To240

theorem range230To240 : chunk 230 10 = 5452217903692 :=
  join_chunk (f := 230) (a := 5) (b := 5) (u := 2759799787598) (v := 2692418116094) range230To235 range235To240

theorem range220To240 : chunk 220 20 = 11175960464440 :=
  join_chunk (f := 220) (a := 10) (b := 10) (u := 5723742560748) (v := 5452217903692) range220To230 range230To240

end ExpandedPlateauSum6970
end Pack_Z6970PlateauChunkedBatch220

section Pack_Z6970PlateauChunkedBatch240

set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem range240To242 : chunk 240 2 = 1058212569282 :=
  join_chunk (f := 240) (a := 1) (b := 1) (u := 530441529668) (v := 527771039614) oneChunk240 oneChunk241

theorem range243To245 : chunk 243 2 = 1042222106964 :=
  join_chunk (f := 243) (a := 1) (b := 1) (u := 522440881612) (v := 519781225352) oneChunk243 oneChunk244

theorem range242To245 : chunk 242 3 = 1567325377716 :=
  join_chunk (f := 242) (a := 1) (b := 2) (u := 525103270752) (v := 1042222106964) oneChunk242 range243To245

theorem range240To245 : chunk 240 5 = 2625537946998 :=
  join_chunk (f := 240) (a := 2) (b := 3) (u := 1058212569282) (v := 1567325377716) range240To242 range242To245

theorem range245To247 : chunk 245 2 = 1031602413444 :=
  join_chunk (f := 245) (a := 1) (b := 1) (u := 517126964490) (v := 514475448954) oneChunk245 oneChunk246

theorem range248To250 : chunk 248 2 = 1015734084182 :=
  join_chunk (f := 248) (a := 1) (b := 1) (u := 509186000120) (v := 506548084062) oneChunk248 oneChunk249

theorem range247To250 : chunk 247 3 = 1527563429456 :=
  join_chunk (f := 247) (a := 1) (b := 2) (u := 511829345274) (v := 1015734084182) oneChunk247 range248To250

theorem range245To250 : chunk 245 5 = 2559165842900 :=
  join_chunk (f := 245) (a := 2) (b := 3) (u := 1031602413444) (v := 1527563429456) range245To247 range247To250

theorem range240To250 : chunk 240 10 = 5184703789898 :=
  join_chunk (f := 240) (a := 5) (b := 5) (u := 2625537946998) (v := 2559165842900) range240To245 range245To250

theorem range250To252 : chunk 250 2 = 1005196184520 :=
  join_chunk (f := 250) (a := 1) (b := 1) (u := 503912940488) (v := 501283244032) oneChunk250 oneChunk251

theorem range253To255 : chunk 253 2 = 989451142204 :=
  join_chunk (f := 253) (a := 1) (b := 1) (u := 496034891436) (v := 493416250768) oneChunk253 oneChunk254

theorem range252To255 : chunk 252 3 = 1488107476978 :=
  join_chunk (f := 252) (a := 1) (b := 2) (u := 498656334774) (v := 989451142204) oneChunk252 range253To255

theorem range250To255 : chunk 250 5 = 2493303661498 :=
  join_chunk (f := 250) (a := 2) (b := 3) (u := 1005196184520) (v := 1488107476978) range250To252 range252To255

theorem range255To257 : chunk 255 2 = 978995854942 :=
  join_chunk (f := 255) (a := 1) (b := 1) (u := 490803095604) (v := 488192759338) oneChunk255 oneChunk256

theorem range258To260 : chunk 258 2 = 963375401360 :=
  join_chunk (f := 258) (a := 1) (b := 1) (u := 482985934428) (v := 480389466932) oneChunk258 oneChunk259

theorem range257To260 : chunk 257 3 = 1448963330302 :=
  join_chunk (f := 257) (a := 1) (b := 2) (u := 485587928942) (v := 963375401360) oneChunk257 range258To260

theorem range255To260 : chunk 255 5 = 2427959185244 :=
  join_chunk (f := 255) (a := 2) (b := 3) (u := 978995854942) (v := 1448963330302) range255To257 range257To260

theorem range250To260 : chunk 250 10 = 4921262846742 :=
  join_chunk (f := 250) (a := 5) (b := 5) (u := 2493303661498) (v := 2427959185244) range250To255 range255To260

theorem range240To260 : chunk 240 20 = 10105966636640 :=
  join_chunk (f := 240) (a := 10) (b := 10) (u := 5184703789898) (v := 4921262846742) range240To250 range250To260

end ExpandedPlateauSum6970
end Pack_Z6970PlateauChunkedBatch240

section Pack_Z6970PlateauChunkedBatch260

set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem range260To262 : chunk 260 2 = 953003641190 :=
  join_chunk (f := 260) (a := 1) (b := 1) (u := 477795853058) (v := 475207788132) oneChunk260 oneChunk261

theorem range263To265 : chunk 263 2 = 937509218582 :=
  join_chunk (f := 263) (a := 1) (b := 1) (u := 470042974178) (v := 467466244404) oneChunk263 oneChunk264

theorem range262To265 : chunk 262 3 = 1410131813908 :=
  join_chunk (f := 262) (a := 1) (b := 2) (u := 472622595326) (v := 937509218582) oneChunk262 range263To265

theorem range260To265 : chunk 260 5 = 2363135455098 :=
  join_chunk (f := 260) (a := 2) (b := 3) (u := 953003641190) (v := 1410131813908) range260To262 range262To265

theorem range265To267 : chunk 265 2 = 927221996322 :=
  join_chunk (f := 265) (a := 1) (b := 1) (u := 464895109780) (v := 462326886542) oneChunk265 oneChunk266

theorem range268To270 : chunk 268 2 = 911855194950 :=
  join_chunk (f := 268) (a := 1) (b := 1) (u := 457204611066) (v := 454650583884) oneChunk268 oneChunk269

theorem range267To270 : chunk 267 3 = 1371619477678 :=
  join_chunk (f := 267) (a := 1) (b := 2) (u := 459764282728) (v := 911855194950) oneChunk267 range268To270

theorem range265To270 : chunk 265 5 = 2298841474000 :=
  join_chunk (f := 265) (a := 2) (b := 3) (u := 927221996322) (v := 1371619477678) range265To267 range267To270

theorem range260To270 : chunk 260 10 = 4661976929098 :=
  join_chunk (f := 260) (a := 5) (b := 5) (u := 2363135455098) (v := 2298841474000) range260To265 range265To270

theorem range270To272 : chunk 270 2 = 901653617568 :=
  join_chunk (f := 270) (a := 1) (b := 1) (u := 452099510378) (v := 449554107190) oneChunk270 oneChunk271

theorem range273To275 : chunk 273 2 = 886416168022 :=
  join_chunk (f := 273) (a := 1) (b := 1) (u := 444474949662) (v := 441941218360) oneChunk273 oneChunk274

theorem range272To275 : chunk 272 3 = 1333427847980 :=
  join_chunk (f := 272) (a := 1) (b := 2) (u := 447011679958) (v := 886416168022) oneChunk272 range273To275

theorem range270To275 : chunk 270 5 = 2235081465548 :=
  join_chunk (f := 270) (a := 2) (b := 3) (u := 901653617568) (v := 1333427847980) range270To272 range272To275

theorem range275To277 : chunk 275 2 = 876301438610 :=
  join_chunk (f := 275) (a := 1) (b := 1) (u := 439413211394) (v := 436888227216) oneChunk275 oneChunk276

theorem range278To280 : chunk 278 2 = 861195219628 :=
  join_chunk (f := 278) (a := 1) (b := 1) (u := 431852811234) (v := 429342408394) oneChunk278 oneChunk279

theorem range277To280 : chunk 277 3 = 1295564215184 :=
  join_chunk (f := 277) (a := 1) (b := 2) (u := 434368995556) (v := 861195219628) oneChunk277 range278To280

theorem range275To280 : chunk 275 5 = 2171865653794 :=
  join_chunk (f := 275) (a := 2) (b := 3) (u := 876301438610) (v := 1295564215184) range275To277 range277To280

theorem range270To280 : chunk 270 10 = 4406947119342 :=
  join_chunk (f := 270) (a := 5) (b := 5) (u := 2235081465548) (v := 2171865653794) range270To275 range275To280

theorem range260To280 : chunk 260 20 = 9068924048440 :=
  join_chunk (f := 260) (a := 10) (b := 10) (u := 4661976929098) (v := 4406947119342) range260To270 range270To280

end ExpandedPlateauSum6970
end Pack_Z6970PlateauChunkedBatch260

section Pack_Z6970PlateauChunkedBatch280

set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem range280To282 : chunk 280 2 = 851168637428 :=
  join_chunk (f := 280) (a := 1) (b := 1) (u := 426835078198) (v := 424333559230) oneChunk280 oneChunk281

theorem range283To285 : chunk 283 2 = 836195667950 :=
  join_chunk (f := 283) (a := 1) (b := 1) (u := 419342560464) (v := 416853107486) oneChunk283 oneChunk284

theorem range282To285 : chunk 282 3 = 1258030806920 :=
  join_chunk (f := 282) (a := 1) (b := 2) (u := 421835138970) (v := 836195667950) oneChunk282 range283To285

theorem range280To285 : chunk 280 5 = 2109199444348 :=
  join_chunk (f := 280) (a := 2) (b := 3) (u := 851168637428) (v := 1258030806920) range280To282 range282To285

theorem range285To287 : chunk 285 2 = 826258628330 :=
  join_chunk (f := 285) (a := 1) (b := 1) (u := 414369527570) (v := 411889100760) oneChunk285 oneChunk286

theorem range288To290 : chunk 288 2 = 811421075568 :=
  join_chunk (f := 288) (a := 1) (b := 1) (u := 406943238882) (v := 404477836686) oneChunk288 oneChunk289

theorem range287To290 : chunk 287 3 = 1220835654670 :=
  join_chunk (f := 287) (a := 1) (b := 2) (u := 409414579102) (v := 811421075568) oneChunk287 range288To290

theorem range285To290 : chunk 285 5 = 2047094283000 :=
  join_chunk (f := 285) (a := 2) (b := 3) (u := 826258628330) (v := 1220835654670) range285To287 range287To290

theorem range280To290 : chunk 280 10 = 4156293727348 :=
  join_chunk (f := 280) (a := 5) (b := 5) (u := 2109199444348) (v := 2047094283000) range280To285 range285To290

theorem range290To292 : chunk 290 2 = 801575070046 :=
  join_chunk (f := 290) (a := 1) (b := 1) (u := 402015645018) (v := 399559425028) oneChunk290 oneChunk291

theorem range293To295 : chunk 293 2 = 786875241290 :=
  join_chunk (f := 293) (a := 1) (b := 1) (u := 394659471908) (v := 392215769382) oneChunk293 oneChunk294

theorem range292To295 : chunk 292 3 = 1183981686702 :=
  join_chunk (f := 292) (a := 1) (b := 2) (u := 397106445412) (v := 786875241290) oneChunk292 range293To295

theorem range290To295 : chunk 290 5 = 1985556756748 :=
  join_chunk (f := 290) (a := 2) (b := 3) (u := 801575070046) (v := 1183981686702) range290To292 range292To295

theorem range295To297 : chunk 295 2 = 777121857508 :=
  join_chunk (f := 295) (a := 1) (b := 1) (u := 389778108184) (v := 387343749324) oneChunk295 oneChunk296

theorem range298To300 : chunk 298 2 = 762562208446 :=
  join_chunk (f := 298) (a := 1) (b := 1) (u := 382490520710) (v := 380071687736) oneChunk298 oneChunk299

theorem range297To300 : chunk 297 3 = 1147477676236 :=
  join_chunk (f := 297) (a := 1) (b := 2) (u := 384915467790) (v := 762562208446) oneChunk297 range298To300

theorem range295To300 : chunk 295 5 = 1924599533744 :=
  join_chunk (f := 295) (a := 2) (b := 3) (u := 777121857508) (v := 1147477676236) range295To297 range297To300

theorem range290To300 : chunk 290 10 = 3910156290492 :=
  join_chunk (f := 290) (a := 5) (b := 5) (u := 1985556756748) (v := 1924599533744) range290To295 range295To300

theorem range280To300 : chunk 280 20 = 8066450017840 :=
  join_chunk (f := 280) (a := 10) (b := 10) (u := 4156293727348) (v := 3910156290492) range280To290 range290To300

end ExpandedPlateauSum6970
end Pack_Z6970PlateauChunkedBatch280

section Pack_Z6970PlateauChunkedBatch300

set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem range300To302 : chunk 300 2 = 752903130196 :=
  join_chunk (f := 300) (a := 1) (b := 1) (u := 377656222088) (v := 375246908108) oneChunk300 oneChunk301

theorem range303To305 : chunk 303 2 = 738486256468 :=
  join_chunk (f := 303) (a := 1) (b := 1) (u := 370441272070) (v := 368044984398) oneChunk303 oneChunk304

theorem range302To305 : chunk 302 3 = 1111327251552 :=
  join_chunk (f := 302) (a := 1) (b := 2) (u := 372840995084) (v := 738486256468) oneChunk302 range303To305

theorem range300To305 : chunk 300 5 = 1864230381748 :=
  join_chunk (f := 300) (a := 2) (b := 3) (u := 752903130196) (v := 1111327251552) range300To302 range302To305

theorem range305To307 : chunk 305 2 = 728923263668 :=
  join_chunk (f := 305) (a := 1) (b := 1) (u := 365654925860) (v := 363268337808) oneChunk305 oneChunk306

theorem range308To310 : chunk 308 2 = 714651909436 :=
  join_chunk (f := 308) (a := 1) (b := 1) (u := 358511206168) (v := 356140703268) oneChunk308 oneChunk309

theorem range307To310 : chunk 307 3 = 1075539928232 :=
  join_chunk (f := 307) (a := 1) (b := 2) (u := 360888018796) (v := 714651909436) oneChunk307 range308To310

theorem range305To310 : chunk 305 5 = 1804463191900 :=
  join_chunk (f := 305) (a := 2) (b := 3) (u := 728923263668) (v := 1075539928232) range305To307 range307To310

theorem range300To310 : chunk 300 10 = 3668693573648 :=
  join_chunk (f := 300) (a := 5) (b := 5) (u := 1864230381748) (v := 1804463191900) range300To305 range305To310

theorem range310To312 : chunk 310 2 = 705186878154 :=
  join_chunk (f := 310) (a := 1) (b := 1) (u := 353773743408) (v := 351413134746) oneChunk310 oneChunk311

theorem range313To315 : chunk 313 2 = 691063927408 :=
  join_chunk (f := 313) (a := 1) (b := 1) (u := 346705471774) (v := 344358455634) oneChunk313 oneChunk314

theorem range312To315 : chunk 312 3 = 1040120033944 :=
  join_chunk (f := 312) (a := 1) (b := 2) (u := 349056106536) (v := 691063927408) oneChunk312 range313To315

theorem range310To315 : chunk 310 5 = 1745306912098 :=
  join_chunk (f := 310) (a := 2) (b := 3) (u := 705186878154) (v := 1040120033944) range310To312 range312To315

theorem range315To317 : chunk 315 2 = 681698829836 :=
  join_chunk (f := 315) (a := 1) (b := 1) (u := 342017875974) (v := 339680953862) oneChunk315 oneChunk316

theorem range318To320 : chunk 318 2 = 667727315214 :=
  join_chunk (f := 318) (a := 1) (b := 1) (u := 335023767456) (v := 332703547758) oneChunk318 oneChunk319

theorem range317To320 : chunk 317 3 = 1005077827258 :=
  join_chunk (f := 317) (a := 1) (b := 2) (u := 337350512044) (v := 667727315214) oneChunk317 range318To320

theorem range315To320 : chunk 315 5 = 1686776657094 :=
  join_chunk (f := 315) (a := 2) (b := 3) (u := 681698829836) (v := 1005077827258) range315To317 range317To320

theorem range310To320 : chunk 310 10 = 3432083569192 :=
  join_chunk (f := 310) (a := 5) (b := 5) (u := 1745306912098) (v := 1686776657094) range310To315 range315To320

theorem range300To320 : chunk 300 20 = 7100777142840 :=
  join_chunk (f := 300) (a := 10) (b := 10) (u := 3668693573648) (v := 3432083569192) range300To310 range310To320

end ExpandedPlateauSum6970
end Pack_Z6970PlateauChunkedBatch300

section Pack_Z6970PlateauChunkedBatch320

set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem range320To322 : chunk 320 2 = 658464219694 :=
  join_chunk (f := 320) (a := 1) (b := 1) (u := 330387065728) (v := 328077153966) oneChunk320 oneChunk321

theorem range323To325 : chunk 323 2 = 644647313536 :=
  join_chunk (f := 323) (a := 1) (b := 1) (u := 323471504596) (v := 321175808940) oneChunk323 oneChunk324

theorem range322To325 : chunk 322 3 = 970418334604 :=
  join_chunk (f := 322) (a := 1) (b := 2) (u := 325771021068) (v := 644647313536) oneChunk322 range323To325

theorem range320To325 : chunk 320 5 = 1628882554298 :=
  join_chunk (f := 320) (a := 2) (b := 3) (u := 658464219694) (v := 970418334604) range320To322 range322To325

theorem range325To327 : chunk 325 2 = 635488384536 :=
  join_chunk (f := 325) (a := 1) (b := 1) (u := 318886776650) (v := 316601607886) oneChunk325 oneChunk326

theorem range328To330 : chunk 328 2 = 621829407954 :=
  join_chunk (f := 328) (a := 1) (b := 1) (u := 312048599524) (v := 309780808430) oneChunk328 oneChunk329

theorem range327To330 : chunk 327 3 = 936152558164 :=
  join_chunk (f := 327) (a := 1) (b := 2) (u := 314323150210) (v := 621829407954) oneChunk327 range328To330

theorem range325To330 : chunk 325 5 = 1571640942700 :=
  join_chunk (f := 325) (a := 2) (b := 3) (u := 635488384536) (v := 936152558164) range325To327 range327To330

theorem range320To330 : chunk 320 10 = 3200523496998 :=
  join_chunk (f := 320) (a := 5) (b := 5) (u := 1628882554298) (v := 1571640942700) range320To325 range325To330

theorem range330To332 : chunk 330 2 = 612776906092 :=
  join_chunk (f := 330) (a := 1) (b := 1) (u := 307516968548) (v := 305259937544) oneChunk330 oneChunk331

theorem range333To335 : chunk 333 2 = 599279319776 :=
  join_chunk (f := 333) (a := 1) (b := 1) (u := 300760726860) (v := 298518592916) oneChunk333 oneChunk334

theorem range332To335 : chunk 332 3 = 902286222506 :=
  join_chunk (f := 332) (a := 1) (b := 2) (u := 303006902730) (v := 599279319776) oneChunk332 range333To335

theorem range330To335 : chunk 330 5 = 1515063128598 :=
  join_chunk (f := 330) (a := 2) (b := 3) (u := 612776906092) (v := 902286222506) range330To332 range332To335

theorem range335To337 : chunk 335 2 = 590335601794 :=
  join_chunk (f := 335) (a := 1) (b := 1) (u := 296283368764) (v := 294052233030) oneChunk335 oneChunk336

theorem range338To340 : chunk 338 2 = 577003015332 :=
  join_chunk (f := 338) (a := 1) (b := 1) (u := 289608020072) (v := 287394995260) oneChunk338 oneChunk339

theorem range337To340 : chunk 337 3 = 868831074050 :=
  join_chunk (f := 337) (a := 1) (b := 2) (u := 291828058718) (v := 577003015332) oneChunk337 range338To340

theorem range335To340 : chunk 335 5 = 1459166675844 :=
  join_chunk (f := 335) (a := 2) (b := 3) (u := 590335601794) (v := 868831074050) range335To337 range337To340

theorem range330To340 : chunk 330 10 = 2974229804442 :=
  join_chunk (f := 330) (a := 5) (b := 5) (u := 1515063128598) (v := 1459166675844) range330To335 range335To340

theorem range320To340 : chunk 320 20 = 6174753301440 :=
  join_chunk (f := 320) (a := 10) (b := 10) (u := 3200523496998) (v := 2974229804442) range320To330 range330To340

end ExpandedPlateauSum6970
end Pack_Z6970PlateauChunkedBatch320

section Pack_Z6970PlateauChunkedBatch340

set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem range340To342 : chunk 340 2 = 568170534122 :=
  join_chunk (f := 340) (a := 1) (b := 1) (u := 285186154118) (v := 282984380004) oneChunk340 oneChunk341

theorem range343To345 : chunk 343 2 = 555006696554 :=
  join_chunk (f := 343) (a := 1) (b := 1) (u := 278596417642) (v := 276410278912) oneChunk343 oneChunk344

theorem range342To345 : chunk 342 3 = 835793534876 :=
  join_chunk (f := 342) (a := 1) (b := 2) (u := 280786838322) (v := 555006696554) oneChunk342 range343To345

theorem range340To345 : chunk 340 5 = 1403964068998 :=
  join_chunk (f := 340) (a := 2) (b := 3) (u := 568170534122) (v := 835793534876) range340To342 range342To345

theorem range345To347 : chunk 345 2 = 546288001134 :=
  join_chunk (f := 345) (a := 1) (b := 1) (u := 274231315940) (v := 272056685194) oneChunk345 oneChunk346

theorem range348To350 : chunk 348 2 = 533296810522 :=
  join_chunk (f := 348) (a := 1) (b := 1) (u := 267726269550) (v := 265570540972) oneChunk348 oneChunk349

theorem range347To350 : chunk 347 3 = 803186096266 :=
  join_chunk (f := 347) (a := 1) (b := 2) (u := 269889285744) (v := 533296810522) oneChunk347 range348To350

theorem range345To350 : chunk 345 5 = 1349474097400 :=
  join_chunk (f := 345) (a := 2) (b := 3) (u := 546288001134) (v := 803186096266) range345To347 range347To350

theorem range340To350 : chunk 340 10 = 2753438166398 :=
  join_chunk (f := 340) (a := 5) (b := 5) (u := 1403964068998) (v := 1349474097400) range340To345 range345To350

theorem range350To352 : chunk 350 2 = 524694546060 :=
  join_chunk (f := 350) (a := 1) (b := 1) (u := 263419247438) (v := 261275298622) oneChunk350 oneChunk351

theorem range353To355 : chunk 353 2 = 511880039794 :=
  join_chunk (f := 353) (a := 1) (b := 1) (u := 257003778766) (v := 254876261028) oneChunk353 oneChunk354

theorem range352To355 : chunk 352 3 = 771015877188 :=
  join_chunk (f := 352) (a := 1) (b := 2) (u := 259135837394) (v := 511880039794) oneChunk352 range353To355

theorem range350To355 : chunk 350 5 = 1295710423248 :=
  join_chunk (f := 350) (a := 2) (b := 3) (u := 524694546060) (v := 771015877188) range350To352 range352To355

theorem range355To357 : chunk 355 2 = 503396947582 :=
  join_chunk (f := 355) (a := 1) (b := 1) (u := 252756204554) (v := 250640743028) oneChunk355 oneChunk356

theorem range358To360 : chunk 358 2 = 490763312200 :=
  join_chunk (f := 358) (a := 1) (b := 1) (u := 246429511158) (v := 244333801042) oneChunk358 oneChunk359

theorem range357To360 : chunk 357 3 = 739296114412 :=
  join_chunk (f := 357) (a := 1) (b := 2) (u := 248532802212) (v := 490763312200) oneChunk357 range358To360

theorem range355To360 : chunk 355 5 = 1242693061994 :=
  join_chunk (f := 355) (a := 2) (b := 3) (u := 503396947582) (v := 739296114412) range355To357 range357To360

theorem range350To360 : chunk 350 10 = 2538403485242 :=
  join_chunk (f := 350) (a := 5) (b := 5) (u := 1295710423248) (v := 1242693061994) range350To355 range355To360

theorem range340To360 : chunk 340 20 = 5291841651640 :=
  join_chunk (f := 340) (a := 10) (b := 10) (u := 2753438166398) (v := 2538403485242) range340To350 range350To360

end ExpandedPlateauSum6970
end Pack_Z6970PlateauChunkedBatch340

section Pack_Z6970PlateauChunkedBatch360

set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem range360To362 : chunk 360 2 = 482402229680 :=
  join_chunk (f := 360) (a := 1) (b := 1) (u := 242242796258) (v := 240159433422) oneChunk360 oneChunk361

theorem range363To365 : chunk 363 2 = 469953790922 :=
  join_chunk (f := 363) (a := 1) (b := 1) (u := 236009934808) (v := 233943856114) oneChunk363 oneChunk364

theorem range362To365 : chunk 362 3 = 708034623168 :=
  join_chunk (f := 362) (a := 1) (b := 2) (u := 238080832246) (v := 469953790922) oneChunk362 range363To365

theorem range360To365 : chunk 360 5 = 1190436852848 :=
  join_chunk (f := 360) (a := 2) (b := 3) (u := 482402229680) (v := 708034623168) range360To362 range362To365

theorem range365To367 : chunk 365 2 = 461717651662 :=
  join_chunk (f := 365) (a := 1) (b := 1) (u := 231885543730) (v := 229832107932) oneChunk365 oneChunk366

theorem range368To370 : chunk 368 2 = 449458884540 :=
  join_chunk (f := 368) (a := 1) (b := 1) (u := 225745830846) (v := 223713053694) oneChunk368 oneChunk369

theorem range367To370 : chunk 367 3 = 677245386338 :=
  join_chunk (f := 367) (a := 1) (b := 2) (u := 227786501798) (v := 449458884540) oneChunk367 range368To370

theorem range365To370 : chunk 365 5 = 1138963038000 :=
  join_chunk (f := 365) (a := 2) (b := 3) (u := 461717651662) (v := 677245386338) range365To367 range367To370

theorem range360To370 : chunk 360 10 = 2329399890848 :=
  join_chunk (f := 360) (a := 5) (b := 5) (u := 1190436852848) (v := 1138963038000) range360To365 range365To370

theorem range370To372 : chunk 370 2 = 441350718258 :=
  join_chunk (f := 370) (a := 1) (b := 1) (u := 221685271078) (v := 219665447180) oneChunk370 oneChunk371

theorem range373To375 : chunk 373 2 = 429286236862 :=
  join_chunk (f := 373) (a := 1) (b := 1) (u := 215643933092) (v := 213642303770) oneChunk373 oneChunk374

theorem range372To375 : chunk 372 3 = 646936914790 :=
  join_chunk (f := 372) (a := 1) (b := 2) (u := 217650677928) (v := 429286236862) oneChunk372 range373To375

theorem range370To375 : chunk 370 5 = 1088287633048 :=
  join_chunk (f := 370) (a := 2) (b := 3) (u := 441350718258) (v := 646936914790) range370To372 range372To375

theorem range375To377 : chunk 375 2 = 421309169400 :=
  join_chunk (f := 375) (a := 1) (b := 1) (u := 211648765344) (v := 209660404056) oneChunk375 oneChunk376

theorem range378To380 : chunk 378 2 = 409443737218 :=
  join_chunk (f := 378) (a := 1) (b := 1) (u := 205705237314) (v := 203738499904) oneChunk378 oneChunk379

theorem range377To380 : chunk 377 3 = 617123938144 :=
  join_chunk (f := 377) (a := 1) (b := 2) (u := 207680200926) (v := 409443737218) oneChunk377 range378To380

theorem range375To380 : chunk 375 5 = 1038433107544 :=
  join_chunk (f := 375) (a := 2) (b := 3) (u := 421309169400) (v := 617123938144) range375To377 range377To380

theorem range370To380 : chunk 370 10 = 2126720740592 :=
  join_chunk (f := 370) (a := 5) (b := 5) (u := 1088287633048) (v := 1038433107544) range370To375 range375To380

theorem range360To380 : chunk 360 20 = 4456120631440 :=
  join_chunk (f := 360) (a := 10) (b := 10) (u := 2329399890848) (v := 2126720740592) range360To370 range370To380

end ExpandedPlateauSum6970
end Pack_Z6970PlateauChunkedBatch360

end Merged_Bundle6970_4f8f215cdc98af46

-- merged module Bundle6970_1215e0a34d36bb31
section Merged_Bundle6970_1215e0a34d36bb31

section Pack_Z6970PlateauNatRows390

set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem oneChunk390 : chunk 390 1 = 182550494468 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 390 182550494468 (by decide) (by decide +kernel)

theorem oneChunk391 : chunk 391 1 = 180667376418 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 391 180667376418 (by decide) (by decide +kernel)

theorem oneChunk392 : chunk 392 1 = 178789955732 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 392 178789955732 (by decide) (by decide +kernel)

theorem oneChunk393 : chunk 393 1 = 176921259438 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 393 176921259438 (by decide) (by decide +kernel)

theorem oneChunk394 : chunk 394 1 = 175058328942 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 394 175058328942 (by decide) (by decide +kernel)

end ExpandedPlateauSum6970
end Pack_Z6970PlateauNatRows390

section Pack_Z6970PlateauNatRows395

set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem oneChunk395 : chunk 395 1 = 173204197134 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 395 173204197134 (by decide) (by decide +kernel)

theorem oneChunk396 : chunk 396 1 = 171355900314 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 396 171355900314 (by decide) (by decide +kernel)

theorem oneChunk397 : chunk 397 1 = 169516477260 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 397 169516477260 (by decide) (by decide +kernel)

theorem oneChunk398 : chunk 398 1 = 167682959140 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 398 167682959140 (by decide) (by decide +kernel)

theorem oneChunk399 : chunk 399 1 = 165858390646 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 399 165858390646 (by decide) (by decide +kernel)

end ExpandedPlateauSum6970
end Pack_Z6970PlateauNatRows395

section Pack_Z6970PlateauNatRows400

set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem oneChunk400 : chunk 400 1 = 164039797788 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 400 164039797788 (by decide) (by decide +kernel)

theorem oneChunk401 : chunk 401 1 = 162230231198 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 401 162230231198 (by decide) (by decide +kernel)

theorem oneChunk402 : chunk 402 1 = 160426711704 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 402 160426711704 (by decide) (by decide +kernel)

theorem oneChunk403 : chunk 403 1 = 158632295900 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 403 158632295900 (by decide) (by decide +kernel)

theorem oneChunk404 : chunk 404 1 = 156843999408 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 404 156843999408 (by decide) (by decide +kernel)

end ExpandedPlateauSum6970
end Pack_Z6970PlateauNatRows400

section Pack_Z6970PlateauNatRows405

set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem oneChunk405 : chunk 405 1 = 155064884810 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 405 155064884810 (by decide) (by decide +kernel)

theorem oneChunk406 : chunk 406 1 = 153291962498 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 406 153291962498 (by decide) (by decide +kernel)

theorem oneChunk407 : chunk 407 1 = 151528301066 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 407 151528301066 (by decide) (by decide +kernel)

theorem oneChunk408 : chunk 408 1 = 149770905648 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 408 149770905648 (by decide) (by decide +kernel)

theorem oneChunk409 : chunk 409 1 = 148022850878 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 409 148022850878 (by decide) (by decide +kernel)

end ExpandedPlateauSum6970
end Pack_Z6970PlateauNatRows405

section Pack_Z6970PlateauNatRows410

set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem oneChunk410 : chunk 410 1 = 146281136608 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 410 146281136608 (by decide) (by decide +kernel)

theorem oneChunk411 : chunk 411 1 = 144548843536 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 411 144548843536 (by decide) (by decide +kernel)

theorem oneChunk412 : chunk 412 1 = 142822966206 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 412 142822966206 (by decide) (by decide +kernel)

theorem oneChunk413 : chunk 413 1 = 141106591404 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 413 141106591404 (by decide) (by decide +kernel)

theorem oneChunk414 : chunk 414 1 = 139396708344 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 414 139396708344 (by decide) (by decide +kernel)

end ExpandedPlateauSum6970
end Pack_Z6970PlateauNatRows410

section Pack_Z6970PlateauNatRows415

set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem oneChunk415 : chunk 415 1 = 137696409924 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 415 137696409924 (by decide) (by decide +kernel)

theorem oneChunk416 : chunk 416 1 = 136002680002 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 416 136002680002 (by decide) (by decide +kernel)

theorem oneChunk417 : chunk 417 1 = 134318617614 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 417 134318617614 (by decide) (by decide +kernel)

theorem oneChunk418 : chunk 418 1 = 132641201236 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 418 132641201236 (by decide) (by decide +kernel)

theorem oneChunk419 : chunk 419 1 = 130973536068 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 419 130973536068 (by decide) (by decide +kernel)

end ExpandedPlateauSum6970
end Pack_Z6970PlateauNatRows415

section Pack_Z6970PlateauNatRows420

set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem oneChunk420 : chunk 420 1 = 129312595172 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 420 129312595172 (by decide) (by decide +kernel)

theorem oneChunk421 : chunk 421 1 = 127661489934 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 421 127661489934 (by decide) (by decide +kernel)

theorem oneChunk422 : chunk 422 1 = 126017187978 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 422 126017187978 (by decide) (by decide +kernel)

theorem oneChunk423 : chunk 423 1 = 124382806896 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 423 124382806896 (by decide) (by decide +kernel)

theorem oneChunk424 : chunk 424 1 = 122755308852 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 424 122755308852 (by decide) (by decide +kernel)

end ExpandedPlateauSum6970
end Pack_Z6970PlateauNatRows420

section Pack_Z6970PlateauNatRows425

set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem oneChunk425 : chunk 425 1 = 121137817670 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 425 121137817670 (by decide) (by decide +kernel)

theorem oneChunk426 : chunk 426 1 = 119527290028 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 426 119527290028 (by decide) (by decide +kernel)

theorem oneChunk427 : chunk 427 1 = 117926856008 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 427 117926856008 (by decide) (by decide +kernel)

theorem oneChunk428 : chunk 428 1 = 116333466774 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 428 116333466774 (by decide) (by decide +kernel)

theorem oneChunk429 : chunk 429 1 = 114750258692 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 429 114750258692 (by decide) (by decide +kernel)

end ExpandedPlateauSum6970
end Pack_Z6970PlateauNatRows425

section Pack_Z6970PlateauNatRows430

set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem oneChunk430 : chunk 430 1 = 113174177390 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 430 113174177390 (by decide) (by decide +kernel)

theorem oneChunk431 : chunk 431 1 = 111608365542 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 431 111608365542 (by decide) (by decide +kernel)

theorem oneChunk432 : chunk 432 1 = 110049763212 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 432 110049763212 (by decide) (by decide +kernel)

theorem oneChunk433 : chunk 433 1 = 108501519408 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 433 108501519408 (by decide) (by decide +kernel)

theorem oneChunk434 : chunk 434 1 = 106960568608 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 434 106960568608 (by decide) (by decide +kernel)

end ExpandedPlateauSum6970
end Pack_Z6970PlateauNatRows430

section Pack_Z6970PlateauNatRows435

set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem oneChunk435 : chunk 435 1 = 105430066176 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 435 105430066176 (by decide) (by decide +kernel)

theorem oneChunk436 : chunk 436 1 = 103906940980 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 436 103906940980 (by decide) (by decide +kernel)

theorem oneChunk437 : chunk 437 1 = 102394354766 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 437 102394354766 (by decide) (by decide +kernel)

theorem oneChunk438 : chunk 438 1 = 100889230764 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 438 100889230764 (by decide) (by decide +kernel)

theorem oneChunk439 : chunk 439 1 = 99394737130 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 439 99394737130 (by decide) (by decide +kernel)

end ExpandedPlateauSum6970
end Pack_Z6970PlateauNatRows435

section Pack_Z6970PlateauNatRows440

set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem oneChunk440 : chunk 440 1 = 97907791430 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 440 97907791430 (by decide) (by decide +kernel)

theorem oneChunk441 : chunk 441 1 = 96431568254 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 441 96431568254 (by decide) (by decide +kernel)

theorem oneChunk442 : chunk 442 1 = 94962979482 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 442 94962979482 (by decide) (by decide +kernel)

theorem oneChunk443 : chunk 443 1 = 93505206160 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 443 93505206160 (by decide) (by decide +kernel)

theorem oneChunk444 : chunk 444 1 = 92055154456 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 444 92055154456 (by decide) (by decide +kernel)

end ExpandedPlateauSum6970
end Pack_Z6970PlateauNatRows440

section Pack_Z6970PlateauNatRows445

set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem oneChunk445 : chunk 445 1 = 90616011900 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 445 90616011900 (by decide) (by decide +kernel)

theorem oneChunk446 : chunk 446 1 = 89184678924 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 446 89184678924 (by decide) (by decide +kernel)

theorem oneChunk447 : chunk 447 1 = 87764349564 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 447 87764349564 (by decide) (by decide +kernel)

theorem oneChunk448 : chunk 448 1 = 86351918490 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 448 86351918490 (by decide) (by decide +kernel)

theorem oneChunk449 : chunk 449 1 = 84950586272 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 449 84950586272 (by decide) (by decide +kernel)

end ExpandedPlateauSum6970
end Pack_Z6970PlateauNatRows445

section Pack_Z6970PlateauNatRows450

set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem oneChunk450 : chunk 450 1 = 83557241792 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 450 83557241792 (by decide) (by decide +kernel)

theorem oneChunk451 : chunk 451 1 = 82175092180 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 451 82175092180 (by decide) (by decide +kernel)

theorem oneChunk452 : chunk 452 1 = 80801020504 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 452 80801020504 (by decide) (by decide +kernel)

theorem oneChunk453 : chunk 453 1 = 79438240476 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 453 79438240476 (by decide) (by decide +kernel)

theorem oneChunk454 : chunk 454 1 = 78083629330 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 454 78083629330 (by decide) (by decide +kernel)

end ExpandedPlateauSum6970
end Pack_Z6970PlateauNatRows450

section Pack_Z6970PlateauNatRows455

set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem oneChunk455 : chunk 455 1 = 76740407384 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 455 76740407384 (by decide) (by decide +kernel)

theorem oneChunk456 : chunk 456 1 = 75405446010 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 456 75405446010 (by decide) (by decide +kernel)

theorem oneChunk457 : chunk 457 1 = 74081972160 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 457 74081972160 (by decide) (by decide +kernel)

theorem oneChunk458 : chunk 458 1 = 72766851318 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 458 72766851318 (by decide) (by decide +kernel)

theorem oneChunk459 : chunk 459 1 = 71463317094 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 459 71463317094 (by decide) (by decide +kernel)

end ExpandedPlateauSum6970
end Pack_Z6970PlateauNatRows455

section Pack_Z6970PlateauNatRows460

set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem oneChunk460 : chunk 460 1 = 70168229060 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 460 70168229060 (by decide) (by decide +kernel)

theorem oneChunk461 : chunk 461 1 = 68884827510 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 461 68884827510 (by decide) (by decide +kernel)

theorem oneChunk462 : chunk 462 1 = 67609966078 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 462 67609966078 (by decide) (by decide +kernel)

theorem oneChunk463 : chunk 463 1 = 66346891766 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 463 66346891766 (by decide) (by decide +kernel)

theorem oneChunk464 : chunk 464 1 = 65092452248 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 464 65092452248 (by decide) (by decide +kernel)

end ExpandedPlateauSum6970
end Pack_Z6970PlateauNatRows460

section Pack_Z6970PlateauNatRows465

set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem oneChunk465 : chunk 465 1 = 63849901266 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 465 63849901266 (by decide) (by decide +kernel)

theorem oneChunk466 : chunk 466 1 = 62616080518 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 466 62616080518 (by decide) (by decide +kernel)

theorem oneChunk467 : chunk 467 1 = 61394250510 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 467 61394250510 (by decide) (by decide +kernel)

theorem oneChunk468 : chunk 468 1 = 60181246936 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 468 60181246936 (by decide) (by decide +kernel)

theorem oneChunk469 : chunk 469 1 = 58980337096 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 469 58980337096 (by decide) (by decide +kernel)

end ExpandedPlateauSum6970
end Pack_Z6970PlateauNatRows465

section Pack_Z6970PlateauNatRows470

set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem oneChunk470 : chunk 470 1 = 57788350654 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 470 57788350654 (by decide) (by decide +kernel)

theorem oneChunk471 : chunk 471 1 = 56608561726 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 471 56608561726 (by decide) (by decide +kernel)

theorem oneChunk472 : chunk 472 1 = 55437793924 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 472 55437793924 (by decide) (by decide +kernel)

theorem oneChunk473 : chunk 473 1 = 54279328204 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 473 54279328204 (by decide) (by decide +kernel)

theorem oneChunk474 : chunk 474 1 = 53129982100 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 474 53129982100 (by decide) (by decide +kernel)

end ExpandedPlateauSum6970
end Pack_Z6970PlateauNatRows470

section Pack_Z6970PlateauNatRows475

set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem oneChunk475 : chunk 475 1 = 51993043436 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 475 51993043436 (by decide) (by decide +kernel)

theorem oneChunk476 : chunk 476 1 = 50865323640 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 476 50865323640 (by decide) (by decide +kernel)

theorem oneChunk477 : chunk 477 1 = 49750117428 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 477 49750117428 (by decide) (by decide +kernel)

theorem oneChunk478 : chunk 478 1 = 48644230102 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 478 48644230102 (by decide) (by decide +kernel)

theorem oneChunk479 : chunk 479 1 = 47550963292 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 479 47550963292 (by decide) (by decide +kernel)

end ExpandedPlateauSum6970
end Pack_Z6970PlateauNatRows475

section Pack_Z6970PlateauNatRows480

set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem oneChunk480 : chunk 480 1 = 46467116146 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 480 46467116146 (by decide) (by decide +kernel)

theorem oneChunk481 : chunk 481 1 = 45395997238 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 481 45395997238 (by decide) (by decide +kernel)

theorem oneChunk482 : chunk 482 1 = 44334399536 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 482 44334399536 (by decide) (by decide +kernel)

theorem oneChunk483 : chunk 483 1 = 43285638580 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 483 43285638580 (by decide) (by decide +kernel)

theorem oneChunk484 : chunk 484 1 = 42246501136 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 484 42246501136 (by decide) (by decide +kernel)

end ExpandedPlateauSum6970
end Pack_Z6970PlateauNatRows480

section Pack_Z6970PlateauNatRows485

set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem oneChunk485 : chunk 485 1 = 41220309734 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 485 41220309734 (by decide) (by decide +kernel)

theorem oneChunk486 : chunk 486 1 = 40203844912 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 486 40203844912 (by decide) (by decide +kernel)

theorem oneChunk487 : chunk 487 1 = 39200436218 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 487 39200436218 (by decide) (by decide +kernel)

theorem oneChunk488 : chunk 488 1 = 38206857934 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 488 38206857934 (by decide) (by decide +kernel)

theorem oneChunk489 : chunk 489 1 = 37226446650 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 489 37226446650 (by decide) (by decide +kernel)

end ExpandedPlateauSum6970
end Pack_Z6970PlateauNatRows485

section Pack_Z6970PlateauNatRows490

set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem oneChunk490 : chunk 490 1 = 36255970372 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 490 36255970372 (by decide) (by decide +kernel)

theorem oneChunk491 : chunk 491 1 = 35298772754 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 491 35298772754 (by decide) (by decide +kernel)

theorem oneChunk492 : chunk 492 1 = 34351615498 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 492 34351615498 (by decide) (by decide +kernel)

theorem oneChunk493 : chunk 493 1 = 33417849352 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 493 33417849352 (by decide) (by decide +kernel)

theorem oneChunk494 : chunk 494 1 = 32494229688 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 494 32494229688 (by decide) (by decide +kernel)

end ExpandedPlateauSum6970
end Pack_Z6970PlateauNatRows490

section Pack_Z6970PlateauNatRows495

set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem oneChunk495 : chunk 495 1 = 31584114370 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 495 31584114370 (by decide) (by decide +kernel)

theorem oneChunk496 : chunk 496 1 = 30684252418 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 496 30684252418 (by decide) (by decide +kernel)

theorem oneChunk497 : chunk 497 1 = 29798008836 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 497 29798008836 (by decide) (by decide +kernel)

theorem oneChunk498 : chunk 498 1 = 28922126266 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 498 28922126266 (by decide) (by decide +kernel)

theorem oneChunk499 : chunk 499 1 = 28059976880 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 499 28059976880 (by decide) (by decide +kernel)

end ExpandedPlateauSum6970
end Pack_Z6970PlateauNatRows495

end Merged_Bundle6970_1215e0a34d36bb31

-- merged module Bundle6970_ad0f3f708d0db891
section Merged_Bundle6970_ad0f3f708d0db891

section Pack_Z6970PlateauChunkedBatch380

set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem range380To382 : chunk 380 2 = 401600990568 :=
  join_chunk (f := 380) (a := 1) (b := 1) (u := 201777065148) (v := 199823925420) oneChunk380 oneChunk381

theorem range383To385 : chunk 383 2 = 389939510040 :=
  join_chunk (f := 383) (a := 1) (b := 1) (u := 195936743694) (v := 194002766346) oneChunk383 oneChunk384

theorem range382To385 : chunk 382 3 = 587815662280 :=
  join_chunk (f := 382) (a := 1) (b := 2) (u := 197876152240) (v := 389939510040) oneChunk382 range383To385

theorem range380To385 : chunk 380 5 = 989416652848 :=
  join_chunk (f := 380) (a := 2) (b := 3) (u := 401600990568) (v := 587815662280) range380To382 range382To385

theorem range385To387 : chunk 385 2 = 382234402320 :=
  join_chunk (f := 385) (a := 1) (b := 1) (u := 192077224020) (v := 190157178300) oneChunk385 oneChunk386

theorem range388To390 : chunk 388 2 = 370781925408 :=
  join_chunk (f := 388) (a := 1) (b := 1) (u := 186339662012) (v := 184442263396) oneChunk388 oneChunk389

theorem range387To390 : chunk 387 3 = 559027564180 :=
  join_chunk (f := 387) (a := 1) (b := 2) (u := 188245638772) (v := 370781925408) oneChunk387 range388To390

theorem range385To390 : chunk 385 5 = 941261966500 :=
  join_chunk (f := 385) (a := 2) (b := 3) (u := 382234402320) (v := 559027564180) range385To387 range387To390

theorem range380To390 : chunk 380 10 = 1930678619348 :=
  join_chunk (f := 380) (a := 5) (b := 5) (u := 989416652848) (v := 941261966500) range380To385 range385To390

theorem range390To392 : chunk 390 2 = 363217870886 :=
  join_chunk (f := 390) (a := 1) (b := 1) (u := 182550494468) (v := 180667376418) oneChunk390 oneChunk391

theorem range393To395 : chunk 393 2 = 351979588380 :=
  join_chunk (f := 393) (a := 1) (b := 1) (u := 176921259438) (v := 175058328942) oneChunk393 oneChunk394

theorem range392To395 : chunk 392 3 = 530769544112 :=
  join_chunk (f := 392) (a := 1) (b := 2) (u := 178789955732) (v := 351979588380) oneChunk392 range393To395

theorem range390To395 : chunk 390 5 = 893987414998 :=
  join_chunk (f := 390) (a := 2) (b := 3) (u := 363217870886) (v := 530769544112) range390To392 range392To395

theorem range395To397 : chunk 395 2 = 344560097448 :=
  join_chunk (f := 395) (a := 1) (b := 1) (u := 173204197134) (v := 171355900314) oneChunk395 oneChunk396

theorem range398To400 : chunk 398 2 = 333541349786 :=
  join_chunk (f := 398) (a := 1) (b := 1) (u := 167682959140) (v := 165858390646) oneChunk398 oneChunk399

theorem range397To400 : chunk 397 3 = 503057827046 :=
  join_chunk (f := 397) (a := 1) (b := 2) (u := 169516477260) (v := 333541349786) oneChunk397 range398To400

theorem range395To400 : chunk 395 5 = 847617924494 :=
  join_chunk (f := 395) (a := 2) (b := 3) (u := 344560097448) (v := 503057827046) range395To397 range397To400

theorem range390To400 : chunk 390 10 = 1741605339492 :=
  join_chunk (f := 390) (a := 5) (b := 5) (u := 893987414998) (v := 847617924494) range390To395 range395To400

theorem range380To400 : chunk 380 20 = 3672283958840 :=
  join_chunk (f := 380) (a := 10) (b := 10) (u := 1930678619348) (v := 1741605339492) range380To390 range390To400

end ExpandedPlateauSum6970
end Pack_Z6970PlateauChunkedBatch380

section Pack_Z6970PlateauChunkedBatch400

set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem range400To402 : chunk 400 2 = 326270028986 :=
  join_chunk (f := 400) (a := 1) (b := 1) (u := 164039797788) (v := 162230231198) oneChunk400 oneChunk401

theorem range403To405 : chunk 403 2 = 315476295308 :=
  join_chunk (f := 403) (a := 1) (b := 1) (u := 158632295900) (v := 156843999408) oneChunk403 oneChunk404

theorem range402To405 : chunk 402 3 = 475903007012 :=
  join_chunk (f := 402) (a := 1) (b := 2) (u := 160426711704) (v := 315476295308) oneChunk402 range403To405

theorem range400To405 : chunk 400 5 = 802173035998 :=
  join_chunk (f := 400) (a := 2) (b := 3) (u := 326270028986) (v := 475903007012) range400To402 range402To405

theorem range405To407 : chunk 405 2 = 308356847308 :=
  join_chunk (f := 405) (a := 1) (b := 1) (u := 155064884810) (v := 153291962498) oneChunk405 oneChunk406

theorem range408To410 : chunk 408 2 = 297793756526 :=
  join_chunk (f := 408) (a := 1) (b := 1) (u := 149770905648) (v := 148022850878) oneChunk408 oneChunk409

theorem range407To410 : chunk 407 3 = 449322057592 :=
  join_chunk (f := 407) (a := 1) (b := 2) (u := 151528301066) (v := 297793756526) oneChunk407 range408To410

theorem range405To410 : chunk 405 5 = 757678904900 :=
  join_chunk (f := 405) (a := 2) (b := 3) (u := 308356847308) (v := 449322057592) range405To407 range407To410

theorem range400To410 : chunk 400 10 = 1559851940898 :=
  join_chunk (f := 400) (a := 5) (b := 5) (u := 802173035998) (v := 757678904900) range400To405 range405To410

theorem range410To412 : chunk 410 2 = 290829980144 :=
  join_chunk (f := 410) (a := 1) (b := 1) (u := 146281136608) (v := 144548843536) oneChunk410 oneChunk411

theorem range413To415 : chunk 413 2 = 280503299748 :=
  join_chunk (f := 413) (a := 1) (b := 1) (u := 141106591404) (v := 139396708344) oneChunk413 oneChunk414

theorem range412To415 : chunk 412 3 = 423326265954 :=
  join_chunk (f := 412) (a := 1) (b := 2) (u := 142822966206) (v := 280503299748) oneChunk412 range413To415

theorem range410To415 : chunk 410 5 = 714156246098 :=
  join_chunk (f := 410) (a := 2) (b := 3) (u := 290829980144) (v := 423326265954) range410To412 range412To415

theorem range415To417 : chunk 415 2 = 273699089926 :=
  join_chunk (f := 415) (a := 1) (b := 1) (u := 137696409924) (v := 136002680002) oneChunk415 oneChunk416

theorem range418To420 : chunk 418 2 = 263614737304 :=
  join_chunk (f := 418) (a := 1) (b := 1) (u := 132641201236) (v := 130973536068) oneChunk418 oneChunk419

theorem range417To420 : chunk 417 3 = 397933354918 :=
  join_chunk (f := 417) (a := 1) (b := 2) (u := 134318617614) (v := 263614737304) oneChunk417 range418To420

theorem range415To420 : chunk 415 5 = 671632444844 :=
  join_chunk (f := 415) (a := 2) (b := 3) (u := 273699089926) (v := 397933354918) range415To417 range417To420

theorem range410To420 : chunk 410 10 = 1385788690942 :=
  join_chunk (f := 410) (a := 5) (b := 5) (u := 714156246098) (v := 671632444844) range410To415 range415To420

theorem range400To420 : chunk 400 20 = 2945640631840 :=
  join_chunk (f := 400) (a := 10) (b := 10) (u := 1559851940898) (v := 1385788690942) range400To410 range410To420

end ExpandedPlateauSum6970
end Pack_Z6970PlateauChunkedBatch400

section Pack_Z6970PlateauChunkedBatch420

set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem range420To422 : chunk 420 2 = 256974085106 :=
  join_chunk (f := 420) (a := 1) (b := 1) (u := 129312595172) (v := 127661489934) oneChunk420 oneChunk421

theorem range423To425 : chunk 423 2 = 247138115748 :=
  join_chunk (f := 423) (a := 1) (b := 1) (u := 124382806896) (v := 122755308852) oneChunk423 oneChunk424

theorem range422To425 : chunk 422 3 = 373155303726 :=
  join_chunk (f := 422) (a := 1) (b := 2) (u := 126017187978) (v := 247138115748) oneChunk422 range423To425

theorem range420To425 : chunk 420 5 = 630129388832 :=
  join_chunk (f := 420) (a := 2) (b := 3) (u := 256974085106) (v := 373155303726) range420To422 range422To425

theorem range425To427 : chunk 425 2 = 240665107698 :=
  join_chunk (f := 425) (a := 1) (b := 1) (u := 121137817670) (v := 119527290028) oneChunk425 oneChunk426

theorem range428To430 : chunk 428 2 = 231083725466 :=
  join_chunk (f := 428) (a := 1) (b := 1) (u := 116333466774) (v := 114750258692) oneChunk428 oneChunk429

theorem range427To430 : chunk 427 3 = 349010581474 :=
  join_chunk (f := 427) (a := 1) (b := 2) (u := 117926856008) (v := 231083725466) oneChunk427 range428To430

theorem range425To430 : chunk 425 5 = 589675689172 :=
  join_chunk (f := 425) (a := 2) (b := 3) (u := 240665107698) (v := 349010581474) range425To427 range427To430

theorem range420To430 : chunk 420 10 = 1219805078004 :=
  join_chunk (f := 420) (a := 5) (b := 5) (u := 630129388832) (v := 589675689172) range420To425 range425To430

theorem range430To432 : chunk 430 2 = 224782542932 :=
  join_chunk (f := 430) (a := 1) (b := 1) (u := 113174177390) (v := 111608365542) oneChunk430 oneChunk431

theorem range433To435 : chunk 433 2 = 215462088016 :=
  join_chunk (f := 433) (a := 1) (b := 1) (u := 108501519408) (v := 106960568608) oneChunk433 oneChunk434

theorem range432To435 : chunk 432 3 = 325511851228 :=
  join_chunk (f := 432) (a := 1) (b := 2) (u := 110049763212) (v := 215462088016) oneChunk432 range433To435

theorem range430To435 : chunk 430 5 = 550294394160 :=
  join_chunk (f := 430) (a := 2) (b := 3) (u := 224782542932) (v := 325511851228) range430To432 range432To435

theorem range435To437 : chunk 435 2 = 209337007156 :=
  join_chunk (f := 435) (a := 1) (b := 1) (u := 105430066176) (v := 103906940980) oneChunk435 oneChunk436

theorem range438To440 : chunk 438 2 = 200283967894 :=
  join_chunk (f := 438) (a := 1) (b := 1) (u := 100889230764) (v := 99394737130) oneChunk438 oneChunk439

theorem range437To440 : chunk 437 3 = 302678322660 :=
  join_chunk (f := 437) (a := 1) (b := 2) (u := 102394354766) (v := 200283967894) oneChunk437 range438To440

theorem range435To440 : chunk 435 5 = 512015329816 :=
  join_chunk (f := 435) (a := 2) (b := 3) (u := 209337007156) (v := 302678322660) range435To437 range437To440

theorem range430To440 : chunk 430 10 = 1062309723976 :=
  join_chunk (f := 430) (a := 5) (b := 5) (u := 550294394160) (v := 512015329816) range430To435 range435To440

theorem range420To440 : chunk 420 20 = 2282114801980 :=
  join_chunk (f := 420) (a := 10) (b := 10) (u := 1219805078004) (v := 1062309723976) range420To430 range430To440

end ExpandedPlateauSum6970
end Pack_Z6970PlateauChunkedBatch420

section Pack_Z6970PlateauChunkedBatch440

set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem range440To442 : chunk 440 2 = 194339359684 :=
  join_chunk (f := 440) (a := 1) (b := 1) (u := 97907791430) (v := 96431568254) oneChunk440 oneChunk441

theorem range443To445 : chunk 443 2 = 185560360616 :=
  join_chunk (f := 443) (a := 1) (b := 1) (u := 93505206160) (v := 92055154456) oneChunk443 oneChunk444

theorem range442To445 : chunk 442 3 = 280523340098 :=
  join_chunk (f := 442) (a := 1) (b := 2) (u := 94962979482) (v := 185560360616) oneChunk442 range443To445

theorem range440To445 : chunk 440 5 = 474862699782 :=
  join_chunk (f := 440) (a := 2) (b := 3) (u := 194339359684) (v := 280523340098) range440To442 range442To445

theorem range445To447 : chunk 445 2 = 179800690824 :=
  join_chunk (f := 445) (a := 1) (b := 1) (u := 90616011900) (v := 89184678924) oneChunk445 oneChunk446

theorem range448To450 : chunk 448 2 = 171302504762 :=
  join_chunk (f := 448) (a := 1) (b := 1) (u := 86351918490) (v := 84950586272) oneChunk448 oneChunk449

theorem range447To450 : chunk 447 3 = 259066854326 :=
  join_chunk (f := 447) (a := 1) (b := 2) (u := 87764349564) (v := 171302504762) oneChunk447 range448To450

theorem range445To450 : chunk 445 5 = 438867545150 :=
  join_chunk (f := 445) (a := 2) (b := 3) (u := 179800690824) (v := 259066854326) range445To447 range447To450

theorem range440To450 : chunk 440 10 = 913730244932 :=
  join_chunk (f := 440) (a := 5) (b := 5) (u := 474862699782) (v := 438867545150) range440To445 range445To450

theorem range450To452 : chunk 450 2 = 165732333972 :=
  join_chunk (f := 450) (a := 1) (b := 1) (u := 83557241792) (v := 82175092180) oneChunk450 oneChunk451

theorem range453To455 : chunk 453 2 = 157521869806 :=
  join_chunk (f := 453) (a := 1) (b := 1) (u := 79438240476) (v := 78083629330) oneChunk453 oneChunk454

theorem range452To455 : chunk 452 3 = 238322890310 :=
  join_chunk (f := 452) (a := 1) (b := 2) (u := 80801020504) (v := 157521869806) oneChunk452 range453To455

theorem range450To455 : chunk 450 5 = 404055224282 :=
  join_chunk (f := 450) (a := 2) (b := 3) (u := 165732333972) (v := 238322890310) range450To452 range452To455

theorem range455To457 : chunk 455 2 = 152145853394 :=
  join_chunk (f := 455) (a := 1) (b := 1) (u := 76740407384) (v := 75405446010) oneChunk455 oneChunk456

theorem range458To460 : chunk 458 2 = 144230168412 :=
  join_chunk (f := 458) (a := 1) (b := 1) (u := 72766851318) (v := 71463317094) oneChunk458 oneChunk459

theorem range457To460 : chunk 457 3 = 218312140572 :=
  join_chunk (f := 457) (a := 1) (b := 2) (u := 74081972160) (v := 144230168412) oneChunk457 range458To460

theorem range455To460 : chunk 455 5 = 370457993966 :=
  join_chunk (f := 455) (a := 2) (b := 3) (u := 152145853394) (v := 218312140572) range455To457 range457To460

theorem range450To460 : chunk 450 10 = 774513218248 :=
  join_chunk (f := 450) (a := 5) (b := 5) (u := 404055224282) (v := 370457993966) range450To455 range455To460

theorem range440To460 : chunk 440 20 = 1688243463180 :=
  join_chunk (f := 440) (a := 10) (b := 10) (u := 913730244932) (v := 774513218248) range440To450 range450To460

end ExpandedPlateauSum6970
end Pack_Z6970PlateauChunkedBatch440

section Pack_Z6970PlateauChunkedBatch460

set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem range460To462 : chunk 460 2 = 139053056570 :=
  join_chunk (f := 460) (a := 1) (b := 1) (u := 70168229060) (v := 68884827510) oneChunk460 oneChunk461

theorem range463To465 : chunk 463 2 = 131439344014 :=
  join_chunk (f := 463) (a := 1) (b := 1) (u := 66346891766) (v := 65092452248) oneChunk463 oneChunk464

theorem range462To465 : chunk 462 3 = 199049310092 :=
  join_chunk (f := 462) (a := 1) (b := 2) (u := 67609966078) (v := 131439344014) oneChunk462 range463To465

theorem range460To465 : chunk 460 5 = 338102366662 :=
  join_chunk (f := 460) (a := 2) (b := 3) (u := 139053056570) (v := 199049310092) range460To462 range462To465

theorem range465To467 : chunk 465 2 = 126465981784 :=
  join_chunk (f := 465) (a := 1) (b := 1) (u := 63849901266) (v := 62616080518) oneChunk465 oneChunk466

theorem range468To470 : chunk 468 2 = 119161584032 :=
  join_chunk (f := 468) (a := 1) (b := 1) (u := 60181246936) (v := 58980337096) oneChunk468 oneChunk469

theorem range467To470 : chunk 467 3 = 180555834542 :=
  join_chunk (f := 467) (a := 1) (b := 2) (u := 61394250510) (v := 119161584032) oneChunk467 range468To470

theorem range465To470 : chunk 465 5 = 307021816326 :=
  join_chunk (f := 465) (a := 2) (b := 3) (u := 126465981784) (v := 180555834542) range465To467 range467To470

theorem range460To470 : chunk 460 10 = 645124182988 :=
  join_chunk (f := 460) (a := 5) (b := 5) (u := 338102366662) (v := 307021816326) range460To465 range465To470

theorem range470To472 : chunk 470 2 = 114396912380 :=
  join_chunk (f := 470) (a := 1) (b := 1) (u := 57788350654) (v := 56608561726) oneChunk470 oneChunk471

theorem range473To475 : chunk 473 2 = 107409310304 :=
  join_chunk (f := 473) (a := 1) (b := 1) (u := 54279328204) (v := 53129982100) oneChunk473 oneChunk474

theorem range472To475 : chunk 472 3 = 162847104228 :=
  join_chunk (f := 472) (a := 1) (b := 2) (u := 55437793924) (v := 107409310304) oneChunk472 range473To475

theorem range470To475 : chunk 470 5 = 277244016608 :=
  join_chunk (f := 470) (a := 2) (b := 3) (u := 114396912380) (v := 162847104228) range470To472 range472To475

theorem range475To477 : chunk 475 2 = 102858367076 :=
  join_chunk (f := 475) (a := 1) (b := 1) (u := 51993043436) (v := 50865323640) oneChunk475 oneChunk476

theorem range478To480 : chunk 478 2 = 96195193394 :=
  join_chunk (f := 478) (a := 1) (b := 1) (u := 48644230102) (v := 47550963292) oneChunk478 oneChunk479

theorem range477To480 : chunk 477 3 = 145945310822 :=
  join_chunk (f := 477) (a := 1) (b := 2) (u := 49750117428) (v := 96195193394) oneChunk477 range478To480

theorem range475To480 : chunk 475 5 = 248803677898 :=
  join_chunk (f := 475) (a := 2) (b := 3) (u := 102858367076) (v := 145945310822) range475To477 range477To480

theorem range470To480 : chunk 470 10 = 526047694506 :=
  join_chunk (f := 470) (a := 5) (b := 5) (u := 277244016608) (v := 248803677898) range470To475 range475To480

theorem range460To480 : chunk 460 20 = 1171171877494 :=
  join_chunk (f := 460) (a := 10) (b := 10) (u := 645124182988) (v := 526047694506) range460To470 range470To480

end ExpandedPlateauSum6970
end Pack_Z6970PlateauChunkedBatch460

section Pack_Z6970PlateauChunkedBatch480

set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem range480To482 : chunk 480 2 = 91863113384 :=
  join_chunk (f := 480) (a := 1) (b := 1) (u := 46467116146) (v := 45395997238) oneChunk480 oneChunk481

theorem range483To485 : chunk 483 2 = 85532139716 :=
  join_chunk (f := 483) (a := 1) (b := 1) (u := 43285638580) (v := 42246501136) oneChunk483 oneChunk484

theorem range482To485 : chunk 482 3 = 129866539252 :=
  join_chunk (f := 482) (a := 1) (b := 2) (u := 44334399536) (v := 85532139716) oneChunk482 range483To485

theorem range480To485 : chunk 480 5 = 221729652636 :=
  join_chunk (f := 480) (a := 2) (b := 3) (u := 91863113384) (v := 129866539252) range480To482 range482To485

theorem range485To487 : chunk 485 2 = 81424154646 :=
  join_chunk (f := 485) (a := 1) (b := 1) (u := 41220309734) (v := 40203844912) oneChunk485 oneChunk486

theorem range488To490 : chunk 488 2 = 75433304584 :=
  join_chunk (f := 488) (a := 1) (b := 1) (u := 38206857934) (v := 37226446650) oneChunk488 oneChunk489

theorem range487To490 : chunk 487 3 = 114633740802 :=
  join_chunk (f := 487) (a := 1) (b := 2) (u := 39200436218) (v := 75433304584) oneChunk487 range488To490

theorem range485To490 : chunk 485 5 = 196057895448 :=
  join_chunk (f := 485) (a := 2) (b := 3) (u := 81424154646) (v := 114633740802) range485To487 range487To490

theorem range480To490 : chunk 480 10 = 417787548084 :=
  join_chunk (f := 480) (a := 5) (b := 5) (u := 221729652636) (v := 196057895448) range480To485 range485To490

theorem range490To492 : chunk 490 2 = 71554743126 :=
  join_chunk (f := 490) (a := 1) (b := 1) (u := 36255970372) (v := 35298772754) oneChunk490 oneChunk491

theorem range493To495 : chunk 493 2 = 65912079040 :=
  join_chunk (f := 493) (a := 1) (b := 1) (u := 33417849352) (v := 32494229688) oneChunk493 oneChunk494

theorem range492To495 : chunk 492 3 = 100263694538 :=
  join_chunk (f := 492) (a := 1) (b := 2) (u := 34351615498) (v := 65912079040) oneChunk492 range493To495

theorem range490To495 : chunk 490 5 = 171818437664 :=
  join_chunk (f := 490) (a := 2) (b := 3) (u := 71554743126) (v := 100263694538) range490To492 range492To495

theorem range495To497 : chunk 495 2 = 62268366788 :=
  join_chunk (f := 495) (a := 1) (b := 1) (u := 31584114370) (v := 30684252418) oneChunk495 oneChunk496

theorem range498To500 : chunk 498 2 = 56982103146 :=
  join_chunk (f := 498) (a := 1) (b := 1) (u := 28922126266) (v := 28059976880) oneChunk498 oneChunk499

theorem range497To500 : chunk 497 3 = 86780111982 :=
  join_chunk (f := 497) (a := 1) (b := 2) (u := 29798008836) (v := 56982103146) oneChunk497 range498To500

theorem range495To500 : chunk 495 5 = 149048478770 :=
  join_chunk (f := 495) (a := 2) (b := 3) (u := 62268366788) (v := 86780111982) range495To497 range497To500

theorem range490To500 : chunk 490 10 = 320866916434 :=
  join_chunk (f := 490) (a := 5) (b := 5) (u := 171818437664) (v := 149048478770) range490To495 range495To500

theorem range480To500 : chunk 480 20 = 738654464518 :=
  join_chunk (f := 480) (a := 10) (b := 10) (u := 417787548084) (v := 320866916434) range480To490 range490To500

end ExpandedPlateauSum6970
end Pack_Z6970PlateauChunkedBatch480

end Merged_Bundle6970_ad0f3f708d0db891

-- merged module Z6970PlateauPriceRow500
section Merged_Z6970PlateauPriceRow500
set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000
namespace ExpandedPlateauSum6970
theorem priceRow500 : row 500 = 27208296914 := by decide +kernel
end ExpandedPlateauSum6970

end Merged_Z6970PlateauPriceRow500

-- merged module Z6970PlateauLast
section Merged_Z6970PlateauLast

set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem oneChunk500 : chunk 500 1 = 27208296914 := (chunk_one 500).trans priceRow500

end ExpandedPlateauSum6970

end Merged_Z6970PlateauLast

-- merged module Z6970PlateauChunkedBatch500
section Merged_Z6970PlateauChunkedBatch500

set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970


end ExpandedPlateauSum6970

end Merged_Z6970PlateauChunkedBatch500

end

-- merged module: Z6970PlateauChunkedBatch160
section
section ZMerged_Bundle6970_885d50e662cbb4eb
section Pack_Z6970PlateauNatRows060

set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem oneChunk60 : chunk 60 1 = 1079285219688 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 60 1079285219688 (by decide) (by decide +kernel)

theorem oneChunk61 : chunk 61 1 = 1075805605730 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 61 1075805605730 (by decide) (by decide +kernel)

theorem oneChunk62 : chunk 62 1 = 1072330653496 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 62 1072330653496 (by decide) (by decide +kernel)

theorem oneChunk63 : chunk 63 1 = 1068862772176 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 63 1068862772176 (by decide) (by decide +kernel)

theorem oneChunk64 : chunk 64 1 = 1065399510382 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 64 1065399510382 (by decide) (by decide +kernel)

end ExpandedPlateauSum6970
end Pack_Z6970PlateauNatRows060

section Pack_Z6970PlateauNatRows065

set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem oneChunk65 : chunk 65 1 = 1061943278530 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 65 1061943278530 (by decide) (by decide +kernel)

theorem oneChunk66 : chunk 66 1 = 1058491623740 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 66 1058491623740 (by decide) (by decide +kernel)

theorem oneChunk67 : chunk 67 1 = 1055046957678 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 67 1055046957678 (by decide) (by decide +kernel)

theorem oneChunk68 : chunk 68 1 = 1051606825944 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 68 1051606825944 (by decide) (by decide +kernel)

theorem oneChunk69 : chunk 69 1 = 1048173641482 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 69 1048173641482 (by decide) (by decide +kernel)

end ExpandedPlateauSum6970
end Pack_Z6970PlateauNatRows065

section Pack_Z6970PlateauNatRows070

set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem oneChunk70 : chunk 70 1 = 1044744948348 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 70 1044744948348 (by decide) (by decide +kernel)

theorem oneChunk71 : chunk 71 1 = 1041323160788 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 71 1041323160788 (by decide) (by decide +kernel)

theorem oneChunk72 : chunk 72 1 = 1037905821288 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 72 1037905821288 (by decide) (by decide +kernel)

theorem oneChunk73 : chunk 73 1 = 1034495345420 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 73 1034495345420 (by decide) (by decide +kernel)

theorem oneChunk74 : chunk 74 1 = 1031089274078 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 74 1031089274078 (by decide) (by decide +kernel)

end ExpandedPlateauSum6970
end Pack_Z6970PlateauNatRows070

section Pack_Z6970PlateauNatRows075

set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem oneChunk75 : chunk 75 1 = 1027690024184 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 75 1027690024184 (by decide) (by decide +kernel)

theorem oneChunk76 : chunk 76 1 = 1024295135014 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 76 1024295135014 (by decide) (by decide +kernel)

theorem oneChunk77 : chunk 77 1 = 1020907024866 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 77 1020907024866 (by decide) (by decide +kernel)

theorem oneChunk78 : chunk 78 1 = 1017523231372 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 78 1017523231372 (by decide) (by decide +kernel)

theorem oneChunk79 : chunk 79 1 = 1014146174232 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 79 1014146174232 (by decide) (by decide +kernel)

end ExpandedPlateauSum6970
end Pack_Z6970PlateauNatRows075

section Pack_Z6970PlateauNatRows080

set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem oneChunk80 : chunk 80 1 = 1010773389408 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 80 1010773389408 (by decide) (by decide +kernel)

theorem oneChunk81 : chunk 81 1 = 1007407298028 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 81 1007407298028 (by decide) (by decide +kernel)

theorem oneChunk82 : chunk 82 1 = 1004045434360 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 82 1004045434360 (by decide) (by decide +kernel)

theorem oneChunk83 : chunk 83 1 = 1000690220982 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 83 1000690220982 (by decide) (by decide +kernel)

theorem oneChunk84 : chunk 84 1 = 997339190444 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 84 997339190444 (by decide) (by decide +kernel)

end ExpandedPlateauSum6970
end Pack_Z6970PlateauNatRows080

section Pack_Z6970PlateauNatRows085

set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem oneChunk85 : chunk 85 1 = 993994766800 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 85 993994766800 (by decide) (by decide +kernel)

theorem oneChunk86 : chunk 86 1 = 990654480858 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 86 990654480858 (by decide) (by decide +kernel)

theorem oneChunk87 : chunk 87 1 = 987320758172 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 87 987320758172 (by decide) (by decide +kernel)

theorem oneChunk88 : chunk 88 1 = 983991127780 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 88 983991127780 (by decide) (by decide +kernel)

theorem oneChunk89 : chunk 89 1 = 980668016764 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 89 980668016764 (by decide) (by decide +kernel)

end ExpandedPlateauSum6970
end Pack_Z6970PlateauNatRows085

end ZMerged_Bundle6970_885d50e662cbb4eb

section ZMerged_Z6970PlateauChunkedBatch160
set_option Elab.async true

-- merged module Bundle6970_dbcfe41a7c5dbb59
section Merged_Bundle6970_dbcfe41a7c5dbb59

section Pack_Z6970PlateauChunkedBatch040

set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem range40To42 : chunk 40 2 = 2296708748130 :=
  join_chunk (f := 40) (a := 1) (b := 1) (u := 1150155075318) (v := 1146553672812) oneChunk40 oneChunk41

theorem range43To45 : chunk 43 2 = 2275153109440 :=
  join_chunk (f := 43) (a := 1) (b := 1) (u := 1139368473090) (v := 1135784636350) oneChunk43 oneChunk44

theorem range42To45 : chunk 42 3 = 3418110448742 :=
  join_chunk (f := 42) (a := 1) (b := 2) (u := 1142957339302) (v := 2275153109440) oneChunk42 range43To45

theorem range40To45 : chunk 40 5 = 5714819196872 :=
  join_chunk (f := 40) (a := 2) (b := 3) (u := 2296708748130) (v := 3418110448742) range40To42 range42To45

theorem range45To47 : chunk 45 2 = 2260845038412 :=
  join_chunk (f := 45) (a := 1) (b := 1) (u := 1132208228360) (v := 1128636810052) oneChunk45 oneChunk46

theorem range48To50 : chunk 48 2 = 2239475678158 :=
  join_chunk (f := 48) (a := 1) (b := 1) (u := 1121513702978) (v := 1117961975180) oneChunk48 oneChunk49

theorem range47To50 : chunk 47 3 = 3364548459862 :=
  join_chunk (f := 47) (a := 1) (b := 2) (u := 1125072781704) (v := 2239475678158) oneChunk47 range48To50

theorem range45To50 : chunk 45 5 = 5625393498274 :=
  join_chunk (f := 45) (a := 2) (b := 3) (u := 2260845038412) (v := 3364548459862) range45To47 range47To50

theorem range40To50 : chunk 40 10 = 11340212695146 :=
  join_chunk (f := 40) (a := 5) (b := 5) (u := 5714819196872) (v := 5625393498274) range40To45 range45To50

theorem range50To52 : chunk 50 2 = 2225290806508 :=
  join_chunk (f := 50) (a := 1) (b := 1) (u := 1114415156678) (v := 1110875649830) oneChunk50 oneChunk51

theorem range53To55 : chunk 53 2 = 2204104753180 :=
  join_chunk (f := 53) (a := 1) (b := 1) (u := 1103813645674) (v := 1100291107506) oneChunk53 oneChunk54

theorem range52To55 : chunk 52 3 = 3311445764864 :=
  join_chunk (f := 52) (a := 1) (b := 2) (u := 1107341011684) (v := 2204104753180) oneChunk52 range53To55

theorem range50To55 : chunk 50 5 = 5536736571372 :=
  join_chunk (f := 50) (a := 2) (b := 3) (u := 2225290806508) (v := 3311445764864) range50To52 range52To55

theorem range55To57 : chunk 55 2 = 2190041084350 :=
  join_chunk (f := 55) (a := 1) (b := 1) (u := 1096775801714) (v := 1093265282636) oneChunk55 oneChunk56

theorem range58To60 : chunk 58 2 = 2169035319836 :=
  join_chunk (f := 58) (a := 1) (b := 1) (u := 1086263374546) (v := 1082771945290) oneChunk58 oneChunk59

theorem range57To60 : chunk 57 3 = 3258797275768 :=
  join_chunk (f := 57) (a := 1) (b := 2) (u := 1089761955932) (v := 2169035319836) oneChunk57 range58To60

theorem range55To60 : chunk 55 5 = 5448838360118 :=
  join_chunk (f := 55) (a := 2) (b := 3) (u := 2190041084350) (v := 3258797275768) range55To57 range57To60

theorem range50To60 : chunk 50 10 = 10985574931490 :=
  join_chunk (f := 50) (a := 5) (b := 5) (u := 5536736571372) (v := 5448838360118) range50To55 range55To60

theorem range40To60 : chunk 40 20 = 22325787626636 :=
  join_chunk (f := 40) (a := 10) (b := 10) (u := 11340212695146) (v := 10985574931490) range40To50 range50To60

end ExpandedPlateauSum6970
end Pack_Z6970PlateauChunkedBatch040

section Pack_Z6970PlateauChunkedBatch060

set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem range60To62 : chunk 60 2 = 2155090825418 :=
  join_chunk (f := 60) (a := 1) (b := 1) (u := 1079285219688) (v := 1075805605730) oneChunk60 oneChunk61

theorem range63To65 : chunk 63 2 = 2134262282558 :=
  join_chunk (f := 63) (a := 1) (b := 1) (u := 1068862772176) (v := 1065399510382) oneChunk63 oneChunk64

theorem range62To65 : chunk 62 3 = 3206592936054 :=
  join_chunk (f := 62) (a := 1) (b := 2) (u := 1072330653496) (v := 2134262282558) oneChunk62 range63To65

theorem range60To65 : chunk 60 5 = 5361683761472 :=
  join_chunk (f := 60) (a := 2) (b := 3) (u := 2155090825418) (v := 3206592936054) range60To62 range62To65

theorem range65To67 : chunk 65 2 = 2120434902270 :=
  join_chunk (f := 65) (a := 1) (b := 1) (u := 1061943278530) (v := 1058491623740) oneChunk65 oneChunk66

theorem range68To70 : chunk 68 2 = 2099780467426 :=
  join_chunk (f := 68) (a := 1) (b := 1) (u := 1051606825944) (v := 1048173641482) oneChunk68 oneChunk69

theorem range67To70 : chunk 67 3 = 3154827425104 :=
  join_chunk (f := 67) (a := 1) (b := 2) (u := 1055046957678) (v := 2099780467426) oneChunk67 range68To70

theorem range65To70 : chunk 65 5 = 5275262327374 :=
  join_chunk (f := 65) (a := 2) (b := 3) (u := 2120434902270) (v := 3154827425104) range65To67 range67To70

theorem range60To70 : chunk 60 10 = 10636946088846 :=
  join_chunk (f := 60) (a := 5) (b := 5) (u := 5361683761472) (v := 5275262327374) range60To65 range65To70

theorem range70To72 : chunk 70 2 = 2086068109136 :=
  join_chunk (f := 70) (a := 1) (b := 1) (u := 1044744948348) (v := 1041323160788) oneChunk70 oneChunk71

theorem range73To75 : chunk 73 2 = 2065584619498 :=
  join_chunk (f := 73) (a := 1) (b := 1) (u := 1034495345420) (v := 1031089274078) oneChunk73 oneChunk74

theorem range72To75 : chunk 72 3 = 3103490440786 :=
  join_chunk (f := 72) (a := 1) (b := 2) (u := 1037905821288) (v := 2065584619498) oneChunk72 range73To75

theorem range70To75 : chunk 70 5 = 5189558549922 :=
  join_chunk (f := 70) (a := 2) (b := 3) (u := 2086068109136) (v := 3103490440786) range70To72 range72To75

theorem range75To77 : chunk 75 2 = 2051985159198 :=
  join_chunk (f := 75) (a := 1) (b := 1) (u := 1027690024184) (v := 1024295135014) oneChunk75 oneChunk76

theorem range78To80 : chunk 78 2 = 2031669405604 :=
  join_chunk (f := 78) (a := 1) (b := 1) (u := 1017523231372) (v := 1014146174232) oneChunk78 oneChunk79

theorem range77To80 : chunk 77 3 = 3052576430470 :=
  join_chunk (f := 77) (a := 1) (b := 2) (u := 1020907024866) (v := 2031669405604) oneChunk77 range78To80

theorem range75To80 : chunk 75 5 = 5104561589668 :=
  join_chunk (f := 75) (a := 2) (b := 3) (u := 2051985159198) (v := 3052576430470) range75To77 range77To80

theorem range70To80 : chunk 70 10 = 10294120139590 :=
  join_chunk (f := 70) (a := 5) (b := 5) (u := 5189558549922) (v := 5104561589668) range70To75 range75To80

theorem range60To80 : chunk 60 20 = 20931066228436 :=
  join_chunk (f := 60) (a := 10) (b := 10) (u := 10636946088846) (v := 10294120139590) range60To70 range70To80

end ExpandedPlateauSum6970
end Pack_Z6970PlateauChunkedBatch060

end Merged_Bundle6970_dbcfe41a7c5dbb59

-- merged module Bundle6970_62eb21ad8feecd27
section Merged_Bundle6970_62eb21ad8feecd27

section Pack_Z6970PlateauNatRows090

set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem oneChunk90 : chunk 90 1 = 977348952368 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 90 977348952368 (by decide) (by decide +kernel)

theorem oneChunk91 : chunk 91 1 = 974036363248 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 91 974036363248 (by decide) (by decide +kernel)

theorem oneChunk92 : chunk 92 1 = 970727775022 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 92 970727775022 (by decide) (by decide +kernel)

theorem oneChunk93 : chunk 93 1 = 967425618348 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 93 967425618348 (by decide) (by decide +kernel)

theorem oneChunk94 : chunk 94 1 = 964127417512 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 94 964127417512 (by decide) (by decide +kernel)

end ExpandedPlateauSum6970
end Pack_Z6970PlateauNatRows090

section Pack_Z6970PlateauNatRows095

set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem oneChunk95 : chunk 95 1 = 960835605284 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 95 960835605284 (by decide) (by decide +kernel)

theorem oneChunk96 : chunk 96 1 = 957547704594 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 96 957547704594 (by decide) (by decide +kernel)

theorem oneChunk97 : chunk 97 1 = 954266150350 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 97 954266150350 (by decide) (by decide +kernel)

theorem oneChunk98 : chunk 98 1 = 950988464100 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 98 950988464100 (by decide) (by decide +kernel)

theorem oneChunk99 : chunk 99 1 = 947717082916 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 99 947717082916 (by decide) (by decide +kernel)

end ExpandedPlateauSum6970
end Pack_Z6970PlateauNatRows095

section Pack_Z6970PlateauNatRows100

set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem oneChunk100 : chunk 100 1 = 944449526938 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 100 944449526938 (by decide) (by decide +kernel)

theorem oneChunk101 : chunk 101 1 = 941188235428 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 101 941188235428 (by decide) (by decide +kernel)

theorem oneChunk102 : chunk 102 1 = 937930727094 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 102 937930727094 (by decide) (by decide +kernel)

theorem oneChunk103 : chunk 103 1 = 934679443410 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 103 934679443410 (by decide) (by decide +kernel)

theorem oneChunk104 : chunk 104 1 = 931431901628 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 104 931431901628 (by decide) (by decide +kernel)

end ExpandedPlateauSum6970
end Pack_Z6970PlateauNatRows100

section Pack_Z6970PlateauNatRows105

set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem oneChunk105 : chunk 105 1 = 928190545460 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 105 928190545460 (by decide) (by decide +kernel)

theorem oneChunk106 : chunk 106 1 = 924952890678 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 106 924952890678 (by decide) (by decide +kernel)

theorem oneChunk107 : chunk 107 1 = 921721383256 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 107 921721383256 (by decide) (by decide +kernel)

theorem oneChunk108 : chunk 108 1 = 918493537458 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 108 918493537458 (by decide) (by decide +kernel)

theorem oneChunk109 : chunk 109 1 = 915271801548 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 109 915271801548 (by decide) (by decide +kernel)

end ExpandedPlateauSum6970
end Pack_Z6970PlateauNatRows105

section Pack_Z6970PlateauNatRows110

set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem oneChunk110 : chunk 110 1 = 912053688258 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 110 912053688258 (by decide) (by decide +kernel)

theorem oneChunk111 : chunk 111 1 = 908841648166 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 111 908841648166 (by decide) (by decide +kernel)

theorem oneChunk112 : chunk 112 1 = 905633192446 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 112 905633192446 (by decide) (by decide +kernel)

theorem oneChunk113 : chunk 113 1 = 902430774014 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 113 902430774014 (by decide) (by decide +kernel)

theorem oneChunk114 : chunk 114 1 = 899231902464 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 114 899231902464 (by decide) (by decide +kernel)

end ExpandedPlateauSum6970
end Pack_Z6970PlateauNatRows110

section Pack_Z6970PlateauNatRows115

set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem oneChunk115 : chunk 115 1 = 896039033074 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 115 896039033074 (by decide) (by decide +kernel)

theorem oneChunk116 : chunk 116 1 = 892849673832 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 116 892849673832 (by decide) (by decide +kernel)

theorem oneChunk117 : chunk 117 1 = 889666282404 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 117 889666282404 (by decide) (by decide +kernel)

theorem oneChunk118 : chunk 118 1 = 886486365146 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 118 886486365146 (by decide) (by decide +kernel)

theorem oneChunk119 : chunk 119 1 = 883312382138 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 119 883312382138 (by decide) (by decide +kernel)

end ExpandedPlateauSum6970
end Pack_Z6970PlateauNatRows115

end Merged_Bundle6970_62eb21ad8feecd27

-- merged module Bundle6970_e7be49e43ce3855b
section Merged_Bundle6970_e7be49e43ce3855b

section Pack_Z6970PlateauChunkedBatch080

set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem range80To82 : chunk 80 2 = 2018180687436 :=
  join_chunk (f := 80) (a := 1) (b := 1) (u := 1010773389408) (v := 1007407298028) oneChunk80 oneChunk81

theorem range83To85 : chunk 83 2 = 1998029411426 :=
  join_chunk (f := 83) (a := 1) (b := 1) (u := 1000690220982) (v := 997339190444) oneChunk83 oneChunk84

theorem range82To85 : chunk 82 3 = 3002074845786 :=
  join_chunk (f := 82) (a := 1) (b := 2) (u := 1004045434360) (v := 1998029411426) oneChunk82 range83To85

theorem range80To85 : chunk 80 5 = 5020255533222 :=
  join_chunk (f := 80) (a := 2) (b := 3) (u := 2018180687436) (v := 3002074845786) range80To82 range82To85

theorem range85To87 : chunk 85 2 = 1984649247658 :=
  join_chunk (f := 85) (a := 1) (b := 1) (u := 993994766800) (v := 990654480858) oneChunk85 oneChunk86

theorem range88To90 : chunk 88 2 = 1964659144544 :=
  join_chunk (f := 88) (a := 1) (b := 1) (u := 983991127780) (v := 980668016764) oneChunk88 oneChunk89

theorem range87To90 : chunk 87 3 = 2951979902716 :=
  join_chunk (f := 87) (a := 1) (b := 2) (u := 987320758172) (v := 1964659144544) oneChunk87 range88To90

theorem range85To90 : chunk 85 5 = 4936629150374 :=
  join_chunk (f := 85) (a := 2) (b := 3) (u := 1984649247658) (v := 2951979902716) range85To87 range87To90

theorem range80To90 : chunk 80 10 = 9956884683596 :=
  join_chunk (f := 80) (a := 5) (b := 5) (u := 5020255533222) (v := 4936629150374) range80To85 range85To90

theorem range90To92 : chunk 90 2 = 1951385315616 :=
  join_chunk (f := 90) (a := 1) (b := 1) (u := 977348952368) (v := 974036363248) oneChunk90 oneChunk91

theorem range93To95 : chunk 93 2 = 1931553035860 :=
  join_chunk (f := 93) (a := 1) (b := 1) (u := 967425618348) (v := 964127417512) oneChunk93 oneChunk94

theorem range92To95 : chunk 92 3 = 2902280810882 :=
  join_chunk (f := 92) (a := 1) (b := 2) (u := 970727775022) (v := 1931553035860) oneChunk92 range93To95

theorem range90To95 : chunk 90 5 = 4853666126498 :=
  join_chunk (f := 90) (a := 2) (b := 3) (u := 1951385315616) (v := 2902280810882) range90To92 range92To95

theorem range95To97 : chunk 95 2 = 1918383309878 :=
  join_chunk (f := 95) (a := 1) (b := 1) (u := 960835605284) (v := 957547704594) oneChunk95 oneChunk96

theorem range98To100 : chunk 98 2 = 1898705547016 :=
  join_chunk (f := 98) (a := 1) (b := 1) (u := 950988464100) (v := 947717082916) oneChunk98 oneChunk99

theorem range97To100 : chunk 97 3 = 2852971697366 :=
  join_chunk (f := 97) (a := 1) (b := 2) (u := 954266150350) (v := 1898705547016) oneChunk97 range98To100

theorem range95To100 : chunk 95 5 = 4771355007244 :=
  join_chunk (f := 95) (a := 2) (b := 3) (u := 1918383309878) (v := 2852971697366) range95To97 range97To100

theorem range90To100 : chunk 90 10 = 9625021133742 :=
  join_chunk (f := 90) (a := 5) (b := 5) (u := 4853666126498) (v := 4771355007244) range90To95 range95To100

theorem range80To100 : chunk 80 20 = 19581905817338 :=
  join_chunk (f := 80) (a := 10) (b := 10) (u := 9956884683596) (v := 9625021133742) range80To90 range90To100

end ExpandedPlateauSum6970
end Pack_Z6970PlateauChunkedBatch080

section Pack_Z6970PlateauChunkedBatch100

set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem range100To102 : chunk 100 2 = 1885637762366 :=
  join_chunk (f := 100) (a := 1) (b := 1) (u := 944449526938) (v := 941188235428) oneChunk100 oneChunk101

theorem range103To105 : chunk 103 2 = 1866111345038 :=
  join_chunk (f := 103) (a := 1) (b := 1) (u := 934679443410) (v := 931431901628) oneChunk103 oneChunk104

theorem range102To105 : chunk 102 3 = 2804042072132 :=
  join_chunk (f := 102) (a := 1) (b := 2) (u := 937930727094) (v := 1866111345038) oneChunk102 range103To105

theorem range100To105 : chunk 100 5 = 4689679834498 :=
  join_chunk (f := 100) (a := 2) (b := 3) (u := 1885637762366) (v := 2804042072132) range100To102 range102To105

theorem range105To107 : chunk 105 2 = 1853143436138 :=
  join_chunk (f := 105) (a := 1) (b := 1) (u := 928190545460) (v := 924952890678) oneChunk105 oneChunk106

theorem range108To110 : chunk 108 2 = 1833765339006 :=
  join_chunk (f := 108) (a := 1) (b := 1) (u := 918493537458) (v := 915271801548) oneChunk108 oneChunk109

theorem range107To110 : chunk 107 3 = 2755486722262 :=
  join_chunk (f := 107) (a := 1) (b := 2) (u := 921721383256) (v := 1833765339006) oneChunk107 range108To110

theorem range105To110 : chunk 105 5 = 4608630158400 :=
  join_chunk (f := 105) (a := 2) (b := 3) (u := 1853143436138) (v := 2755486722262) range105To107 range107To110

theorem range100To110 : chunk 100 10 = 9298309992898 :=
  join_chunk (f := 100) (a := 5) (b := 5) (u := 4689679834498) (v := 4608630158400) range100To105 range105To110

theorem range110To112 : chunk 110 2 = 1820895336424 :=
  join_chunk (f := 110) (a := 1) (b := 1) (u := 912053688258) (v := 908841648166) oneChunk110 oneChunk111

theorem range113To115 : chunk 113 2 = 1801662676478 :=
  join_chunk (f := 113) (a := 1) (b := 1) (u := 902430774014) (v := 899231902464) oneChunk113 oneChunk114

theorem range112To115 : chunk 112 3 = 2707295868924 :=
  join_chunk (f := 112) (a := 1) (b := 2) (u := 905633192446) (v := 1801662676478) oneChunk112 range113To115

theorem range110To115 : chunk 110 5 = 4528191205348 :=
  join_chunk (f := 110) (a := 2) (b := 3) (u := 1820895336424) (v := 2707295868924) range110To112 range112To115

theorem range115To117 : chunk 115 2 = 1788888706906 :=
  join_chunk (f := 115) (a := 1) (b := 1) (u := 896039033074) (v := 892849673832) oneChunk115 oneChunk116

theorem range118To120 : chunk 118 2 = 1769798747284 :=
  join_chunk (f := 118) (a := 1) (b := 1) (u := 886486365146) (v := 883312382138) oneChunk118 oneChunk119

theorem range117To120 : chunk 117 3 = 2659465029688 :=
  join_chunk (f := 117) (a := 1) (b := 2) (u := 889666282404) (v := 1769798747284) oneChunk117 range118To120

theorem range115To120 : chunk 115 5 = 4448353736594 :=
  join_chunk (f := 115) (a := 2) (b := 3) (u := 1788888706906) (v := 2659465029688) range115To117 range117To120

theorem range110To120 : chunk 110 10 = 8976544941942 :=
  join_chunk (f := 110) (a := 5) (b := 5) (u := 4528191205348) (v := 4448353736594) range110To115 range115To120

theorem range100To120 : chunk 100 20 = 18274854934840 :=
  join_chunk (f := 100) (a := 10) (b := 10) (u := 9298309992898) (v := 8976544941942) range100To110 range110To120

end ExpandedPlateauSum6970
end Pack_Z6970PlateauChunkedBatch100

end Merged_Bundle6970_e7be49e43ce3855b

-- merged module Bundle6970_f11240a2c578bb4b
section Merged_Bundle6970_f11240a2c578bb4b

section Pack_Z6970PlateauNatRows120

set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem oneChunk120 : chunk 120 1 = 880141838078 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 120 880141838078 (by decide) (by decide +kernel)

theorem oneChunk121 : chunk 121 1 = 876977195486 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 121 876977195486 (by decide) (by decide +kernel)

theorem oneChunk122 : chunk 122 1 = 873815957378 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 122 873815957378 (by decide) (by decide +kernel)

theorem oneChunk123 : chunk 123 1 = 870660588736 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 123 870660588736 (by decide) (by decide +kernel)

theorem oneChunk124 : chunk 124 1 = 867508590870 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 124 867508590870 (by decide) (by decide +kernel)

end ExpandedPlateauSum6970
end Pack_Z6970PlateauNatRows120

section Pack_Z6970PlateauNatRows125

set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem oneChunk125 : chunk 125 1 = 864362431250 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 125 864362431250 (by decide) (by decide +kernel)

theorem oneChunk126 : chunk 126 1 = 861219609456 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 126 861219609456 (by decide) (by decide +kernel)

theorem oneChunk127 : chunk 127 1 = 858082595470 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 127 858082595470 (by decide) (by decide +kernel)

theorem oneChunk128 : chunk 128 1 = 854948887114 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 128 854948887114 (by decide) (by decide +kernel)

theorem oneChunk129 : chunk 129 1 = 851820956910 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 129 851820956910 (by decide) (by decide +kernel)

end ExpandedPlateauSum6970
end Pack_Z6970PlateauNatRows125

section Pack_Z6970PlateauNatRows130

set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem oneChunk130 : chunk 130 1 = 848696300898 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 130 848696300898 (by decide) (by decide +kernel)

theorem oneChunk131 : chunk 131 1 = 845577394164 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 131 845577394164 (by decide) (by decide +kernel)

theorem oneChunk132 : chunk 132 1 = 842461730940 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 132 842461730940 (by decide) (by decide +kernel)

theorem oneChunk133 : chunk 133 1 = 839351788900 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 133 839351788900 (by decide) (by decide +kernel)

theorem oneChunk134 : chunk 134 1 = 836245060446 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 134 836245060446 (by decide) (by decide +kernel)

end ExpandedPlateauSum6970
end Pack_Z6970PlateauNatRows130

section Pack_Z6970PlateauNatRows135

set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem oneChunk135 : chunk 135 1 = 833144025864 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 135 833144025864 (by decide) (by decide +kernel)

theorem oneChunk136 : chunk 136 1 = 830046175700 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 136 830046175700 (by decide) (by decide +kernel)

theorem oneChunk137 : chunk 137 1 = 826953992878 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 137 826953992878 (by decide) (by decide +kernel)

theorem oneChunk138 : chunk 138 1 = 823864966062 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 138 823864966062 (by decide) (by decide +kernel)

theorem oneChunk139 : chunk 139 1 = 820781580840 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 139 820781580840 (by decide) (by decide +kernel)

end ExpandedPlateauSum6970
end Pack_Z6970PlateauNatRows135

section Pack_Z6970PlateauNatRows140

set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem oneChunk140 : chunk 140 1 = 817701323968 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 140 817701323968 (by decide) (by decide +kernel)

theorem oneChunk141 : chunk 141 1 = 814626683724 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 141 814626683724 (by decide) (by decide +kernel)

theorem oneChunk142 : chunk 142 1 = 811555144932 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 142 811555144932 (by decide) (by decide +kernel)

theorem oneChunk143 : chunk 143 1 = 808489198582 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 143 808489198582 (by decide) (by decide +kernel)

theorem oneChunk144 : chunk 144 1 = 805426327542 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 144 805426327542 (by decide) (by decide +kernel)

end ExpandedPlateauSum6970
end Pack_Z6970PlateauNatRows140

section Pack_Z6970PlateauNatRows145

set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem oneChunk145 : chunk 145 1 = 802369025540 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 145 802369025540 (by decide) (by decide +kernel)

theorem oneChunk146 : chunk 146 1 = 799314773464 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 146 799314773464 (by decide) (by decide +kernel)

theorem oneChunk147 : chunk 147 1 = 796266067804 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 147 796266067804 (by decide) (by decide +kernel)

theorem oneChunk148 : chunk 148 1 = 793220387440 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 148 793220387440 (by decide) (by decide +kernel)

theorem oneChunk149 : chunk 149 1 = 790180231652 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 149 790180231652 (by decide) (by decide +kernel)

end ExpandedPlateauSum6970
end Pack_Z6970PlateauNatRows145

end Merged_Bundle6970_f11240a2c578bb4b

-- merged module Bundle6970_6a90077dc296d543
section Merged_Bundle6970_6a90077dc296d543

section Pack_Z6970PlateauNatRows150

set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem oneChunk150 : chunk 150 1 = 787143077288 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 150 787143077288 (by decide) (by decide +kernel)

theorem oneChunk151 : chunk 151 1 = 784111426442 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 151 784111426442 (by decide) (by decide +kernel)

theorem oneChunk152 : chunk 152 1 = 781082753904 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 152 781082753904 (by decide) (by decide +kernel)

theorem oneChunk153 : chunk 153 1 = 778059564606 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 153 778059564606 (by decide) (by decide +kernel)

theorem oneChunk154 : chunk 154 1 = 775039331258 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 154 775039331258 (by decide) (by decide +kernel)

end ExpandedPlateauSum6970
end Pack_Z6970PlateauNatRows150

section Pack_Z6970PlateauNatRows155

set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem oneChunk155 : chunk 155 1 = 772024561654 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 155 772024561654 (by decide) (by decide +kernel)

theorem oneChunk156 : chunk 156 1 = 769012726398 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 156 769012726398 (by decide) (by decide +kernel)

theorem oneChunk157 : chunk 157 1 = 766006336172 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 157 766006336172 (by decide) (by decide +kernel)

theorem oneChunk158 : chunk 158 1 = 763002859448 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 158 763002859448 (by decide) (by decide +kernel)

theorem oneChunk159 : chunk 159 1 = 760004809822 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 159 760004809822 (by decide) (by decide +kernel)

end ExpandedPlateauSum6970
end Pack_Z6970PlateauNatRows155

section Pack_Z6970PlateauNatRows160

set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem oneChunk160 : chunk 160 1 = 757009653608 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 160 757009653608 (by decide) (by decide +kernel)

theorem oneChunk161 : chunk 161 1 = 754019907342 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 161 754019907342 (by decide) (by decide +kernel)

theorem oneChunk162 : chunk 162 1 = 751033035156 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 162 751033035156 (by decide) (by decide +kernel)

theorem oneChunk163 : chunk 163 1 = 748051556548 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 163 748051556548 (by decide) (by decide +kernel)

theorem oneChunk164 : chunk 164 1 = 745072933444 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 164 745072933444 (by decide) (by decide +kernel)

end ExpandedPlateauSum6970
end Pack_Z6970PlateauNatRows160

section Pack_Z6970PlateauNatRows165

set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem oneChunk165 : chunk 165 1 = 742099688330 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 165 742099688330 (by decide) (by decide +kernel)

theorem oneChunk166 : chunk 166 1 = 739129280902 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 166 739129280902 (by decide) (by decide +kernel)

theorem oneChunk167 : chunk 167 1 = 736164236658 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 167 736164236658 (by decide) (by decide +kernel)

theorem oneChunk168 : chunk 168 1 = 733202013036 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 168 733202013036 (by decide) (by decide +kernel)

theorem oneChunk169 : chunk 169 1 = 730245138574 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 169 730245138574 (by decide) (by decide +kernel)

end ExpandedPlateauSum6970
end Pack_Z6970PlateauNatRows165

section Pack_Z6970PlateauNatRows170

set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem oneChunk170 : chunk 170 1 = 727291068428 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 170 727291068428 (by decide) (by decide +kernel)

theorem oneChunk171 : chunk 171 1 = 724342334200 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 171 724342334200 (by decide) (by decide +kernel)

theorem oneChunk172 : chunk 172 1 = 721396388738 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 172 721396388738 (by decide) (by decide +kernel)

theorem oneChunk173 : chunk 173 1 = 718455766732 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 173 718455766732 (by decide) (by decide +kernel)

theorem oneChunk174 : chunk 174 1 = 715517918700 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 174 715517918700 (by decide) (by decide +kernel)

end ExpandedPlateauSum6970
end Pack_Z6970PlateauNatRows170

section Pack_Z6970PlateauNatRows175

set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem oneChunk175 : chunk 175 1 = 712585382444 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 175 712585382444 (by decide) (by decide +kernel)

theorem oneChunk176 : chunk 176 1 = 709655606126 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 176 709655606126 (by decide) (by decide +kernel)

theorem oneChunk177 : chunk 177 1 = 706731130686 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 177 706731130686 (by decide) (by decide +kernel)

theorem oneChunk178 : chunk 178 1 = 703809401904 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 178 703809401904 (by decide) (by decide +kernel)

theorem oneChunk179 : chunk 179 1 = 700892963884 :=
  ExpandedPlateauNatural6970.row_of_kernel_total 179 700892963884 (by decide) (by decide +kernel)

end ExpandedPlateauSum6970
end Pack_Z6970PlateauNatRows175

end Merged_Bundle6970_6a90077dc296d543

-- merged module Bundle6970_6a9c0637e4e77975
section Merged_Bundle6970_6a9c0637e4e77975

section Pack_Z6970PlateauChunkedBatch120

set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem range120To122 : chunk 120 2 = 1757119033564 :=
  join_chunk (f := 120) (a := 1) (b := 1) (u := 880141838078) (v := 876977195486) oneChunk120 oneChunk121

theorem range123To125 : chunk 123 2 = 1738169179606 :=
  join_chunk (f := 123) (a := 1) (b := 1) (u := 870660588736) (v := 867508590870) oneChunk123 oneChunk124

theorem range122To125 : chunk 122 3 = 2611985136984 :=
  join_chunk (f := 122) (a := 1) (b := 2) (u := 873815957378) (v := 1738169179606) oneChunk122 range123To125

theorem range120To125 : chunk 120 5 = 4369104170548 :=
  join_chunk (f := 120) (a := 2) (b := 3) (u := 1757119033564) (v := 2611985136984) range120To122 range122To125

theorem range125To127 : chunk 125 2 = 1725582040706 :=
  join_chunk (f := 125) (a := 1) (b := 1) (u := 864362431250) (v := 861219609456) oneChunk125 oneChunk126

theorem range128To130 : chunk 128 2 = 1706769844024 :=
  join_chunk (f := 128) (a := 1) (b := 1) (u := 854948887114) (v := 851820956910) oneChunk128 oneChunk129

theorem range127To130 : chunk 127 3 = 2564852439494 :=
  join_chunk (f := 127) (a := 1) (b := 2) (u := 858082595470) (v := 1706769844024) oneChunk127 range128To130

theorem range125To130 : chunk 125 5 = 4290434480200 :=
  join_chunk (f := 125) (a := 2) (b := 3) (u := 1725582040706) (v := 2564852439494) range125To127 range127To130

theorem range120To130 : chunk 120 10 = 8659538650748 :=
  join_chunk (f := 120) (a := 5) (b := 5) (u := 4369104170548) (v := 4290434480200) range120To125 range125To130

theorem range130To132 : chunk 130 2 = 1694273695062 :=
  join_chunk (f := 130) (a := 1) (b := 1) (u := 848696300898) (v := 845577394164) oneChunk130 oneChunk131

theorem range133To135 : chunk 133 2 = 1675596849346 :=
  join_chunk (f := 133) (a := 1) (b := 1) (u := 839351788900) (v := 836245060446) oneChunk133 oneChunk134

theorem range132To135 : chunk 132 3 = 2518058580286 :=
  join_chunk (f := 132) (a := 1) (b := 2) (u := 842461730940) (v := 1675596849346) oneChunk132 range133To135

theorem range130To135 : chunk 130 5 = 4212332275348 :=
  join_chunk (f := 130) (a := 2) (b := 3) (u := 1694273695062) (v := 2518058580286) range130To132 range132To135

theorem range135To137 : chunk 135 2 = 1663190201564 :=
  join_chunk (f := 135) (a := 1) (b := 1) (u := 833144025864) (v := 830046175700) oneChunk135 oneChunk136

theorem range138To140 : chunk 138 2 = 1644646546902 :=
  join_chunk (f := 138) (a := 1) (b := 1) (u := 823864966062) (v := 820781580840) oneChunk138 oneChunk139

theorem range137To140 : chunk 137 3 = 2471600539780 :=
  join_chunk (f := 137) (a := 1) (b := 2) (u := 826953992878) (v := 1644646546902) oneChunk137 range138To140

theorem range135To140 : chunk 135 5 = 4134790741344 :=
  join_chunk (f := 135) (a := 2) (b := 3) (u := 1663190201564) (v := 2471600539780) range135To137 range137To140

theorem range130To140 : chunk 130 10 = 8347123016692 :=
  join_chunk (f := 130) (a := 5) (b := 5) (u := 4212332275348) (v := 4134790741344) range130To135 range135To140

theorem range120To140 : chunk 120 20 = 17006661667440 :=
  join_chunk (f := 120) (a := 10) (b := 10) (u := 8659538650748) (v := 8347123016692) range120To130 range130To140

end ExpandedPlateauSum6970
end Pack_Z6970PlateauChunkedBatch120

section Pack_Z6970PlateauChunkedBatch140

set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem range140To142 : chunk 140 2 = 1632328007692 :=
  join_chunk (f := 140) (a := 1) (b := 1) (u := 817701323968) (v := 814626683724) oneChunk140 oneChunk141

theorem range143To145 : chunk 143 2 = 1613915526124 :=
  join_chunk (f := 143) (a := 1) (b := 1) (u := 808489198582) (v := 805426327542) oneChunk143 oneChunk144

theorem range142To145 : chunk 142 3 = 2425470671056 :=
  join_chunk (f := 142) (a := 1) (b := 2) (u := 811555144932) (v := 1613915526124) oneChunk142 range143To145

theorem range140To145 : chunk 140 5 = 4057798678748 :=
  join_chunk (f := 140) (a := 2) (b := 3) (u := 1632328007692) (v := 2425470671056) range140To142 range142To145

theorem range145To147 : chunk 145 2 = 1601683799004 :=
  join_chunk (f := 145) (a := 1) (b := 1) (u := 802369025540) (v := 799314773464) oneChunk145 oneChunk146

theorem range148To150 : chunk 148 2 = 1583400619092 :=
  join_chunk (f := 148) (a := 1) (b := 1) (u := 793220387440) (v := 790180231652) oneChunk148 oneChunk149

theorem range147To150 : chunk 147 3 = 2379666686896 :=
  join_chunk (f := 147) (a := 1) (b := 2) (u := 796266067804) (v := 1583400619092) oneChunk147 range148To150

theorem range145To150 : chunk 145 5 = 3981350485900 :=
  join_chunk (f := 145) (a := 2) (b := 3) (u := 1601683799004) (v := 2379666686896) range145To147 range147To150

theorem range140To150 : chunk 140 10 = 8039149164648 :=
  join_chunk (f := 140) (a := 5) (b := 5) (u := 4057798678748) (v := 3981350485900) range140To145 range145To150

theorem range150To152 : chunk 150 2 = 1571254503730 :=
  join_chunk (f := 150) (a := 1) (b := 1) (u := 787143077288) (v := 784111426442) oneChunk150 oneChunk151

theorem range153To155 : chunk 153 2 = 1553098895864 :=
  join_chunk (f := 153) (a := 1) (b := 1) (u := 778059564606) (v := 775039331258) oneChunk153 oneChunk154

theorem range152To155 : chunk 152 3 = 2334181649768 :=
  join_chunk (f := 152) (a := 1) (b := 2) (u := 781082753904) (v := 1553098895864) oneChunk152 range153To155

theorem range150To155 : chunk 150 5 = 3905436153498 :=
  join_chunk (f := 150) (a := 2) (b := 3) (u := 1571254503730) (v := 2334181649768) range150To152 range152To155

theorem range155To157 : chunk 155 2 = 1541037288052 :=
  join_chunk (f := 155) (a := 1) (b := 1) (u := 772024561654) (v := 769012726398) oneChunk155 oneChunk156

theorem range158To160 : chunk 158 2 = 1523007669270 :=
  join_chunk (f := 158) (a := 1) (b := 1) (u := 763002859448) (v := 760004809822) oneChunk158 oneChunk159

theorem range157To160 : chunk 157 3 = 2289014005442 :=
  join_chunk (f := 157) (a := 1) (b := 2) (u := 766006336172) (v := 1523007669270) oneChunk157 range158To160

theorem range155To160 : chunk 155 5 = 3830051293494 :=
  join_chunk (f := 155) (a := 2) (b := 3) (u := 1541037288052) (v := 2289014005442) range155To157 range157To160

theorem range150To160 : chunk 150 10 = 7735487446992 :=
  join_chunk (f := 150) (a := 5) (b := 5) (u := 3905436153498) (v := 3830051293494) range150To155 range155To160

theorem range140To160 : chunk 140 20 = 15774636611640 :=
  join_chunk (f := 140) (a := 10) (b := 10) (u := 8039149164648) (v := 7735487446992) range140To150 range150To160

end ExpandedPlateauSum6970
end Pack_Z6970PlateauChunkedBatch140

end Merged_Bundle6970_6a9c0637e4e77975

-- merged module Z6970PlateauChunkedBatch160
section Merged_Z6970PlateauChunkedBatch160

set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem range160To162 : chunk 160 2 = 1511029560950 :=
  join_chunk (f := 160) (a := 1) (b := 1) (u := 757009653608) (v := 754019907342) oneChunk160 oneChunk161

theorem range163To165 : chunk 163 2 = 1493124489992 :=
  join_chunk (f := 163) (a := 1) (b := 1) (u := 748051556548) (v := 745072933444) oneChunk163 oneChunk164

theorem range162To165 : chunk 162 3 = 2244157525148 :=
  join_chunk (f := 162) (a := 1) (b := 2) (u := 751033035156) (v := 1493124489992) oneChunk162 range163To165

theorem range160To165 : chunk 160 5 = 3755187086098 :=
  join_chunk (f := 160) (a := 2) (b := 3) (u := 1511029560950) (v := 2244157525148) range160To162 range162To165

theorem range165To167 : chunk 165 2 = 1481228969232 :=
  join_chunk (f := 165) (a := 1) (b := 1) (u := 742099688330) (v := 739129280902) oneChunk165 oneChunk166

theorem range168To170 : chunk 168 2 = 1463447151610 :=
  join_chunk (f := 168) (a := 1) (b := 1) (u := 733202013036) (v := 730245138574) oneChunk168 oneChunk169

theorem range167To170 : chunk 167 3 = 2199611388268 :=
  join_chunk (f := 167) (a := 1) (b := 2) (u := 736164236658) (v := 1463447151610) oneChunk167 range168To170

theorem range165To170 : chunk 165 5 = 3680840357500 :=
  join_chunk (f := 165) (a := 2) (b := 3) (u := 1481228969232) (v := 2199611388268) range165To167 range167To170

theorem range160To170 : chunk 160 10 = 7436027443598 :=
  join_chunk (f := 160) (a := 5) (b := 5) (u := 3755187086098) (v := 3680840357500) range160To165 range165To170

theorem range170To172 : chunk 170 2 = 1451633402628 :=
  join_chunk (f := 170) (a := 1) (b := 1) (u := 727291068428) (v := 724342334200) oneChunk170 oneChunk171

theorem range173To175 : chunk 173 2 = 1433973685432 :=
  join_chunk (f := 173) (a := 1) (b := 1) (u := 718455766732) (v := 715517918700) oneChunk173 oneChunk174

theorem range172To175 : chunk 172 3 = 2155370074170 :=
  join_chunk (f := 172) (a := 1) (b := 2) (u := 721396388738) (v := 1433973685432) oneChunk172 range173To175

theorem range170To175 : chunk 170 5 = 3607003476798 :=
  join_chunk (f := 170) (a := 2) (b := 3) (u := 1451633402628) (v := 2155370074170) range170To172 range172To175

theorem range175To177 : chunk 175 2 = 1422240988570 :=
  join_chunk (f := 175) (a := 1) (b := 1) (u := 712585382444) (v := 709655606126) oneChunk175 oneChunk176

theorem range178To180 : chunk 178 2 = 1404702365788 :=
  join_chunk (f := 178) (a := 1) (b := 1) (u := 703809401904) (v := 700892963884) oneChunk178 oneChunk179

theorem range177To180 : chunk 177 3 = 2111433496474 :=
  join_chunk (f := 177) (a := 1) (b := 2) (u := 706731130686) (v := 1404702365788) oneChunk177 range178To180

theorem range175To180 : chunk 175 5 = 3533674485044 :=
  join_chunk (f := 175) (a := 2) (b := 3) (u := 1422240988570) (v := 2111433496474) range175To177 range177To180

theorem range170To180 : chunk 170 10 = 7140677961842 :=
  join_chunk (f := 170) (a := 5) (b := 5) (u := 3607003476798) (v := 3533674485044) range170To175 range175To180

theorem range160To180 : chunk 160 20 = 14576705405440 :=
  join_chunk (f := 160) (a := 10) (b := 10) (u := 7436027443598) (v := 7140677961842) range160To170 range170To180

end ExpandedPlateauSum6970

end Merged_Z6970PlateauChunkedBatch160

end ZMerged_Z6970PlateauChunkedBatch160

end

-- merged module: Bundle6970_14fb4a88f76c1c84
section
section Pack_Z6970PlateauChunkedBatch000

set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem range0To2 : chunk 0 2 = 2595329426944 :=
  join_chunk (f := 0) (a := 1) (b := 1) (u := 1299598582628) (v := 1295730844316) oneChunk0 oneChunk1

theorem range3To5 : chunk 3 2 = 2572182344854 :=
  join_chunk (f := 3) (a := 1) (b := 1) (u := 1288015161678) (v := 1284167183176) oneChunk3 oneChunk4

theorem range2To5 : chunk 2 3 = 3864051254178 :=
  join_chunk (f := 2) (a := 1) (b := 2) (u := 1291868909324) (v := 2572182344854) oneChunk2 range3To5

theorem range0To5 : chunk 0 5 = 6459380681122 :=
  join_chunk (f := 0) (a := 2) (b := 3) (u := 2595329426944) (v := 3864051254178) range0To2 range2To5

theorem range5To7 : chunk 5 2 = 2556820626486 :=
  join_chunk (f := 5) (a := 1) (b := 1) (u := 1280327358320) (v := 1276493268166) oneChunk5 oneChunk6

theorem range8To10 : chunk 8 2 = 2533881869572 :=
  join_chunk (f := 8) (a := 1) (b := 1) (u := 1268847027256) (v := 1265034842316) oneChunk8 oneChunk9

theorem range7To10 : chunk 7 3 = 3806549167288 :=
  join_chunk (f := 7) (a := 1) (b := 2) (u := 1272667297716) (v := 2533881869572) oneChunk7 range8To10

theorem range5To10 : chunk 5 5 = 6363369793774 :=
  join_chunk (f := 5) (a := 2) (b := 3) (u := 2556820626486) (v := 3806549167288) range5To7 range7To10

theorem range0To10 : chunk 0 10 = 12822750474896 :=
  join_chunk (f := 0) (a := 5) (b := 5) (u := 6459380681122) (v := 6363369793774) range0To5 range5To10

theorem range10To12 : chunk 10 2 = 2518658175942 :=
  join_chunk (f := 10) (a := 1) (b := 1) (u := 1261228322388) (v := 1257429853554) oneChunk10 oneChunk11

theorem range13To15 : chunk 13 2 = 2495925155294 :=
  join_chunk (f := 13) (a := 1) (b := 1) (u := 1249852191842) (v := 1246072963452) oneChunk13 oneChunk14

theorem range12To15 : chunk 12 3 = 3749562169780 :=
  join_chunk (f := 12) (a := 1) (b := 2) (u := 1253637014486) (v := 2495925155294) oneChunk12 range13To15

theorem range10To15 : chunk 10 5 = 6268220345722 :=
  join_chunk (f := 10) (a := 2) (b := 3) (u := 2518658175942) (v := 3749562169780) range10To12 range12To15

theorem range15To17 : chunk 15 2 = 2480837744744 :=
  join_chunk (f := 15) (a := 1) (b := 1) (u := 1242301716574) (v := 1238536028170) oneChunk15 oneChunk16

theorem range18To20 : chunk 18 2 = 2458307824350 :=
  join_chunk (f := 18) (a := 1) (b := 1) (u := 1231026066504) (v := 1227281757846) oneChunk18 oneChunk19

theorem range17To20 : chunk 17 3 = 3693086110474 :=
  join_chunk (f := 17) (a := 1) (b := 2) (u := 1234778286124) (v := 2458307824350) oneChunk17 range18To20

theorem range15To20 : chunk 15 5 = 6173923855218 :=
  join_chunk (f := 15) (a := 2) (b := 3) (u := 2480837744744) (v := 3693086110474) range15To17 range17To20

theorem range10To20 : chunk 10 10 = 12442144200940 :=
  join_chunk (f := 10) (a := 5) (b := 5) (u := 6268220345722) (v := 6173923855218) range10To15 range15To20

theorem range0To20 : chunk 0 20 = 25264894675836 :=
  join_chunk (f := 0) (a := 10) (b := 10) (u := 12822750474896) (v := 12442144200940) range0To10 range10To20

end ExpandedPlateauSum6970
end Pack_Z6970PlateauChunkedBatch000

section Pack_Z6970PlateauChunkedBatch020

set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem range20To22 : chunk 20 2 = 2443354923372 :=
  join_chunk (f := 20) (a := 1) (b := 1) (u := 1223542935298) (v := 1219811988074) oneChunk20 oneChunk21

theorem range23To25 : chunk 23 2 = 2421025418672 :=
  join_chunk (f := 23) (a := 1) (b := 1) (u := 1212368832124) (v := 1208656586548) oneChunk23 oneChunk24

theorem range22To25 : chunk 22 3 = 3637111909050 :=
  join_chunk (f := 22) (a := 1) (b := 2) (u := 1216086490378) (v := 2421025418672) oneChunk22 range23To25

theorem range20To25 : chunk 20 5 = 6080466832422 :=
  join_chunk (f := 20) (a := 2) (b := 3) (u := 2443354923372) (v := 3637111909050) range20To22 range22To25

theorem range25To27 : chunk 25 2 = 2406205221884 :=
  join_chunk (f := 25) (a := 1) (b := 1) (u := 1204952144290) (v := 1201253077594) oneChunk25 oneChunk26

theorem range28To30 : chunk 28 2 = 2384073401340 :=
  join_chunk (f := 28) (a := 1) (b := 1) (u := 1193875816282) (v := 1190197585058) oneChunk28 oneChunk29

theorem range27To30 : chunk 27 3 = 3581635179190 :=
  join_chunk (f := 27) (a := 1) (b := 2) (u := 1197561777850) (v := 2384073401340) oneChunk27 range28To30

theorem range25To30 : chunk 25 5 = 5987840401074 :=
  join_chunk (f := 25) (a := 2) (b := 3) (u := 2406205221884) (v := 3581635179190) range25To27 range27To30

theorem range20To30 : chunk 20 10 = 12068307233496 :=
  join_chunk (f := 20) (a := 5) (b := 5) (u := 6080466832422) (v := 5987840401074) range20To25 range25To30

theorem range30To32 : chunk 30 2 = 2369384071510 :=
  join_chunk (f := 30) (a := 1) (b := 1) (u := 1186524654358) (v := 1182859417152) oneChunk30 oneChunk31

theorem range33To35 : chunk 33 2 = 2347447154912 :=
  join_chunk (f := 33) (a := 1) (b := 1) (u := 1175547124348) (v := 1171900030564) oneChunk33 oneChunk34

theorem range32To35 : chunk 32 3 = 3526646597462 :=
  join_chunk (f := 32) (a := 1) (b := 2) (u := 1179199442550) (v := 2347447154912) oneChunk32 range33To35

theorem range30To35 : chunk 30 5 = 5896030668972 :=
  join_chunk (f := 30) (a := 2) (b := 3) (u := 2369384071510) (v := 3526646597462) range30To32 range32To35

theorem range35To37 : chunk 35 2 = 2332886822932 :=
  join_chunk (f := 35) (a := 1) (b := 1) (u := 1168260555844) (v := 1164626267088) oneChunk35 oneChunk36

theorem range38To40 : chunk 38 2 = 2311141983218 :=
  join_chunk (f := 38) (a := 1) (b := 1) (u := 1157377999790) (v := 1153763983428) oneChunk38 oneChunk39

theorem range37To40 : chunk 37 3 = 3472141543036 :=
  join_chunk (f := 37) (a := 1) (b := 2) (u := 1160999559818) (v := 2311141983218) oneChunk37 range38To40

theorem range35To40 : chunk 35 5 = 5805028365968 :=
  join_chunk (f := 35) (a := 2) (b := 3) (u := 2332886822932) (v := 3472141543036) range35To37 range37To40

theorem range30To40 : chunk 30 10 = 11701059034940 :=
  join_chunk (f := 30) (a := 5) (b := 5) (u := 5896030668972) (v := 5805028365968) range30To35 range35To40

theorem range20To40 : chunk 20 20 = 23769366268436 :=
  join_chunk (f := 20) (a := 10) (b := 10) (u := 12068307233496) (v := 11701059034940) range20To30 range30To40

end ExpandedPlateauSum6970
end Pack_Z6970PlateauChunkedBatch020

end

-- merged module: Z6970PlateauTotal
section
set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem range20To60 : chunk 20 40 = 46095153895072 :=
  join_chunk (f := 20) (a := 20) (b := 20) (u := 23769366268436) (v := 22325787626636) range20To40 range40To60

theorem range0To60 : chunk 0 60 = 71360048570908 :=
  join_chunk (f := 0) (a := 20) (b := 40) (u := 25264894675836) (v := 46095153895072) range0To20 range20To60

theorem range80To120 : chunk 80 40 = 37856760752178 :=
  join_chunk (f := 80) (a := 20) (b := 20) (u := 19581905817338) (v := 18274854934840) range80To100 range100To120

theorem range60To120 : chunk 60 60 = 58787826980614 :=
  join_chunk (f := 60) (a := 20) (b := 40) (u := 20931066228436) (v := 37856760752178) range60To80 range80To120

theorem range0To120 : chunk 0 120 = 130147875551522 :=
  join_chunk (f := 0) (a := 60) (b := 60) (u := 71360048570908) (v := 58787826980614) range0To60 range60To120

theorem range140To180 : chunk 140 40 = 30351342017080 :=
  join_chunk (f := 140) (a := 20) (b := 20) (u := 15774636611640) (v := 14576705405440) range140To160 range160To180

theorem range120To180 : chunk 120 60 = 47358003684520 :=
  join_chunk (f := 120) (a := 20) (b := 40) (u := 17006661667440) (v := 30351342017080) range120To140 range140To180

theorem range180To220 : chunk 180 40 = 25689312460680 :=
  join_chunk (f := 180) (a := 20) (b := 20) (u := 13411408966840) (v := 12277903493840) range180To200 range200To220

theorem range220To260 : chunk 220 40 = 21281927101080 :=
  join_chunk (f := 220) (a := 20) (b := 20) (u := 11175960464440) (v := 10105966636640) range220To240 range240To260

theorem range180To260 : chunk 180 80 = 46971239561760 :=
  join_chunk (f := 180) (a := 40) (b := 40) (u := 25689312460680) (v := 21281927101080) range180To220 range220To260

theorem range120To260 : chunk 120 140 = 94329243246280 :=
  join_chunk (f := 120) (a := 60) (b := 80) (u := 47358003684520) (v := 46971239561760) range120To180 range180To260

theorem range0To260 : chunk 0 260 = 224477118797802 :=
  join_chunk (f := 0) (a := 120) (b := 140) (u := 130147875551522) (v := 94329243246280) range0To120 range120To260

theorem range280To320 : chunk 280 40 = 15167227160680 :=
  join_chunk (f := 280) (a := 20) (b := 20) (u := 8066450017840) (v := 7100777142840) range280To300 range300To320

theorem range260To320 : chunk 260 60 = 24236151209120 :=
  join_chunk (f := 260) (a := 20) (b := 40) (u := 9068924048440) (v := 15167227160680) range260To280 range280To320

theorem range340To380 : chunk 340 40 = 9747962283080 :=
  join_chunk (f := 340) (a := 20) (b := 20) (u := 5291841651640) (v := 4456120631440) range340To360 range360To380

theorem range320To380 : chunk 320 60 = 15922715584520 :=
  join_chunk (f := 320) (a := 20) (b := 40) (u := 6174753301440) (v := 9747962283080) range320To340 range340To380

theorem range260To380 : chunk 260 120 = 40158866793640 :=
  join_chunk (f := 260) (a := 60) (b := 60) (u := 24236151209120) (v := 15922715584520) range260To320 range320To380

theorem range400To440 : chunk 400 40 = 5227755433820 :=
  join_chunk (f := 400) (a := 20) (b := 20) (u := 2945640631840) (v := 2282114801980) range400To420 range420To440

theorem range380To440 : chunk 380 60 = 8900039392660 :=
  join_chunk (f := 380) (a := 20) (b := 40) (u := 3672283958840) (v := 5227755433820) range380To400 range400To440

theorem range440To480 : chunk 440 40 = 2859415340674 :=
  join_chunk (f := 440) (a := 20) (b := 20) (u := 1688243463180) (v := 1171171877494) range440To460 range460To480

theorem range480To501 : chunk 480 21 = 765862761432 :=
  join_chunk (f := 480) (a := 20) (b := 1) (u := 738654464518) (v := 27208296914) range480To500 oneChunk500

theorem range440To501 : chunk 440 61 = 3625278102106 :=
  join_chunk (f := 440) (a := 40) (b := 21) (u := 2859415340674) (v := 765862761432) range440To480 range480To501

theorem range380To501 : chunk 380 121 = 12525317494766 :=
  join_chunk (f := 380) (a := 60) (b := 61) (u := 8900039392660) (v := 3625278102106) range380To440 range440To501

theorem range260To501 : chunk 260 241 = 52684184288406 :=
  join_chunk (f := 260) (a := 120) (b := 121) (u := 40158866793640) (v := 12525317494766) range260To380 range380To501

theorem range0To501 : chunk 0 501 = 277161303086208 :=
  join_chunk (f := 0) (a := 260) (b := 241) (u := 224477118797802) (v := 52684184288406) range0To260 range260To501

theorem exact_plateau_sum : chunk 0 501 = 277161303086208 := range0To501

end ExpandedPlateauSum6970

end

-- merged module: Z6970PlateauCertificate
section
set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem certified_plateau : (∑ z : ExpandedPivotOpt6970.Column, ExpandedTaper6970.triangle z) ≤ 277161303086208 :=
  le_of_eq (global_sum.trans exact_plateau_sum)

end ExpandedPlateauSum6970

end

-- merged module: Z6970ExpandedHceilH2307Actual
section
set_option Elab.async true
set_option autoImplicit false

namespace ExpandedOrderH2307

theorem actual_hceil : 46355 * (21230822871131 - 1) < sourceRank :=
  hceil_of_plateau ExpandedPlateauSum6970.certified_plateau

end ExpandedOrderH2307

end

-- merged module: Jet4_Step1Cut
section
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 4000000
set_option maxRecDepth 25000

/-!
# Step 1 Proper Cut (`dim 4 → 3` in `𝔸⁵`), PR #714 `69.78` Wrapper, & Anchor Regularity (`Jet4_Step1Cut`)

Module Group 4, File 1 (`Koala6978.Jet4.Descent`).

Provides:
1. `anchor70_exists_xdeg`: `m_anc = 70` anchor in `Row5` with explicit `x`-degree cap
   `(P.coeff m).natDegree ≤ 12575640` (reusing `Jet4_NodeRank`, zero Group 1 edits).
2. `PR714_78` bank wrapper from unmodified `ExpandedWidePrimary6970.primary_family 179652 133458`,
   yielding `exists_pr714_cut41` (`OrderAt ≥ 41`, `Box₄(4024, 1679, 500)`, `deg_x ≤ 538955999`)
   and `exists_bank4_cut32` (`bank4ContactSpace Γ s 32 ≠ ⊥`).
3. Algebraic-closure bridges (`GeoJets5Alg`, `GeoJets4Alg`), unconditional non-divisibility
   `row4ToAlg5_not_mem_span_of_deg4_pos`, and cylinder-height exclusion
   `ht_comap_lt_of_regularAt5` (`RegularAt5 f S` forbids `P = (P ∩ GeoJets4Alg)[y₄]`).
4. `step1_bezout_5D`: cutting any `f : Row5` (`1 ≤ f.degreeOf 4`) by `Q₁ : Row 4`
   (`Q₁ ≠ 0`, `OrderAt ≥ 41`) into prime 3-folds `V ⊂ 𝔸⁵` (`ht V = 2`, `dim V = 3`)
   with `∑_V cycleLength · affineDegree V ≤ f.totalDegree * 4024`.
-/

namespace Koala6978.Jet4.Descent

/-! ## Section 1: `anchor70_exists_xdeg` (with explicit `x`-degree bound `≤ 12,575,640`) -/

section Anchor70XDeg

open Koala6978.Jet4.NodeRank

private def aCut70List' : List ℕ :=
  [ 0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0, 62, 60, 57, 56, 55,
   54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39,
   38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 25, 24,
   23, 22, 21, 20, 20, 19, 18, 17, 16, 16, 15, 14, 14, 13, 12, 12,
   11, 11, 10,  9,  9,  8,  8,  7,  7,  6,  6,  6,  5,  5,  4,  4,
    4,  3,  3,  3,  2,  2,  2,  2,  1,  1,  1,  1,  1,  1]

private def aCut70' (s : ℕ) : ℕ := aCut70List'.getD s 0

private def anchorDimCheck24' : ℤ :=
  fsum (fun s =>
    24 * ((70 * 179652 : ℤ) - 133458 * (s : ℤ)) * flayerCard5 s 47 10 + flayerIdx24 s 47 10) 0 94

private def anchorRankCheck24' : ℤ :=
  fsum (fun s => frowSum24 70 47 10 (min s 47) s (aCut70' s)) 0 94

private theorem anchorDimCheck24'_ge : (24 * 4946253713811 : ℤ) ≤ anchorDimCheck24' := by
  decide +kernel

private theorem anchorRankCheck24'_le : anchorRankCheck24' ≤ 24 * 18840929 := by
  decide +kernel

private theorem anchorRoom' : 262144 * 18840929 < 4946253713811 := by
  decide

end Anchor70XDeg

section Anchor70XDegProof

noncomputable section

open Polynomial MvPolynomial
open K1 K1_13 PolynomialDifferential ReedSolomon.HiddenDerivative
open Koala6978.Jet4 Koala6978.Jet4.NodeRank
open scoped BigOperators

private abbrev anchorSpace70' : Submodule K1_13.Geom SourcePoly5 :=
  eulerSpace5 70 179652 133458 93 47 10

private instance instFiniteAnchorSpace70' : Module.Finite K1_13.Geom anchorSpace70' :=
  eulerSpace5_finite 70 179652 133458 93 47 10 (by decide)

private theorem finrank_anchorSpace70'_ge :
    4946253713811 ≤ Module.finrank K1_13.Geom anchorSpace70' := by
  have h1 := finrank_eulerSpace5_ge 70 179652 133458 93 47 10 (by decide)
  have heq : anchorDimCheck24' =
      ∑ s ∈ Finset.range 94,
        (24 * ((70 * 179652 : ℤ) - 133458 * (s : ℤ)) * layerCard5 s 47 10 + layerIdx24 s 47 10) := by
    unfold anchorDimCheck24'
    rw [fsum_zero_eq_sum_range]
    simp only [flayerCard5_eq, flayerIdx24_eq]
  have h2 : (24 * 4946253713811 : ℤ) ≤
      ∑ s ∈ Finset.range 94,
        (24 * ((70 * 179652 : ℤ) - 133458 * (s : ℤ)) * layerCard5 s 47 10 + layerIdx24 s 47 10) :=
    heq ▸ anchorDimCheck24'_ge
  have h3 : (24 * 4946253713811 : ℤ) ≤ 24 * (Module.finrank K1_13.Geom anchorSpace70' : ℤ) :=
    h2.trans h1
  omega

private def anchorRow70' (w : K1.I → K1.K) (i : K1.I) :
    anchorSpace70' →ₗ[K1_13.Geom] Local5 :=
  (localConstraintAt 70 (K1_13.embed (K1.node i)) (K1_13.embed (w i))).domRestrict anchorSpace70'

private theorem anchorRow70'_rank (w : K1.I → K1.K) (i : K1.I) :
    Module.finrank K1_13.Geom (LinearMap.range (anchorRow70' w i)) ≤ 18840929 := by
  have h1 := euler_node_rank_le_5 70 179652 133458 93 47 10 (by decide) aCut70'
    (K1_13.embed (K1.node i)) (K1_13.embed (w i))
  have heq : anchorRankCheck24' =
      ∑ s ∈ Finset.range 94, rowSum24 70 47 10 (min s 47) s (aCut70' s) := by
    unfold anchorRankCheck24'
    rw [fsum_zero_eq_sum_range]
    simp only [frowSum24_eq]
  have h2 : ∑ s ∈ Finset.range 94, rowSum24 70 47 10 (min s 47) s (aCut70' s) ≤ 24 * 18840929 :=
    heq ▸ anchorRankCheck24'_le
  have h3 : 24 * (Module.finrank K1_13.Geom (LinearMap.range (anchorRow70' w i)) : ℤ) ≤ 24 * 18840929 :=
    h1.trans h2
  omega

private theorem exists_local70' (w : K1.I → K1.K) :
    ∃ Q : anchorSpace70', Q ≠ 0 ∧ ∀ i : K1.I, anchorRow70' w i Q = 0 := by
  have hr : (∑ i : K1.I, Module.finrank K1_13.Geom (LinearMap.range (anchorRow70' w i))) ≤
      262144 * 18840929 := calc
    _ ≤ ∑ _ : K1.I, (18840929 : ℕ) := Finset.sum_le_sum fun i _ => anchorRow70'_rank w i
    _ = 262144 * 18840929 := by simp
  have hroom : 262144 * 18840929 < Module.finrank K1_13.Geom anchorSpace70' :=
    anchorRoom'.trans_le finrank_anchorSpace70'_ge
  exact LinearMap.exists_ne_zero_of_sum_finrank_range_lt (anchorRow70' w) (hr.trans_lt hroom)

private theorem coeff_flatten5' (P : Row5) (m : Fin 5 →₀ ℕ) (i : ℕ) :
    ((MvPolynomial.optionEquivRight K1_13.Geom (Fin 5)).symm P).coeff (m.optionElim i) =
      (P.coeff m).coeff i := by
  rw [← MvPolynomial.optionEquivRight_coeff_coeff, AlgEquiv.apply_symm_apply]

/-- Exact `m_anc = 70` anchor with explicit `x`-degree cap `(P.coeff m).natDegree ≤ 12575640`. -/
theorem anchor70_exists_xdeg {w Γ s} (hm : Messages6978 w Γ s) :
    ∃ P : Row5, P ≠ 0 ∧ P.totalDegree ≤ 93 ∧ K1_13.indexDegree P ≤ 47 ∧
      P.degreeOf 4 ≤ 10 ∧
      (∀ m ∈ P.support, (P.coeff m).natDegree ≤ 12575640) ∧
      ∀ γ ∈ Γ, K1_13.atJet P (K1_13.extend (s γ)) = 0 := by
  classical
  obtain ⟨Q, hQ, hloc⟩ := exists_local70' w
  let P : Row5 := MvPolynomial.optionEquivRight K1_13.Geom (Fin 5) Q.val
  have hP : P ≠ 0 := by
    intro h
    exact hQ (Subtype.ext ((MvPolynomial.optionEquivRight K1_13.Geom (Fin 5)).injective
      (h.trans (map_zero _).symm)))
  have hmem_box : ∀ m ∈ P.support,
      m.sum (fun _ a => a) ≤ 93 ∧ m.sum (fun i a => i.val * a) ≤ 47 ∧ m 4 ≤ 10 ∧
        (P.coeff m).natDegree ≤ 12575640 := by
    intro m hm_supp
    have hne : P.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm_supp
    let d := (P.coeff m).natDegree
    have hdc : (P.coeff m).coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
    let u : SourceExp5 := m.optionElim d
    have hu : u ∈ Q.val.support := by
      rw [MvPolynomial.mem_support_iff]
      have hcf := coeff_flatten5' P m d
      rw [show (MvPolynomial.optionEquivRight K1_13.Geom (Fin 5)).symm P = Q.val from
        AlgEquiv.symm_apply_apply _ _] at hcf
      rw [hcf]
      exact hdc
    have helig : BoxEligible5 93 47 10 u := (Q.property hu).1
    have hwt : u.weight (differentialWeight (d := 4) 133458) < 70 * 179652 := (Q.property hu).2
    have hdeg_eq : m.sum (fun _ a => a) = u.weight (jetDegreeWeight (d := 4)) := by
      rw [source_jetDegree5]
      simp [u, Finsupp.sum_fintype, Fin.sum_univ_five]
    have hidx_eq : m.sum (fun i a => i.val * a) = u.weight (jetDerivativeWeight (d := 4)) := by
      rw [source_jetDerivative5]
      simp [u, Finsupp.sum_fintype, Fin.sum_univ_five]
    have h4_eq : m 4 = u (some 4) := by simp [u]
    have hd_le : d ≤ u.weight (differentialWeight (d := 4) 133458) := by
      have hnone : u none = d := by simp [u]
      have hsingle : u none * differentialWeight (d := 4) 133458 none ≤
          u.weight (differentialWeight (d := 4) 133458) := by
        rw [Finsupp.weight_apply, Finsupp.sum_fintype]
        · exact Finset.single_le_sum (f := fun x => u x * differentialWeight (d := 4) 133458 x)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ none)
        · intro x; simp
      have hdw : differentialWeight (d := 4) 133458 none = 1 := rfl
      rw [hnone, hdw, mul_one] at hsingle
      exact hsingle
    refine ⟨hdeg_eq ▸ helig.1, hidx_eq ▸ helig.2.1, h4_eq ▸ helig.2.2, ?_⟩
    exact (hd_le.trans hwt.le).trans (by decide)
  have htot : P.totalDegree ≤ 93 := by
    rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
    intro m hm_supp; exact (hmem_box m hm_supp).1
  have hidx : K1_13.indexDegree P ≤ 47 := by
    rw [K1_13.indexDegree, Finset.sup_le_iff]
    intro m hm_supp; exact (hmem_box m hm_supp).2.1
  have hdeg4 : P.degreeOf 4 ≤ 10 := by
    rw [MvPolynomial.degreeOf_eq_sup, Finset.sup_le_iff]
    intro m hm_supp; exact (hmem_box m hm_supp).2.2.1
  have hxdeg : ∀ m ∈ P.support, (P.coeff m).natDegree ≤ 12575640 :=
    fun m hm_supp => (hmem_box m hm_supp).2.2.2
  refine ⟨P, hP, htot, hidx, hdeg4, hxdeg, ?_⟩
  intro γ hγ
  rw [atJet_unflatten5]
  obtain ⟨T, hTcard, hThits⟩ := hm.hits γ hγ
  have hSdeg : (K1_13.extend (s γ)).natDegree ≤ 133458 :=
    Polynomial.natDegree_map_le.trans (hm.degree γ hγ)
  have hspec_deg : (differentialSpecialization Q.val (K1_13.extend (s γ))).natDegree < 70 * 179652 := by
    have h1 := natDegree_differentialSpecialization_le Q.val (K1_13.extend (s γ)) hSdeg
    have h2 : differentialWeightedDegree 133458 Q.val ≤ 70 * 179652 - 1 := by
      rw [differentialWeightedDegree, MvPolynomial.weightedTotalDegree, Finset.sup_le_iff]
      intro u hu
      have hlt : u.weight (differentialWeight (d := 4) 133458) < 70 * 179652 := (Q.property hu).2
      omega
    exact (h1.trans h2).trans_lt (by decide)
  have heval (i : K1.I) (hi : i ∈ T) :
      (K1_13.extend (s γ)).eval (K1_13.embed (K1.node i)) = K1_13.embed (w i) := by
    rw [K1_13.extend, Polynomial.eval_map, Polynomial.eval₂_hom, hThits i hi]
  exact eq_zero_of_natDegree_lt_mul_of_pow_X_sub_C_dvd_at_injOn
    (fun i => K1_13.embed (K1.node i)) T 70 179652
    ((RingHom.injective K1_13.embed).comp K1.node.injective).injOn hTcard
    (fun i hi => X_sub_C_pow_dvd_differentialSpecialization_of_contact
      Q.val (K1_13.extend (s γ)) (K1_13.embed (K1.node i)) (K1_13.embed (w i))
      (heval i hi) (hloc i))
    hspec_deg

end
end Anchor70XDegProof

/-! ## Section 2: Unmodified PR #714 Bank at `A = 179,652`, `D = 133,458` + `exists_bank4_cut32` -/

section PR714AndBank4

noncomputable section

open Polynomial Finset MvPolynomial
open P3 (I K node)
open K1_13 (Geom embed extend Row Shape shape InBox Contact atJet OrderAt indexDegree)
open K1_13_2_2 (JetExp)
open K1_13_3 (Symbol symbolAt)
open K1_13_3_1 (line eval_line line_contacts_zero order_of_locator_lines)
open Koala6978.Jet4
open ProximityPrize.Benchmark
open scoped BigOperators

abbrev pr714Cutoff78 : ℕ := 3000 * agreement6978 - 1
abbrev pr714Width78 : ℕ := agreement6978 - bankDegree6978 + 3
abbrev pr714SymCount : ℕ := 427286700047
abbrev pr714LayerNeed78 : ℕ := 17381408813923
abbrev pr714SourceRank78 : ℕ := ExpandedWidePrimary6970.sourceRank agreement6978 bankDegree6978

def PR714TrueWeight78 (P : Row 4) (T : ℕ) : Prop :=
  ExpandedPrimary6970.TrueWeightLE bankDegree6978 P T

def PR714RequiredOrder78 (T : ℕ) : ℕ :=
  (pr714Cutoff78 - T) / pr714Width78 + 1

def PR714BankRow78 (w : I → K) (T : ℕ) (P : Row 4) : Prop :=
  InBox (shape P) ExpandedPrimary6970.primaryBox ∧ PR714TrueWeight78 P T ∧
    ExpandedPrimary6970.JetsBounded P ∧ Contact w P

def PR714PrimaryRank78 (w : I → K) : Prop :=
  ∃ e : Fin pr714SourceRank78 → Row 4, LinearIndependent Geom e ∧
    ∀ i, PR714BankRow78 w pr714Cutoff78 (e i)

theorem pr714_primary_rank_78 (w : I → K) : PR714PrimaryRank78 w :=
  ExpandedWidePrimary6970.primary_family agreement6978 bankDegree6978
    (by decide) (by decide) (by decide) w le_rfl

theorem pr714_sourceRank_ge : 802968942976777742 ≤ pr714SourceRank78 := by
  have hr : (∑ i : ExpandedTaper6970.BlockIndex, ExpandedTaper6970.debit i) ≤ 358677469259814 :=
    ExpandedTaper6970.rank_budget_of_certificates
      ExpandedPlateauSum6970.certified_plateau ExpandedTaper6970.exact_remainder_le
  let R := ExpandedWidePrimary6970.rankCharge
  have hR : R ≤ 358677469259814 := by simpa only [R, ExpandedWidePrimary6970.rankCharge_eq] using hr
  change 802968942976777742 ≤
    (3000 * 179652 * 427286700047 + 528262870825850 - 133458 * 1015009542543574) - 262144 * R
  omega

theorem pr714_ceil_gt : pr714Width78 * (pr714LayerNeed78 - 1) < pr714SourceRank78 := by
  have h := pr714_sourceRank_ge
  change 46197 * (17381408813923 - 1) < pr714SourceRank78
  omega

private def Bounded78 (Q : Polynomial (Polynomial Geom)) (b : ℕ) : Prop :=
  ∀ j, (Q.coeff j).natDegree ≤ b + pr714Width78 * j

private theorem bounded78_mul {F G : Polynomial (Polynomial Geom)} {a b : ℕ}
    (hF : Bounded78 F a) (hG : Bounded78 G b) : Bounded78 (F * G) (a + b) := by
  intro j
  rw [Polynomial.coeff_mul]
  apply natDegree_sum_le_of_forall_le
  intro ij hij
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  refine natDegree_mul_le.trans ((Nat.add_le_add (hF ij.1) (hG ij.2)).trans ?_)
  rw [← hsum, Nat.mul_add]
  omega

private theorem bounded78_C (f : Polynomial Geom) {a : ℕ} (hf : f.natDegree ≤ a) :
    Bounded78 (Polynomial.C f) a := by
  intro j
  by_cases h : j = 0
  · simpa [h] using hf
  · simp [Polynomial.coeff_C, h]

private theorem bounded78_prod {ι : Type*} (A : Finset ι)
    (f : ι → Polynomial (Polynomial Geom)) (b : ι → ℕ) (hf : ∀ i ∈ A, Bounded78 (f i) (b i)) :
    Bounded78 (∏ i ∈ A, f i) (∑ i ∈ A, b i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using bounded78_C (1 : Polynomial Geom) (a := 0) (by simp)
  | insert i A hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact bounded78_mul (hf i (Finset.mem_insert_self _ _))
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

private theorem bounded78_pow {f : Polynomial (Polynomial Geom)} {b : ℕ}
    (hf : Bounded78 f b) (n : ℕ) : Bounded78 (f ^ n) (b * n) := by
  induction n with
  | zero => simpa using bounded78_C (1 : Polynomial Geom) (a := 0) (by simp)
  | succ n ih =>
    rw [pow_succ, Nat.mul_succ]
    exact bounded78_mul ih hf

private theorem line_degree_78 (P : Row 4) (S U : Polynomial Geom) (T : ℕ)
    (hP : PR714TrueWeight78 P T) (hS : S.natDegree ≤ bankDegree6978)
    (hU : U.natDegree ≤ agreement6978 + 3) (j : ℕ) :
    ((line P S U).coeff j).natDegree ≤ T + pr714Width78 * j := by
  let b (i : Fin 4) : ℕ := bankDegree6978 - i.val
  let F (i : Fin 4) : Polynomial (Polynomial Geom) :=
    Polynomial.C (K1_13.jet S i) + Polynomial.C (K1_13.jet U i) * Polynomial.X
  have hF (i : Fin 4) : Bounded78 (F i) (b i) := by
    intro k
    have hs : (K1_13.jet S i).natDegree ≤ b i :=
      (natDegree_hasseDeriv_le S i.val).trans (Nat.sub_le_sub_right hS _)
    have hu : (K1_13.jet U i).natDegree ≤ b i + pr714Width78 := by
      refine (natDegree_hasseDeriv_le U i.val).trans ((Nat.sub_le_sub_right hU _).trans ?_)
      have hi : i.val ≤ bankDegree6978 := (Nat.le_of_lt_succ i.isLt).trans (by decide)
      have hwidth : agreement6978 + 3 = pr714Width78 + bankDegree6978 := by decide
      change agreement6978 + 3 - i.val ≤ (bankDegree6978 - i.val) + pr714Width78
      rw [hwidth, Nat.add_sub_assoc hi, Nat.add_comm pr714Width78]
    change ((Polynomial.C (K1_13.jet S i) + Polynomial.C (K1_13.jet U i) *
      Polynomial.X).coeff k).natDegree ≤ b i + pr714Width78 * k
    rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X]
    by_cases h0 : k = 0
    · simpa [h0] using hs
    · by_cases h1 : k = 1
      · simpa [h1] using hu
      · simp [h0, h1]
  unfold line
  rw [MvPolynomial.eval₂_eq, Polynomial.finsetSum_coeff]
  apply natDegree_sum_le_of_forall_le
  intro m hm
  have hterm := bounded78_mul (bounded78_C (P.coeff m) le_rfl)
    (bounded78_prod m.support (fun i => F i ^ m i) (fun i => b i * m i)
      (fun i _ => bounded78_pow (hF i) (m i))) j
  exact hterm.trans (Nat.add_le_add_right (hP m hm) _)

private def locator78 (x : I → Geom) (A : Finset I) : Polynomial Geom :=
  ∏ i ∈ A, (Polynomial.X - Polynomial.C (x i))

private theorem locator78_monic (x : I → Geom) (A : Finset I) : (locator78 x A).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _

private theorem locator78_natDegree (x : I → Geom) (A : Finset I) :
    (locator78 x A).natDegree = A.card := by
  classical
  unfold locator78
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
  simp

private theorem locator78_eval_zero (x : I → Geom) (A : Finset I) (i : I) (hi : i ∈ A) :
    (locator78 x A).eval (x i) = 0 := by
  unfold locator78
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero hi (by simp)

theorem pr714_order_of_contact_78 (w : I → K) (P : Row 4) {T : ℕ} (hT : T ≤ pr714Cutoff78)
    (hw : PR714TrueWeight78 P T) (hc : Contact w P) {S : Polynomial Geom}
    (hS : S.natDegree ≤ bankDegree6978)
    {H : Finset I} (hH : agreement6978 ≤ H.card)
    (hits : ∀ i ∈ H, S.eval (embed (node i)) = embed (w i)) :
    OrderAt P S (PR714RequiredOrder78 T) := by
  classical
  obtain ⟨A, hAH, hA⟩ := Finset.exists_subset_card_eq hH
  let x (i : I) := embed (node i)
  apply order_of_locator_lines P S (locator78 x A) (locator78_monic x A).ne_zero
  intro V hV j hj
  let L := locator78 x A
  let U := L * V
  have hU : U.natDegree ≤ agreement6978 + 3 :=
    natDegree_mul_le.trans (by rw [locator78_natDegree, hA]; exact Nat.add_le_add_left hV _)
  let Q := line P S U
  have hcontact (i : I) (hi : i ∈ A) (c : Geom) :
      (Polynomial.X - Polynomial.C (x i)) ^ 3000 ∣ Q.eval (Polynomial.C c) := by
    rw [show Q = line P S U from rfl, eval_line]
    apply hc
    have hL : L.eval (x i) = 0 := locator78_eval_zero x A i hi
    have hU0 : U.eval (x i) = 0 := by simp [U, hL]
    simpa [x, eval_smul, hU0] using hits i (hAH hi)
  have hx : Function.Injective x :=
    (RingHom.injective embed).comp IRSProfile.domain.injective
  have hj' : j ≤ (pr714Cutoff78 - T) / pr714Width78 := Nat.lt_succ_iff.mp hj
  have hq := Nat.div_mul_le_self (pr714Cutoff78 - T) pr714Width78
  rw [Nat.mul_comm _ pr714Width78] at hq
  have hjle : T + pr714Width78 * j ≤ pr714Cutoff78 := by
    calc
      T + pr714Width78 * j ≤ T + pr714Width78 * ((pr714Cutoff78 - T) / pr714Width78) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left pr714Width78 hj') T
      _ ≤ T + (pr714Cutoff78 - T) := Nat.add_le_add_left hq T
      _ = pr714Cutoff78 := Nat.add_sub_of_le hT
  have hb := (line_degree_78 P S U T hw hS hU j).trans hjle
  have hdegree : (Q.coeff j).natDegree < 3000 * A.card := by
    rw [hA]
    exact hb.trans_lt (Nat.sub_lt (Nat.mul_pos (by decide) (by decide)) (by decide))
  exact line_contacts_zero Q A x hx 3000 hcontact j hdegree

private def jetWeight78 (m : JetExp) : ℕ :=
  m.sum (fun i a => (bankDegree6978 - i.val) * a)

private def jetEval78 (S : Polynomial Geom) : Row 4 →ₗ[Geom] Polynomial Geom where
  toFun P := atJet P S
  map_add' P Q := map_add (MvPolynomial.eval (K1_13.jet S)) P Q
  map_smul' c P := by
    change MvPolynomial.eval (K1_13.jet S) (c • P) = c • MvPolynomial.eval (K1_13.jet S) P
    have hsmul : (c • P : Row 4) = MvPolynomial.C (Polynomial.C c) * P := by
      ext m k
      simp [MvPolynomial.coeff_C_mul]
    rw [hsmul, map_mul, MvPolynomial.eval_C]
    ext k
    simp

private theorem jetEval78_apply (S : Polynomial Geom) (P : Row 4) :
    jetEval78 S P = atJet P S := rfl

private theorem dvd_smul_poly78 (p q : Polynomial Geom) (c : Geom) (h : p ∣ q) :
    p ∣ c • q := by
  obtain ⟨r, rfl⟩ := h
  exact ⟨c • r, (Algebra.mul_smul_comm c p r).symm⟩

private theorem bankRow78_iff {w : I → K} {T : ℕ} {P : Row 4} :
    PR714BankRow78 w T P ↔
      (∀ m ∈ P.support, m.sum (fun _ a => a) ≤ 4024 ∧
        m.sum (fun i a => i.val * a) ≤ 1679 ∧ m 3 ≤ 500 ∧
        (P.coeff m).natDegree + jetWeight78 m ≤ T ∧ m ∈ ExpandedColumns6970.jetExponents) ∧
      Contact w P := by
  simp only [PR714BankRow78, InBox, shape, indexDegree, MvPolynomial.totalDegree,
    MvPolynomial.degreeOf_le_iff, Finset.sup_le_iff, PR714TrueWeight78,
    ExpandedPrimary6970.JetsBounded, ExpandedPrimary6970.TrueWeightLE, jetWeight78]
  constructor
  · rintro ⟨⟨hb, hj, ht⟩, hT, hs, hc⟩
    exact ⟨fun m hm => ⟨hb m hm, hj m hm, ht m hm, hT m hm, hs m hm⟩, hc⟩
  · rintro ⟨h, hc⟩
    exact ⟨⟨fun m hm => (h m hm).1, fun m hm => (h m hm).2.1, fun m hm => (h m hm).2.2.1⟩,
      fun m hm => (h m hm).2.2.2.1, fun m hm => (h m hm).2.2.2.2, hc⟩

private def bankSub78 (w : I → K) (T : ℕ) : Submodule Geom (Row 4) where
  carrier := {P | PR714BankRow78 w T P}
  zero_mem' := by
    apply bankRow78_iff.mpr
    simp [Contact, atJet]
  add_mem' {P Q} hP hQ := by
    obtain ⟨hP, hp⟩ := bankRow78_iff.mp hP
    obtain ⟨hQ, hq⟩ := bankRow78_iff.mp hQ
    apply bankRow78_iff.mpr
    constructor
    · intro m hm
      have hor := Finset.mem_union.mp (MvPolynomial.support_add hm)
      have bounds :
          m.sum (fun _ a => a) ≤ 4024 ∧ m.sum (fun i a => i.val * a) ≤ 1679 ∧
            m 3 ≤ 500 ∧ jetWeight78 m ≤ T ∧ m ∈ ExpandedColumns6970.jetExponents := by
        rcases hor with h | h
        · obtain ⟨hb, hj, ht, hw, hjets⟩ := hP m h
          exact ⟨hb, hj, ht, by omega, hjets⟩
        · obtain ⟨hb, hj, ht, hw, hjets⟩ := hQ m h
          exact ⟨hb, hj, ht, by omega, hjets⟩
      obtain ⟨hb, hj, ht, hw, hjets⟩ := bounds
      refine ⟨hb, hj, ht, ?_, hjets⟩
      have hsum : ((P + Q).coeff m).natDegree ≤
          max (P.coeff m).natDegree (Q.coeff m).natDegree := by
        change ((P.coeff m) + (Q.coeff m)).natDegree ≤ _
        exact natDegree_add_le _ _
      have hdegree (R : Row 4) (hR : m ∈ R.support → (R.coeff m).natDegree + jetWeight78 m ≤ T) :
          (R.coeff m).natDegree ≤ T - jetWeight78 m := by
        by_cases h : m ∈ R.support
        · have := hR h; omega
        · have hz : R.coeff m = 0 := by
            by_contra hnz
            exact h (MvPolynomial.mem_support_iff.mpr hnz)
          rw [hz, natDegree_zero]
          exact Nat.zero_le _
      have hp' := hdegree P (fun h => (hP m h).2.2.2.1)
      have hq' := hdegree Q (fun h => (hQ m h).2.2.2.1)
      have := hsum.trans (max_le hp' hq')
      omega
    · intro i S hS
      rw [← jetEval78_apply, map_add, jetEval78_apply, jetEval78_apply]
      exact dvd_add (hp i S hS) (hq i S hS)
  smul_mem' c P hP := by
    obtain ⟨hP, hp⟩ := bankRow78_iff.mp hP
    apply bankRow78_iff.mpr
    constructor
    · intro m hm
      obtain ⟨hb, hj, ht, hw, hjets⟩ := hP m (MvPolynomial.support_smul hm)
      refine ⟨hb, hj, ht, ?_, hjets⟩
      rw [MvPolynomial.coeff_smul]
      exact (Nat.add_le_add_right (natDegree_smul_le c (P.coeff m)) _).trans hw
    · intro i S hS
      have h : jetEval78 S (c • P) = c • jetEval78 S P := (jetEval78 S).map_smul c P
      rw [jetEval78_apply, jetEval78_apply] at h
      rw [h]
      exact dvd_smul_poly78 _ _ c (hp i S hS)

private def wideCoeffArray78 (T : ℕ) :
    Row 4 →ₗ[Geom] (((Fin 4 → Fin 4025) × Fin (T + 1)) → Geom) :=
  LinearMap.pi fun u =>
    (Polynomial.lcoeff Geom u.2.val).comp
      ((MvPolynomial.lcoeff (Polynomial Geom) (Finsupp.equivFunOnFinite.symm (fun i => (u.1 i).val))
        : Row 4 →ₗ[Polynomial Geom] Polynomial Geom).restrictScalars Geom)

private instance finiteBank78 (w : I → K) (T : ℕ) : Module.Finite Geom (bankSub78 w T) := by
  classical
  let f : bankSub78 w T →ₗ[Geom] (((Fin 4 → Fin 4025) × Fin (T + 1)) → Geom) :=
    (wideCoeffArray78 T).comp (bankSub78 w T).subtype
  have hzero (Q : bankSub78 w T) (hQ : f Q = 0) : Q = 0 := by
    obtain ⟨P, hP⟩ := Q
    change PR714BankRow78 w T P at hP
    apply Subtype.ext
    change P = 0
    apply MvPolynomial.ext
    intro m
    change _ = 0
    by_contra hnz
    have hm := MvPolynomial.mem_support_iff.mpr hnz
    have hT : (P.coeff m).natDegree ≤ T := (Nat.le_add_right _ _).trans (hP.2.1 m hm)
    let u : Fin 4 → Fin 4025 := fun i => ⟨m i, Nat.lt_succ_of_le <|
      (MvPolynomial.le_degreeOf_of_mem_support i hm).trans <|
        (P.degreeOf_le_totalDegree i).trans hP.1.1⟩
    apply hnz
    ext k
    rw [Polynomial.coeff_zero]
    by_cases hk : k < T + 1
    · have hval := congrFun hQ (u, ⟨k, hk⟩)
      change (P.coeff (Finsupp.equivFunOnFinite.symm (fun i => (u i).val))).coeff k = 0 at hval
      have heq : Finsupp.equivFunOnFinite.symm (fun i => (u i).val) = m :=
        Finsupp.equivFunOnFinite.symm_apply_apply m
      rwa [heq] at hval
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  apply Module.Finite.of_injective f
  intro P Q h
  apply sub_eq_zero.mp
  have hz := f.map_sub P Q
  rw [h, sub_self] at hz
  exact hzero (P - Q) hz

private def linearFactor78 (x : Geom) : Polynomial Geom :=
  Polynomial.X - Polynomial.C x

private theorem linearFactor78_ne (x : Geom) : linearFactor78 x ≠ 0 :=
  (Polynomial.monic_X_sub_C x).ne_zero

private theorem linearFactor78_degree (x : Geom) : (linearFactor78 x).natDegree = 1 :=
  Polynomial.natDegree_X_sub_C x

private theorem support_linear_mul78 (x : Geom) (P : Row 4) :
    (MvPolynomial.C (linearFactor78 x) * P).support = P.support := by
  ext m
  simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul, ne_eq, mul_eq_zero,
    linearFactor78_ne x, false_or]

private def symbolLinear78 (x : Geom) : Row 4 →ₗ[Geom] Symbol where
  toFun := symbolAt x
  map_add' := map_add (symbolAt x)
  map_smul' c P := by
    change MvPolynomial.map (Polynomial.evalRingHom x) (c • P) =
      c • MvPolynomial.map (Polynomial.evalRingHom x) P
    ext m
    simp [MvPolynomial.coeff_map, Polynomial.eval_smul]

private theorem divide_specialization78 (P : Row 4) (x : Geom) (h : symbolAt x P = 0) :
    ∃ Q : Row 4, MvPolynomial.C (linearFactor78 x) * Q = P := by
  have hdvd (m : JetExp) : linearFactor78 x ∣ P.coeff m := by
    rw [linearFactor78, Polynomial.dvd_iff_isRoot]
    have hm := congrArg (fun R : Symbol => R.coeff m) h
    simpa [symbolAt, MvPolynomial.coeff_map] using hm
  choose q hq using hdvd
  let Q : Row 4 := ∑ m ∈ P.support, MvPolynomial.monomial m (q m)
  refine ⟨Q, ?_⟩
  apply MvPolynomial.ext
  intro m
  rw [MvPolynomial.coeff_C_mul]
  change linearFactor78 x * (∑ n ∈ P.support, MvPolynomial.monomial n (q n)).coeff m = P.coeff m
  rw [MvPolynomial.coeff_sum]
  by_cases hm : m ∈ P.support
  · rw [Finset.sum_eq_single m]
    · simp [hq m]
    · intro n _ hnm; simp [MvPolynomial.coeff_monomial, hnm]
    · intro h'; exact (h' hm).elim
  · rw [Finset.sum_eq_zero (fun n hn => by
      have hnm : n ≠ m := fun e => hm (e ▸ hn)
      simp [MvPolynomial.coeff_monomial, hnm]), mul_zero]
    exact (MvPolynomial.notMem_support_iff.mp hm).symm

private def bankEval78 (w : I → K) (x : Geom) (T : ℕ) : bankSub78 w T →ₗ[Geom] Symbol :=
  (symbolLinear78 x).comp (bankSub78 w T).subtype

private theorem mul_cutoff_iff_78 (w : I → K) (x : Geom) (hx : ∀ i : I, x ≠ embed (node i))
    (T : ℕ) (P : Row 4) :
    PR714BankRow78 w (T + 1) (MvPolynomial.C (linearFactor78 x) * P) ↔ PR714BankRow78 w T P := by
  rw [bankRow78_iff, bankRow78_iff, support_linear_mul78]
  apply and_congr
  · refine forall_congr' fun m => forall_congr' fun hm => ?_
    rw [MvPolynomial.coeff_C_mul, natDegree_mul (linearFactor78_ne x)
      (MvPolynomial.mem_support_iff.mp hm), linearFactor78_degree]
    constructor <;> rintro ⟨hb, hj, ht, hw, hJets⟩ <;>
      exact ⟨hb, hj, ht, by omega, hJets⟩
  · simp only [Contact, atJet, map_mul, MvPolynomial.eval_C]
    apply forall_congr'; intro i
    apply forall_congr'; intro S
    apply forall_congr'; intro hS
    generalize (3000 : ℕ) = m
    have hc : IsCoprime (linearFactor78 (embed (node i))) (linearFactor78 x) :=
      isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr (hx i).symm).isUnit
    have hd : IsCoprime (linearFactor78 (embed (node i)) ^ m) (linearFactor78 x) := hc.pow_left
    exact hd.dvd_mul_left_iff

private theorem zero_cutoff_kernel_78 (w : I → K) (x : Geom) :
    LinearMap.ker (bankEval78 w x 0) = ⊥ := by
  apply LinearMap.ker_eq_bot'.mpr
  intro P hP
  change symbolAt x P.val = 0 at hP
  obtain ⟨Q, hQ⟩ := divide_specialization78 P.val x hP
  have hp : PR714TrueWeight78 P.val 0 := P.property.2.1
  apply Subtype.ext
  change P.val = 0
  rw [← hQ]
  suffices Q = 0 by simp [this]
  apply MvPolynomial.ext
  intro m
  change _ = 0
  by_contra hnz
  have hm : m ∈ P.val.support := by
    rw [← hQ, support_linear_mul78]
    exact MvPolynomial.mem_support_iff.mpr hnz
  have h := hp m hm
  rw [← hQ, MvPolynomial.coeff_C_mul, natDegree_mul (linearFactor78_ne x) hnz,
    linearFactor78_degree] at h
  omega

private theorem kernel_finrank_78 (w : I → K) (x : Geom) (hx : ∀ i : I, x ≠ embed (node i))
    (T : ℕ) : Module.finrank Geom (LinearMap.ker (bankEval78 w x (T + 1))) =
      Module.finrank Geom (bankSub78 w T) := by
  let mulL : bankSub78 w T →ₗ[Geom] bankSub78 w (T + 1) :=
    { toFun := fun P => ⟨MvPolynomial.C (linearFactor78 x) * P.val,
        (mul_cutoff_iff_78 w x hx T P.val).mpr P.property⟩
      map_add' := fun P Q => Subtype.ext (mul_add _ _ _)
      map_smul' := fun c P => Subtype.ext
        ((LinearMap.mulLeft Geom (MvPolynomial.C (linearFactor78 x))).map_smul c P.val) }
  have hker_mem (P : bankSub78 w T) : mulL P ∈ LinearMap.ker (bankEval78 w x (T + 1)) := by
    rw [LinearMap.mem_ker]
    have hstep : bankEval78 w x (T + 1) (mulL P) =
        symbolAt x (MvPolynomial.C (linearFactor78 x) * P.val) := rfl
    rw [hstep]
    have h0 : symbolAt x (MvPolynomial.C (linearFactor78 x)) = 0 := by
      simp only [symbolAt, linearFactor78, MvPolynomial.map_C, Polynomial.coe_evalRingHom,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, map_zero]
    rw [RingHom.map_mul, h0, zero_mul]
  let L : bankSub78 w T →ₗ[Geom] (LinearMap.ker (bankEval78 w x (T + 1))) :=
    LinearMap.codRestrict _ mulL hker_mem
  have hL : Function.Bijective L := by
    have hnz : (MvPolynomial.C (linearFactor78 x) : Row 4) ≠ 0 := by
      simpa only [ne_eq, MvPolynomial.C_eq_zero] using linearFactor78_ne x
    constructor
    · intro P Q h
      apply Subtype.ext
      have heq := congrArg (fun V : LinearMap.ker (bankEval78 w x (T + 1)) => V.val.val) h
      change MvPolynomial.C (linearFactor78 x) * P.val =
        MvPolynomial.C (linearFactor78 x) * Q.val at heq
      exact mul_left_cancel₀ hnz heq
    · intro P
      have h : symbolAt x P.val.val = 0 := LinearMap.mem_ker.mp P.property
      obtain ⟨Q, hQ⟩ := divide_specialization78 P.val.val x h
      have hmem : PR714BankRow78 w (T + 1) (MvPolynomial.C (linearFactor78 x) * Q) := by
        rw [hQ]
        exact P.val.property
      refine ⟨⟨Q, (mul_cutoff_iff_78 w x hx T Q).mp hmem⟩, Subtype.ext (Subtype.ext hQ)⟩
  exact (LinearEquiv.ofBijective L hL).finrank_eq.symm

theorem pr714_symbol_families_78 (w : I → K) (x : Geom) (hx : ∀ i : I, x ≠ embed (node i)) :
    ∃ r : ℕ → ℕ, pr714SourceRank78 ≤ ∑ T ∈ Finset.range (pr714Cutoff78 + 1), r T ∧
      ∀ T ≤ pr714Cutoff78, ∃ e : Fin (r T) → Row 4,
        (∀ i, PR714BankRow78 w T (e i)) ∧
        LinearIndependent Geom (fun i => symbolAt x (e i)) := by
  classical
  let r (T : ℕ) := Module.finrank Geom (LinearMap.range (bankEval78 w x T))
  refine ⟨r, ?_, fun T _ => ?_⟩
  · have heq (T : ℕ) : Module.finrank Geom (bankSub78 w T) =
        ∑ V ∈ Finset.range (T + 1), r V := by
      induction T with
      | zero =>
        have h := LinearMap.finrank_range_add_finrank_ker
          (K := Geom) (V := bankSub78 w 0) (V₂ := Symbol) (bankEval78 w x 0)
        rw [zero_cutoff_kernel_78, finrank_bot, Nat.add_zero] at h
        simpa only [Nat.zero_add, Finset.sum_range_one] using h.symm
      | succ T ih =>
        have h := LinearMap.finrank_range_add_finrank_ker
          (K := Geom) (V := bankSub78 w (T + 1)) (V₂ := Symbol) (bankEval78 w x (T + 1))
        rw [kernel_finrank_78 w x hx, ih, Nat.add_comm] at h
        rw [Finset.sum_range_succ]
        exact h.symm
    obtain ⟨e, he, hmem⟩ := pr714_primary_rank_78 w
    have hi : LinearIndependent Geom
        (fun i => (⟨e i, hmem i⟩ : bankSub78 w pr714Cutoff78)) :=
      LinearIndependent.of_comp (bankSub78 w pr714Cutoff78).subtype he
    rw [← heq]
    simpa only [Fintype.card_fin] using hi.fintype_card_le_finrank
  · let b := Module.finBasis Geom (LinearMap.range (bankEval78 w x T))
    choose e he using fun i : Fin (r T) => LinearMap.mem_range.mp (b i).property
    refine ⟨fun i => (e i).val, fun i => (e i).property, ?_⟩
    have h : LinearIndependent Geom (fun i => (b i).val) :=
      b.linearIndependent.map' (LinearMap.range (bankEval78 w x T)).subtype
        (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    have heq : (fun i => symbolAt x (e i).val) = fun i => (b i).val := funext he
    rwa [heq]

private theorem exists_fresh_geom : ∃ x : Geom, ∀ i : I, x ≠ embed (node i) := by
  classical
  let used : Finset Geom := Finset.univ.image fun i : I => embed (node i)
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset used
  refine ⟨x, fun i h => hx ?_⟩
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h.symm⟩

/-- Unconditional existence of a nonzero PR #714 polynomial `Q : Row 4` vanishing to order `≥ 41`
    along all `γ ∈ Γ`, with `InBox (4024, 1679, 500)` and `x`-degree `≤ 538,955,999`. -/
theorem exists_pr714_cut41 {w Γ s} (hm : Messages6978 w Γ s) :
    ∃ Q : Row 4, Q ≠ 0 ∧ InBox (shape Q) ExpandedPrimary6970.primaryBox ∧
      (∀ m ∈ Q.support, (Q.coeff m).natDegree ≤ pr714Cutoff78) ∧
      ∀ γ ∈ Γ, OrderAt Q (extend (s γ)) 41 := by
  classical
  obtain ⟨x, hx⟩ := exists_fresh_geom
  obtain ⟨r, hr, hfam⟩ := pr714_symbol_families_78 w x hx
  have hr_le (T : ℕ) (hT : T ≤ pr714Cutoff78) : r T ≤ pr714SymCount := by
    obtain ⟨e, he, hli⟩ := hfam T hT
    let amb : Submodule Geom Symbol :=
      MvPolynomial.restrictSupport Geom (ExpandedColumns6970.jetColumns : Set JetExp)
    have _ : Module.Finite Geom amb :=
      MvPolynomial.restrictSupport_finite (ExpandedColumns6970.jetColumns.finite_toSet)
    let _ : Fintype (ExpandedColumns6970.jetColumns : Set JetExp) :=
      ExpandedColumns6970.jetColumns.finite_toSet.fintype
    have hfr : Module.finrank Geom amb = pr714SymCount := by
      unfold amb
      rw [Module.finrank_eq_card_basis (MvPolynomial.basisRestrictSupport Geom _)]
      rw [← Set.toFinset_card _]
      have heq : (ExpandedColumns6970.jetColumns : Set JetExp).toFinset =
          ExpandedColumns6970.jetColumns := by
        ext e; simp
      rw [heq, ExpandedShape6970.jet_count]
    let u (i : Fin (r T)) : amb := ⟨symbolAt x (e i), by
      rw [MvPolynomial.mem_restrictSupport_iff]
      intro m hm
      have hm_fin : m ∈ (symbolAt x (e i)).support := Finset.mem_coe.mp hm
      have hm' : m ∈ (e i).support := by
        rw [MvPolynomial.mem_support_iff] at hm_fin ⊢
        intro h0
        apply hm_fin
        simp [symbolAt, MvPolynomial.coeff_map, h0]
      have hjets := (he i).2.2.1 m hm'
      simpa only [ExpandedColumns6970.jetColumns, Set.Finite.mem_toFinset, Finset.mem_coe] using hjets⟩
    have hu : LinearIndependent Geom u := hli.of_comp amb.subtype
    have hc := hu.fintype_card_le_finrank
    rw [Fintype.card_fin, hfr] at hc
    exact hc
  -- Threshold: T ≤ 537108119 gives PR714RequiredOrder78 T ≥ 41
  have hex : ∃ T ∈ Finset.range (pr714Cutoff78 + 1), T ≤ 537108119 ∧ 0 < r T := by
    by_contra hnone
    push Not at hnone
    have hsplit : ∑ T ∈ Finset.range (pr714Cutoff78 + 1), r T ≤
        ∑ T ∈ Finset.Ico 537108120 (pr714Cutoff78 + 1), pr714SymCount := by
      have hsub : (Finset.range (pr714Cutoff78 + 1)).filter (fun T => 0 < r T) ⊆
          Finset.Ico 537108120 (pr714Cutoff78 + 1) := by
        intro T hT
        rw [Finset.mem_filter] at hT
        rw [Finset.mem_Ico]
        have hlt := Finset.mem_range.mp hT.1
        have hnot := hnone T hT.1
        have hgt : 537108119 < T := by
          by_contra hle; exact Nat.not_lt_of_ge (hnot (Nat.le_of_not_lt hle)) hT.2
        exact ⟨by omega, hlt⟩
      calc
        ∑ T ∈ Finset.range (pr714Cutoff78 + 1), r T
          = ∑ T ∈ (Finset.range (pr714Cutoff78 + 1)).filter (fun T => 0 < r T), r T := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun T _ => ?_
              split_ifs with h
              · rfl
              · omega
        _ ≤ ∑ T ∈ (Finset.range (pr714Cutoff78 + 1)).filter (fun T => 0 < r T), pr714SymCount :=
              Finset.sum_le_sum fun T hT =>
                hr_le T (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hT).1))
        _ ≤ ∑ T ∈ Finset.Ico 537108120 (pr714Cutoff78 + 1), pr714SymCount :=
              Finset.sum_le_sum_of_subset hsub
    simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul] at hsplit
    have hlow := pr714_sourceRank_ge
    have hlt : (pr714Cutoff78 + 1 - 537108120) * pr714SymCount < 802968942976777742 := by decide
    omega
  obtain ⟨T, hTrange, hTsmall, hrpos⟩ := hex
  have hTle : T ≤ pr714Cutoff78 := Nat.le_of_lt_succ (Finset.mem_range.mp hTrange)
  obtain ⟨e, he, hli⟩ := hfam T hTle
  let i0 : Fin (r T) := ⟨0, hrpos⟩
  let Q : Row 4 := e i0
  have hQne : Q ≠ 0 := by
    intro h0
    apply hli.ne_zero i0
    change symbolAt x Q = 0
    rw [h0, map_zero]
  have hQbank := he i0
  have hord_ge : 41 ≤ PR714RequiredOrder78 T := by
    unfold PR714RequiredOrder78 pr714Cutoff78 pr714Width78 agreement6978 bankDegree6978
    omega
  refine ⟨Q, hQne, hQbank.1, ?_, ?_⟩
  · intro m hm_supp
    have htw := hQbank.2.1 m hm_supp
    have hle : (Q.coeff m).natDegree ≤ T := (Nat.le_add_right _ _).trans htw
    exact hle.trans hTle
  · intro γ hγ
    obtain ⟨H, hHcard, hHhits⟩ := hm.hits γ hγ
    have hord := pr714_order_of_contact_78 w Q hTle hQbank.2.1 hQbank.2.2.2
      (S := extend (s γ))
      (Polynomial.natDegree_map_le.trans (hm.degree γ hγ)) hHcard
      (fun i hi => by
        change (Polynomial.map embed (s γ)).eval (embed (node i)) = embed (w i)
        rw [Polynomial.eval_map, Polynomial.eval₂_hom, hHhits i hi])
    intro m hm_supp
    exact hord_ge.trans (hord m hm_supp)

/-- Unconditional existence of a nonzero `bank4` polynomial `Q ∈ bank4ContactSpace Γ s 32`. -/
theorem exists_bank4_cut32 {w Γ s} (hm : Messages6978 w Γ s) :
    ∃ Q : GeoJets5, Q ≠ 0 ∧ Q ∈ bank4ContactSpace Γ s 32 := by
  have hsum := bank4_layer_sum hm
  have hfin_amb : Module.Finite K1_13_6.GenericField bank4AmbientSpace := by
    have hset : Box5Support 1350 720 180 =
        (Koala6978.Jet4.NodeRank.box5SymFinset 1350 720 180 : Set (Fin 5 →₀ ℕ)) := by
      ext u
      simp only [Box5Support, Set.mem_ofPred_eq, Finset.mem_coe,
        Koala6978.Jet4.NodeRank.mem_box5SymFinset]
      have h1 : u.sum (fun _ a => a) = u.weight Koala6978.Jet4.NodeRank.gradeWeight5 := by
        rw [Koala6978.Jet4.NodeRank.weight_gradeWeight5]
        simp [Finsupp.sum_fintype, Fin.sum_univ_five]
      have h2 : u.sum (fun i a => i.val * a) = u.weight Koala6978.Jet4.NodeRank.oldWeight5 := by
        rw [Koala6978.Jet4.NodeRank.weight_oldWeight5]
        simp [Finsupp.sum_fintype, Fin.sum_univ_five]
      rw [h1, h2]
    unfold bank4AmbientSpace
    exact MvPolynomial.restrictSupport_finite
      (hset ▸ (Koala6978.Jet4.NodeRank.box5SymFinset 1350 720 180).finite_toSet)
  have _ : Module.Finite K1_13_6.GenericField bank4AmbientSpace := hfin_amb
  have hle_amb (l : ℕ) :
      Module.finrank K1_13_6.GenericField (bank4ContactSpace Γ s (l + 1)) ≤ bank4SymCount := by
    rw [← finrank_bank4AmbientSpace]
    exact Submodule.finrank_mono (inf_le_left : bank4ContactSpace Γ s (l + 1) ≤ bank4AmbientSpace)
  have hne : bank4ContactSpace Γ s 32 ≠ ⊥ := by
    intro hbot
    have hzero (l : ℕ) (hl : 31 ≤ l) :
        Module.finrank K1_13_6.GenericField (bank4ContactSpace Γ s (l + 1)) = 0 := by
      have hsub : bank4ContactSpace Γ s (l + 1) ≤ ⊥ :=
        (bank4ContactSpace_antitone Γ s (by omega : 32 ≤ l + 1)).trans hbot.le
      rw [le_bot_iff.mp hsub, finrank_bot]
    have hcap : ∑ l ∈ Finset.range 1000,
        Module.finrank K1_13_6.GenericField (bank4ContactSpace Γ s (l + 1)) ≤
        31 * bank4SymCount := by
      calc
        ∑ l ∈ Finset.range 1000,
            Module.finrank K1_13_6.GenericField (bank4ContactSpace Γ s (l + 1))
          = ∑ l ∈ Finset.range 31,
              Module.finrank K1_13_6.GenericField (bank4ContactSpace Γ s (l + 1)) := by
              rw [← Finset.sum_subset (Finset.range_mono (by decide : 31 ≤ 1000))]
              intro l hl hnot
              rw [Finset.mem_range] at hl hnot
              exact hzero l (by omega)
        _ ≤ ∑ _l ∈ Finset.range 31, bank4SymCount :=
              Finset.sum_le_sum fun l _ => hle_amb l
        _ = 31 * bank4SymCount := by simp
    have hgt : 31 * bank4SymCount < bank4LayerNeed := by decide
    omega
  obtain ⟨Q, hQmem, hQne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨Q, hQne, hQmem⟩

end
end PR714AndBank4

/-! ## Section 3: Algebraic-Closure Bridges (`GeoJets5Alg`, `GeoJets4Alg`), Non-Divisibility, & Cylinder Height -/

section AlgClosureBridge

noncomputable section

open Polynomial MvPolynomial
open K1 K1_13 K1_13_6
open Koala6978.Jet4 Koala6978.Jet4.AlgGeo
open scoped BigOperators

abbrev GeoJets4 := MvPolynomial (Fin 4) K1_13_6.GenericField
abbrev GeoJets4Alg := MvPolynomial (Fin 4) K1_13_6.GeoField

/-- Canonical field embedding `GenericField →+* GeoField`. -/
abbrev genericToAlg : K1_13_6.GenericField →+* K1_13_6.GeoField :=
  algebraMap K1_13_6.GenericField K1_13_6.GeoField

/-- Coefficient-wise embedding `GeoJets5 →+* GeoJets5Alg`. -/
def toAlg5 : GeoJets5 →+* GeoJets5Alg :=
  MvPolynomial.map genericToAlg

/-- Coefficient-wise embedding `GeoJets4 →+* GeoJets4Alg`. -/
def toAlg4 : GeoJets4 →+* GeoJets4Alg :=
  MvPolynomial.map genericToAlg

/-- Embedding `Row5 →+* GeoJets5Alg`. -/
def row5ToAlg : Row5 →+* GeoJets5Alg :=
  toAlg5.comp toGenericField5

/-- Embedding `Row 4 →+* GeoJets4`. -/
def row4ToGeneric4 : K1_13.Row 4 →+* GeoJets4 :=
  MvPolynomial.map polyToGeneric

/-- Embedding `Row 4 →+* GeoJets4Alg`. -/
def row4ToAlg4 : K1_13.Row 4 →+* GeoJets4Alg :=
  toAlg4.comp row4ToGeneric4

/-- Variable inclusion `GeoJets4Alg →+* GeoJets5Alg` (`y_i ↦ y_i`, `i : Fin 4`). -/
def liftGeo4Alg : GeoJets4Alg →+* GeoJets5Alg :=
  (MvPolynomial.rename Fin.castSucc).toRingHom

/-- Embedding `Row 4 →+* GeoJets5Alg` via `liftRow` / `liftGeo4Alg`. -/
def row4ToAlg5 : K1_13.Row 4 →+* GeoJets5Alg :=
  liftGeo4Alg.comp row4ToAlg4

theorem genericToAlg_injective : Function.Injective genericToAlg :=
  RingHom.injective genericToAlg

theorem toAlg5_injective : Function.Injective toAlg5 :=
  MvPolynomial.map_injective genericToAlg genericToAlg_injective

theorem toAlg4_injective : Function.Injective toAlg4 :=
  MvPolynomial.map_injective genericToAlg genericToAlg_injective

theorem row5ToAlg_injective : Function.Injective row5ToAlg :=
  toAlg5_injective.comp toGenericField5_injective

theorem row4ToAlg4_injective : Function.Injective row4ToAlg4 :=
  toAlg4_injective.comp (MvPolynomial.map_injective polyToGeneric polyToGeneric_injective)

theorem liftGeo4Alg_injective : Function.Injective liftGeo4Alg :=
  MvPolynomial.rename_injective Fin.castSucc (Fin.castSucc_injective 4)

theorem row4ToAlg5_injective : Function.Injective row4ToAlg5 :=
  liftGeo4Alg_injective.comp row4ToAlg4_injective

theorem row4ToAlg5_eq_row5ToAlg_liftRow (Q : K1_13.Row 4) :
    row4ToAlg5 Q = row5ToAlg (liftRow Q) := by
  have h : row4ToAlg5 = row5ToAlg.comp liftRow := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [row4ToAlg5, liftGeo4Alg, row4ToAlg4, toAlg4, row4ToGeneric4, row5ToAlg,
        toAlg5, toGenericField5, liftRow]
    · intro i; simp [row4ToAlg5, liftGeo4Alg, row4ToAlg4, toAlg4, row4ToGeneric4, row5ToAlg,
        toAlg5, toGenericField5, liftRow]
  exact RingHom.congr_fun h Q

theorem support_toAlg5 (Q : GeoJets5) : (toAlg5 Q).support = Q.support := by
  ext m
  simp only [MvPolynomial.mem_support_iff, toAlg5, MvPolynomial.coeff_map, ne_eq]
  constructor
  · intro h h0; exact h (by rw [h0, map_zero])
  · intro h h0; exact h (genericToAlg_injective (h0.trans (map_zero genericToAlg).symm))

theorem totalDegree_toAlg5 (Q : GeoJets5) : (toAlg5 Q).totalDegree = Q.totalDegree := by
  simp only [MvPolynomial.totalDegree, support_toAlg5]

theorem totalDegree_row5ToAlg (P : Row5) : (row5ToAlg P).totalDegree = P.totalDegree := by
  rw [row5ToAlg, RingHom.comp_apply, totalDegree_toAlg5, totalDegree_toGenericField5]

theorem degreeOf_toAlg5 (Q : GeoJets5) (i : Fin 5) : (toAlg5 Q).degreeOf i = Q.degreeOf i := by
  simp only [MvPolynomial.degreeOf_eq_sup, support_toAlg5]

theorem degreeOf_row5ToAlg (P : Row5) (i : Fin 5) : (row5ToAlg P).degreeOf i = P.degreeOf i := by
  rw [row5ToAlg, RingHom.comp_apply, degreeOf_toAlg5]
  simp only [MvPolynomial.degreeOf_eq_sup, support_toGenericField5]

theorem totalDegree_row4ToAlg5 (Q : K1_13.Row 4) : (row4ToAlg5 Q).totalDegree = Q.totalDegree := by
  rw [row4ToAlg5_eq_row5ToAlg_liftRow, totalDegree_row5ToAlg]
  unfold liftRow
  rw [MvPolynomial.totalDegree, MvPolynomial.totalDegree]
  change (MvPolynomial.rename Fin.castSucc Q).support.sup (fun m => m.sum fun _ a => a) = _
  rw [MvPolynomial.support_rename_of_injective (Fin.castSucc_injective 4), Finset.sup_image]
  refine Finset.sup_congr rfl fun u _ => ?_
  exact Finsupp.sum_mapDomain_index (h := fun _ a => a) (fun _ => rfl) (fun _ _ _ => rfl)

theorem degreeOf_four_liftGeo4Alg (Q : GeoJets4Alg) : (liftGeo4Alg Q).degreeOf 4 = 0 := by
  rw [MvPolynomial.degreeOf_eq_sup]
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro m hm
  change m ∈ (MvPolynomial.rename Fin.castSucc Q).support at hm
  rw [MvPolynomial.support_rename_of_injective (Fin.castSucc_injective 4)] at hm
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hm
  have h0 : (Finsupp.mapDomain Fin.castSucc u) 4 = 0 := by
    rw [Finsupp.mapDomain_of_notMem_range]
    rintro ⟨i, hi⟩
    have hi4 : i.val < 4 := i.isLt
    have hval := congrArg Fin.val hi
    dsimp at hval
    omega
  exact h0.le

theorem degreeOf_four_row4ToAlg5 (Q : K1_13.Row 4) : (row4ToAlg5 Q).degreeOf 4 = 0 :=
  degreeOf_four_liftGeo4Alg (row4ToAlg4 Q)

/-- Unconditional non-divisibility: if `F ∈ GeoJets5Alg` has `1 ≤ F.degreeOf 4` and `0 ≠ Q ∈ GeoJets4Alg`,
    then `liftGeo4Alg Q ∉ Ideal.span {F}`. -/
theorem liftGeo4Alg_not_mem_span_of_deg4_pos {F : GeoJets5Alg} (hF : 1 ≤ F.degreeOf 4)
    {Q : GeoJets4Alg} (hQ : Q ≠ 0) :
    liftGeo4Alg Q ∉ Ideal.span ({F} : Set GeoJets5Alg) := by
  intro hmem
  obtain ⟨H, hH⟩ := Ideal.mem_span_singleton.mp hmem
  have hQ' : liftGeo4Alg Q ≠ 0 := fun h0 => hQ (liftGeo4Alg_injective (h0.trans (map_zero liftGeo4Alg).symm))
  have hFne : F ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hH; exact hQ' hH
  have hHne : H ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hH; exact hQ' hH
  let equivLast : GeoJets5Alg ≃ₐ[K1_13_6.GeoField] Polynomial GeoJets4Alg :=
    (MvPolynomial.renameEquiv K1_13_6.GeoField (finRotate 5)).trans
      (MvPolynomial.finSuccEquiv K1_13_6.GeoField 4)
  have hnat_deg (G : GeoJets5Alg) : (equivLast G).natDegree = G.degreeOf 4 := by
    change ((MvPolynomial.finSuccEquiv K1_13_6.GeoField 4)
      (MvPolynomial.rename (finRotate 5) G)).natDegree = G.degreeOf 4
    rw [MvPolynomial.natDegree_finSuccEquiv]
    rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup,
      MvPolynomial.support_rename_of_injective (finRotate 5).injective, Finset.sup_image]
    refine Finset.sup_congr rfl fun m _ => ?_
    change (Finsupp.mapDomain (finRotate 5) m) 0 = m 4
    have hrot0 : (finRotate 5).symm (0 : Fin 5) = (4 : Fin 5) := by decide
    rw [Finsupp.mapDomain_equiv_apply, hrot0]
  have hmul : equivLast (liftGeo4Alg Q) = equivLast F * equivLast H := by
    rw [← map_mul, hH]
  have h1 : equivLast F ≠ 0 := fun h0 => hFne (equivLast.injective (h0.trans (map_zero equivLast).symm))
  have h2 : equivLast H ≠ 0 := fun h0 => hHne (equivLast.injective (h0.trans (map_zero equivLast).symm))
  have hd := congrArg Polynomial.natDegree hmul
  rw [Polynomial.natDegree_mul h1 h2, hnat_deg, hnat_deg, hnat_deg,
    degreeOf_four_liftGeo4Alg Q] at hd
  omega

theorem row4ToAlg5_not_mem_span_of_deg4_pos {F : GeoJets5Alg} (hF : 1 ≤ F.degreeOf 4)
    {Q : K1_13.Row 4} (hQ : Q ≠ 0) :
    row4ToAlg5 Q ∉ Ideal.span ({F} : Set GeoJets5Alg) :=
  liftGeo4Alg_not_mem_span_of_deg4_pos hF
    (fun h0 => hQ (row4ToAlg4_injective (h0.trans (map_zero _).symm)))

/-- Generic 5-jet point over `GeoField`. -/
def jetPoint5Alg (S : Polynomial K1_13.Geom) : Fin 5 → K1_13_6.GeoField :=
  fun i => genericToAlg (jetPoint5 S i)

/-- Evaluation of `Q ∈ GeoJets5Alg` at `jetPoint5Alg S`. -/
def evalAlg5 (S : Polynomial K1_13.Geom) : GeoJets5Alg →+* K1_13_6.GeoField :=
  MvPolynomial.eval (jetPoint5Alg S)

theorem evalAlg5_toAlg5 (S : Polynomial K1_13.Geom) (Q : GeoJets5) :
    evalAlg5 S (toAlg5 Q) = genericToAlg (evalGeneric5 S Q) := by
  unfold evalAlg5 toAlg5 evalGeneric5 jetPoint5Alg
  rw [MvPolynomial.eval_map]
  exact (MvPolynomial.hom_eval₂ Q (RingHom.id _) genericToAlg (jetPoint5 S)).symm

theorem evalAlg5_row5ToAlg (S : Polynomial K1_13.Geom) (P : Row5) :
    evalAlg5 S (row5ToAlg P) = genericToAlg (polyToGeneric (K1_13.atJet P S)) := by
  rw [row5ToAlg, RingHom.comp_apply, evalAlg5_toAlg5, evalGeneric5_toGenericField5]

theorem evalAlg5_row5ToAlg_eq_zero_iff (S : Polynomial K1_13.Geom) (P : Row5) :
    evalAlg5 S (row5ToAlg P) = 0 ↔ K1_13.atJet P S = 0 := by
  rw [evalAlg5_row5ToAlg]
  constructor
  · intro h
    have h1 : polyToGeneric (K1_13.atJet P S) = 0 :=
      genericToAlg_injective (h.trans (map_zero genericToAlg).symm)
    exact polyToGeneric_injective (h1.trans (map_zero polyToGeneric).symm)
  · intro h; rw [h, map_zero, map_zero]

/-- Vanishing of `Q ∈ GeoJets5Alg` to order `≥ d` at `jetPoint5Alg S`. -/
def OrderAtAlg5 (Q : GeoJets5Alg) (S : Polynomial K1_13.Geom) (d : ℕ) : Prop :=
  ∀ m ∈ (shiftPoly (jetPoint5Alg S) Q).support, d ≤ multiOrder m

theorem shiftPoly_toAlg5 (S : Polynomial K1_13.Geom) (Q : GeoJets5) :
    shiftPoly (jetPoint5Alg S) (toAlg5 Q) = toAlg5 (shiftJetGeo5 Q S) := by
  rw [shiftJetGeo5_eq_shiftPoly]
  have h : ((shiftPoly (jetPoint5Alg S)).toRingHom).comp toAlg5 =
      toAlg5.comp (shiftPoly (jetPoint5 S)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [shiftPoly, toAlg5]
    · intro i; simp [shiftPoly, toAlg5, jetPoint5Alg]
  exact RingHom.congr_fun h Q

theorem orderAtAlg5_toAlg5 {Q : GeoJets5} {S : Polynomial K1_13.Geom} {d : ℕ}
    (h : OrderAtGeo5 Q S d) : OrderAtAlg5 (toAlg5 Q) S d := by
  intro m hm
  rw [shiftPoly_toAlg5, support_toAlg5] at hm
  exact h m hm

theorem orderAtAlg5_row5ToAlg {P : Row5} {S : Polynomial K1_13.Geom} {d : ℕ}
    (h : K1_13.OrderAt P S d) : OrderAtAlg5 (row5ToAlg P) S d :=
  orderAtAlg5_toAlg5 ((orderAt_iff_orderAtGeo5 P S d).mp h)

theorem orderAtAlg5_row4ToAlg5 {Q : K1_13.Row 4} {S : Polynomial K1_13.Geom} {d : ℕ}
    (h : K1_13.OrderAt Q S d) : OrderAtAlg5 (row4ToAlg5 Q) S d := by
  rw [row4ToAlg5_eq_row5ToAlg_liftRow]
  apply orderAtAlg5_row5ToAlg
  intro m hm
  have hshift : K1_13.shiftJet (liftRow Q) S = liftRow (K1_13.shiftJet Q S) := by
    let sh5 : Row5 →+* Row5 :=
      MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i => MvPolynomial.X i + MvPolynomial.C (K1_13.jet S i))
    let sh4 : K1_13.Row 4 →+* K1_13.Row 4 :=
      MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i => MvPolynomial.X i + MvPolynomial.C (K1_13.jet S i))
    have hcomp : sh5.comp liftRow = liftRow.comp sh4 := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [sh5, sh4, liftRow]
      · intro i; simp [sh5, sh4, liftRow, K1_13.jet]
    exact RingHom.congr_fun hcomp Q
  rw [hshift] at hm
  change m ∈ (MvPolynomial.rename Fin.castSucc (K1_13.shiftJet Q S)).support at hm
  rw [MvPolynomial.support_rename_of_injective (Fin.castSucc_injective 4)] at hm
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hm
  have hsum : (Finsupp.mapDomain Fin.castSucc u).sum (fun _ a => a) = u.sum (fun _ a => a) :=
    Finsupp.sum_mapDomain_index_inj (Fin.castSucc_injective 4)
  rw [hsum]
  exact h u hu

theorem orderAtAlg5_hasseDeriv {Q : GeoJets5Alg} {S : Polynomial K1_13.Geom} {r : ℕ}
    (h : OrderAtAlg5 Q S r) (α : Fin 5 →₀ ℕ) :
    OrderAtAlg5 (hasseDeriv α Q) S (r - multiOrder α) := by
  intro m hm
  rw [shiftPoly_hasseDeriv] at hm
  have hsupp := mem_support_hasseDeriv hm
  have hr := h (m + α) hsupp
  rw [multiOrder_add] at hr
  omega

theorem evalAlg5_eq_zero_of_orderAtAlg5 {Q : GeoJets5Alg} {S : Polynomial K1_13.Geom} {r : ℕ}
    (h : OrderAtAlg5 Q S r) (hr : 1 ≤ r) :
    evalAlg5 S Q = 0 := by
  by_contra hnz
  have h0 : (shiftPoly (jetPoint5Alg S) Q).coeff 0 = evalAlg5 S Q := by
    have hev : MvPolynomial.eval (0 : Fin 5 → K1_13_6.GeoField) (shiftPoly (jetPoint5Alg S) Q) =
        evalAlg5 S Q := by
      have hcomp : (MvPolynomial.eval (0 : Fin 5 → K1_13_6.GeoField)).comp
          (shiftPoly (jetPoint5Alg S)).toRingHom = evalAlg5 S := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [shiftPoly, evalAlg5]
        · intro i; simp [shiftPoly, evalAlg5]
      exact RingHom.congr_fun hcomp Q
    rw [← hev, MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
  have hmem : (0 : Fin 5 →₀ ℕ) ∈ (shiftPoly (jetPoint5Alg S) Q).support :=
    MvPolynomial.mem_support_iff.mpr (h0.trans_ne hnz)
  have hord := h 0 hmem
  rw [multiOrder_zero] at hord
  omega

theorem evalAlg5_hasseDeriv_eq_zero {Q : GeoJets5Alg} {S : Polynomial K1_13.Geom} {r : ℕ}
    (h : OrderAtAlg5 Q S r) {α : Fin 5 →₀ ℕ} (hα : multiOrder α < r) :
    evalAlg5 S (hasseDeriv α Q) = 0 :=
  evalAlg5_eq_zero_of_orderAtAlg5 (orderAtAlg5_hasseDeriv h α) (by omega)

/-- **Cylinder Height Exclusion (3-line proof):**
    If `P ⊂ GeoJets5Alg` is prime containing `row5ToAlg f` and vanishing at a regular point `S`
    (`RegularAt5 f S`), then `P` cannot be a cylinder `(P ∩ GeoJets4Alg)[y₄]`, so
    `(P.comap liftGeo4Alg).height < P.height`!
    This immediately forces `ht (V ∩ GeoJets4Alg) = 1` when `ht V = 2` and
    `ht (S ∩ GeoJets4Alg) = 2` when `ht S = 3`. -/
theorem ht_comap_lt_of_regularAt5 {f : Row5} {S : Polynomial K1_13.Geom}
    (hreg : RegularAt5 f S) {P : Ideal GeoJets5Alg} (hP : P.IsPrime)
    (hfP : row5ToAlg f ∈ P) (hS : ∀ g ∈ P, evalAlg5 S g = 0) :
    (P.comap liftGeo4Alg).height < P.height := by
  let I₄ := P.comap liftGeo4Alg
  have hI4_prime : I₄.IsPrime := hP.comap liftGeo4Alg
  -- Show `I₄.map liftGeo4Alg` is prime and strictly contained in `P`!
  -- Use `equivLast : GeoJets5Alg ≃ₐ[GeoField] Polynomial GeoJets4Alg`!
  let equivLast : GeoJets5Alg ≃ₐ[K1_13_6.GeoField] Polynomial GeoJets4Alg :=
    (MvPolynomial.renameEquiv K1_13_6.GeoField (finRotate 5)).trans
      (MvPolynomial.finSuccEquiv K1_13_6.GeoField 4)
  have hrot_cast (i : Fin 4) : (finRotate 5) i.castSucc = i.succ := by
    fin_cases i <;> decide
  have hrot_four : (finRotate 5) (4 : Fin 5) = (0 : Fin 5) := by decide
  have hequiv_lift (q : GeoJets4Alg) : equivLast (liftGeo4Alg q) = Polynomial.C q := by
    change MvPolynomial.finSuccEquiv K1_13_6.GeoField 4
      (MvPolynomial.rename (finRotate 5) (MvPolynomial.rename Fin.castSucc q)) = Polynomial.C q
    rw [MvPolynomial.rename_rename]
    have hfun : ((finRotate 5) ∘ Fin.castSucc : Fin 4 → Fin 5) = Fin.succ := by
      funext i; exact hrot_cast i
    rw [hfun]
    induction q using MvPolynomial.induction_on with
    | C a =>
      simp only [MvPolynomial.rename_C, MvPolynomial.finSuccEquiv_apply, MvPolynomial.eval₂Hom_C,
        RingHom.comp_apply]
    | add p₁ p₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | mul_X p i ih =>
      rw [map_mul, MvPolynomial.rename_X, map_mul, ih, MvPolynomial.finSuccEquiv_X_succ,
        ← Polynomial.C_mul]
  have hequiv_X4 : equivLast (MvPolynomial.X 4) = Polynomial.X := by
    change MvPolynomial.finSuccEquiv K1_13_6.GeoField 4
      (MvPolynomial.rename (finRotate 5) (MvPolynomial.X 4)) = Polynomial.X
    rw [MvPolynomial.rename_X, hrot_four, MvPolynomial.finSuccEquiv_X_zero]
  let π : Polynomial GeoJets4Alg →+* Polynomial (GeoJets4Alg ⧸ I₄) :=
    Polynomial.mapRingHom (Ideal.Quotient.mk I₄)
  let Φ : GeoJets5Alg →+* Polynomial (GeoJets4Alg ⧸ I₄) := π.comp equivLast.toRingHom
  have hker_prime : (RingHom.ker Φ).IsPrime := by
    have _ : IsDomain (GeoJets4Alg ⧸ I₄) := Ideal.Quotient.isDomain I₄
    exact RingHom.ker_isPrime Φ
  have hker_le_P : RingHom.ker Φ ≤ P := by
    intro g hg
    have hcoeff (k : ℕ) : (equivLast g).coeff k ∈ I₄ := by
      have hk := congrArg (fun p : Polynomial (GeoJets4Alg ⧸ I₄) => p.coeff k)
        (RingHom.mem_ker.mp hg)
      change (Polynomial.map (Ideal.Quotient.mk I₄) (equivLast g)).coeff k = 0 at hk
      rw [Polynomial.coeff_map] at hk
      exact Ideal.Quotient.eq_zero_iff_mem.mp hk
    have hg_eq : g = ∑ k ∈ (equivLast g).support,
        liftGeo4Alg ((equivLast g).coeff k) * (MvPolynomial.X 4 : GeoJets5Alg) ^ k := by
      apply equivLast.injective
      rw [map_sum]
      conv_lhs => rw [(equivLast g).as_sum_support_C_mul_X_pow]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, map_pow, hequiv_lift, hequiv_X4]
    rw [hg_eq]
    exact Ideal.sum_mem P fun k _ => Ideal.mul_mem_right _ P (hcoeff k)
  have hker_lt_P : RingHom.ker Φ < P := by
    refine lt_of_le_of_ne hker_le_P ?_
    intro heq
    have hf_ker : row5ToAlg f ∈ RingHom.ker Φ := heq ▸ hfP
    have hcoeff_f (k : ℕ) : (equivLast (row5ToAlg f)).coeff k ∈ I₄ := by
      have hk := congrArg (fun p : Polynomial (GeoJets4Alg ⧸ I₄) => p.coeff k)
        (RingHom.mem_ker.mp hf_ker)
      change (Polynomial.map (Ideal.Quotient.mk I₄) (equivLast (row5ToAlg f))).coeff k = 0 at hk
      rw [Polynomial.coeff_map] at hk
      exact Ideal.Quotient.eq_zero_iff_mem.mp hk
    have hsep_eq : equivLast (row5ToAlg (separant5 f)) =
        Polynomial.derivative (equivLast (row5ToAlg f)) := by
      have hpderiv : row5ToAlg (separant5 f) = MvPolynomial.pderiv 4 (row5ToAlg f) := by
        unfold separant5 row5ToAlg toAlg5 toGenericField5
        simp only [RingHom.comp_apply]
        rw [MvPolynomial.pderiv_map, MvPolynomial.pderiv_map]
      rw [hpderiv]
      generalize row5ToAlg f = G
      induction G using MvPolynomial.induction_on with
      | C a =>
        have hC : equivLast (MvPolynomial.C a) = Polynomial.C (MvPolynomial.C a) := by
          have := hequiv_lift (MvPolynomial.C a)
          simpa [liftGeo4Alg] using this
        rw [MvPolynomial.pderiv_C, map_zero, hC, Polynomial.derivative_C]
      | add p₁ p₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
      | mul_X p i ih =>
        simp only [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, map_add, map_mul, ih]
        by_cases hi : i = 4
        · subst hi
          rw [Pi.single_eq_same, map_one, mul_one, hequiv_X4, Polynomial.derivative_mul,
            Polynomial.derivative_X, mul_one, add_comm, mul_comm (Polynomial.derivative _)]
        · rw [Pi.single_eq_of_ne hi, map_zero, mul_zero, zero_add]
          have hi' : ∃ j : Fin 4, i = Fin.castSucc j :=
            ⟨⟨i.val, by omega⟩, Fin.ext rfl⟩
          obtain ⟨j, rfl⟩ := hi'
          have hXi : (MvPolynomial.X (Fin.castSucc j) : GeoJets5Alg) =
              liftGeo4Alg (MvPolynomial.X j) := by
            simp [liftGeo4Alg]
          rw [hXi, hequiv_lift, Polynomial.derivative_mul, Polynomial.derivative_C, mul_zero,
            add_zero, mul_comm]
    have hsep_ker : row5ToAlg (separant5 f) ∈ RingHom.ker Φ := by
      rw [RingHom.mem_ker]
      ext k
      change (Polynomial.map (Ideal.Quotient.mk I₄) (equivLast (row5ToAlg (separant5 f)))).coeff k = 0
      rw [Polynomial.coeff_map, hsep_eq, Polynomial.coeff_derivative,
        Ideal.Quotient.eq_zero_iff_mem]
      exact I₄.mul_mem_right _ (hcoeff_f (k + 1))
    have hsep_P : row5ToAlg (separant5 f) ∈ P := hker_le_P hsep_ker
    have hsep_zero : K1_13.atJet (separant5 f) S = 0 :=
      (evalAlg5_row5ToAlg_eq_zero_iff S (separant5 f)).mp (hS _ hsep_P)
    exact hreg hsep_zero
  have hht_lt : (RingHom.ker Φ).height < P.height := by
    have hle := Ideal.height_add_one_le_of_lt_of_isPrime hker_lt_P
    have hfin_ker : (RingHom.ker Φ).height ≠ ⊤ := Ideal.height_ne_top_of_isPrime
    exact (ENat.add_one_le_iff hfin_ker).mp hle
  have hht_le : I₄.height ≤ (RingHom.ker Φ).height := by
    let liftP (Q : Ideal GeoJets4Alg) : Ideal GeoJets5Alg :=
      RingHom.ker ((Polynomial.mapRingHom (Ideal.Quotient.mk Q)).comp equivLast.toRingHom)
    have hlift_prime (Q : Ideal GeoJets4Alg) (hQ : Q.IsPrime) : (liftP Q).IsPrime := by
      have _ : IsDomain (GeoJets4Alg ⧸ Q) := Ideal.Quotient.isDomain Q
      exact RingHom.ker_isPrime _
    have hlift_comap (Q : Ideal GeoJets4Alg) : (liftP Q).comap liftGeo4Alg = Q := by
      ext q
      simp only [Ideal.mem_comap, liftP, RingHom.mem_ker]
      change Polynomial.map (Ideal.Quotient.mk Q) (equivLast (liftGeo4Alg q)) = 0 ↔ q ∈ Q
      rw [hequiv_lift, Polynomial.map_C, Polynomial.C_eq_zero, Ideal.Quotient.eq_zero_iff_mem]
    have hlift_mono {Q₁ Q₂ : Ideal GeoJets4Alg} (h : Q₁ ≤ Q₂) : liftP Q₁ ≤ liftP Q₂ := by
      intro g hg
      rw [RingHom.mem_ker] at hg ⊢
      ext k
      have hk := congrArg (fun p => p.coeff k) hg
      change (Polynomial.map (Ideal.Quotient.mk Q₁) (equivLast g)).coeff k = 0 at hk
      change (Polynomial.map (Ideal.Quotient.mk Q₂) (equivLast g)).coeff k = 0
      rw [Polynomial.coeff_map, Ideal.Quotient.eq_zero_iff_mem] at hk ⊢
      exact h hk
    have hlift_strict {Q₁ Q₂ : Ideal GeoJets4Alg} (h : Q₁ < Q₂) : liftP Q₁ < liftP Q₂ := by
      refine lt_of_le_of_ne (hlift_mono h.le) ?_
      intro heq
      exact h.ne (by rw [← hlift_comap Q₁, heq, hlift_comap Q₂])
    obtain ⟨c, hclast, hclen⟩ := Ideal.exists_ltSeries_length_eq_height I₄
    let fMap : PrimeSpectrum GeoJets4Alg → PrimeSpectrum GeoJets5Alg :=
      fun q => ⟨liftP q.asIdeal, hlift_prime q.asIdeal q.isPrime⟩
    let c' : LTSeries (PrimeSpectrum GeoJets5Alg) :=
      c.map fMap (fun _ _ h => hlift_strict h)
    have hc'_last : c'.last = ⟨RingHom.ker Φ, hker_prime⟩ := by
      apply PrimeSpectrum.ext
      change liftP c.last.asIdeal = RingHom.ker Φ
      rw [hclast]
    have h1 : (c'.length : ℕ∞) ≤ (RingHom.ker Φ).height := by
      have hord : (RingHom.ker Φ).height =
          Order.height (⟨RingHom.ker Φ, hker_prime⟩ : PrimeSpectrum GeoJets5Alg) :=
        PrimeSpectrum.height_eq_orderHeight ⟨RingHom.ker Φ, hker_prime⟩
      rw [hord]
      exact Order.length_le_height (x := (⟨RingHom.ker Φ, hker_prime⟩ : PrimeSpectrum GeoJets5Alg)) hc'_last.le
    rw [← hclen]
    exact h1
  exact lt_of_le_of_lt hht_le hht_lt

end
end AlgClosureBridge

/-! ## Section 4: Step 1 Proper Cut (`dim 4 → 3` in `𝔸⁵`) via `bezout_proper_cut_5D_alg` -/

section Step1Cut

noncomputable section

open Polynomial MvPolynomial Finset
open K1 K1_13 K1_13_6
open Koala6978.Jet4 Koala6978.Jet4.AlgGeo
open scoped BigOperators

/-- If `f : Row5` has `RegularAt5 f S` and `atJet f S = 0`, then any irreducible factor `F`
    of `row5ToAlg f` in `GeoJets5Alg` vanishing at `jetPoint5Alg S` satisfies `1 ≤ F.degreeOf 4`. -/
theorem factor_deg4_pos_of_regularAt5 {f : Row5} {S : Polynomial K1_13.Geom}
    (hreg : RegularAt5 f S)
    {F : GeoJets5Alg} (hdvd : F ∣ row5ToAlg f) (hF0 : evalAlg5 S F = 0) :
    1 ≤ F.degreeOf 4 := by
  by_contra hlt
  have hdeg0 : F.degreeOf 4 = 0 := by omega
  obtain ⟨G, hG⟩ := hdvd
  have hpderiv_F : MvPolynomial.pderiv 4 F = 0 := MvPolynomial.pderiv_eq_zero_of_degreeOf_eq_zero hdeg0
  have hsep : row5ToAlg (separant5 f) = MvPolynomial.pderiv 4 (row5ToAlg f) := by
    unfold separant5 row5ToAlg toAlg5 toGenericField5
    simp only [RingHom.comp_apply]
    rw [MvPolynomial.pderiv_map, MvPolynomial.pderiv_map]
  have hsep0 : evalAlg5 S (row5ToAlg (separant5 f)) = 0 := by
    rw [hsep, hG, Derivation.leibniz, hpderiv_F, smul_eq_mul, smul_eq_mul, mul_zero, add_zero,
      map_mul, hF0, zero_mul]
  exact hreg ((evalAlg5_row5ToAlg_eq_zero_iff S (separant5 f)).mp hsep0)

/-- Sum of `totalDegree` of distinct irreducible factors of a nonzero polynomial `G`
    in `GeoJets5Alg` is bounded by `G.totalDegree`. -/
theorem sum_totalDegree_factors_le [DecidableEq GeoJets5Alg] {G : GeoJets5Alg} (hG : G ≠ 0) :
    ∑ F ∈ (UniqueFactorizationMonoid.factors G).toFinset, F.totalDegree ≤ G.totalDegree := by
  have hprod_le : (∏ F ∈ (UniqueFactorizationMonoid.factors G).toFinset, F) ∣ G := by
    have hnd : (UniqueFactorizationMonoid.factors G).toFinset.val ≤
        UniqueFactorizationMonoid.factors G := Multiset.dedup_le _
    have hprod_eq : (∏ F ∈ (UniqueFactorizationMonoid.factors G).toFinset, F) =
        (UniqueFactorizationMonoid.factors G).toFinset.val.prod := by
      simp [Finset.prod_eq_multiset_prod]
    rw [hprod_eq]
    exact (Multiset.prod_dvd_prod_of_le hnd).trans (UniqueFactorizationMonoid.factors_prod hG).dvd
  obtain ⟨H, hH⟩ := hprod_le
  have hPne : (∏ F ∈ (UniqueFactorizationMonoid.factors G).toFinset, F) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro F hF
    exact (UniqueFactorizationMonoid.irreducible_of_factor F
      (Multiset.mem_toFinset.mp hF)).ne_zero
  have hHne : H ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hH; exact hG hH
  have htd_mul (A B : GeoJets5Alg) (hA : A ≠ 0) (hB : B ≠ 0) :
      (A * B).totalDegree = A.totalDegree + B.totalDegree :=
    MvPolynomial.totalDegree_mul_of_isDomain hA hB
  have htd_prod : ∀ (s : Finset GeoJets5Alg), (∀ F ∈ s, F ≠ 0) →
      (∏ F ∈ s, F).totalDegree = ∑ F ∈ s, F.totalDegree := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | insert F s hFs ih =>
      rw [Finset.prod_insert hFs, Finset.sum_insert hFs, htd_mul]
      · rw [ih (fun x hx => hs x (Finset.mem_insert_of_mem hx))]
      · exact hs F (Finset.mem_insert_self _ _)
      · exact Finset.prod_ne_zero_iff.mpr fun x hx => hs x (Finset.mem_insert_of_mem hx)
  conv_rhs => rw [hH]
  rw [htd_mul _ _ hPne hHne, htd_prod _ (fun F hF =>
    (UniqueFactorizationMonoid.irreducible_of_factor F
      (Multiset.mem_toFinset.mp hF)).ne_zero)]
  exact Nat.le_add_right _ _

/-- `MvPolynomial.affineDegree (Ideal.span {F}) ≤ F.totalDegree` for any irreducible `F ∈ GeoJets5Alg`. -/
theorem affineDegree_span_singleton_le {F : GeoJets5Alg} (hFirr : Irreducible F) :
    MvPolynomial.affineDegree (Ideal.span ({F} : Set GeoJets5Alg)) ≤ (F.totalDegree : ℚ) := by
  have hFne : F ≠ 0 := hFirr.ne_zero
  have hFprime : Prime F := UniqueFactorizationMonoid.irreducible_iff_prime.mp hFirr
  have hPprime : (Ideal.span ({F} : Set GeoJets5Alg)).IsPrime :=
    (Ideal.span_singleton_prime hFne).mpr hFprime
  have hFnot : F ∉ (⊥ : Ideal GeoJets5Alg) := fun h => hFne (Ideal.mem_bot.mp h)
  have hbez := bezout_proper_cut_5D_alg (Ideal.isPrime_bot (α := GeoJets5Alg)) hFnot
  have hbot_sup : (⊥ : Ideal GeoJets5Alg) ⊔ Ideal.span ({F} : Set GeoJets5Alg) =
      Ideal.span ({F} : Set GeoJets5Alg) := bot_sup_eq _
  rw [hbot_sup] at hbez
  have hmem : Ideal.span ({F} : Set GeoJets5Alg) ∈
      (Ideal.span ({F} : Set GeoJets5Alg)).minimalPrimesFinset := by
    rw [Ideal.mem_minimalPrimesFinset]
    exact ⟨⟨hPprime, le_rfl⟩, fun _ hQ _ => hQ.2⟩
  have hterm : (Koala6978.Jet4.AlgGeo.cycleWeight (Ideal.span ({F} : Set GeoJets5Alg))
      (Ideal.span ({F} : Set GeoJets5Alg)) : ℚ) *
      MvPolynomial.affineDegree (Ideal.span ({F} : Set GeoJets5Alg)) ≤
      ∑ W ∈ (Ideal.span ({F} : Set GeoJets5Alg)).minimalPrimesFinset,
        (Koala6978.Jet4.AlgGeo.cycleWeight (Ideal.span ({F} : Set GeoJets5Alg)) W : ℚ) *
        MvPolynomial.affineDegree W :=
    Finset.single_le_sum (fun W _ => mul_nonneg (Nat.cast_nonneg _)
      (MvPolynomial.affineDegree_nonneg W)) hmem
  have hcw1 : 1 ≤ Koala6978.Jet4.AlgGeo.cycleWeight (Ideal.span ({F} : Set GeoJets5Alg))
      (Ideal.span ({F} : Set GeoJets5Alg)) := by
    have _ : (Ideal.span ({F} : Set GeoJets5Alg)).IsPrime := hPprime
    have hcl : (1 : ℕ∞) ≤ Koala6978.Jet4.AlgGeo.cycleLength
        (Ideal.span ({F} : Set GeoJets5Alg)) (Ideal.span ({F} : Set GeoJets5Alg)) := by
      unfold Koala6978.Jet4.AlgGeo.cycleLength
      have hmap : (Ideal.span ({F} : Set GeoJets5Alg)).map
          (algebraMap GeoJets5Alg (Localization.AtPrime (Ideal.span ({F} : Set GeoJets5Alg)))) =
          IsLocalRing.maximalIdeal (Localization.AtPrime (Ideal.span ({F} : Set GeoJets5Alg))) :=
        Localization.AtPrime.map_eq_maximalIdeal
      rw [hmap]
      have hlen : Module.length (Localization.AtPrime (Ideal.span ({F} : Set GeoJets5Alg)))
          (IsLocalRing.ResidueField (Localization.AtPrime (Ideal.span ({F} : Set GeoJets5Alg)))) = 1 := by
        rw [Module.length_eq_of_surjective (IsLocalRing.residue_surjective),
          Module.length_eq_one]
      exact hlen.ge
    have hbez_all := bezout_proper_cut (Ideal.isPrime_bot (α := GeoJets5Alg)) hFnot
    have hfin : Koala6978.Jet4.AlgGeo.cycleLength
        (Ideal.span ({F} : Set GeoJets5Alg)) (Ideal.span ({F} : Set GeoJets5Alg)) ≠ ⊤ := by
      have h1 := hbez_all.1 (Ideal.span ({F} : Set GeoJets5Alg))
        (by rw [hbot_sup]; exact ⟨⟨hPprime, le_rfl⟩, fun _ hQ _ => hQ.2⟩)
      simpa only [hbot_sup] using h1
    have hcw_eq : Koala6978.Jet4.AlgGeo.cycleWeight (Ideal.span ({F} : Set GeoJets5Alg))
        (Ideal.span ({F} : Set GeoJets5Alg)) =
        (Koala6978.Jet4.AlgGeo.cycleLength (Ideal.span ({F} : Set GeoJets5Alg))
          (Ideal.span ({F} : Set GeoJets5Alg))).toNat := by
      simp only [Koala6978.Jet4.AlgGeo.cycleWeight, hPprime, ↓reduceDIte]
    rw [hcw_eq]
    have := ENat.toNat_le_toNat hcl hfin
    simpa using this
  have hbot_deg : MvPolynomial.affineDegree (⊥ : Ideal GeoJets5Alg) = 1 :=
    MvPolynomial.affineDegree_bot
  have h1le : (1 : ℚ) ≤ (Koala6978.Jet4.AlgGeo.cycleWeight (Ideal.span ({F} : Set GeoJets5Alg))
      (Ideal.span ({F} : Set GeoJets5Alg)) : ℚ) := by exact_mod_cast hcw1
  calc
    MvPolynomial.affineDegree (Ideal.span ({F} : Set GeoJets5Alg))
      = 1 * MvPolynomial.affineDegree (Ideal.span ({F} : Set GeoJets5Alg)) := (one_mul _).symm
    _ ≤ (Koala6978.Jet4.AlgGeo.cycleWeight (Ideal.span ({F} : Set GeoJets5Alg))
          (Ideal.span ({F} : Set GeoJets5Alg)) : ℚ) *
          MvPolynomial.affineDegree (Ideal.span ({F} : Set GeoJets5Alg)) :=
        mul_le_mul_of_nonneg_right h1le (MvPolynomial.affineDegree_nonneg _)
    _ ≤ MvPolynomial.affineDegree (⊥ : Ideal GeoJets5Alg) * (F.totalDegree : ℚ) :=
        hterm.trans hbez
    _ = (F.totalDegree : ℚ) := by rw [hbot_deg, one_mul]

/-- **Step 1 Proper Cut (`dim 4 → 3` in `𝔸⁵`):**
    For any irreducible factor `F ∈ GeoJets5Alg` with `1 ≤ F.degreeOf 4` and any nonzero
    `Q₁ : Row 4` with `Q₁.totalDegree ≤ 4024`, cutting `Ideal.span {F}` by `row4ToAlg5 Q₁`
    yields a finite cover by prime 3-folds `V ⊂ 𝔸⁵` (`ht V = 2`, `dim V = 3`) with
    `∑_V cycleWeight · affineDegree V ≤ F.totalDegree * 4024`. -/
theorem step1_bezout_5D {F : GeoJets5Alg} (hFirr : Irreducible F) (hF4 : 1 ≤ F.degreeOf 4)
    {Q₁ : K1_13.Row 4} (hQne : Q₁ ≠ 0) (hQdeg : Q₁.totalDegree ≤ 4024) :
    let P := Ideal.span ({F} : Set GeoJets5Alg)
    let I := P ⊔ Ideal.span ({row4ToAlg5 Q₁} : Set GeoJets5Alg)
    P.IsPrime ∧ row4ToAlg5 Q₁ ∉ P ∧
      (∑ V ∈ I.minimalPrimesFinset,
        (Koala6978.Jet4.AlgGeo.cycleWeight I V : ℚ) * MvPolynomial.affineDegree V) ≤
      (F.totalDegree : ℚ) * 4024 := by
  intro P I
  have hFprime : Prime F := UniqueFactorizationMonoid.irreducible_iff_prime.mp hFirr
  have hPprime : P.IsPrime := (Ideal.span_singleton_prime hFirr.ne_zero).mpr hFprime
  have hQnot : row4ToAlg5 Q₁ ∉ P := row4ToAlg5_not_mem_span_of_deg4_pos hF4 hQne
  have hbez := bezout_proper_cut_5D_alg hPprime hQnot
  have hdegP : MvPolynomial.affineDegree P ≤ (F.totalDegree : ℚ) :=
    affineDegree_span_singleton_le hFirr
  have hdegQ : ((row4ToAlg5 Q₁).totalDegree : ℚ) ≤ 4024 := by
    rw [totalDegree_row4ToAlg5]
    exact_mod_cast hQdeg
  refine ⟨hPprime, hQnot, ?_⟩
  calc
    ∑ V ∈ I.minimalPrimesFinset,
        (Koala6978.Jet4.AlgGeo.cycleWeight I V : ℚ) * MvPolynomial.affineDegree V
      ≤ MvPolynomial.affineDegree P * ((row4ToAlg5 Q₁).totalDegree : ℚ) := hbez
    _ ≤ (F.totalDegree : ℚ) * 4024 :=
        mul_le_mul hdegP hdegQ (Nat.cast_nonneg _) (Nat.cast_nonneg _)

end
end Step1Cut

end Koala6978.Jet4.Descent

end

-- merged module: Jet4_Step2Descent
section
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 4000000
set_option maxRecDepth 25000

/-!
# Step 2/3 Complete-Intersection Multiplicity (`local_length_4`), Filtered 5D Bézout, & Alg-Closed Taylor Chart (`Jet4_Step2Descent`)

Module Group 4, File 2 (`Koala6978.Jet4.Descent`).

Provides:
1. `local_length_3_5D` & `local_length_4_5D`: `∏ i, a i ≤ cycleLength (Ideal.span (Set.range F)) P`
   for any height-3 or height-4 minimal prime `P` of `Ideal.span (Set.range F)` in `GeoJets5Alg`,
   generalizing `Fast063`/`Fast068`/`Fast074` (`n = 2, 3`) to `n = 4` via `ext_after_regular`
   and inductive regular sequences in `MvPolynomial (Fin d) E`.
2. `unmixed_pair_atPrime` & `unmixed_triple_atPrime`: regular sequences of length 2 and 3 in
   a 4D regular local ring `Localization.AtPrime C` have no embedded primes of height `≥ 3` / `≥ 4`.
3. `filterMinimalPrimes` + `hilbert_nzd_cut` + `bezout_4cut_filtered`: multi-step 5D Bézout
   through filtered minimal primes `(F) → I₁ → J₁ → I₂ → J₂ → I₃` preserving localizations
   at every height-4 curve `C` avoiding `V_bad` and `S_bad`.
4. `curve_taylor_chart_bound_5D_alg` & `zeroDim_card_le_alg5`: lifting `Jet4_TaylorChart5`
   and 0D point counting cleanly to `GeoJets5Alg`.
-/

namespace Koala6978.Jet4.Descent

/-! ## Section 1: `n = 4` Growth Bound, Jet Surjection, & Regular Sequences in `MvPolynomial` -/

section LocalLength4

noncomputable section

open Ideal IsLocalRing MvPolynomial RingTheory.Sequence
open CategoryTheory Abelian
open K1_13_6 K1_13_7_4_2
open Koala6978.Jet4 Koala6978.Jet4.AlgGeo
open scoped BigOperators Pointwise Pointwise

private theorem ascFactorial_le_4 {t : ℕ} (ht : 0 < t) :
    t.ascFactorial 4 ≤ t ^ 4 + 23 * t ^ 3 := by
  have h1 : t ≤ t ^ 3 := by
    have : t * 1 ≤ t * t ^ 2 := Nat.mul_le_mul_left t (Nat.one_le_pow 2 t ht)
    simpa [pow_succ'] using this
  have h2 : t ^ 2 ≤ t ^ 3 := by
    have : t ^ 2 * 1 ≤ t ^ 2 * t := Nat.mul_le_mul_left (t ^ 2) ht
    simpa [pow_succ] using this
  have hexp : t.ascFactorial 4 = t ^ 4 + 6 * t ^ 3 + 11 * t ^ 2 + 6 * t := by
    simp only [Nat.ascFactorial_succ, Nat.ascFactorial_zero]
    ring
  rw [hexp]
  nlinarith

private theorem power_le_of_growth_4 (M C : ℕ)
    (h : ∀ t : ℕ, 0 < t → (M * t + 3).choose 4 ≤ (t + 3).choose 4 * C) :
    M ^ 4 ≤ C := by
  by_contra! hc
  let t := 23 * C + 1
  have ht : 0 < t := Nat.succ_pos _
  have hpow : 0 < t ^ 3 := Nat.pow_pos ht
  have hnat : (M * t).ascFactorial 4 ≤ C * t.ascFactorial 4 := by
    simp only [Nat.ascFactorial_eq_factorial_mul_choose']
    exact (Nat.mul_le_mul_left _ (h t ht)).trans_eq (by ac_rfl)
  have hsmall : C * t.ascFactorial 4 < (C + 1) * t ^ 4 := calc
    C * t.ascFactorial 4 ≤ C * (t ^ 4 + 23 * t ^ 3) :=
      Nat.mul_le_mul_left _ (ascFactorial_le_4 ht)
    _ = C * t ^ 4 + (23 * C) * t ^ 3 := by ring
    _ < C * t ^ 4 + t * t ^ 3 :=
      Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hpow) _
    _ = (C + 1) * t ^ 4 := by ring
  have hlarge : (C + 1) * t ^ 4 ≤ (M * t).ascFactorial 4 := calc
    (C + 1) * t ^ 4 ≤ M ^ 4 * t ^ 4 := Nat.mul_le_mul_right _ hc
    _ = (M * t) ^ 4 := (mul_pow _ _ _).symm
    _ ≤ (M * t).ascFactorial 4 := Nat.pow_succ_le_ascFactorial _ _
  exact (not_lt_of_ge (hlarge.trans hnat)) hsmall

theorem colength_ge_of_growth_4 {R : Type*} [CommRing R] {M : ℕ}
    (m : Ideal R) (f : Fin 4 → R)
    (hcontain : Ideal.span (Set.range f) ≤ m ^ M)
    (hgrow : ∀ t : ℕ, 0 < t → ((t + 3).choose 4 : ℕ∞) ≤ colength (m ^ t)) :
    (↑(M ^ 4) : ℕ∞) ≤ colength (Ideal.span (Set.range f)) := by
  let I := Ideal.span (Set.range f)
  change (↑(M ^ 4) : ℕ∞) ≤ colength I
  by_cases htop : colength I = ⊤
  · simp [htop]
  let C := (colength I).toNat
  have hC : (C : ℕ∞) = colength I := ENat.natCast_toNat htop
  rw [← hC, ENat.natCast_le_natCast]
  by_cases hM : M = 0
  · simp [hM]
  have hMpos := Nat.pos_of_ne_zero hM
  apply power_le_of_growth_4 M C
  intro t ht
  have hp : I ^ t ≤ m ^ (M * t) :=
    (Ideal.pow_right_mono hcontain t).trans_eq (pow_mul m M t).symm
  have h := (hgrow (M * t) (Nat.mul_pos hMpos ht)).trans
    ((colength_le_of_le hp).trans (colength_pow_le f ht))
  change (↑((M * t + 3).choose 4) : ℕ∞) ≤
    ↑((t + 3).choose 4) * colength I at h
  rw [← hC, ← ENat.natCast_mul] at h
  exact ENat.natCast_le_natCast.mp h

private theorem length_le_of_ring_surjection' {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : Function.Surjective f) :
    Module.length B B ≤ Module.length A A := by
  letI : Algebra A B := f.toAlgebra
  rw [← Module.length_eq_of_surjective (M := B) hf]
  exact Module.length_le_of_surjective (Algebra.linearMap A B) hf

/-- Length lower bound `((t + n - 1).choose n) ≤ colength (m_P^t)` for ANY prime `P` of
    height `n` in `GeoJets5Alg` (`MvPolynomial (Fin 5) GeoField`). -/
theorem length_maximalIdeal_pow_ge_5D {P : Ideal GeoJets5Alg} (hP : P.IsPrime)
    {n : ℕ} (hht : P.height = n) {t : ℕ} (ht : 0 < t) :
    ((t + n - 1).choose n : ℕ∞) ≤
      colength ((IsLocalRing.maximalIdeal (Localization.AtPrime P)) ^ t) := by
  let R := Localization.AtPrime P
  let K := ResidueField R
  let m := maximalIdeal R
  have hd : Module.finrank K (CotangentSpace R) = n := by
    have h := (IsRegularLocalRing.iff_finrank_cotangentSpace R).mp inferInstance
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height P R, hht] at h
    exact_mod_cast h
  by_cases h : 2 ≤ t
  · have _ : Algebra.FormallySmooth GeoJets5Alg R :=
      Algebra.FormallySmooth.of_isLocalization P.primeCompl
    have _ : Algebra.FormallySmooth K1_13_6.GeoField R :=
      Algebra.FormallySmooth.comp K1_13_6.GeoField GeoJets5Alg R
    have _ : Algebra.EssFiniteType GeoJets5Alg R :=
      Algebra.EssFiniteType.of_isLocalization R P.primeCompl
    have _ : Algebra.EssFiniteType K1_13_6.GeoField R :=
      Algebra.EssFiniteType.comp K1_13_6.GeoField GeoJets5Alg R
    have _ : Algebra.EssFiniteType K1_13_6.GeoField K :=
      Algebra.EssFiniteType.of_surjective (IsScalarTower.toAlgHom K1_13_6.GeoField R K)
        (residue_surjective (R := R))
    obtain ⟨f, hf⟩ := K1_13_7_4_2_2.exists_jet_surjection (k := K1_13_6.GeoField) h
      (Module.finBasisOfFinrankEq K (CotangentSpace R) hd)
    change _ ≤ Module.length R (R ⧸ m ^ t)
    rw [Module.length_eq_of_surjective (R := R ⧸ m ^ t) Ideal.Quotient.mk_surjective]
    exact (K1_13_7_4_2_2.length_jets K n t ht).trans (length_le_of_ring_surjection' f hf)
  · have ht' : t = 1 := by omega
    subst t
    rw [pow_one, show 1 + n - 1 = n by omega, Nat.choose_self, Nat.cast_one]
    change (1 : ℕ∞) ≤ Module.length R K
    rw [Module.length_eq_of_surjective (residue_surjective (R := R)), Module.length_eq_one]

/-- Every maximal ideal `M` of `MvPolynomial (Fin d) E` (over any field `E`) contains a
    weakly regular sequence of length `d`. Proof by induction on `d` peeling off `X 0` via
    `finSuccEquiv` and quotienting by an irreducible polynomial in `E[X 0]`. -/
theorem exists_weaklyRegular_of_isMaximal :
    ∀ (d : ℕ) (E : Type) [Field E] (M : Ideal (MvPolynomial (Fin d) E)),
      M.IsMaximal →
      ∃ rs : List (MvPolynomial (Fin d) E), rs.length = d ∧
        (∀ x ∈ rs, x ∈ M) ∧ IsWeaklyRegular (MvPolynomial (Fin d) E) rs
  | 0, E, _, M, _ => by
    refine ⟨[], rfl, by simp, ?_⟩
    constructor
    intro i hi
    exact (Nat.not_lt_zero i hi).elim
  | d + 1, E, _, M, hM => by
    classical
    -- Embed `Polynomial E →+* MvPolynomial (Fin (d + 1)) E` via `X 0`
    let emb0 : Polynomial E →+* MvPolynomial (Fin (d + 1)) E :=
      Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)
    -- `M` is maximal in a finitely generated `E`-algebra, so `MvPolynomial / M` is finite over `E` (Zariski lemma)
    let : Field (MvPolynomial (Fin (d + 1)) E ⧸ M) := Ideal.Quotient.field M
    have hfin : Module.Finite E (MvPolynomial (Fin (d + 1)) E ⧸ M) :=
      finite_of_finite_type_of_isJacobsonRing E (MvPolynomial (Fin (d + 1)) E ⧸ M)
    -- Therefore `Ideal.Quotient.mk M (X 0)` is integral over `E`, so `emb0⁻¹(M) ≠ ⊥`
    have hint : IsIntegral E (Ideal.Quotient.mk M (MvPolynomial.X 0)) :=
      Algebra.IsIntegral.isIntegral _
    let p : Polynomial E := minpoly E (Ideal.Quotient.mk M (MvPolynomial.X 0))
    have hp_irr : Irreducible p := minpoly.irreducible hint
    have hp_ne : p ≠ 0 := hp_irr.ne_zero
    have hp_mem : emb0 p ∈ M := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      have hev : Ideal.Quotient.mk M (emb0 p) = Polynomial.aeval (Ideal.Quotient.mk M (MvPolynomial.X 0)) p := by
        have hcomp : (Ideal.Quotient.mk M).comp emb0 =
            (Polynomial.aeval (Ideal.Quotient.mk M (MvPolynomial.X 0))).toRingHom := by
          apply Polynomial.ringHom_ext
          · intro a
            simp only [RingHom.comp_apply, emb0, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
              AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_C]
            rfl
          · simp [emb0]
        exact RingHom.congr_fun hcomp p
      rw [hev, minpoly.aeval]
    -- Let `F := Polynomial E ⧸ Ideal.span {p}` (a field!)
    have : (Ideal.span ({p} : Set (Polynomial E))).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible hp_irr
    let F := Polynomial E ⧸ Ideal.span ({p} : Set (Polynomial E))
    let _ : Field F := Ideal.Quotient.field _
    -- Build the ring isomorphism `(MvPolynomial (Fin (d + 1)) E ⧸ span {emb0 p}) ≃+* MvPolynomial (Fin d) F`
    -- via `finSuccEquiv` or directly via `eval₂Hom`!
    let toQ : MvPolynomial (Fin (d + 1)) E →+* MvPolynomial (Fin d) F :=
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp ((Ideal.Quotient.mk _).comp Polynomial.C))
        (Fin.cons (MvPolynomial.C (Ideal.Quotient.mk _ Polynomial.X)) (fun j => MvPolynomial.X j))
    have htoQ_emb0 (q : Polynomial E) : toQ (emb0 q) = MvPolynomial.C (Ideal.Quotient.mk _ q) := by
      have hcomp : toQ.comp emb0 = MvPolynomial.C.comp (Ideal.Quotient.mk _) := by
        apply Polynomial.ringHom_ext
        · intro a; simp [toQ, emb0]
        · simp [toQ, emb0]
      exact RingHom.congr_fun hcomp q
    have htoQ_surj : Function.Surjective toQ := by
      intro g
      induction g using MvPolynomial.induction_on with
      | C a =>
        obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
        exact ⟨emb0 q, htoQ_emb0 q⟩
      | add g₁ g₂ ih₁ ih₂ =>
        obtain ⟨u₁, rfl⟩ := ih₁; obtain ⟨u₂, rfl⟩ := ih₂
        exact ⟨u₁ + u₂, map_add toQ u₁ u₂⟩
      | mul_X g j ih =>
        obtain ⟨u, rfl⟩ := ih
        exact ⟨u * MvPolynomial.X j.succ, by simp [toQ]⟩
    -- Compute `RingHom.ker toQ = Ideal.span {emb0 p}` via `MvPolynomial.finSuccEquiv`!
    have htoQ_ker : RingHom.ker toQ = Ideal.span ({emb0 p} : Set (MvPolynomial (Fin (d + 1)) E)) := by
      apply le_antisymm
      · intro g hg
        rw [RingHom.mem_ker] at hg
        -- Expand `g` in `MvPolynomial (Fin d) (Polynomial E)` using `optionEquivLeft` / `finSuccEquiv`
        -- Even simpler: map `g` to `MvPolynomial (Fin d) (Polynomial E)` by `toPoly : MvPolynomial (Fin (d+1)) E ≃+* MvPolynomial (Fin d) (Polynomial E)`
        let toPoly : MvPolynomial (Fin (d + 1)) E →+* MvPolynomial (Fin d) (Polynomial E) :=
          MvPolynomial.eval₂Hom (MvPolynomial.C.comp Polynomial.C)
            (Fin.cons (MvPolynomial.C Polynomial.X) (fun j => MvPolynomial.X j))
        let fromPoly : MvPolynomial (Fin d) (Polynomial E) →+* MvPolynomial (Fin (d + 1)) E :=
          MvPolynomial.eval₂Hom emb0 (fun j => MvPolynomial.X j.succ)
        have hleft : fromPoly.comp toPoly = RingHom.id _ := by
          apply MvPolynomial.ringHom_ext
          · intro a; simp [fromPoly, toPoly, emb0]
          · intro i; refine Fin.cases ?_ ?_ i <;> simp [fromPoly, toPoly, emb0]
        have hfact : (MvPolynomial.map (Ideal.Quotient.mk (Ideal.span ({p} : Set (Polynomial E))))).comp toPoly = toQ := by
          apply MvPolynomial.ringHom_ext
          · intro a; simp [toPoly, toQ]
          · intro i; refine Fin.cases ?_ ?_ i <;> simp [toPoly, toQ]
        have hmap0 : MvPolynomial.map (Ideal.Quotient.mk (Ideal.span ({p} : Set (Polynomial E)))) (toPoly g) = 0 := by
          rw [← RingHom.comp_apply, hfact, hg]
        have hcoeff_dvd (m : Fin d →₀ ℕ) : p ∣ (toPoly g).coeff m := by
          have hm := congrArg (fun h => h.coeff m) hmap0
          rw [MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero] at hm
          exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hm)
        choose c hc using hcoeff_dvd
        let hpoly : MvPolynomial (Fin d) (Polynomial E) :=
          ∑ m ∈ (toPoly g).support, MvPolynomial.monomial m (c m)
        have htoPoly_eq : toPoly g = MvPolynomial.C p * hpoly := by
          apply MvPolynomial.ext; intro m
          rw [MvPolynomial.coeff_C_mul]
          change (toPoly g).coeff m = p * (∑ n ∈ (toPoly g).support, MvPolynomial.monomial n (c n)).coeff m
          rw [MvPolynomial.coeff_sum]
          by_cases hm : m ∈ (toPoly g).support
          · rw [Finset.sum_eq_single m]
            · simp [hc m]
            · intro n _ hnm; simp [MvPolynomial.coeff_monomial, hnm]
            · intro h'; exact (h' hm).elim
          · rw [Finset.sum_eq_zero (fun n hn => by
              have hnm : n ≠ m := fun e => hm (e ▸ hn)
              simp [MvPolynomial.coeff_monomial, hnm]), mul_zero]
            exact MvPolynomial.notMem_support_iff.mp hm
        have hg_eq : g = emb0 p * fromPoly hpoly := by
          have := congrArg fromPoly htoPoly_eq
          have hid : fromPoly (toPoly g) = g := RingHom.congr_fun hleft g
          rw [hid, map_mul] at this
          simpa [fromPoly] using this
        exact Ideal.mem_span_singleton.mpr ⟨fromPoly hpoly, hg_eq⟩
      · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, htoQ_emb0]
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl), map_zero]
    -- Push `M` forward along `toQ` to a maximal ideal `M'` of `MvPolynomial (Fin d) F`!
    let M' : Ideal (MvPolynomial (Fin d) F) := M.map toQ
    have hker_le_M : RingHom.ker toQ ≤ M := by
      rw [htoQ_ker, Ideal.span_singleton_le_iff_mem]; exact hp_mem
    have hM'_comap : M'.comap toQ = M :=
      Ideal.comap_map_of_surjective toQ htoQ_surj M |>.trans (sup_eq_left.mpr hker_le_M)
    have hM'_max : M'.IsMaximal := by
      have hne : M' ≠ ⊤ := by
        intro htop
        have : M = ⊤ := by rw [← hM'_comap, htop, Ideal.comap_top]
        exact hM.ne_top this
      refine ⟨hne, fun J hJ => ?_⟩
      have hlt : M < J.comap toQ := by
        refine lt_of_le_of_ne (hM'_comap ▸ Ideal.comap_mono hJ.le) ?_
        intro heq
        apply hJ.ne
        have hmap := Ideal.map_comap_of_surjective toQ htoQ_surj J
        rw [← heq] at hmap
        exact hmap
      have htop_c : J.comap toQ = ⊤ := by
        by_contra hnt
        exact hlt.ne (hM.eq_of_le hnt hlt.le)
      rw [← Ideal.map_comap_of_surjective toQ htoQ_surj J, htop_c, Ideal.map_top toQ]
    -- Apply IH to `(d, F, M')`!
    obtain ⟨rs', hlen', hmem', hreg'⟩ := exists_weaklyRegular_of_isMaximal d F M' hM'_max
    -- Lift each element of `rs'` along surjective `toQ`
    have hlift : ∀ x ∈ rs', ∃ y : MvPolynomial (Fin (d + 1)) E, toQ y = x ∧ y ∈ M := by
      intro x hx
      obtain ⟨y, rfl⟩ := htoQ_surj x
      refine ⟨y, rfl, ?_⟩
      rw [← hM'_comap]
      exact hmem' _ hx
    let liftEl (x : MvPolynomial (Fin d) F) : MvPolynomial (Fin (d + 1)) E :=
      Classical.choose (htoQ_surj x)
    have hlift_spec (x : MvPolynomial (Fin d) F) : toQ (liftEl x) = x :=
      Classical.choose_spec (htoQ_surj x)
    let rs : List (MvPolynomial (Fin (d + 1)) E) := emb0 p :: rs'.map liftEl
    refine ⟨rs, by simp [rs, hlen'], ?_, ?_⟩
    · intro x hx
      simp only [rs, List.mem_cons, List.mem_map] at hx
      rcases hx with rfl | ⟨z, hz, rfl⟩
      · exact hp_mem
      · rw [← hM'_comap, Ideal.mem_comap, hlift_spec]
        exact hmem' z hz
    · -- `IsWeaklyRegular` of `emb0 p :: rs'.map liftEl`:
      -- `emb0 p` is nonzero in the domain `MvPolynomial (Fin (d+1)) E`, and quotienting by `emb0 p`
      -- is isomorphic via `toQ` to `MvPolynomial (Fin d) F` where `rs'` is weakly regular!
      have hemb0_ne : emb0 p ≠ 0 := by
        intro h0
        have hinj : Function.Injective emb0 := by
          let toP : MvPolynomial (Fin (d + 1)) E →+* Polynomial E :=
            MvPolynomial.eval₂Hom Polynomial.C (Fin.cons Polynomial.X (fun _ => 0))
          have hleft : toP.comp emb0 = RingHom.id (Polynomial E) := by
            apply Polynomial.ringHom_ext
            · intro c; simp [toP, emb0]
            · simp [toP, emb0]
          intro a b hab
          calc a = toP (emb0 a) := (RingHom.congr_fun hleft a).symm
            _ = toP (emb0 b) := congrArg toP hab
            _ = b := RingHom.congr_fun hleft b
        exact hp_ne (hinj (h0.trans (map_zero emb0).symm))
      have hreg0 : IsSMulRegular (MvPolynomial (Fin (d + 1)) E) (emb0 p) :=
        (IsLeftCancelMulZero.mul_left_cancel_of_ne_zero hemb0_ne).isSMulRegular
      rw [RingTheory.Sequence.isWeaklyRegular_cons_iff]
      refine ⟨hreg0, ?_⟩
      -- Transfer `IsWeaklyRegular (MvPolynomial (Fin d) F) rs'` along the quotient ring equiv!
      let eQ : QuotSMulTop (emb0 p) (MvPolynomial (Fin (d + 1)) E) ≃+* MvPolynomial (Fin d) F :=
        (Ideal.quotEquivOfEq (by
          rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top, ← htoQ_ker])).trans
          (RingHom.quotientKerEquivOfSurjective htoQ_surj)
      have hcongr : List.Forall₂
          (fun (r : MvPolynomial (Fin (d + 1)) E) (s : MvPolynomial (Fin d) F) =>
            ∀ x : QuotSMulTop (emb0 p) (MvPolynomial (Fin (d + 1)) E), eQ (r • x) = s • eQ x)
          (rs'.map liftEl) rs' := by
        rw [List.forall₂_map_left_iff]
        refine List.forall₂_same.mpr fun s _ x => ?_
        obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        change eQ (Submodule.Quotient.mk (liftEl s * u)) = s * eQ (Submodule.Quotient.mk u)
        have hval (v : MvPolynomial (Fin (d + 1)) E) : eQ (Submodule.Quotient.mk v) = toQ v := rfl
        rw [hval, hval, map_mul, hlift_spec]
      exact (eQ.toAddEquiv.isWeaklyRegular_congr hcongr).mpr hreg'

/-- Helper: every maximal ideal in `MvPolynomial (Fin d) E` has height at least `d`. -/
private theorem mvPoly_maximal_height_ge :
    ∀ (d : ℕ) (E : Type) [Field E] (M : Ideal (MvPolynomial (Fin d) E)),
      M.IsMaximal → (d : ℕ∞) ≤ M.height
  | 0, _, _, _, _ => bot_le
  | d + 1, E, _, M, hM => by
    classical
    let emb0 : Polynomial E →+* MvPolynomial (Fin (d + 1)) E :=
      Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)
    let _ : Field (MvPolynomial (Fin (d + 1)) E ⧸ M) := Ideal.Quotient.field M
    have hfin : Module.Finite E (MvPolynomial (Fin (d + 1)) E ⧸ M) :=
      finite_of_finite_type_of_isJacobsonRing E (MvPolynomial (Fin (d + 1)) E ⧸ M)
    have hint : IsIntegral E (Ideal.Quotient.mk M (MvPolynomial.X 0)) :=
      Algebra.IsIntegral.isIntegral _
    let p : Polynomial E := minpoly E (Ideal.Quotient.mk M (MvPolynomial.X 0))
    have hp_irr : Irreducible p := minpoly.irreducible hint
    have hp_ne : p ≠ 0 := hp_irr.ne_zero
    have hp_mem : emb0 p ∈ M := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      have hcomp : (Ideal.Quotient.mk M).comp emb0 =
          (Polynomial.aeval (Ideal.Quotient.mk M (MvPolynomial.X 0))).toRingHom := by
        apply Polynomial.ringHom_ext
        · intro a
          simp only [RingHom.comp_apply, emb0, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
            AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_C]
          rfl
        · simp [emb0]
      have hev : Ideal.Quotient.mk M (emb0 p) = Polynomial.aeval (Ideal.Quotient.mk M (MvPolynomial.X 0)) p :=
        RingHom.congr_fun hcomp p
      rw [hev, minpoly.aeval]
    have : (Ideal.span ({p} : Set (Polynomial E))).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible hp_irr
    let F := Polynomial E ⧸ Ideal.span ({p} : Set (Polynomial E))
    let _ : Field F := Ideal.Quotient.field _
    let toQ : MvPolynomial (Fin (d + 1)) E →+* MvPolynomial (Fin d) F :=
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp ((Ideal.Quotient.mk _).comp Polynomial.C))
        (Fin.cons (MvPolynomial.C (Ideal.Quotient.mk _ Polynomial.X)) (fun j => MvPolynomial.X j))
    have htoQ_emb0 (q : Polynomial E) : toQ (emb0 q) = MvPolynomial.C (Ideal.Quotient.mk _ q) := by
      have hcomp : toQ.comp emb0 = MvPolynomial.C.comp (Ideal.Quotient.mk _) := by
        apply Polynomial.ringHom_ext
        · intro a; simp [toQ, emb0]
        · simp [toQ, emb0]
      exact RingHom.congr_fun hcomp q
    have htoQ_surj : Function.Surjective toQ := by
      intro g
      induction g using MvPolynomial.induction_on with
      | C a =>
        obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
        exact ⟨emb0 q, htoQ_emb0 q⟩
      | add g₁ g₂ ih₁ ih₂ =>
        obtain ⟨u₁, rfl⟩ := ih₁; obtain ⟨u₂, rfl⟩ := ih₂
        exact ⟨u₁ + u₂, map_add toQ u₁ u₂⟩
      | mul_X g j ih =>
        obtain ⟨u, rfl⟩ := ih
        exact ⟨u * MvPolynomial.X j.succ, by simp [toQ]⟩
    have hker_ne_bot : RingHom.ker toQ ≠ ⊥ := by
      intro hbot
      have h0 : emb0 p = 0 := Ideal.mem_bot.mp (hbot ▸ (by
        rw [RingHom.mem_ker, htoQ_emb0, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl),
          map_zero]))
      have hinj : Function.Injective emb0 := by
        let toP : MvPolynomial (Fin (d + 1)) E →+* Polynomial E :=
          MvPolynomial.eval₂Hom Polynomial.C (Fin.cons Polynomial.X (fun _ => 0))
        have hleft : toP.comp emb0 = RingHom.id (Polynomial E) := by
          apply Polynomial.ringHom_ext
          · intro c; simp [toP, emb0]
          · simp [toP, emb0]
        intro a b hab
        calc a = toP (emb0 a) := (RingHom.congr_fun hleft a).symm
          _ = toP (emb0 b) := congrArg toP hab
          _ = b := RingHom.congr_fun hleft b
      exact hp_ne (hinj (h0.trans (map_zero emb0).symm))
    have hker_le_M : RingHom.ker toQ ≤ M := by
      intro g hg
      have h0 : toQ g = 0 := RingHom.mem_ker.mp hg
      -- Pull `toQ g = 0` back: `g` maps to `0` under `toQ`, and `M = ker(mk M)` contains `ker toQ`?
      -- Wait: prove `ker toQ = span {emb0 p}` via `toPoly` (same 10 lines as above)!
      let toPoly : MvPolynomial (Fin (d + 1)) E →+* MvPolynomial (Fin d) (Polynomial E) :=
        MvPolynomial.eval₂Hom (MvPolynomial.C.comp Polynomial.C)
          (Fin.cons (MvPolynomial.C Polynomial.X) (fun j => MvPolynomial.X j))
      let fromPoly : MvPolynomial (Fin d) (Polynomial E) →+* MvPolynomial (Fin (d + 1)) E :=
        MvPolynomial.eval₂Hom emb0 (fun j => MvPolynomial.X j.succ)
      have hleft : fromPoly.comp toPoly = RingHom.id _ := by
        apply MvPolynomial.ringHom_ext
        · intro a; simp [fromPoly, toPoly, emb0]
        · intro i; refine Fin.cases ?_ ?_ i <;> simp [fromPoly, toPoly, emb0]
      have hfact : (MvPolynomial.map (Ideal.Quotient.mk (Ideal.span ({p} : Set (Polynomial E))))).comp toPoly = toQ := by
        apply MvPolynomial.ringHom_ext
        · intro a; simp [toPoly, toQ]
        · intro i; refine Fin.cases ?_ ?_ i <;> simp [toPoly, toQ]
      have hmap0 : MvPolynomial.map (Ideal.Quotient.mk (Ideal.span ({p} : Set (Polynomial E)))) (toPoly g) = 0 := by
        rw [← RingHom.comp_apply, hfact, h0]
      have hcoeff_dvd (m : Fin d →₀ ℕ) : p ∣ (toPoly g).coeff m := by
        have hm := congrArg (fun h => h.coeff m) hmap0
        rw [MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero] at hm
        exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hm)
      choose c hc using hcoeff_dvd
      let hpoly : MvPolynomial (Fin d) (Polynomial E) :=
        ∑ m ∈ (toPoly g).support, MvPolynomial.monomial m (c m)
      have htoPoly_eq : toPoly g = MvPolynomial.C p * hpoly := by
        apply MvPolynomial.ext; intro m
        rw [MvPolynomial.coeff_C_mul]
        change (toPoly g).coeff m = p * (∑ n ∈ (toPoly g).support, MvPolynomial.monomial n (c n)).coeff m
        rw [MvPolynomial.coeff_sum]
        by_cases hm : m ∈ (toPoly g).support
        · rw [Finset.sum_eq_single m]
          · simp [hc m]
          · intro n _ hnm; simp [MvPolynomial.coeff_monomial, hnm]
          · intro h'; exact (h' hm).elim
        · rw [Finset.sum_eq_zero (fun n hn => by
            have hnm : n ≠ m := fun e => hm (e ▸ hn)
            simp [MvPolynomial.coeff_monomial, hnm]), mul_zero]
          exact MvPolynomial.notMem_support_iff.mp hm
      have hg_eq : g = emb0 p * fromPoly hpoly := by
        have := congrArg fromPoly htoPoly_eq
        have hid : fromPoly (toPoly g) = g := RingHom.congr_fun hleft g
        rw [hid, map_mul] at this
        simpa [fromPoly] using this
      rw [hg_eq]
      exact Ideal.mul_mem_right _ M hp_mem
    let M' : Ideal (MvPolynomial (Fin d) F) := M.map toQ
    have hM'_comap : M'.comap toQ = M :=
      (Ideal.comap_map_of_surjective toQ htoQ_surj M).trans (sup_eq_left.mpr hker_le_M)
    have hM'_max : M'.IsMaximal := by
      have hne : M' ≠ ⊤ := fun htop => hM.ne_top (by rw [← hM'_comap, htop, Ideal.comap_top])
      refine ⟨hne, fun J hJ => ?_⟩
      have hlt : M < J.comap toQ := by
        refine lt_of_le_of_ne (hM'_comap ▸ Ideal.comap_mono hJ.le) fun heq => hJ.ne ?_
        have hmap := Ideal.map_comap_of_surjective toQ htoQ_surj J
        rw [← heq] at hmap; exact hmap
      have htop_c : J.comap toQ = ⊤ := by
        by_contra hnt; exact hlt.ne (hM.eq_of_le hnt hlt.le)
      rw [← Ideal.map_comap_of_surjective toQ htoQ_surj J, htop_c, Ideal.map_top toQ]
    have hIH : (d : ℕ∞) ≤ M'.height := mvPoly_maximal_height_ge d F M' hM'_max
    obtain ⟨s, hs_last, hs_len⟩ := Ideal.exists_ltSeries_length_eq_height M'
    have hlen_ge : d ≤ s.length := by
      have h' : (d : ℕ∞) ≤ (s.length : ℕ∞) := hs_len ▸ hIH
      exact ENat.natCast_le_natCast.mp h'
    -- Lift `s` along `toQ` and prepend `⊥ < (s 0).comap toQ` directly as an `LTSeries`!
    have hmap_strict : ∀ {x y : PrimeSpectrum (MvPolynomial (Fin d) F)},
        x < y → PrimeSpectrum.comap toQ x < PrimeSpectrum.comap toQ y := by
      intro x y hxy
      change x.asIdeal.comap toQ < y.asIdeal.comap toQ
      exact lt_of_le_of_ne (Ideal.comap_mono hxy.le) fun heq => hxy.ne (PrimeSpectrum.ext (by
        have h1 := Ideal.map_comap_of_surjective toQ htoQ_surj x.asIdeal
        have h2 := Ideal.map_comap_of_surjective toQ htoQ_surj y.asIdeal
        rw [← h1, ← h2, heq]))
    have hbot_lt : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (MvPolynomial (Fin (d + 1)) E)) <
        PrimeSpectrum.comap toQ (s 0) := by
      change (⊥ : Ideal _) < (s 0).asIdeal.comap toQ
      refine lt_of_le_of_ne bot_le fun heq => hker_ne_bot ?_
      apply le_antisymm _ bot_le
      intro g hg
      rw [heq, Ideal.mem_comap, RingHom.mem_ker.mp hg]
      exact Ideal.zero_mem _
    let s' : LTSeries (PrimeSpectrum (MvPolynomial (Fin (d + 1)) E)) :=
      { length := s.length + 1
        toFun := Fin.cons ⟨⊥, Ideal.isPrime_bot⟩ (fun i => PrimeSpectrum.comap toQ (s i))
        step := fun i => by
          refine Fin.cases ?_ ?_ i
          · simpa using hbot_lt
          · intro j
            simpa using hmap_strict (s.step j) }
    have hs'_last : s'.last = ⟨M, hM.isPrime⟩ := PrimeSpectrum.ext (by
      change (s.last.asIdeal).comap toQ = M
      rw [hs_last]; exact hM'_comap)
    have hM_ge : (s'.length : ℕ∞) ≤ M.height := by
      have hord : M.height = Order.height (⟨M, hM.isPrime⟩ : PrimeSpectrum (MvPolynomial (Fin (d + 1)) E)) :=
        PrimeSpectrum.height_eq_orderHeight ⟨M, hM.isPrime⟩
      rw [hord]
      exact Order.length_le_height (p := s') (x := (⟨M, hM.isPrime⟩ : PrimeSpectrum _)) (by rw [hs'_last])
    have hs'_len : s'.length = s.length + 1 := rfl
    calc ((d + 1 : ℕ) : ℕ∞) ≤ ((s.length + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.add_le_add_right hlen_ge 1
      _ = (s'.length : ℕ∞) := by rw [hs'_len]
      _ ≤ M.height := hM_ge

private theorem height_le_map_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B]
    (f : A ≃+* B) (Q : Ideal A) [Q.IsPrime] :
    Q.height ≤ (Q.map f.toRingHom).height := by
  have : (Q.map f.toRingHom).IsPrime := Ideal.map_isPrime_of_equiv f
  have hord1 : Q.height = Order.height (⟨Q, inferInstance⟩ : PrimeSpectrum A) :=
    PrimeSpectrum.height_eq_orderHeight ⟨Q, inferInstance⟩
  have hord2 : (Q.map f.toRingHom).height =
      Order.height (⟨Q.map f.toRingHom, inferInstance⟩ : PrimeSpectrum B) :=
    PrimeSpectrum.height_eq_orderHeight ⟨Q.map f.toRingHom, inferInstance⟩
  rw [hord1, hord2]
  apply iSup_le; intro s
  apply iSup_le; intro hs
  let s' : LTSeries (PrimeSpectrum B) := s.map (PrimeSpectrum.comap f.symm.toRingHom) (by
    intro x y hxy
    exact lt_of_le_of_ne (Ideal.comap_mono hxy.le) fun heq => hxy.ne (PrimeSpectrum.ext (by
      have h3 : x.asIdeal.comap f.symm.toRingHom = y.asIdeal.comap f.symm.toRingHom :=
        congrArg PrimeSpectrum.asIdeal heq
      ext z
      have := SetLike.ext_iff.mp h3 (f z)
      simpa [Ideal.mem_comap] using this)))
  have hs' : s'.last ≤ ⟨Q.map f.toRingHom, inferInstance⟩ := by
    change (s.last.asIdeal).comap f.symm.toRingHom ≤ Q.map f.toRingHom
    intro b hb
    rw [Ideal.mem_comap] at hb
    have hQ : f.symm b ∈ Q := hs hb
    simpa using Ideal.mem_map_of_mem f.toRingHom hQ
  exact Order.length_le_height hs'

/-- Helper: ring equivalences preserve prime ideal height. -/
private theorem height_map_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (P : Ideal R) [P.IsPrime] : (P.map e.toRingHom).height = P.height := by
  have : (P.map e.toRingHom).IsPrime := Ideal.map_isPrime_of_equiv e
  apply le_antisymm
  · have h := height_le_map_of_ringEquiv e.symm (P.map e.toRingHom)
    have hback : (P.map e.toRingHom).map e.symm.toRingHom = P := by
      rw [Ideal.map_map]
      have hcomp : e.symm.toRingHom.comp e.toRingHom = RingHom.id R := by
        ext x; exact e.symm_apply_apply x
      rw [hcomp, Ideal.map_id]
    rwa [hback] at h
  · exact height_le_map_of_ringEquiv e P

/-- Helper: `(P.comap algebraMap).map algebraMap = P` in a localization. -/
private theorem map_comap_loc {R : Type*} [CommRing R] (M : Submonoid R)
    (S : Type*) [CommRing S] [Algebra R S] [IsLocalization M S] (I : Ideal S) :
    (I.comap (algebraMap R S)).map (algebraMap R S) = I := by
  apply le_antisymm Ideal.map_comap_le
  intro x hx
  obtain ⟨⟨a, s⟩, has⟩ := IsLocalization.surj M x
  dsimp only at has
  have ha : a ∈ I.comap (algebraMap R S) := by
    rw [Ideal.mem_comap, ← has]
    exact Ideal.mul_mem_right _ I hx
  have hu : IsUnit (algebraMap R S s.1) := IsLocalization.map_units S s
  have hmem : algebraMap R S a ∈ (I.comap (algebraMap R S)).map (algebraMap R S) :=
    Ideal.mem_map_of_mem _ ha
  have h2 := Ideal.mul_mem_right (↑hu.unit⁻¹ : S) _ hmem
  rw [← has, mul_assoc, hu.mul_val_inv, mul_one] at h2
  exact h2

/-- Helper: `(P.map algebraMap).comap algebraMap = P` for prime `P` disjoint from `M`. -/
private theorem comap_map_of_isPrime_disjoint_loc {R : Type*} [CommRing R] (M : Submonoid R)
    (S : Type*) [CommRing S] [Algebra R S] [IsLocalization M S]
    {P : Ideal R} (hP : P.IsPrime) (hd : Disjoint (M : Set R) (P : Set R)) :
    (P.map (algebraMap R S)).comap (algebraMap R S) = P := by
  apply le_antisymm _ Ideal.le_comap_map
  intro x hx
  rw [Ideal.mem_comap] at hx
  obtain ⟨⟨a, s⟩, hxs⟩ := (IsLocalization.mem_map_algebraMap_iff M S).mp hx
  dsimp only at hxs
  rw [← map_mul] at hxs
  obtain ⟨⟨c, hc⟩, heq⟩ := IsLocalization.exists_of_eq (M := M) hxs.symm
  have hcx : c * (x * s.1) ∈ P := by
    rw [← heq]; exact Ideal.mul_mem_left P c a.2
  rw [mul_comm x s.1, ← mul_assoc] at hcx
  rcases hP.mem_or_mem hcx with hcs | hxP
  · exact (Set.disjoint_left.mp hd (M.mul_mem hc s.2) hcs).elim
  · exact hxP

/-- Helper: contracting the maximal ideal of `Localization.AtPrime P` recovers `P`. -/
private theorem comap_maximalIdeal_atPrime {R : Type*} [CommRing R] (P : Ideal R) [P.IsPrime] :
    (maximalIdeal (Localization.AtPrime P)).comap (algebraMap R (Localization.AtPrime P)) = P := by
  ext x
  exact IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime P) P x

/-- Helper: transfer a regular sequence in the maximal ideal across a ring isomorphism of local rings. -/
private theorem transfer_regular_seq_ringEquiv {A B : Type*} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] (e : A ≃+* B) {rs : List A}
    (hmem : ∀ x ∈ rs, x ∈ maximalIdeal A) (hreg : IsRegular A rs) :
    (rs.map e).length = rs.length ∧
      (∀ x ∈ rs.map e, x ∈ maximalIdeal B) ∧ IsRegular B (rs.map e) := by
  have hcongr : List.Forall₂ (fun (r : A) (s : B) => ∀ x : A, e (r • x) = s • e x) rs (rs.map e) :=
    List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun r _ x => e.map_mul r x)
  have hwr : IsWeaklyRegular B (rs.map e) := (e.toAddEquiv.isWeaklyRegular_congr hcongr).mp hreg.1
  have hmem_B : ∀ x ∈ rs.map e, x ∈ maximalIdeal B := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
    have hnu : ¬ IsUnit w := (IsLocalRing.mem_maximalIdeal w).mp (hmem w hw)
    exact (IsLocalRing.mem_maximalIdeal (e w)).mpr fun hu => hnu (by
      have h1 : IsUnit (e.symm (e w)) := hu.map e.symm.toRingHom
      simpa using h1)
  have htop_B : Ideal.ofList (rs.map e) • (⊤ : Submodule B B) ≠ ⊤ := by
    intro htop
    rw [Ideal.smul_eq_mul, Ideal.mul_top] at htop
    have hle : Ideal.ofList (rs.map e) ≤ maximalIdeal B :=
      Ideal.span_le.mpr fun x hx => hmem_B x (by simpa using hx)
    exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top (top_le_iff.mp (htop ▸ hle))
  exact ⟨List.length_map e, hmem_B, ⟨hwr, htop_B.symm⟩⟩

/-- Every prime ideal `P` of height `d` in `MvPolynomial (Fin n) E` (over any field `E`)
    has a regular sequence of length `d` inside `maximalIdeal (Localization.AtPrime P)`.
    Proved by induction on `n - d`: if `d < n`, some coordinate `X i` is transcendental mod `P`,
    so localizing at `E[X i] \ {0}` reduces `n` by `1` while keeping `d` and `Localization.AtPrime P`! -/
theorem exists_regular_seq_atPrime_mvPoly :
    ∀ (k : ℕ) (n : ℕ) (E : Type) [Field E] (P : Ideal (MvPolynomial (Fin n) E))
      [P.IsPrime], P.height + k = n →
      ∃ rs : List (Localization.AtPrime P), rs.length = P.height.toNat ∧
        (∀ x ∈ rs, x ∈ maximalIdeal (Localization.AtPrime P)) ∧
        IsRegular (Localization.AtPrime P) rs
  | 0, n, E, _, P, hP, hht => by
    have hhd : ringKrullDim (MvPolynomial (Fin n) E) = n := by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite]
      simp
    have hPht : P.height = n := by simpa using hht
    have : FiniteRingKrullDim (MvPolynomial (Fin n) E) :=
      finiteRingKrullDim_iff_ne_bot_and_top.mpr (by
        rw [hhd]; exact ⟨WithBot.coe_ne_bot, by
          rw [← WithBot.coe_top]; exact fun h => ENat.natCast_ne_top n (WithBot.coe_inj.mp h)⟩)
    have hPmax : P.IsMaximal :=
      Ideal.isMaximal_of_height_eq_ringKrullDim (by rw [hhd, hPht]; rfl)
    obtain ⟨rs, hlen, hmem, hwr⟩ := exists_weaklyRegular_of_isMaximal n E P hPmax
    have hreg := hwr.isRegular_of_isLocalization_of_mem (Localization.AtPrime P) P hmem
    refine ⟨rs.map (algebraMap _ _), by simp [hlen, hPht], ?_, hreg⟩
    intro x hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime P) P w).mpr (hmem w hw)
  | k + 1, 0, E, _, P, hP, hht => by
    exfalso
    have h0 : P.height + ((k + 1 : ℕ) : ℕ∞) = (0 : ℕ∞) := by simp at hht
    have hle : ((k + 1 : ℕ) : ℕ∞) ≤ (0 : ℕ∞) := h0 ▸ le_add_self
    have hnat : k + 1 ≤ 0 := ENat.natCast_le_natCast.mp (by simp at hle)
    omega
  | k + 1, n + 1, E, _, P, hP, hht => by
    classical
    have hPnotMax : ¬ P.IsMaximal := by
      intro hm
      have hge : ((n + 1 : ℕ) : ℕ∞) ≤ P.height := mvPoly_maximal_height_ge (n + 1) E P hm
      have hle : ((n + 1 : ℕ) : ℕ∞) + ((k + 1 : ℕ) : ℕ∞) ≤ ((n + 1 : ℕ) : ℕ∞) := by
        calc ((n + 1 : ℕ) : ℕ∞) + ((k + 1 : ℕ) : ℕ∞)
            ≤ P.height + ((k + 1 : ℕ) : ℕ∞) := add_le_add_left hge _
          _ = ((n + 1 : ℕ) : ℕ∞) := by simpa using hht
      have hnat : (n + 1) + (k + 1) ≤ n + 1 := ENat.natCast_le_natCast.mp (by exact_mod_cast hle)
      omega
    -- Therefore there exists `i₀ : Fin (n + 1)` transcendental mod `P`!
    have hex_i : ∃ i₀ : Fin (n + 1), ∀ q : Polynomial E, q ≠ 0 →
        Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X i₀) q ∉ P := by
      by_contra hall
      push Not at hall
      have hgen_int (i : Fin (n + 1)) : IsIntegral E (Ideal.Quotient.mk P (MvPolynomial.X i)) := by
        obtain ⟨q, hqne, hqmem⟩ := hall i
        refine ⟨q * Polynomial.C q.leadingCoeff⁻¹, Polynomial.monic_mul_leadingCoeff_inv hqne, ?_⟩
        change Polynomial.aeval (Ideal.Quotient.mk P (MvPolynomial.X i)) (q * Polynomial.C q.leadingCoeff⁻¹) = 0
        rw [map_mul]
        have hcomp : (Ideal.Quotient.mk P).comp
            (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X i)) =
            (Polynomial.aeval (Ideal.Quotient.mk P (MvPolynomial.X i))).toRingHom := by
          apply Polynomial.ringHom_ext
          · intro a
            simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
              AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_C]
            rfl
          · simp
        have h0 : Polynomial.aeval (Ideal.Quotient.mk P (MvPolynomial.X i)) q = 0 := by
          change (Polynomial.aeval (Ideal.Quotient.mk P (MvPolynomial.X i))).toRingHom q = 0
          rw [← RingHom.congr_fun hcomp q]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr hqmem
        rw [h0, zero_mul]
      have hint : Algebra.IsIntegral E (MvPolynomial (Fin (n + 1)) E ⧸ P) := ⟨fun z => by
        obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective z
        induction g using MvPolynomial.induction_on with
        | C a => exact isIntegral_algebraMap
        | add g₁ g₂ ih₁ ih₂ => rw [map_add]; exact ih₁.add ih₂
        | mul_X g i ih => rw [map_mul]; exact ih.mul (hgen_int i)⟩
      have : IsDomain (MvPolynomial (Fin (n + 1)) E ⧸ P) := Ideal.Quotient.isDomain P
      have hfield : IsField (MvPolynomial (Fin (n + 1)) E ⧸ P) :=
        (Algebra.IsIntegral.isField_iff_isField (R := E) (S := MvPolynomial (Fin (n + 1)) E ⧸ P)
          (algebraMap E _).injective).mp (Field.toIsField E)
      exact hPnotMax ((Ideal.Quotient.maximal_ideal_iff_isField_quotient P).mpr hfield)
    obtain ⟨i₀, hi₀⟩ := hex_i
    -- Permute `i₀` to `0`, then pass to `MvPolynomial (Fin n) (RatFunc E)`!
    let σ : Fin (n + 1) ≃ Fin (n + 1) := Equiv.swap i₀ 0
    let ePerm : MvPolynomial (Fin (n + 1)) E ≃+* MvPolynomial (Fin (n + 1)) E :=
      (MvPolynomial.renameEquiv E σ).toRingEquiv
    let P₀ : Ideal (MvPolynomial (Fin (n + 1)) E) := P.map ePerm.toRingHom
    have hP₀_prime : P₀.IsPrime := Ideal.map_isPrime_of_equiv ePerm
    have hP₀_ht : P₀.height = P.height := height_map_of_ringEquiv ePerm P
    have h0_trans : ∀ q : Polynomial E, q ≠ 0 →
        Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0) q ∉ P₀ := by
      intro q hqne hmem
      have hpre : Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X i₀) q ∈ P := by
        have heq : ePerm (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X i₀) q) =
            Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0) q := by
          have hcomp : ePerm.toRingHom.comp (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X i₀)) =
              Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0) := by
            apply Polynomial.ringHom_ext
            · intro a; simp [ePerm]
            · simp [ePerm, σ]
          exact RingHom.congr_fun hcomp q
        rw [← heq] at hmem
        exact (Ideal.mem_map_iff_of_surjective _ ePerm.surjective).mp hmem |> fun ⟨y, hy, hyx⟩ =>
          ePerm.injective hyx ▸ hy
      exact hi₀ q hqne hpre
    -- Embed `MvPolynomial (Fin (n + 1)) E →+* MvPolynomial (Fin n) (RatFunc E)` sending `X 0 ↦ C (RatFunc.X)`
    let emb : MvPolynomial (Fin (n + 1)) E →+* MvPolynomial (Fin n) (RatFunc E) :=
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap E (RatFunc E)))
        (Fin.cons (MvPolynomial.C RatFunc.X) (fun j => MvPolynomial.X j))
    let S : Submonoid (MvPolynomial (Fin (n + 1)) E) :=
      (nonZeroDivisors (Polynomial E)).map (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0))
    have hS_disj : S ≤ P₀.primeCompl := by
      rintro _ ⟨q, hq, rfl⟩
      exact h0_trans q (mem_nonZeroDivisors_iff_ne_zero.mp hq)
    -- `MvPolynomial (Fin n) (RatFunc E)` is the localization of `MvPolynomial (Fin (n + 1)) E` at `S`!
    let _ : Algebra (MvPolynomial (Fin (n + 1)) E) (MvPolynomial (Fin n) (RatFunc E)) := emb.toAlgebra
    have hloc : IsLocalization S (MvPolynomial (Fin n) (RatFunc E)) := by
      rw [isLocalization_iff]
      refine ⟨?_, ?_, ?_⟩
      · rintro ⟨_, q, hq, rfl⟩
        have hqne : q ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hq
        have heq : emb (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0) q) =
            MvPolynomial.C (algebraMap (Polynomial E) (RatFunc E) q) := by
          have hcomp : emb.comp (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) =
              MvPolynomial.C.comp (algebraMap (Polynomial E) (RatFunc E)) := by
            apply Polynomial.ringHom_ext
            · intro a; simp [emb]
            · simp [emb, RatFunc.algebraMap_X]
          exact RingHom.congr_fun hcomp q
        change IsUnit (emb _)
        rw [heq]
        have hne : algebraMap (Polynomial E) (RatFunc E) q ≠ 0 := fun hc =>
          hqne (IsFractionRing.injective (Polynomial E) (RatFunc E) (hc.trans (map_zero _).symm))
        exact (IsUnit.mk0 _ hne).map MvPolynomial.C
      · intro z
        have hex_den (m : Fin n →₀ ℕ) : ∃ d : Polynomial E, d ≠ 0 ∧
            ∃ num : Polynomial E, algebraMap (Polynomial E) (RatFunc E) d * z.coeff m =
              algebraMap (Polynomial E) (RatFunc E) num := by
          obtain ⟨⟨num, d⟩, hd⟩ := IsLocalization.surj (nonZeroDivisors (Polynomial E)) (z.coeff m)
          exact ⟨d.1, mem_nonZeroDivisors_iff_ne_zero.mp d.2, num, by simpa [mul_comm] using hd⟩
        choose d hd_ne num hnum using hex_den
        let D : Polynomial E := ∏ m ∈ z.support, d m
        have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m _ => hd_ne m
        have hD_mem : D ∈ nonZeroDivisors (Polynomial E) := mem_nonZeroDivisors_iff_ne_zero.mpr hD_ne
        let s : S := ⟨Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0) D, D, hD_mem, rfl⟩
        let a : MvPolynomial (Fin (n + 1)) E :=
          ∑ m ∈ z.support,
            Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)
              ((∏ m' ∈ z.support.erase m, d m') * num m) *
            (∏ j : Fin n, MvPolynomial.X j.succ ^ m j)
        refine ⟨⟨a, s⟩, ?_⟩
        have hemb_poly (q : Polynomial E) :
            emb (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0) q) =
              MvPolynomial.C (algebraMap (Polynomial E) (RatFunc E) q) := by
          have hcomp : emb.comp (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) =
              MvPolynomial.C.comp (algebraMap (Polynomial E) (RatFunc E)) := by
            apply Polynomial.ringHom_ext
            · intro c; simp [emb]
            · simp [emb, RatFunc.algebraMap_X]
          exact RingHom.congr_fun hcomp q
        change z * emb s.1 = emb a
        rw [hemb_poly D]
        unfold a
        rw [map_sum]
        conv_lhs => rw [MvPolynomial.as_sum z, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [map_mul, hemb_poly, map_prod emb]
        have hprodX : (∏ j : Fin n, emb (MvPolynomial.X j.succ ^ m j)) =
            MvPolynomial.monomial m (1 : RatFunc E) := by
          rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype]
          · refine Finset.prod_congr rfl fun j _ => ?_
            simp [emb]
          · intro j; simp
        rw [hprodX, MvPolynomial.C_mul_monomial, mul_one, mul_comm (MvPolynomial.monomial m _),
          MvPolynomial.C_mul_monomial]
        congr 1
        have hD_eq : D = (∏ m' ∈ z.support.erase m, d m') * d m := by
          rw [mul_comm, Finset.mul_prod_erase z.support d hm]
        rw [hD_eq, map_mul, mul_assoc, hnum m, ← map_mul]
      · intro x y hxy
        have hemb_inj : Function.Injective emb := by
          intro u v huv
          let toPoly : MvPolynomial (Fin (n + 1)) E →+* MvPolynomial (Fin n) (Polynomial E) :=
            MvPolynomial.eval₂Hom (MvPolynomial.C.comp Polynomial.C)
              (Fin.cons (MvPolynomial.C Polynomial.X) (fun j => MvPolynomial.X j))
          let fromPoly : MvPolynomial (Fin n) (Polynomial E) →+* MvPolynomial (Fin (n + 1)) E :=
            MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0))
              (fun j => MvPolynomial.X j.succ)
          have hleft : fromPoly.comp toPoly = RingHom.id _ := by
            apply MvPolynomial.ringHom_ext
            · intro c; simp [fromPoly, toPoly]
            · intro i; refine Fin.cases ?_ ?_ i <;> simp [fromPoly, toPoly]
          have hfact : (MvPolynomial.map (algebraMap (Polynomial E) (RatFunc E))).comp toPoly = emb := by
            apply MvPolynomial.ringHom_ext
            · intro c; simp [toPoly, emb]
            · intro i; refine Fin.cases ?_ ?_ i <;> simp [toPoly, emb, RatFunc.algebraMap_X]
          have hmap : MvPolynomial.map (algebraMap (Polynomial E) (RatFunc E)) (toPoly u) =
              MvPolynomial.map (algebraMap (Polynomial E) (RatFunc E)) (toPoly v) := by
            rw [← RingHom.comp_apply, ← RingHom.comp_apply, hfact, huv]
          have ht : toPoly u = toPoly v :=
            MvPolynomial.map_injective _ (IsFractionRing.injective (Polynomial E) (RatFunc E)) hmap
          calc u = fromPoly (toPoly u) := (RingHom.congr_fun hleft u).symm
            _ = fromPoly (toPoly v) := congrArg fromPoly ht
            _ = v := RingHom.congr_fun hleft v
        exact ⟨1, by simp [hemb_inj hxy]⟩
    -- Push `P₀` to `P₁ := P₀.map emb` in `MvPolynomial (Fin n) (RatFunc E)`!
    let P₁ : Ideal (MvPolynomial (Fin n) (RatFunc E)) := P₀.map emb
    have hP₁_prime : P₁.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint S _ P₀ hP₀_prime
      (Set.disjoint_left.mpr fun s hs hsP => hS_disj hs hsP)
    have hP₁_ht : P₁.height = P₀.height :=
      IsLocalization.height_map_of_disjoint S P₀ (Set.disjoint_left.mpr fun s hs hsP => hS_disj hs hsP)
    have hht₁ : P₁.height + k = n := by
      rw [hP₁_ht, hP₀_ht]
      have h1 : P.height + ((k + 1 : ℕ) : ℕ∞) = ((n + 1 : ℕ) : ℕ∞) := by simpa using hht
      have hne : P.height ≠ ⊤ := by
        intro ht; rw [ht] at h1; exact ENat.top_ne_natCast (n + 1) (by simpa using h1)
      have hadd : ((P.height.toNat + (k + 1) : ℕ) : ℕ∞) = ((n + 1 : ℕ) : ℕ∞) := by
        rw [Nat.cast_add, ENat.natCast_toNat hne]; exact h1
      have hnat : P.height.toNat + k = n := by
        have := ENat.natCast_inj.mp hadd; omega
      rw [← ENat.natCast_toNat hne]
      exact_mod_cast hnat
    obtain ⟨rs₁, hlen₁, hmem₁, hreg₁⟩ := exists_regular_seq_atPrime_mvPoly k n (RatFunc E) P₁ hht₁
    have hP₁_comap : P₁.comap emb = P₀ :=
      comap_map_of_isPrime_disjoint_loc S _ hP₀_prime
        (Set.disjoint_left.mpr fun s hs hsP => hS_disj hs hsP)
    let toLoc0 : MvPolynomial (Fin n) (RatFunc E) →+* Localization.AtPrime P₀ :=
      IsLocalization.lift (M := S) (g := algebraMap (MvPolynomial (Fin (n + 1)) E) (Localization.AtPrime P₀))
        (fun s => IsLocalization.map_units (Localization.AtPrime P₀) (⟨s.1, hS_disj s.2⟩ : P₀.primeCompl))
    have hemb_alg : algebraMap (MvPolynomial (Fin (n + 1)) E) (MvPolynomial (Fin n) (RatFunc E)) = emb := rfl
    have htoLoc0_comp (x : MvPolynomial (Fin (n + 1)) E) :
        toLoc0 (emb x) = algebraMap (MvPolynomial (Fin (n + 1)) E) (Localization.AtPrime P₀) x :=
      IsLocalization.lift_eq _ x
    let _ : Algebra (MvPolynomial (Fin n) (RatFunc E)) (Localization.AtPrime P₀) := toLoc0.toAlgebra
    have htoLoc0_alg : algebraMap (MvPolynomial (Fin n) (RatFunc E)) (Localization.AtPrime P₀) = toLoc0 := rfl
    have hloc10 : IsLocalization.AtPrime (Localization.AtPrime P₀) P₁ := by
      change IsLocalization P₁.primeCompl (Localization.AtPrime P₀)
      rw [isLocalization_iff]
      refine ⟨?_, ?_, ?_⟩
      · rintro ⟨z, hz⟩
        obtain ⟨⟨a, s⟩, has⟩ := IsLocalization.surj S z
        dsimp only at has
        rw [hemb_alg] at has
        have ha : a ∉ P₀ := by
          intro haP
          apply hz
          have hmem_z : z * emb s.1 ∈ P₁ := by
            rw [has]; exact Ideal.mem_map_of_mem emb haP
          rcases hP₁_prime.mem_or_mem hmem_z with hzP | hsP
          · exact hzP
          · exfalso; exact hS_disj s.2 ((SetLike.ext_iff.mp hP₁_comap s.1).mp hsP)
        have hmul : toLoc0 z * algebraMap _ (Localization.AtPrime P₀) s.1 =
            algebraMap _ (Localization.AtPrime P₀) a := by
          have := congrArg toLoc0 has
          rw [map_mul, htoLoc0_comp, htoLoc0_comp] at this
          exact this
        have hu_a : IsUnit (algebraMap _ (Localization.AtPrime P₀) a) :=
          IsLocalization.map_units _ (⟨a, ha⟩ : P₀.primeCompl)
        exact isUnit_of_mul_isUnit_left (hmul.symm ▸ hu_a)
      · intro w
        obtain ⟨⟨a, t⟩, hat⟩ := IsLocalization.surj P₀.primeCompl w
        dsimp only at hat
        refine ⟨⟨emb a, ⟨emb t.1, fun ht => t.2 ((SetLike.ext_iff.mp hP₁_comap t.1).mp ht)⟩⟩, ?_⟩
        change w * toLoc0 (emb t.1) = toLoc0 (emb a)
        rw [htoLoc0_comp, htoLoc0_comp]
        exact hat
      · intro z₁ z₂ hz
        rw [htoLoc0_alg] at hz
        obtain ⟨⟨a₁, s₁⟩, h₁⟩ := IsLocalization.surj S z₁
        obtain ⟨⟨a₂, s₂⟩, h₂⟩ := IsLocalization.surj S z₂
        dsimp only at h₁ h₂
        rw [hemb_alg] at h₁ h₂
        have hloc_eq : algebraMap _ (Localization.AtPrime P₀) (a₁ * s₂.1) =
            algebraMap _ (Localization.AtPrime P₀) (a₂ * s₁.1) := by
          have hz1 : toLoc0 z₁ * algebraMap _ (Localization.AtPrime P₀) s₁.1 =
              algebraMap _ (Localization.AtPrime P₀) a₁ := by
            have := congrArg toLoc0 h₁; rw [map_mul, htoLoc0_comp, htoLoc0_comp] at this; exact this
          have hz2 : toLoc0 z₂ * algebraMap _ (Localization.AtPrime P₀) s₂.1 =
              algebraMap _ (Localization.AtPrime P₀) a₂ := by
            have := congrArg toLoc0 h₂; rw [map_mul, htoLoc0_comp, htoLoc0_comp] at this; exact this
          rw [map_mul, map_mul, ← hz1, ← hz2, hz]
          ring
        obtain ⟨⟨c, hc⟩, hc_eq⟩ := IsLocalization.exists_of_eq (M := P₀.primeCompl) hloc_eq
        refine ⟨⟨emb c, fun h => hc ((SetLike.ext_iff.mp hP₁_comap c).mp h)⟩, ?_⟩
        have hsc : emb c * (z₁ * emb s₁.1) * emb s₂.1 = emb c * (z₂ * emb s₂.1) * emb s₁.1 := by
          rw [h₁, h₂, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
          exact congrArg emb (by simpa [mul_assoc, mul_left_comm, mul_comm] using hc_eq)
        have hunit1 : IsUnit (emb s₁.1) := IsLocalization.map_units _ s₁
        have hunit2 : IsUnit (emb s₂.1) := IsLocalization.map_units _ s₂
        have h1' : emb c * z₁ * (emb s₁.1 * emb s₂.1) = emb c * z₂ * (emb s₁.1 * emb s₂.1) := by
          linear_combination hsc
        exact (hunit1.mul hunit2).mul_right_cancel h1'
    have he_ex : Nonempty (Localization.AtPrime P₁ ≃+* Localization.AtPrime P) := by
      let e10 : Localization.AtPrime P₁ ≃+* Localization.AtPrime P₀ :=
        (IsLocalization.algEquiv P₁.primeCompl (Localization.AtPrime P₁) (Localization.AtPrime P₀)).toRingEquiv
      let e0P : Localization.AtPrime P₀ ≃+* Localization.AtPrime P :=
        IsLocalization.ringEquivOfRingEquiv (M := P₀.primeCompl) (T := P.primeCompl)
          (Localization.AtPrime P₀) (Localization.AtPrime P) ePerm.symm (by
          refine Submonoid.ext fun x => ?_
          rw [Submonoid.mem_map]
          constructor
          · rintro ⟨y, hy, rfl⟩ hmem
            apply hy
            have : ePerm (ePerm.symm y) ∈ P₀ := Ideal.mem_map_of_mem ePerm.toRingHom hmem
            simpa using this
          · intro hx
            refine ⟨ePerm x, fun hmap => hx ?_, ePerm.symm_apply_apply x⟩
            obtain ⟨y, hy, hyx⟩ := (Ideal.mem_map_iff_of_surjective _ ePerm.surjective).mp hmap
            exact ePerm.injective hyx ▸ hy)
      exact ⟨e10.trans e0P⟩
    obtain ⟨e⟩ := he_ex
    obtain ⟨hlen_e, hmem_e, hreg_e⟩ := transfer_regular_seq_ringEquiv e hmem₁ hreg₁
    exact ⟨rs₁.map e, by rw [hlen_e, hlen₁, hP₁_ht, hP₀_ht], hmem_e, hreg_e⟩

end
end LocalLength4

/-! ## Section 2: `regular_on_triple_quotient`, `cancel_quad_5D`, & `local_length_3_5D` / `local_length_4_5D` -/

section CancelAndLength

noncomputable section

open Ideal IsLocalRing MvPolynomial RingTheory.Sequence
open CategoryTheory Abelian
open K1_13_6 K1_13_7_4_2
open Koala6978.Jet4 Koala6978.Jet4.AlgGeo
open scoped BigOperators Pointwise Pointwise

universe u

private theorem ext_after_regular' {R : Type u} [CommRing R] (N M : ModuleCat.{u} R)
    {a : R} (ha : IsSMulRegular M a) {n : ℕ}
    (h : ∀ i < n + 1, Subsingleton (Ext N M i)) :
    ∀ i < n, Subsingleton (Ext N (ModuleCat.of R (QuotSMulTop a M)) i) := by
  intro i hi
  have h₀ := AddCommGrpCat.isZero_of_iff_subsingleton.mpr (h i (by omega))
  have h₁ := AddCommGrpCat.isZero_of_iff_subsingleton.mpr (h (i + 1) (by omega))
  exact AddCommGrpCat.subsingleton_of_isZero <| ShortComplex.Exact.isZero_of_both_zeros
    (Ext.covariant_sequence_exact₃' N ha.smulShortComplex_shortExact i (i + 1) rfl)
    (h₀.eq_zero_of_src _) (h₁.eq_zero_of_tgt _)

private theorem regular_on_triple_quotient {R : Type u} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R]
    {a b c : R} (ha : IsSMulRegular R a) (hb : IsSMulRegular (QuotSMulTop a R) b)
    (hc : IsSMulRegular (QuotSMulTop b (QuotSMulTop a R)) c)
    (rs : List R) (hlen : rs.length = 4) (hmem : ∀ x ∈ rs, x ∈ maximalIdeal R)
    (hreg : IsRegular R rs) :
    ∃ r ∈ maximalIdeal R, IsSMulRegular (R ⧸ span ({a, b, c} : Set R)) r := by
  let N := ModuleCat.of R (R ⧸ maximalIdeal R)
  let M := ModuleCat.of R R
  let M₁ := ModuleCat.of R (QuotSMulTop a R)
  let M₂ := ModuleCat.of R (QuotSMulTop b (QuotSMulTop a R))
  let M₃ := ModuleCat.of R (QuotSMulTop c (QuotSMulTop b (QuotSMulTop a R)))
  have hAnn : Module.annihilator R N = maximalIdeal R := Ideal.annihilator_quotient
  have hSupp : Module.support R N ⊆ PrimeSpectrum.zeroLocus (maximalIdeal R) := by
    rw [Module.support_eq_zeroLocus, hAnn]
  have hlt : maximalIdeal R • (⊤ : Submodule R M) < ⊤ := by
    change maximalIdeal R • (⊤ : Ideal R) < ⊤
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top.lt_top
  have h₀ : ∀ i < 4, Subsingleton (Ext N M i) := by
    rw [← hlen]
    exact ModuleCat.subsingleton_ext_of_exists_isRegular _ N hSupp M hlt rs hmem hreg
  have h₁ : ∀ i < 3, Subsingleton (Ext N M₁ i) := ext_after_regular' N M ha h₀
  have h₂ : ∀ i < 2, Subsingleton (Ext N M₂ i) := ext_after_regular' N M₁ hb h₁
  have h₃ : ∀ i < 1, Subsingleton (Ext N M₃ i) := ext_after_regular' N M₂ hc h₂
  have hHom : Subsingleton (N →ₗ[R] M₃) :=
    (Ext.addEquiv₀.trans ModuleCat.homAddEquiv).subsingleton_congr.mp (h₃ 0 (by decide))
  obtain ⟨r, hr, hreg₃⟩ := IsSMulRegular.subsingleton_linearMap_iff.mp hHom
  -- Show `(R ⧸ span {a, b, c}) ≃ₗ[R] M₃`
  have e : (R ⧸ span ({a, b, c} : Set R)) ≃ₗ[R] QuotSMulTop c (QuotSMulTop b (QuotSMulTop a R)) := by
    have hlist : (Ideal.ofList [a, b, c] • (⊤ : Submodule R R)) = span ({a, b, c} : Set R) := by
      rw [Ideal.smul_eq_mul, Ideal.mul_top, Ideal.ofList_cons, Ideal.ofList_cons,
        Ideal.ofList_singleton, Ideal.span_insert, Ideal.span_insert]
    have e1 := Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner R a [b, c]
    have e2 := Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner (QuotSMulTop a R) b [c]
    have hlast : (Ideal.ofList [c] • (⊤ : Submodule R (QuotSMulTop b (QuotSMulTop a R)))) =
        c • (⊤ : Submodule R (QuotSMulTop b (QuotSMulTop a R))) := by
      rw [Ideal.ofList_singleton, Submodule.ideal_span_singleton_smul]
    let e3 : ((QuotSMulTop b (QuotSMulTop a R)) ⧸
        (Ideal.ofList [c] • (⊤ : Submodule R (QuotSMulTop b (QuotSMulTop a R))))) ≃ₗ[R]
        QuotSMulTop c (QuotSMulTop b (QuotSMulTop a R)) :=
      Submodule.quotEquivOfEq _ _ hlast
    exact (Submodule.quotEquivOfEq _ _ hlist.symm).trans (e1.trans (e2.trans e3))
  exact ⟨r, hAnn ▸ hr, (e.isSMulRegular_congr r).mpr hreg₃⟩

private theorem height_bound' {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    {I : Ideal R} (hI : I.radical = maximalIdeal R)
    (s : Finset R) (hs : (↑s : Set R) ⊆ maximalIdeal R) (hle : I ≤ span (↑s : Set R)) :
    (maximalIdeal R).height ≤ s.card := by
  apply Ideal.height_le_card_of_mem_minimalPrimes_span_finset
  refine ⟨⟨inferInstance, span_le.mpr hs⟩, ?_⟩
  intro p hp _
  exact hI ▸ hp.1.radical_le_iff.mpr (hle.trans hp.2)

private theorem parameter_pair' {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    [IsDomain R] [UniqueFactorizationMonoid R] {a b : R}
    (s : Finset R) (hrad : (span (insert a (insert b (↑s : Set R)))).radical = maximalIdeal R)
    (hheight : (↑(s.card + 1) : ℕ∞) < (maximalIdeal R).height) :
    IsSMulRegular R a ∧ IsSMulRegular (QuotSMulTop a R) b := by
  classical
  let I := span (insert a (insert b (↑s : Set R)))
  have hm : (insert a (insert b (↑s : Set R))) ⊆ maximalIdeal R := fun _ hx =>
    hrad ▸ I.le_radical (subset_span hx)
  have hsmall (x : R) (hx : x ∈ maximalIdeal R) (hle : I ≤ span (↑(insert x s) : Set R)) :
      False := by
    have hs : (↑(insert x s) : Set R) ⊆ maximalIdeal R := by
      intro z hz
      simp only [Finset.coe_insert, Set.mem_insert_iff] at hz
      rcases hz with rfl | hz
      · exact hx
      · exact hm (by simp [hz])
    exact hheight.not_ge ((height_bound' hrad (insert x s) hs hle).trans
      (by exact_mod_cast Finset.card_insert_le x s))
  have ha : a ≠ 0 := by
    intro hzero; apply hsmall b (hm (by simp)); simp [I, hzero]
  have hab : IsRelPrime a b := by
    apply (UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors ha).mpr
    intro d hda hdb hd
    apply hsmall d ((IsLocalRing.mem_maximalIdeal d).mpr hd.not_isUnit)
    apply span_le.mpr
    intro z hz
    simp only [Set.mem_insert_iff] at hz
    have hdmem : d ∈ span (↑(insert d s) : Set R) := subset_span (by simp)
    rcases hz with rfl | rfl | hz
    · exact Ideal.mem_of_dvd _ hda hdmem
    · exact Ideal.mem_of_dvd _ hdb hdmem
    · exact subset_span (by simp [hz])
  have hpa : a • (⊤ : Submodule R R) = (span {a} : Ideal R) := by
    rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top]
  refine ⟨(IsLeftCancelMulZero.mul_left_cancel_of_ne_zero ha).isSMulRegular, ?_⟩
  apply ((Submodule.quotEquivOfEq _ _ hpa).isSMulRegular_congr b).mpr
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
  intro x hx
  exact mem_span_singleton.mpr (hab.dvd_of_dvd_mul_left (mem_span_singleton.mp hx))

private theorem cancel_triple_gen {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    [IsDomain R] [UniqueFactorizationMonoid R] {a b c x : R}
    (hh : (maximalIdeal R).height = 3)
    (hrad : (span ({a, b, c} : Set R)).radical = maximalIdeal R)
    (href : ∃ rs : List R, rs.length = 3 ∧ (∀ z ∈ rs, z ∈ maximalIdeal R) ∧ IsRegular R rs)
    (hx : c * x ∈ span ({a, b} : Set R)) : x ∈ span ({a, b} : Set R) := by
  classical
  obtain ⟨ha, hb⟩ := parameter_pair' (a := a) (b := b) {c} (by simpa using hrad) (by rw [hh]; norm_num)
  obtain ⟨rs, hlen, hmem, hreg⟩ := href
  obtain ⟨r, hr, hregular⟩ := K1_13_7_4_2_1.regular_on_pair_quotient ha hb rs hlen hmem hreg
  have hrad' : (span (insert c ({a, b} : Set R))).radical = maximalIdeal R := by
    rw [Set.insert_comm c a, Set.pair_comm c b]; exact hrad
  have hr' : r ∈ (span (insert c ({a, b} : Set R))).radical := hrad'.symm ▸ hr
  obtain ⟨k, hk⟩ := Ideal.mem_radical_iff.mp hr'
  rw [Ideal.span_insert] at hk
  obtain ⟨v, hv, w, hw, hsum⟩ := Submodule.mem_sup.mp hk
  obtain ⟨t, rfl⟩ := mem_span_singleton.mp hv
  apply mem_of_isSMulRegular_quotient_of_smul_mem (hregular.pow k)
  change r ^ k * x ∈ span ({a, b} : Set R)
  rw [← hsum, add_mul, mul_comm c t, mul_assoc]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hx) (Ideal.mul_mem_right _ _ hw)

/-- If `(a, b)` is a regular sequence in `R = Localization.AtPrime C` (`C` height-4 prime in `GeoJets5Alg`),
    then `R ⧸ span {a, b}` has NO associated primes of height `≥ 3` (hence `c` is regular on `R / (a, b)`
    whenever `(a, b, c, d)` is `m_C`-primary!). -/
theorem unmixed_pair_atPrime {C : Ideal GeoJets5Alg} (hC : C.IsPrime) (hCht : C.height = 4)
    {a b : Localization.AtPrime C}
    (ha : IsSMulRegular (Localization.AtPrime C) a)
    (hb : IsSMulRegular (QuotSMulTop a (Localization.AtPrime C)) b)
    {P : Ideal (Localization.AtPrime C)} (hPass : P ∈ associatedPrimes (Localization.AtPrime C)
      (Localization.AtPrime C ⧸ span ({a, b} : Set (Localization.AtPrime C)))) :
    P.height ≤ 2 := by
  classical
  let R := Localization.AtPrime C
  have hPprime : P.IsPrime := hPass.1
  by_contra! hPgt
  -- Pull `P` back to `Q := P.comap (algebraMap GeoJets5Alg R) : Ideal GeoJets5Alg` (`Q ≤ C`, `Q.height = P.height ≥ 3`)
  let Q : Ideal GeoJets5Alg := P.comap (algebraMap GeoJets5Alg R)
  have hQprime : Q.IsPrime := hPprime.comap _
  have hQle : Q ≤ C := by
    intro g hg
    by_contra hgC
    have hu : IsUnit (algebraMap GeoJets5Alg R g) := IsLocalization.map_units R (⟨g, hgC⟩ : C.primeCompl)
    exact hPprime.ne_top (Ideal.eq_top_of_isUnit_mem P hg hu)
  have hQP_map : Q.map (algebraMap GeoJets5Alg R) = P :=
    map_comap_loc C.primeCompl R P
  have hQht : Q.height = P.height := by
    rw [← hQP_map]
    exact (IsLocalization.height_map_of_disjoint C.primeCompl Q
      (Set.disjoint_left.mpr fun s hs hsQ => hs (hQle hsQ))).symm
  -- Since `3 ≤ P.height ≤ 4`, `Q.height = 3` or `Q.height = 4`
  have hQle4 : Q.height ≤ 4 := hCht ▸ Ideal.height_mono hQle
  have hQ34 : Q.height = 3 ∨ Q.height = 4 := by
    have hne : Q.height ≠ ⊤ := by
      intro ht; rw [ht] at hQle4; exact absurd hQle4 (by decide)
    have hnat : 3 ≤ Q.height.toNat ∧ Q.height.toNat ≤ 4 := by
      constructor
      · have : (3 : ℕ∞) ≤ Q.height := by rw [hQht]; exact Order.add_one_le_of_lt hPgt
        exact ENat.natCast_le_natCast.mp (ENat.natCast_toNat hne ▸ this)
      · exact ENat.natCast_le_natCast.mp (ENat.natCast_toNat hne ▸ hQle4)
    rcases (by omega : Q.height.toNat = 3 ∨ Q.height.toNat = 4) with h3 | h4
    · left; rw [← ENat.natCast_toNat hne, h3]; rfl
    · right; rw [← ENat.natCast_toNat hne, h4]; rfl
  -- Obtain a regular sequence of length `≥ 3` in `Localization.AtPrime Q` (hence length 3!)
  have hreg3_Q : ∃ rs : List (Localization.AtPrime Q), rs.length = 3 ∧
      (∀ z ∈ rs, z ∈ maximalIdeal (Localization.AtPrime Q)) ∧ IsRegular (Localization.AtPrime Q) rs := by
    rcases hQ34 with h3 | h4
    · obtain ⟨rs, hlen, hmem, hreg⟩ :=
        exists_regular_seq_atPrime_mvPoly 2 5 K1_13_6.GeoField Q (by rw [h3]; decide)
      exact ⟨rs, by rw [hlen, h3]; rfl, hmem, hreg⟩
    · obtain ⟨rs, hlen, hmem, hreg⟩ :=
        exists_regular_seq_atPrime_mvPoly 1 5 K1_13_6.GeoField Q (by rw [h4]; decide)
      -- Take the prefix `[r0, r1, r2]` of length 3 (still regular!)
      have hlen4 : rs.length = 4 := by rw [hlen, h4]; rfl
      match rs, hlen4, hmem, hreg with
      | [r0, r1, r2, r3], _, hmem4, hreg4 =>
        refine ⟨[r0, r1, r2], rfl, fun z hz => hmem4 z (by simp only [List.mem_cons] at hz ⊢; tauto), ?_⟩
        have hwr4 := hreg4.1
        rw [RingTheory.Sequence.isWeaklyRegular_cons_iff] at hwr4
        obtain ⟨hr0, hwr3⟩ := hwr4
        rw [RingTheory.Sequence.isWeaklyRegular_cons_iff] at hwr3
        obtain ⟨hr1, hwr2⟩ := hwr3
        rw [RingTheory.Sequence.isWeaklyRegular_cons_iff] at hwr2
        obtain ⟨hr2, _⟩ := hwr2
        have hwr : IsWeaklyRegular (Localization.AtPrime Q) [r0, r1, r2] := by
          rw [RingTheory.Sequence.isWeaklyRegular_cons_iff]
          refine ⟨hr0, ?_⟩
          rw [RingTheory.Sequence.isWeaklyRegular_cons_iff]
          refine ⟨hr1, ?_⟩
          rw [RingTheory.Sequence.isWeaklyRegular_cons_iff]
          exact ⟨hr2, by simp [RingTheory.Sequence.IsWeaklyRegular]⟩
        refine ⟨hwr, ?_⟩
        intro htop
        rw [Ideal.smul_eq_mul, Ideal.mul_top] at htop
        have hle : Ideal.ofList [r0, r1, r2] ≤ maximalIdeal (Localization.AtPrime Q) :=
          Ideal.span_le.mpr fun z hz => hmem4 z (by simp only [List.mem_cons, Set.mem_ofPred_eq] at hz ⊢; tauto)
        exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top (top_le_iff.mp (htop ▸ hle))
  -- Build the localization map `φ : R →+* Localization.AtPrime Q` (since `C.primeCompl ≤ Q.primeCompl`)
  let φ : R →+* Localization.AtPrime Q :=
    IsLocalization.lift (M := C.primeCompl) (g := algebraMap GeoJets5Alg (Localization.AtPrime Q))
      (fun s => IsLocalization.map_units (Localization.AtPrime Q) (⟨s.1, fun h => s.2 (hQle h)⟩ : Q.primeCompl))
  have hφ_comp (x : GeoJets5Alg) : φ (algebraMap GeoJets5Alg R x) =
      algebraMap GeoJets5Alg (Localization.AtPrime Q) x :=
    IsLocalization.lift_eq _ x
  let _ : Algebra R (Localization.AtPrime Q) := φ.toAlgebra
  have hφ_alg : algebraMap R (Localization.AtPrime Q) = φ := rfl
  have hlocRP : IsLocalization.AtPrime (Localization.AtPrime Q) P := by
    change IsLocalization P.primeCompl (Localization.AtPrime Q)
    rw [isLocalization_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨x, hx⟩
      obtain ⟨⟨u, s⟩, hus⟩ := IsLocalization.surj C.primeCompl x
      dsimp only at hus
      have hu : u ∉ Q := by
        intro huQ
        apply hx
        have hxs : x * algebraMap GeoJets5Alg R s.1 ∈ P := by
          rw [hus]; exact hQP_map ▸ Ideal.mem_map_of_mem _ huQ
        rcases hPprime.mem_or_mem hxs with hxP | hsP
        · exact hxP
        · exact absurd (Ideal.eq_top_of_isUnit_mem P hsP (IsLocalization.map_units R s)) hPprime.ne_top
      have hmul : φ x * algebraMap GeoJets5Alg (Localization.AtPrime Q) s.1 =
          algebraMap GeoJets5Alg (Localization.AtPrime Q) u := by
        have h1 := congrArg φ hus
        rw [map_mul, hφ_comp, hφ_comp] at h1
        exact h1
      have huQ : IsUnit (algebraMap GeoJets5Alg (Localization.AtPrime Q) u) :=
        IsLocalization.map_units (Localization.AtPrime Q) (⟨u, hu⟩ : Q.primeCompl)
      exact isUnit_of_mul_isUnit_left (hmul.symm ▸ huQ)
    · intro w
      obtain ⟨⟨u, t⟩, hut⟩ := IsLocalization.surj Q.primeCompl w
      dsimp only at hut
      refine ⟨⟨algebraMap GeoJets5Alg R u, ⟨algebraMap GeoJets5Alg R t.1, fun ht => t.2 ht⟩⟩, ?_⟩
      change w * φ (algebraMap GeoJets5Alg R t.1) = φ (algebraMap GeoJets5Alg R u)
      rw [hφ_comp, hφ_comp]
      exact hut
    · intro x₁ x₂ hx
      rw [hφ_alg] at hx
      obtain ⟨⟨u₁, s₁⟩, h₁⟩ := IsLocalization.surj C.primeCompl x₁
      obtain ⟨⟨u₂, s₂⟩, h₂⟩ := IsLocalization.surj C.primeCompl x₂
      dsimp only at h₁ h₂
      have heq : algebraMap GeoJets5Alg (Localization.AtPrime Q) (u₁ * s₂.1) =
          algebraMap GeoJets5Alg (Localization.AtPrime Q) (u₂ * s₁.1) := by
        have hx1 : φ x₁ * algebraMap GeoJets5Alg (Localization.AtPrime Q) s₁.1 =
            algebraMap GeoJets5Alg (Localization.AtPrime Q) u₁ := by
          have := congrArg φ h₁; rw [map_mul, hφ_comp, hφ_comp] at this; exact this
        have hx2 : φ x₂ * algebraMap GeoJets5Alg (Localization.AtPrime Q) s₂.1 =
            algebraMap GeoJets5Alg (Localization.AtPrime Q) u₂ := by
          have := congrArg φ h₂; rw [map_mul, hφ_comp, hφ_comp] at this; exact this
        rw [map_mul, map_mul, ← hx1, ← hx2, hx]; ring
      obtain ⟨⟨c, hc⟩, hc_eq⟩ := IsLocalization.exists_of_eq (M := Q.primeCompl) heq
      refine ⟨⟨algebraMap GeoJets5Alg R c, fun h => hc h⟩, ?_⟩
      have hsc : algebraMap GeoJets5Alg R c * (x₁ * algebraMap GeoJets5Alg R s₁.1) *
          algebraMap GeoJets5Alg R s₂.1 =
          algebraMap GeoJets5Alg R c * (x₂ * algebraMap GeoJets5Alg R s₂.1) *
          algebraMap GeoJets5Alg R s₁.1 := by
        rw [h₁, h₂, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
        exact congrArg (algebraMap GeoJets5Alg R) (by simpa [mul_assoc, mul_left_comm, mul_comm] using hc_eq)
      have hu1 := IsLocalization.map_units R s₁
      have hu2 := IsLocalization.map_units R s₂
      exact (hu1.mul hu2).mul_left_cancel (by linear_combination hsc)
  -- `φ` is flat, so `φ a` is regular on `Localization.AtPrime Q` and `φ b` is regular on `QuotSMulTop (φ a) _`!
  have hfa : IsSMulRegular (Localization.AtPrime Q) (φ a) :=
    (IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (by
      intro h0
      have ha0 : a ≠ 0 := fun hz => by
        have h10 : (1 : R) = 0 := ha (by
          change a • (1 : R) = a • (0 : R)
          rw [hz]; simp)
        exact one_ne_zero h10
      exact ha0 (IsLocalization.injective (M := P.primeCompl) (Localization.AtPrime Q)
        (fun _ hs => mem_nonZeroDivisors_of_ne_zero fun h => hs (h ▸ P.zero_mem))
        (h0.trans (map_zero φ).symm)))).isSMulRegular
  have hfb : IsSMulRegular (QuotSMulTop (φ a) (Localization.AtPrime Q)) (φ b) := by
    have hpa : a • (⊤ : Submodule R R) = (span {a} : Ideal R) := by
      rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top]
    have hpb : φ a • (⊤ : Submodule (Localization.AtPrime Q) (Localization.AtPrime Q)) =
        (span {φ a} : Ideal (Localization.AtPrime Q)) := by
      rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top]
    have hb_quot : ∀ x : R, b * x ∈ span ({a} : Set R) → x ∈ span ({a} : Set R) :=
      (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mp
        (((Submodule.quotEquivOfEq _ _ hpa).isSMulRegular_congr b).mp hb)
    apply ((Submodule.quotEquivOfEq _ _ hpb).isSMulRegular_congr (φ b)).mpr
    rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
    intro y hy
    obtain ⟨⟨u, s⟩, hus⟩ := IsLocalization.surj P.primeCompl y
    dsimp only at hus
    rw [hφ_alg] at hus
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hy
    obtain ⟨⟨v, t⟩, hvt⟩ := IsLocalization.surj P.primeCompl w
    dsimp only at hvt
    rw [hφ_alg] at hvt
    have hmul : φ (b * u * t.1) = φ (a * v * s.1) := by
      rw [map_mul, map_mul, map_mul, map_mul, ← hus, ← hvt]
      calc φ b * (y * φ s.1) * φ t.1 = (φ b • y) * φ s.1 * φ t.1 := by rw [smul_eq_mul]; ring
        _ = (φ a * w) * φ s.1 * φ t.1 := by rw [hw]
        _ = φ a * (w * φ t.1) * φ s.1 := by ring
    obtain ⟨⟨c, hc⟩, hceq⟩ := IsLocalization.exists_of_eq (M := P.primeCompl) hmul
    have hbc : b * (c * u * t.1) ∈ span ({a} : Set R) :=
      Ideal.mem_span_singleton.mpr ⟨c * v * s.1, by linear_combination hceq⟩
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (hb_quot _ hbc)
    have hunit_c : IsUnit (φ c) := IsLocalization.map_units _ (⟨c, hc⟩ : P.primeCompl)
    have hunit_s : IsUnit (φ s.1) := IsLocalization.map_units _ s
    have hunit_t : IsUnit (φ t.1) := IsLocalization.map_units _ t
    refine Ideal.mem_span_singleton.mpr ⟨φ q * ↑(hunit_c.mul (hunit_s.mul hunit_t)).unit⁻¹, ?_⟩
    have heq2 : φ c * (y * φ s.1) * φ t.1 = φ a * φ q := by
      rw [hus, ← map_mul, ← map_mul, ← map_mul]
      exact congrArg φ hq
    have hunit_all := hunit_c.mul (hunit_s.mul hunit_t)
    apply hunit_all.mul_right_cancel
    calc y * (φ c * (φ s.1 * φ t.1)) = φ c * (y * φ s.1) * φ t.1 := by ring
      _ = φ a * φ q := heq2
      _ = φ a * (φ q * ↑hunit_all.unit⁻¹) * (φ c * (φ s.1 * φ t.1)) := by
          rw [mul_assoc, mul_assoc, hunit_all.val_inv_mul, mul_one]
  -- By `regular_on_pair_quotient` in `Localization.AtPrime Q`, there is `r ∈ maximalIdeal (Localization.AtPrime Q)` regular on `Q-loc / (φ a, φ b)`!
  obtain ⟨rs, hlen, hmem, hreg⟩ := hreg3_Q
  obtain ⟨r, hr, hreg_r⟩ := K1_13_7_4_2_1.regular_on_pair_quotient hfa hfb rs hlen hmem hreg
  -- On the other hand, since `P ∈ associatedPrimes R (R ⧸ span {a, b})`, `P = ann(x)` for some `x ∈ R ⧸ span {a, b}`!
  obtain ⟨_, x0, hx0⟩ := isAssociatedPrime_iff.mp hPass
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective x0
  -- Write `r = φ r₀ / φ s₀` with `r₀ ∈ P`!
  obtain ⟨⟨r₀, s₀⟩, hr₀⟩ := IsLocalization.surj P.primeCompl r
  dsimp only at hr₀
  rw [hφ_alg] at hr₀
  have hr₀P : r₀ ∈ P := by
    have hmem' : φ r₀ ∈ maximalIdeal (Localization.AtPrime Q) := by
      rw [← hr₀]; exact Ideal.mul_mem_right _ _ hr
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime Q) P r₀).mp hmem'
  -- Since `r₀ ∈ P = colon ⊥ {mk u}`, `r₀ * u ∈ span {a, b}`!
  have hr₀u : r₀ * u ∈ span ({a, b} : Set R) := by
    have : r₀ • (Ideal.Quotient.mk (span ({a, b} : Set R)) u) = 0 := by
      have hmem : r₀ ∈ Submodule.colon (⊥ : Submodule R (R ⧸ span ({a, b} : Set R)))
          {Ideal.Quotient.mk (span ({a, b} : Set R)) u} := hx0 ▸ hr₀P
      exact (Submodule.mem_colon_singleton.mp hmem)
    change Ideal.Quotient.mk (span ({a, b} : Set R)) (r₀ * u) = 0 at this
    exact Ideal.Quotient.eq_zero_iff_mem.mp this
  -- Map to `Localization.AtPrime Q`: `r * (φ s₀ * φ u) = φ (r₀ * u) ∈ span {φ a, φ b}`!
  have hruQ : r * (φ s₀.1 * φ u) ∈ span ({φ a, φ b} : Set (Localization.AtPrime Q)) := by
    have h1 : r * (φ s₀.1 * φ u) = φ (r₀ * u) := by
      rw [map_mul, ← mul_assoc, hr₀]
    rw [h1]
    have hsub : (span ({a, b} : Set R)).map φ = span ({φ a, φ b} : Set (Localization.AtPrime Q)) := by
      rw [Ideal.map_span, Set.image_pair]
    rw [← hsub]
    exact Ideal.mem_map_of_mem φ hr₀u
  -- Since `r` is regular on `Localization.AtPrime Q ⧸ span {φ a, φ b}`, `φ s₀ * φ u ∈ span {φ a, φ b}`!
  have hsuQ : φ s₀.1 * φ u ∈ span ({φ a, φ b} : Set (Localization.AtPrime Q)) :=
    mem_of_isSMulRegular_quotient_of_smul_mem hreg_r hruQ
  -- Hence `φ u ∈ span {φ a, φ b} = (span {a, b}).map φ`!
  have huQ : φ u ∈ (span ({a, b} : Set R)).map φ := by
    rw [Ideal.map_span, Set.image_pair]
    have hu_s : IsUnit (φ s₀.1) := IsLocalization.map_units (Localization.AtPrime Q) s₀
    have h2 := Ideal.mul_mem_left _ (↑hu_s.unit⁻¹ : Localization.AtPrime Q) hsuQ
    rw [← mul_assoc, hu_s.val_inv_mul, one_mul] at h2
    exact h2
  -- By `IsLocalization.mem_map_algebraMap_iff`, `∃ c ∈ P.primeCompl, c * u ∈ span {a, b}`!
  obtain ⟨⟨z, c⟩, hcz⟩ := (IsLocalization.mem_map_algebraMap_iff P.primeCompl (Localization.AtPrime Q)).mp huQ
  dsimp only at hcz
  rw [hφ_alg] at hcz
  have heq : φ (c.1 * u) = φ z.1 := by
    rw [map_mul, mul_comm (φ c.1), hcz]
  obtain ⟨⟨d, hd⟩, hdeq⟩ := IsLocalization.exists_of_eq (M := P.primeCompl) heq
  have hdc_mem : d * c.1 ∈ P := by
    rw [SetLike.ext_iff.mp hx0, Submodule.mem_colon_singleton]
    change Ideal.Quotient.mk (span ({a, b} : Set R)) (d * c.1 * u) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, mul_assoc, hdeq]
    exact Ideal.mul_mem_left _ d z.2
  exact (P.primeCompl.mul_mem hd c.2) hdc_mem

/-- Exact dimension-height relation in `GeoJets5Alg = MvPolynomial (Fin 5) GeoField`:
    `(affineHilbertPolynomial P).natDegree + P.height.toNat = 5` for every prime ideal `P`. -/
theorem prime_natDegree_add_height_eq_five :
    ∀ (d : ℕ) (P : Ideal GeoJets5Alg) [P.IsPrime], P.height = d →
      (MvPolynomial.affineHilbertPolynomial P).natDegree + d = 5
  | 0, P, hP, hht => by
    have hPbot : P = ⊥ := Ideal.height_eq_zero_iff_eq_bot.mp hht
    rw [hPbot, MvPolynomial.natDegree_affineHilbertPolynomial_bot, Nat.card_fin]
  | d + 1, P, hP, hht => by
    obtain ⟨s, hs_last, hs_len⟩ := Ideal.exists_ltSeries_length_eq_height P
    have hlen : s.length = d + 1 := ENat.natCast_inj.mp (hs_len.trans hht)
    let Q : Ideal GeoJets5Alg := (s.eraseLast).last.asIdeal
    have hQprime : Q.IsPrime := (s.eraseLast).last.isPrime
    have hQltP : Q < P := by
      have hne : s.length ≠ 0 := by omega
      have hlast : s.last = ⟨P, hP⟩ := hs_last
      have hlt : (s.eraseLast).last < s.last := by
        change s ⟨s.length - 1, by omega⟩ < s ⟨s.length, Nat.lt_succ_self _⟩
        exact s.strictMono (by exact Fin.mk_lt_mk.mpr (by omega))
      rw [hlast] at hlt
      exact hlt
    have hQht_ge : (d : ℕ∞) ≤ Q.height := by
      have hord : Q.height = Order.height (⟨Q, hQprime⟩ : PrimeSpectrum GeoJets5Alg) :=
        PrimeSpectrum.height_eq_orderHeight ⟨Q, hQprime⟩
      rw [hord]
      have hlen' : (s.eraseLast).length = d := by
        simp [RelSeries.eraseLast_length, hlen]
      rw [← hlen']
      exact Order.length_le_height (p := s.eraseLast) (x := (s.eraseLast).last) le_rfl
    have hQht_le : Q.height ≤ d := by
      have hadd := Ideal.height_add_one_le_of_lt_of_isPrime hQltP
      rw [hht] at hadd
      have hne : Q.height ≠ ⊤ := fun ht => by
        rw [ht] at hadd; exact absurd hadd (by simp)
      rw [← ENat.natCast_toNat hne] at hadd ⊢
      have hnat : Q.height.toNat + 1 ≤ d + 1 := ENat.natCast_le_natCast.mp (by exact_mod_cast hadd)
      exact_mod_cast (by omega : Q.height.toNat ≤ d)
    have hQht : Q.height = d := le_antisymm hQht_le hQht_ge
    obtain ⟨g, hgP, hgQ⟩ := IsConcreteLE.exists_of_lt hQltP
    obtain ⟨E, hE, hEP⟩ := Ideal.exists_minimalPrimes_le
      (sup_le hQltP.le ((Ideal.span_singleton_le_iff_mem P).mpr hgP))
    have : E.IsPrime := hE.1.1
    have hQltE : Q < E := lt_of_le_of_ne (le_sup_left.trans hE.1.2) fun heq =>
      hgQ (heq ▸ hE.1.2 (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton g))))
    have hEht := Ideal.height_add_one_le_of_lt_of_isPrime hQltE
    rw [hQht] at hEht
    have hEP_eq : E = P := Ideal.eq_of_le_of_height_le E hEP (by rw [hht]; exact_mod_cast hEht)
    have hdrop := MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one hgQ (hEP_eq ▸ hE)
    have hIH := prime_natDegree_add_height_eq_five d Q hQht
    omega

/-- Helper: every prime ideal of `GeoJets5Alg` has finite height (`≤ 5`). -/
theorem prime_height_ne_top_5D (P : Ideal GeoJets5Alg) [P.IsPrime] : P.height ≠ ⊤ := by
  have hord : P.height = Order.height (⟨P, inferInstance⟩ : PrimeSpectrum GeoJets5Alg) :=
    PrimeSpectrum.height_eq_orderHeight ⟨P, inferInstance⟩
  have hle : (P.height : WithBot ℕ∞) ≤ ringKrullDim GeoJets5Alg := by
    rw [hord]; exact Order.height_le_krullDim (a := (⟨P, inferInstance⟩ : PrimeSpectrum GeoJets5Alg))
  have hdim : ringKrullDim GeoJets5Alg = ((5 : ℕ) : WithBot ℕ∞) := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite]; simp
  rw [hdim] at hle
  intro ht
  rw [ht] at hle
  exact ENat.top_ne_natCast 5 (le_antisymm (WithBot.coe_le_coe.mp hle) le_top)

/-- Convenient wrapper for `prime_natDegree_add_height_eq_five`. -/
theorem prime_natDegree_add_height_toNat_eq_five (P : Ideal GeoJets5Alg) [P.IsPrime] :
    (MvPolynomial.affineHilbertPolynomial P).natDegree + P.height.toNat = 5 :=
  prime_natDegree_add_height_eq_five P.height.toNat P (ENat.natCast_toNat (prime_height_ne_top_5D P)).symm

/-- Quad-cancellation in `R = Localization.AtPrime C` for any height-4 prime `C` in `GeoJets5Alg`. -/
theorem cancel_quad_5D {C : Ideal GeoJets5Alg} (hC : C.IsPrime) (hCht : C.height = 4)
    {a b c d x : Localization.AtPrime C}
    (hrad : (span ({a, b, c, d} : Set (Localization.AtPrime C))).radical =
      maximalIdeal (Localization.AtPrime C))
    (hx : d * x ∈ span ({a, b, c} : Set (Localization.AtPrime C))) :
    x ∈ span ({a, b, c} : Set (Localization.AtPrime C)) := by
  classical
  let R := Localization.AtPrime C
  have hh : (maximalIdeal R).height = 4 := by
    apply WithBot.coe_inj.mp
    rw [IsLocalRing.maximalIdeal_height_eq_ringKrullDim,
      IsLocalization.AtPrime.ringKrullDim_eq_height C R, hCht]
  have hcard_cd : (({c, d} : Finset R).card : ℕ∞) + 1 < (maximalIdeal R).height := by
    rw [hh]
    have hle2 : ({c, d} : Finset R).card ≤ 2 := Finset.card_le_two
    have hle3 : (({c, d} : Finset R).card + 1 : ℕ) < 4 := by omega
    exact_mod_cast hle3
  have hrad_pair : (span (insert a (insert b (({c, d} : Finset R) : Set R)))).radical = maximalIdeal R := by
    have hset : insert a (insert b (({c, d} : Finset R) : Set R)) = ({a, b, c, d} : Set R) := by simp
    rw [hset]
    exact hrad
  obtain ⟨ha, hb⟩ := parameter_pair' (a := a) (b := b) ({c, d} : Finset R) hrad_pair hcard_cd
  -- Show `c` is regular on `R / (a, b)`: if not, `c ∈ P` for some `P ∈ associatedPrimes R (R / (a, b))`!
  have hc_quot : IsSMulRegular (R ⧸ span ({a, b} : Set R)) c := by
    by_contra hnot
    have hmem_un : c ∈ ⋃ P ∈ associatedPrimes R (R ⧸ span ({a, b} : Set R)), (P : Set R) := by
      rw [biUnion_associatedPrimes_eq_compl_regular R (R ⧸ span ({a, b} : Set R))]
      exact hnot
    simp only [Set.mem_iUnion, SetLike.mem_coe] at hmem_un
    obtain ⟨P, hPass, hcP⟩ := hmem_un
    have hPprime : P.IsPrime := hPass.1
    have hPht2 : P.height ≤ 2 := unmixed_pair_atPrime hC hCht ha hb hPass
    obtain ⟨_, x0, hx0⟩ := isAssociatedPrime_iff.mp hPass
    have hab_le_P : span ({a, b} : Set R) ≤ P := by
      intro z hz
      rw [hx0, Submodule.mem_colon_singleton]
      obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective x0
      change Ideal.Quotient.mk (span ({a, b} : Set R)) (z * u) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right u _ hz)
    have hrad_Pd : (P ⊔ span ({d} : Set R)).radical = maximalIdeal R := by
      apply le_antisymm
      · exact (IsLocalRing.maximalIdeal.isMaximal R).isPrime.radical_le_iff.mpr
          (sup_le (IsLocalRing.le_maximalIdeal hPprime.ne_top)
            ((Ideal.span_singleton_le_iff_mem _).mpr (hrad ▸ Ideal.le_radical (subset_span (by simp)))))
      · rw [← hrad]
        apply Ideal.radical_mono
        apply Ideal.span_le.mpr
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact Ideal.mem_sup_left (hab_le_P (subset_span (by simp)))
        · exact Ideal.mem_sup_left (hab_le_P (subset_span (by simp)))
        · exact Ideal.mem_sup_left hcP
        · exact Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton z))
    let Q : Ideal GeoJets5Alg := P.comap (algebraMap GeoJets5Alg R)
    have hQprime : Q.IsPrime := hPprime.comap _
    have hQleC : Q ≤ C := fun g hg => by
      by_contra hgC
      exact hPprime.ne_top (Ideal.eq_top_of_isUnit_mem P hg
        (IsLocalization.map_units R (⟨g, hgC⟩ : C.primeCompl)))
    have hQP : Q.map (algebraMap GeoJets5Alg R) = P := map_comap_loc C.primeCompl R P
    have hQht : Q.height ≤ 2 := by
      have heq : Q.height = P.height := by
        rw [← hQP]
        exact (IsLocalization.height_map_of_disjoint C.primeCompl Q
          (Set.disjoint_left.mpr fun s hs hsQ => hs (hQleC hsQ))).symm
      exact heq ▸ hPht2
    -- Write `d = d_num / s_d` in `R = Localization.AtPrime C`; then `C ∈ (Q ⊔ span {d_num}).minimalPrimes`!
    obtain ⟨⟨d_num, s_d⟩, hds⟩ := IsLocalization.surj C.primeCompl d
    dsimp only at hds
    have hd_not_Q : d_num ∉ Q := by
      intro hdQ
      have hdP : d ∈ P := by
        have hmul : d * algebraMap GeoJets5Alg R s_d.1 ∈ P := by
          rw [hds]; exact hQP ▸ Ideal.mem_map_of_mem _ hdQ
        rcases hPprime.mem_or_mem hmul with h1 | h2
        · exact h1
        · exact absurd (Ideal.eq_top_of_isUnit_mem P h2 (IsLocalization.map_units R s_d)) hPprime.ne_top
      have hPmax : P = maximalIdeal R := by
        rw [← hrad_Pd, sup_eq_left.mpr ((Ideal.span_singleton_le_iff_mem P).mpr hdP)]
        exact hPprime.radical.symm
      rw [hPmax, hh] at hPht2
      exact absurd hPht2 (by decide)
    have hCminQd : C ∈ (Q ⊔ Ideal.span ({d_num} : Set GeoJets5Alg)).minimalPrimes := by
      have hd_in_C : d_num ∈ C := by
        have hd_m : d ∈ maximalIdeal R := hrad ▸ Ideal.le_radical (subset_span (by simp))
        have hmul : algebraMap GeoJets5Alg R d_num ∈ maximalIdeal R := by
          rw [← hds]; exact Ideal.mul_mem_right _ _ hd_m
        exact (IsLocalization.AtPrime.to_map_mem_maximal_iff R C d_num).mp hmul
      refine ⟨⟨hC, sup_le hQleC ((Ideal.span_singleton_le_iff_mem C).mpr hd_in_C)⟩, fun W hW hWC => ?_⟩
      have hWmap_p : (W.map (algebraMap GeoJets5Alg R)).IsPrime :=
        IsLocalization.isPrime_of_isPrime_disjoint C.primeCompl R W hW.1
          (Set.disjoint_left.mpr fun s hs hsW => hs (hWC hsW))
      have hPd_le_W : P ⊔ span ({d} : Set R) ≤ W.map (algebraMap GeoJets5Alg R) := by
        refine sup_le (hQP ▸ Ideal.map_mono (le_sup_left.trans hW.2)) ?_
        rw [Ideal.span_singleton_le_iff_mem]
        have hmul : d * algebraMap GeoJets5Alg R s_d.1 ∈ W.map (algebraMap GeoJets5Alg R) := by
          rw [hds]; exact Ideal.mem_map_of_mem _ (hW.2 (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton d_num))))
        have hu := IsLocalization.map_units R s_d
        have h2 := Ideal.mul_mem_right (↑hu.unit⁻¹ : R) _ hmul
        rwa [mul_assoc, hu.mul_val_inv, mul_one] at h2
      have hm_le_W : maximalIdeal R ≤ W.map (algebraMap GeoJets5Alg R) := by
        rw [← hrad_Pd]; exact hWmap_p.radical_le_iff.mpr hPd_le_W
      have hWcom := comap_map_of_isPrime_disjoint_loc C.primeCompl R hW.1
        (Set.disjoint_left.mpr fun s hs hsW => hs (hWC hsW))
      have hCleW : C ≤ W := by
        rw [← comap_maximalIdeal_atPrime C, ← hWcom]
        exact Ideal.comap_mono hm_le_W
      exact hCleW
    have hdrop := MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one hd_not_Q hCminQd
    have hQdim := prime_natDegree_add_height_toNat_eq_five Q
    have hCdim := prime_natDegree_add_height_toNat_eq_five C
    have hQht_nat : Q.height.toNat ≤ 2 := by
      have hne : Q.height ≠ ⊤ := fun ht => absurd (ht ▸ hQht) (by decide)
      exact ENat.natCast_le_natCast.mp (ENat.natCast_toNat hne ▸ hQht)
    have h4 : (4 : ℕ∞).toNat = 4 := rfl
    rw [hCht, h4] at hCdim
    omega
  -- Convert `hc_quot` to `IsSMulRegular (QuotSMulTop b (QuotSMulTop a R)) c`!
  have e2 : (R ⧸ span ({a, b} : Set R)) ≃ₗ[R] QuotSMulTop b (QuotSMulTop a R) := by
    have hfirst : (Ideal.ofList [a, b] • (⊤ : Submodule R R)) = span ({a, b} : Set R) := by
      rw [Ideal.smul_eq_mul, Ideal.mul_top, Ideal.ofList_cons, Ideal.ofList_singleton, Ideal.span_insert]
    have hsecond : (Ideal.ofList [b] • (⊤ : Submodule R (QuotSMulTop a R))) = b • ⊤ := by
      rw [Ideal.ofList_singleton, Submodule.ideal_span_singleton_smul]
    have e' := Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner R a [b]
    rwa [hfirst, hsecond] at e'
  have hc : IsSMulRegular (QuotSMulTop b (QuotSMulTop a R)) c :=
    (e2.isSMulRegular_congr c).mp hc_quot
  -- Now get regular sequence of length 4 in `R = Localization.AtPrime C` and apply `regular_on_triple_quotient`!
  obtain ⟨rs, hlen, hmem, hreg⟩ :=
    exists_regular_seq_atPrime_mvPoly 1 5 K1_13_6.GeoField C (by rw [hCht]; decide)
  have hlen4 : rs.length = 4 := by rw [hlen, hCht]; rfl
  obtain ⟨r, hr, hregular⟩ := regular_on_triple_quotient ha hb hc rs hlen4 hmem hreg
  have hrad' : (span (insert d ({a, b, c} : Set R))).radical = maximalIdeal R := by
    have hset : insert d ({a, b, c} : Set R) = {a, b, c, d} := by
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hset]; exact hrad
  have hr' : r ∈ (span (insert d ({a, b, c} : Set R))).radical := hrad'.symm ▸ hr
  obtain ⟨k, hk⟩ := Ideal.mem_radical_iff.mp hr'
  rw [Ideal.span_insert] at hk
  obtain ⟨v, hv, w, hw, hsum⟩ := Submodule.mem_sup.mp hk
  obtain ⟨t, rfl⟩ := mem_span_singleton.mp hv
  apply mem_of_isSMulRegular_quotient_of_smul_mem (hregular.pow k)
  change r ^ k * x ∈ span ({a, b, c} : Set R)
  rw [← hsum, add_mul, mul_comm d t, mul_assoc]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hx) (Ideal.mul_mem_right _ _ hw)

private theorem remaining_zero' {R : Type*} [CommRing R] {n : ℕ} (g : Fin (n + 1) → R) :
    remainingIdeal g 0 = span (Set.range (Fin.tail g)) := by
  unfold remainingIdeal
  congr 1; ext z; simp [Set.mem_image, Set.mem_range, Fin.exists_fin_succ, Fin.tail]

private theorem reindex_remaining' {R ι : Type*} [CommRing R] (f : ι → R)
    (e : ι ≃ ι) (j : ι) : remainingIdeal (f ∘ e) j = remainingIdeal f (e j) := by
  unfold remainingIdeal
  congr 1; ext x
  constructor
  · rintro ⟨k, hk, rfl⟩; exact ⟨e k, fun he => hk (e.injective he), rfl⟩
  · rintro ⟨k, hk, rfl⟩; obtain ⟨l, rfl⟩ := e.surjective k
    exact ⟨l, fun he => hk (congrArg e he), rfl⟩

private theorem indexed_cancel' {R : Type*} [CommRing R] [IsLocalRing R] {n : ℕ}
    (h : ∀ (g : Fin (n + 1) → R), (span (Set.range g)).radical = maximalIdeal R →
      ∀ x, g 0 * x ∈ remainingIdeal g 0 → x ∈ remainingIdeal g 0)
    (f : Fin (n + 1) → R) (hf : (span (Set.range f)).radical = maximalIdeal R)
    (i : Fin (n + 1)) (x : R) (hx : f i * x ∈ remainingIdeal f i) :
    x ∈ remainingIdeal f i := by
  classical
  let e := Equiv.swap (0 : Fin (n + 1)) i
  have he : e 0 = i := Equiv.swap_apply_left _ _
  have hrem : remainingIdeal (f ∘ e) 0 = remainingIdeal f i := by rw [reindex_remaining', he]
  rw [← hrem] at hx ⊢
  exact h (f ∘ e) (by rw [EquivLike.range_comp]; exact hf) x (by simpa only [Function.comp_apply, he] using hx)

/-- **4-Generator Complete-Intersection Local Length Lower Bound in `GeoJets5Alg`:**
    For any height-4 minimal prime `C` of `Ideal.span (Set.range F)` (`F : Fin 4 → GeoJets5Alg`),
    if `F i ∈ m_C ^ (a i)` (`a i > 0`), then `∏ i, a i ≤ cycleLength (Ideal.span (Set.range F)) C`. -/
theorem local_length_4_5D {C : Ideal GeoJets5Alg} (hC : C.IsPrime) (hCht : C.height = 4)
    (F : Fin 4 → GeoJets5Alg) (a : Fin 4 → ℕ)
    (hmin : C ∈ (Ideal.span (Set.range F)).minimalPrimes)
    (ha : ∀ i, 0 < a i)
    (hv : ∀ i, algebraMap GeoJets5Alg (Localization.AtPrime C) (F i) ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime C) ^ (a i)) :
    ((∏ i, a i : ℕ) : ℕ∞) ≤ Koala6978.Jet4.AlgGeo.cycleLength (Ideal.span (Set.range F)) C := by
  classical
  let R := Localization.AtPrime C
  let m := maximalIdeal R
  let f : Fin 4 → R := fun i => algebraMap GeoJets5Alg R (F i)
  let I := Ideal.span (Set.range f)
  have hmap : (Ideal.span (Set.range F)).map (algebraMap GeoJets5Alg R) = I := by
    rw [Ideal.map_span, ← Set.range_comp]; rfl
  have hrad : I.radical = m := by
    rw [← hmap, IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes R C _ hmin]
    exact Localization.AtPrime.map_eq_maximalIdeal
  have hcancel (e : Fin 4 → ℕ) (he : ∀ j, 0 < e j) (i : Fin 4) (y : R)
      (hy : f i * y ∈ remainingIdeal (fun j => f j ^ e j) i) :
      y ∈ remainingIdeal (fun j => f j ^ e j) i := by
    let d (j : Fin 4) : ℕ := if j = i then 1 else e j
    let g (j : Fin 4) : R := f j ^ d j
    have hd (j : Fin 4) : 0 < d j := by by_cases hj : j = i <;> simp [d, hj, he j]
    have hg : (Ideal.span (Set.range g)).radical = m := (radical_span_powers f d hd).trans hrad
    have hgi : g i = f i := by simp [g, d]
    have hremain : remainingIdeal g i = remainingIdeal (fun j => f j ^ e j) i := by
      unfold remainingIdeal; congr 1
      exact Set.image_congr fun j hj => by simp [g, d, show j ≠ i from hj]
    rw [← hremain] at hy ⊢
    refine indexed_cancel' (n := 3) (fun g' hg' z hz => ?_) g hg i y (by simpa only [hgi] using hy)
    rw [remaining_zero'] at hz ⊢
    have hset3 : Set.range (Fin.tail g') = ({g' 1, g' 2, g' 3} : Set R) := by
      ext w
      constructor
      · rintro ⟨j, rfl⟩; fin_cases j <;> simp [Fin.tail]
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
    have hset4 : Set.range g' = ({g' 1, g' 2, g' 3, g' 0} : Set R) := by
      ext w
      constructor
      · rintro ⟨j, rfl⟩; fin_cases j <;> simp
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
        · exact ⟨0, rfl⟩
    rw [hset3] at hz ⊢
    rw [hset4] at hg'
    exact cancel_quad_5D hC hCht hg' hz
  let M := ∏ i, a i
  let b (i : Fin 4) := ∏ j ∈ Finset.univ.erase i, a j
  have hb (i : Fin 4) : 0 < b i := Finset.prod_pos fun j _ => ha j
  have hab (i : Fin 4) : b i * a i = M := Finset.prod_erase_mul Finset.univ a (Finset.mem_univ i)
  let g (i : Fin 4) := f i ^ b i
  have hcontain : Ideal.span (Set.range g) ≤ m ^ M := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change f i ^ b i ∈ m ^ M
    have hp := Ideal.pow_mem_pow (hv i) (b i)
    rw [← pow_mul, mul_comm (a i) (b i), hab i] at hp
    exact hp
  have hlength := colength_ge_of_growth_4 m g hcontain
    (fun t ht => length_maximalIdeal_pow_ge_5D hC hCht ht)
  have hscale := power_colength f b hb hcancel
  change (↑(M ^ 4) : ℕ∞) ≤ colength (Ideal.span (Set.range g)) at hlength
  rw [hscale] at hlength
  have hprod : (∏ i, b i) * M = M ^ 4 := by
    change (∏ i, b i) * (∏ i, a i) = M ^ 4
    rw [← Finset.prod_mul_distrib]
    simp only [hab, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hbprod : 0 < ∏ i, b i := Finset.prod_pos fun i _ => hb i
  have hb0 : (↑(∏ i, b i) : ℕ∞) ≠ 0 := by exact_mod_cast hbprod.ne'
  rw [← hprod, ENat.natCast_mul] at hlength
  have hbound := (ENat.mul_le_mul_left_iff hb0 (ENat.natCast_ne_top _)).mp hlength
  unfold Koala6978.Jet4.AlgGeo.cycleLength
  change (M : ℕ∞) ≤ colength ((Ideal.span (Set.range F)).map (algebraMap GeoJets5Alg R))
  rw [hmap]
  exact hbound

/-- **3-Generator Complete-Intersection Local Length Lower Bound in `GeoJets5Alg`:**
    Same for any height-3 minimal prime `S` of `Ideal.span (Set.range F)` (`F : Fin 3 → GeoJets5Alg`). -/
theorem local_length_3_5D {S : Ideal GeoJets5Alg} (hS : S.IsPrime) (hSht : S.height = 3)
    (F : Fin 3 → GeoJets5Alg) (a : Fin 3 → ℕ)
    (hmin : S ∈ (Ideal.span (Set.range F)).minimalPrimes)
    (ha : ∀ i, 0 < a i)
    (hv : ∀ i, algebraMap GeoJets5Alg (Localization.AtPrime S) (F i) ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime S) ^ (a i)) :
    ((∏ i, a i : ℕ) : ℕ∞) ≤ Koala6978.Jet4.AlgGeo.cycleLength (Ideal.span (Set.range F)) S := by
  classical
  let R := Localization.AtPrime S
  let m := maximalIdeal R
  let f : Fin 3 → R := fun i => algebraMap GeoJets5Alg R (F i)
  let I := Ideal.span (Set.range f)
  have hmap : (Ideal.span (Set.range F)).map (algebraMap GeoJets5Alg R) = I := by
    rw [Ideal.map_span, ← Set.range_comp]; rfl
  have hrad : I.radical = m := by
    rw [← hmap, IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes R S _ hmin]
    exact Localization.AtPrime.map_eq_maximalIdeal
  have hh : m.height = 3 := by
    apply WithBot.coe_inj.mp
    rw [IsLocalRing.maximalIdeal_height_eq_ringKrullDim,
      IsLocalization.AtPrime.ringKrullDim_eq_height S R, hSht]
  have href : ∃ rs : List R, rs.length = 3 ∧ (∀ z ∈ rs, z ∈ m) ∧ IsRegular R rs := by
    obtain ⟨rs, hlen, hmem, hreg⟩ :=
      exists_regular_seq_atPrime_mvPoly 2 5 K1_13_6.GeoField S (by rw [hSht]; decide)
    exact ⟨rs, by rw [hlen, hSht]; rfl, hmem, hreg⟩
  have hcancel (e : Fin 3 → ℕ) (he : ∀ j, 0 < e j) (i : Fin 3) (y : R)
      (hy : f i * y ∈ remainingIdeal (fun j => f j ^ e j) i) :
      y ∈ remainingIdeal (fun j => f j ^ e j) i := by
    let d (j : Fin 3) : ℕ := if j = i then 1 else e j
    let g (j : Fin 3) : R := f j ^ d j
    have hd (j : Fin 3) : 0 < d j := by by_cases hj : j = i <;> simp [d, hj, he j]
    have hg : (Ideal.span (Set.range g)).radical = m := (radical_span_powers f d hd).trans hrad
    have hgi : g i = f i := by simp [g, d]
    have hremain : remainingIdeal g i = remainingIdeal (fun j => f j ^ e j) i := by
      unfold remainingIdeal; congr 1
      exact Set.image_congr fun j hj => by simp [g, d, show j ≠ i from hj]
    rw [← hremain] at hy ⊢
    refine indexed_cancel' (n := 2) (fun g' hg' z hz => ?_) g hg i y (by simpa only [hgi] using hy)
    rw [remaining_zero'] at hz ⊢
    have hset2 : Set.range (Fin.tail g') = ({g' 1, g' 2} : Set R) := by
      ext w
      constructor
      · rintro ⟨j, rfl⟩; fin_cases j <;> simp [Fin.tail]
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    have hset3 : Set.range g' = ({g' 1, g' 2, g' 0} : Set R) := by
      ext w
      constructor
      · rintro ⟨j, rfl⟩; fin_cases j <;> simp
      · rintro (rfl | rfl | rfl)
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨0, rfl⟩
    rw [hset2] at hz ⊢
    rw [hset3] at hg'
    exact cancel_triple_gen hh hg' href hz
  let M := ∏ i, a i
  let b (i : Fin 3) := ∏ j ∈ Finset.univ.erase i, a j
  have hb (i : Fin 3) : 0 < b i := Finset.prod_pos fun j _ => ha j
  have hab (i : Fin 3) : b i * a i = M := Finset.prod_erase_mul Finset.univ a (Finset.mem_univ i)
  let g (i : Fin 3) := f i ^ b i
  have hcontain : Ideal.span (Set.range g) ≤ m ^ M := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change f i ^ b i ∈ m ^ M
    have hp := Ideal.pow_mem_pow (hv i) (b i)
    rw [← pow_mul, mul_comm (a i) (b i), hab i] at hp
    exact hp
  have hlength := colength_ge_of_growth (Or.inr rfl) m g hcontain
    (fun t ht => length_maximalIdeal_pow_ge_5D hS hSht ht)
  have hscale := power_colength f b hb hcancel
  change (↑(M ^ 3) : ℕ∞) ≤ colength (Ideal.span (Set.range g)) at hlength
  rw [hscale] at hlength
  have hprod : (∏ i, b i) * M = M ^ 3 := by
    change (∏ i, b i) * (∏ i, a i) = M ^ 3
    rw [← Finset.prod_mul_distrib]
    simp only [hab, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hbprod : 0 < ∏ i, b i := Finset.prod_pos fun i _ => hb i
  have hb0 : (↑(∏ i, b i) : ℕ∞) ≠ 0 := by exact_mod_cast hbprod.ne'
  rw [← hprod, ENat.natCast_mul] at hlength
  have hbound := (ENat.mul_le_mul_left_iff hb0 (ENat.natCast_ne_top _)).mp hlength
  unfold Koala6978.Jet4.AlgGeo.cycleLength
  change (M : ℕ∞) ≤ colength ((Ideal.span (Set.range F)).map (algebraMap GeoJets5Alg R))
  rw [hmap]
  exact hbound

end
end CancelAndLength

/-! ## Section 3: Filtered Multi-Step Bézout (`filterMinimalPrimes`, `hilbert_nzd_cut`, `exists_avoiding_alg5`) -/

section FilteredBezout5D

noncomputable section

open Ideal MvPolynomial Finset Filter
open K1_13_6
open Koala6978.Jet4 Koala6978.Jet4.AlgGeo
open scoped BigOperators Pointwise

/-- Prime avoidance for a `GeoField`-subspace `V` avoiding finitely many ideals `P ∈ bad`. -/
theorem exists_avoiding_alg5 (V : Submodule K1_13_6.GeoField GeoJets5Alg)
    (bad : Finset (Ideal GeoJets5Alg))
    (hw : ∀ P ∈ bad, ∃ Q ∈ V, Q ∉ P) :
    ∃ Q ∈ V, ∀ P ∈ bad, Q ∉ P := by
  let W (P : bad) : Submodule K1_13_6.GeoField V :=
    (P.1.restrictScalars K1_13_6.GeoField).comap V.subtype
  have hW (P : bad) : W P ≠ ⊤ := by
    obtain ⟨Q, hQV, hQP⟩ := hw P.1 P.2
    intro h
    apply hQP
    have : (⟨Q, hQV⟩ : V) ∈ W P := by rw [h]; trivial
    exact this
  obtain ⟨Q, hQ⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (ι := bad) (K := K1_13_6.GeoField) (M := V) W hW
  exact ⟨Q.1, Q.2, fun P hP => hQ ⟨P, hP⟩⟩

/-- Intersection of the `P`-primary components of `I` over a subset `good` of primes. -/
def filterMinimalPrimes (I : Ideal GeoJets5Alg) (good : Finset (Ideal GeoJets5Alg)) :
    Ideal GeoJets5Alg :=
  ⨅ P ∈ good, ⨅ (_ : P.IsPrime),
    (I.map (algebraMap GeoJets5Alg (Localization.AtPrime P))).comap
      (algebraMap GeoJets5Alg (Localization.AtPrime P))

theorem le_filterMinimalPrimes (I : Ideal GeoJets5Alg) (good : Finset (Ideal GeoJets5Alg)) :
    I ≤ filterMinimalPrimes I good := by
  intro x hx
  simp only [filterMinimalPrimes, Ideal.mem_iInf, Ideal.mem_comap]
  intro P _ _
  exact Ideal.mem_map_of_mem _ hx

/-- Any `Q` avoiding every `P ∈ good` is a non-zero-divisor modulo `filterMinimalPrimes I good`. -/
theorem colon_filterMinimalPrimes_eq_self {I : Ideal GeoJets5Alg}
    {good : Finset (Ideal GeoJets5Alg)} {Q : GeoJets5Alg}
    (havoid : ∀ P ∈ good, Q ∉ P) :
    (filterMinimalPrimes I good).colon {Q} = filterMinimalPrimes I good := by
  apply le_antisymm _ Ideal.le_colon
  intro x hx
  rw [Submodule.mem_colon_singleton] at hx
  simp only [filterMinimalPrimes, Ideal.mem_iInf, Ideal.mem_comap] at hx ⊢
  intro P hP hPprime
  have hQnot : Q ∉ P := havoid P hP
  have hQx := hx P hP hPprime
  rw [smul_eq_mul, map_mul] at hQx
  have hu : IsUnit (algebraMap GeoJets5Alg (Localization.AtPrime P) Q) :=
    IsLocalization.map_units (Localization.AtPrime P) (⟨Q, hQnot⟩ : P.primeCompl)
  have h2 := Ideal.mul_mem_right (↑hu.unit⁻¹ : Localization.AtPrime P) _ hQx
  rw [mul_assoc, hu.mul_val_inv, mul_one] at h2
  exact h2

/-- Monotonicity of `affineHilbertFunction` under `I ≤ J`. -/
theorem affineHilbertFunction_le_of_le' {I J : Ideal GeoJets5Alg} (hle : I ≤ J) (N : ℕ) :
    MvPolynomial.affineHilbertFunction J N ≤ MvPolynomial.affineHilbertFunction I N := by
  let q := Ideal.Quotient.factorₐ K1_13_6.GeoField hle
  let cut : MvPolynomial.quotientDegreeLE I N →ₗ[K1_13_6.GeoField]
      MvPolynomial.quotientDegreeLE J N :=
    (q.toLinearMap.domRestrict _).codRestrict _ fun y => by
      obtain ⟨p, hp, hpy⟩ := MvPolynomial.mem_quotientDegreeLE.mp y.property
      change q y.val ∈ _
      rw [← hpy]
      exact MvPolynomial.mk_mem_quotientDegreeLE hp
  have hsurj : Function.Surjective cut := by
    intro y
    obtain ⟨p, hp, hpy⟩ := MvPolynomial.mem_quotientDegreeLE.mp y.property
    exact ⟨⟨Ideal.Quotient.mk I p, MvPolynomial.mk_mem_quotientDegreeLE hp⟩, Subtype.ext hpy⟩
  have hr := LinearMap.finrank_range_le cut
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hr
  exact hr

/-- Monotonicity of leading coefficient of `affineHilbertPolynomial` under `I ≤ J`. -/
theorem hilbert_le_of_ideal_le {I J : Ideal GeoJets5Alg} (hle : I ≤ J) {d : ℕ}
    (hI : (MvPolynomial.affineHilbertPolynomial I).natDegree ≤ d) :
    (MvPolynomial.affineHilbertPolynomial J).natDegree ≤ d ∧
      (MvPolynomial.affineHilbertPolynomial J).coeff d ≤
        (MvPolynomial.affineHilbertPolynomial I).coeff d := by
  have hJ : (MvPolynomial.affineHilbertPolynomial J).natDegree ≤ d :=
    (MvPolynomial.natDegree_affineHilbertPolynomial_le_of_le hle).trans hI
  refine ⟨hJ, ?_⟩
  refine Polynomial.coeff_le_of_natDegree_le_of_eventually_eval_natCast_le hJ hI ?_
  filter_upwards [MvPolynomial.eventually_eval_affineHilbertPolynomial J,
    MvPolynomial.eventually_eval_affineHilbertPolynomial I] with N h1 h2
  rw [h1, h2]
  exact_mod_cast affineHilbertFunction_le_of_le' hle N

/-- Short-exact-sequence Hilbert function bound for any ideal `I` and polynomial `g`. -/
private theorem hilbert_step_any' (I : Ideal GeoJets5Alg) (g : GeoJets5Alg) (N : ℕ)
    (hN : g.totalDegree ≤ N) :
    MvPolynomial.affineHilbertFunction (I ⊔ Ideal.span {g}) N +
      MvPolynomial.affineHilbertFunction (I.colon {g}) (N - g.totalDegree) ≤
    MvPolynomial.affineHilbertFunction I N := by
  let J := I ⊔ Ideal.span {g}
  let A := I.colon {g}
  let q := Ideal.Quotient.factorₐ K1_13_6.GeoField (show I ≤ J from le_sup_left)
  let cut : MvPolynomial.quotientDegreeLE I N →ₗ[K1_13_6.GeoField]
      MvPolynomial.quotientDegreeLE J N :=
    (q.toLinearMap.domRestrict _).codRestrict _ fun y => by
      obtain ⟨p, hp, hpy⟩ := MvPolynomial.mem_quotientDegreeLE.mp y.property
      change q y.val ∈ _
      rw [← hpy]
      exact MvPolynomial.mk_mem_quotientDegreeLE hp
  have hcut : Function.Surjective cut := by
    intro y
    obtain ⟨p, hp, hpy⟩ := MvPolynomial.mem_quotientDegreeLE.mp y.property
    exact ⟨⟨Ideal.Quotient.mk I p, MvPolynomial.mk_mem_quotientDegreeLE hp⟩, Subtype.ext hpy⟩
  let mul := (K1_13_6_3_6.quotientMul I g).restrictScalars K1_13_6.GeoField
  let emb : MvPolynomial.quotientDegreeLE A (N - g.totalDegree) →ₗ[K1_13_6.GeoField]
      MvPolynomial.quotientDegreeLE I N :=
    (mul.domRestrict _).codRestrict _ fun y => by
      obtain ⟨p, hp, hpy⟩ := MvPolynomial.mem_quotientDegreeLE.mp y.property
      change K1_13_6_3_6.quotientMul I g y.val ∈ _
      rw [← hpy, K1_13_6_3_6.quotientMul_mk]
      exact MvPolynomial.mk_mem_quotientDegreeLE ((MvPolynomial.totalDegree_mul p g).trans (by omega))
  have hemb (y : MvPolynomial.quotientDegreeLE A (N - g.totalDegree)) :
      emb y ∈ LinearMap.ker cut := by
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    change q (K1_13_6_3_6.quotientMul I g y.val) = 0
    have hex := LinearMap.exact_iff.mp (K1_13_6_3_6.quotientMul_exact I g)
    have hm : K1_13_6_3_6.quotientMul I g y.val ∈ LinearMap.range (K1_13_6_3_6.quotientMul I g) :=
      LinearMap.mem_range_self _ _
    rw [← hex] at hm
    exact hm
  have hinj : Function.Injective (emb.codRestrict (LinearMap.ker cut) hemb) := by
    intro x y he
    exact Subtype.ext (K1_13_6_3_6.quotientMul_injective I g (congrArg (fun z => z.val.val) he))
  have hker := LinearMap.finrank_le_finrank_of_injective hinj
  have hrank := cut.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hcut, finrank_top] at hrank
  change MvPolynomial.affineHilbertFunction J N +
      MvPolynomial.affineHilbertFunction A (N - g.totalDegree) ≤ _
  unfold MvPolynomial.affineHilbertFunction
  omega

/-- **Non-Zero-Divisor Hilbert Cut (`dim d → d - 1` for ANY ideal `J`):**
    If `(affineHilbertPolynomial J).natDegree ≤ d` (`1 ≤ d`) and `J.colon {Q} = J`, then
    `(affineHilbertPolynomial (J ⊔ span {Q})).natDegree ≤ d - 1` and
    `coeff (d - 1) ≤ deg(Q) * d * coeff d`. -/
theorem hilbert_nzd_cut {J : Ideal GeoJets5Alg} {d : ℕ} (hd : 1 ≤ d)
    (hJ : (MvPolynomial.affineHilbertPolynomial J).natDegree ≤ d)
    {Q : GeoJets5Alg} (hnzd : J.colon {Q} = J) :
    (MvPolynomial.affineHilbertPolynomial (J ⊔ Ideal.span {Q})).natDegree ≤ d - 1 ∧
      (MvPolynomial.affineHilbertPolynomial (J ⊔ Ideal.span {Q})).coeff (d - 1) ≤
        (Q.totalDegree : ℚ) * (d : ℚ) * (MvPolynomial.affineHilbertPolynomial J).coeff d := by
  let b := Q.totalDegree
  let P_J := MvPolynomial.affineHilbertPolynomial J
  let P_cut := MvPolynomial.affineHilbertPolynomial (J ⊔ Ideal.span {Q})
  let D : Polynomial ℚ := P_J - Polynomial.taylor (-(b : ℚ)) P_J
  have hev : ∀ᶠ N : ℕ in atTop, P_cut.eval (N : ℚ) ≤ D.eval (N : ℚ) := by
    obtain ⟨N₀, h₀⟩ := MvPolynomial.exists_eval_affineHilbertPolynomial J
    filter_upwards [MvPolynomial.eventually_eval_affineHilbertPolynomial (J ⊔ Ideal.span {Q}),
      MvPolynomial.eventually_eval_affineHilbertPolynomial J,
      eventually_ge_atTop (N₀ + b)] with N hcut hJev hN
    have hstep : MvPolynomial.affineHilbertFunction (J ⊔ Ideal.span {Q}) N +
        MvPolynomial.affineHilbertFunction J (N - b) ≤
        MvPolynomial.affineHilbertFunction J N := by
      have hsub := hilbert_step_any' J Q N (by omega)
      rwa [hnzd] at hsub
    have hNb : P_J.eval ((N - b : ℕ) : ℚ) = (MvPolynomial.affineHilbertFunction J (N - b) : ℚ) :=
      h₀ (N - b) (by omega)
    have htay : (Polynomial.taylor (-(b : ℚ)) P_J).eval (N : ℚ) = P_J.eval ((N - b : ℕ) : ℚ) := by
      rw [Polynomial.taylor_eval, Nat.cast_sub (by omega)]
      ring_nf
    rw [hcut, Polynomial.eval_sub, hJev, htay, hNb]
    have hq : (MvPolynomial.affineHilbertFunction (J ⊔ Ideal.span {Q}) N : ℚ) +
        (MvPolynomial.affineHilbertFunction J (N - b) : ℚ) ≤
        (MvPolynomial.affineHilbertFunction J N : ℚ) := by exact_mod_cast hstep
    linarith
  -- Compute degree and `(d-1)`-coefficient of `D = P_J - taylor (-b) P_J` using `taylor_coeff` + `hasseDeriv`!
  have htay_coeff_eq (k : ℕ) :
      (Polynomial.taylor (-(b : ℚ)) P_J).coeff k =
        ∑ i ∈ Finset.range (d + 1), (i.choose k : ℚ) * P_J.coeff i * (-(b : ℚ)) ^ (i - k) := by
    rw [Polynomial.taylor_coeff, Polynomial.hasseDeriv_apply]
    change Polynomial.evalRingHom (-(b : ℚ)) (∑ i ∈ P_J.support, _) = _
    rw [map_sum]
    have hsub : P_J.support ⊆ Finset.range (d + 1) := by
      intro i hi
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Polynomial.le_natDegree_of_mem_supp i hi).trans hJ))
    rw [Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun i _ => ?_
      change Polynomial.eval (-(b : ℚ)) _ = _
      simp [Polynomial.eval_monomial]
    · intro i _ hi
      have hc0 : P_J.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
      simp [hc0]
  have hD_deg : D.natDegree ≤ d - 1 := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    by_cases hkd : k = d
    · rw [hkd, Polynomial.coeff_sub, htay_coeff_eq d]
      rw [Finset.sum_eq_single d]
      · simp
      · intro i hi hne
        have hlt : i < d := by have := Finset.mem_range.mp hi; omega
        rw [Nat.choose_eq_zero_of_lt hlt]; simp
      · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_self d))).elim
    · have hgt : d < k := by omega
      rw [Polynomial.coeff_sub, Polynomial.coeff_eq_zero_of_natDegree_lt (hJ.trans_lt hgt),
        Polynomial.coeff_eq_zero_of_natDegree_lt ((by rwa [Polynomial.natDegree_taylor] :
          (Polynomial.taylor (-(b : ℚ)) P_J).natDegree ≤ d).trans_lt hgt), sub_self]
  have hD_coeff : D.coeff (d - 1) = (b : ℚ) * (d : ℚ) * P_J.coeff d := by
    rw [Polynomial.coeff_sub, htay_coeff_eq (d - 1)]
    have hsum : ∑ i ∈ Finset.range (d + 1),
        (i.choose (d - 1) : ℚ) * P_J.coeff i * (-(b : ℚ)) ^ (i - (d - 1)) =
        P_J.coeff (d - 1) - (b : ℚ) * (d : ℚ) * P_J.coeff d := by
      rw [Finset.sum_range_succ, Finset.sum_eq_single (d - 1)]
      · have hsub1 : d - (d - 1) = 1 := by omega
        have hch : d.choose (d - 1) = d := by
          rw [Nat.choose_symm (by omega), Nat.choose_one_right]
        rw [Nat.choose_self, Nat.sub_self, pow_zero, hsub1, pow_one, hch]
        push_cast; ring
      · intro i hi hne
        have hlt : i < d - 1 := by have := Finset.mem_range.mp hi; omega
        rw [Nat.choose_eq_zero_of_lt hlt]; simp
      · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
    linarith
  have hcut_deg : P_cut.natDegree ≤ d - 1 := by
    by_contra! hgt
    have hne_top : J ⊔ Ideal.span {Q} ≠ ⊤ := by
      intro htop
      have h0 : P_cut = 0 := by simp [P_cut, htop]
      rw [h0, Polynomial.natDegree_zero] at hgt
      omega
    have hlc : 0 < P_cut.leadingCoeff := MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos hne_top
    have hle_c := Polynomial.coeff_le_of_natDegree_le_of_eventually_eval_natCast_le le_rfl
      (hD_deg.trans hgt.le) hev
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hD_deg.trans_lt hgt)] at hle_c
    exact (not_le_of_gt hlc) hle_c
  refine ⟨hcut_deg, ?_⟩
  rw [← hD_coeff]
  exact Polynomial.coeff_le_of_natDegree_le_of_eventually_eval_natCast_le hcut_deg hD_deg hev

/-- **Multi-Step Filtered 4-Cut 5D Bézout Budget (`F → I₁ → J₁ → I₂ → J₂ → I₃`):**
    Combines 3 proper cuts (`Q₁`, `Q₂`, `Q₃`) with minimal-prime filtering (`J₁`, `J₂`),
    yielding `∑ C ∈ I₃.minimalPrimesFinset, cycleWeight I₃ C * (affineHilbertPolynomial C).coeff 1 ≤
    F.totalDegree * Q₁.totalDegree * Q₂.totalDegree * Q₃.totalDegree`. -/
theorem bezout_4cut_filtered {F : GeoJets5Alg} (hFirr : Irreducible F)
    {Q₁ Q₂ Q₃ : GeoJets5Alg}
    (hQ₁ : Q₁ ∉ Ideal.span ({F} : Set GeoJets5Alg))
    (V_good : Finset (Ideal GeoJets5Alg))
    (hQ₂ : ∀ V ∈ V_good, Q₂ ∉ V)
    (S_good : Finset (Ideal GeoJets5Alg))
    (hQ₃ : ∀ S ∈ S_good, Q₃ ∉ S) :
    let I₁ := Ideal.span ({F} : Set GeoJets5Alg) ⊔ Ideal.span {Q₁}
    let J₁ := filterMinimalPrimes I₁ V_good
    let I₂ := J₁ ⊔ Ideal.span {Q₂}
    let J₂ := filterMinimalPrimes I₂ S_good
    let I₃ := J₂ ⊔ Ideal.span {Q₃}
    (MvPolynomial.affineHilbertPolynomial I₃).natDegree ≤ 1 ∧
      (∑ C ∈ I₃.minimalPrimesFinset,
        (Koala6978.Jet4.AlgGeo.cycleWeight I₃ C : ℚ) *
          (MvPolynomial.affineHilbertPolynomial C).coeff 1) ≤
      (F.totalDegree : ℚ) * (Q₁.totalDegree : ℚ) * (Q₂.totalDegree : ℚ) * (Q₃.totalDegree : ℚ) := by
  intro I₁ J₁ I₂ J₂ I₃
  have hFprime : Prime F := UniqueFactorizationMonoid.irreducible_iff_prime.mp hFirr
  have hPprime : (Ideal.span ({F} : Set GeoJets5Alg)).IsPrime :=
    (Ideal.span_singleton_prime hFirr.ne_zero).mpr hFprime
  -- Step 0: `(F)` has `natDegree ≤ 4` and `4! * coeff 4 ≤ F.totalDegree`!
  have hF0_not : F ∉ (⊥ : Ideal GeoJets5Alg) := fun h => hFirr.ne_zero (Ideal.mem_bot.mp h)
  have hbot_nzd : (⊥ : Ideal GeoJets5Alg).colon {F} = ⊥ := by
    apply le_antisymm _ Ideal.le_colon
    intro x hx
    rw [Submodule.mem_colon_singleton, smul_eq_mul, Ideal.mem_bot, mul_eq_zero] at hx
    rcases hx with rfl | h0
    · exact Ideal.mem_bot.mpr rfl
    · exact (hFirr.ne_zero h0).elim
  have hbot_hp : (MvPolynomial.affineHilbertPolynomial (⊥ : Ideal GeoJets5Alg)).natDegree ≤ 5 ∧
      (MvPolynomial.affineHilbertPolynomial (⊥ : Ideal GeoJets5Alg)).coeff 5 = 1 / 120 := by
    have hdeg5 : (MvPolynomial.affineHilbertPolynomial (⊥ : Ideal GeoJets5Alg)).natDegree = 5 := by
      rw [MvPolynomial.natDegree_affineHilbertPolynomial_bot, Nat.card_fin]
    have hdeg1 : MvPolynomial.affineDegree (⊥ : Ideal GeoJets5Alg) = 1 := MvPolynomial.affineDegree_bot
    rw [MvPolynomial.affineDegree, hdeg5, Polynomial.leadingCoeff, hdeg5] at hdeg1
    refine ⟨hdeg5.le, ?_⟩
    have hfac : ((Nat.factorial 5 : ℕ) : ℚ) = 120 := by norm_num
    rw [hfac] at hdeg1
    linarith
  have hI0 := hilbert_nzd_cut (by decide : 1 ≤ 5) hbot_hp.1 hbot_nzd
  rw [bot_sup_eq] at hI0
  have hI0_deg : (MvPolynomial.affineHilbertPolynomial (Ideal.span ({F} : Set GeoJets5Alg))).natDegree ≤ 4 :=
    hI0.1
  have hI0_c4 : (MvPolynomial.affineHilbertPolynomial (Ideal.span ({F} : Set GeoJets5Alg))).coeff 4 ≤
      (F.totalDegree : ℚ) / 24 := by
    have h := hI0.2
    rw [hbot_hp.2] at h
    linarith
  -- Step 1: cut by `Q₁`
  have hI0_nzd : (Ideal.span ({F} : Set GeoJets5Alg)).colon {Q₁} = Ideal.span ({F} : Set GeoJets5Alg) := by
    apply le_antisymm _ Ideal.le_colon
    intro x hx
    rw [Submodule.mem_colon_singleton, smul_eq_mul] at hx
    exact (hPprime.mem_or_mem hx).resolve_right hQ₁
  have hI1 := hilbert_nzd_cut (by decide : 1 ≤ 4) hI0_deg hI0_nzd
  have hJ1 := hilbert_le_of_ideal_le (le_filterMinimalPrimes I₁ V_good) hI1.1
  -- Step 2: cut by `Q₂`
  have hJ1_nzd := colon_filterMinimalPrimes_eq_self (I := I₁) hQ₂
  have hI2 := hilbert_nzd_cut (by decide : 1 ≤ 3) hJ1.1 hJ1_nzd
  have hJ2 := hilbert_le_of_ideal_le (le_filterMinimalPrimes I₂ S_good) hI2.1
  -- Step 3: cut by `Q₃`
  have hJ2_nzd := colon_filterMinimalPrimes_eq_self (I := I₂) hQ₃
  have hI3 := hilbert_nzd_cut (by decide : 1 ≤ 2) hJ2.1 hJ2_nzd
  have hbud := (Koala6978.Jet4.AlgGeo.coefficient_budget_any 1 I₃ hI3.1).2
  refine ⟨hI3.1, ?_⟩
  have h1 : (MvPolynomial.affineHilbertPolynomial I₁).coeff 3 ≤
      (Q₁.totalDegree : ℚ) * 4 * ((F.totalDegree : ℚ) / 24) :=
    hI1.2.trans (mul_le_mul_of_nonneg_left hI0_c4 (by positivity))
  have h2 : (MvPolynomial.affineHilbertPolynomial I₂).coeff 2 ≤
      (Q₂.totalDegree : ℚ) * 3 * ((Q₁.totalDegree : ℚ) * 4 * ((F.totalDegree : ℚ) / 24)) :=
    hI2.2.trans (mul_le_mul_of_nonneg_left (hJ1.2.trans h1) (by positivity))
  have h3 : (MvPolynomial.affineHilbertPolynomial I₃).coeff 1 ≤
      (Q₃.totalDegree : ℚ) * 2 *
        ((Q₂.totalDegree : ℚ) * 3 * ((Q₁.totalDegree : ℚ) * 4 * ((F.totalDegree : ℚ) / 24))) :=
    hI3.2.trans (mul_le_mul_of_nonneg_left (hJ2.2.trans h2) (by positivity))
  calc
    ∑ C ∈ I₃.minimalPrimesFinset,
        (Koala6978.Jet4.AlgGeo.cycleWeight I₃ C : ℚ) *
          (MvPolynomial.affineHilbertPolynomial C).coeff 1
      ≤ (MvPolynomial.affineHilbertPolynomial I₃).coeff 1 := hbud
    _ ≤ (Q₃.totalDegree : ℚ) * 2 *
          ((Q₂.totalDegree : ℚ) * 3 * ((Q₁.totalDegree : ℚ) * 4 * ((F.totalDegree : ℚ) / 24))) := h3
    _ = (F.totalDegree : ℚ) * (Q₁.totalDegree : ℚ) * (Q₂.totalDegree : ℚ) * (Q₃.totalDegree : ℚ) := by
        ring

end
end FilteredBezout5D

/-! ## Section 4: 0D Point Counting & 1D Curve Taylor Chart Bound in `GeoJets5Alg` -/

section CurveTaylorAlg5

noncomputable section

open Polynomial MvPolynomial Finset
open K1 K1_13 K1_13_6
open Koala6978.Jet4 Koala6978.Jet4.AlgGeo
open scoped BigOperators Pointwise

theorem jetPoint5Alg_injOn {w Γ s} (hm : Messages6978 w Γ s) :
    Set.InjOn (fun γ => jetPoint5Alg (K1_13.extend (s γ))) (Γ : Set K1.K) := by
  intro γ₁ hγ₁ γ₂ hγ₂ heq
  have h0 : jetPoint5Alg (K1_13.extend (s γ₁)) 0 = jetPoint5Alg (K1_13.extend (s γ₂)) 0 :=
    congrFun heq 0
  have h1 : K1_13.extend (s γ₁) = K1_13.extend (s γ₂) := by
    have h2 : polyToGeneric (K1_13.extend (s γ₁)) = polyToGeneric (K1_13.extend (s γ₂)) :=
      genericToAlg_injective (by simpa [jetPoint5Alg, jetPoint5, K1_13.jet] using h0)
    exact polyToGeneric_injective h2
  exact hm.distinct hγ₁ hγ₂ (Polynomial.map_injective K1_13.embed K1_13.embed.injective h1)

/-- 0D point counting bound in `GeoJets5Alg`: if `P` is a prime of dimension `≤ 1` and `Q ∉ P`,
    then `|Γ|` on `zeroLocus GeoField (P ⊔ span {Q})` is at most `affineDegree P * Q.totalDegree`. -/
theorem zeroDim_cut_card_le_alg5 {w Γ s} (hm : Messages6978 w Γ s)
    {P : Ideal GeoJets5Alg} (hP : P.IsPrime)
    (hdim : (MvPolynomial.affineHilbertPolynomial P).natDegree ≤ 1)
    {Q : GeoJets5Alg} (hQ : Q ∉ P)
    (honP : ∀ γ ∈ Γ, jetPoint5Alg (K1_13.extend (s γ)) ∈ MvPolynomial.zeroLocus K1_13_6.GeoField P)
    (honQ : ∀ γ ∈ Γ, evalAlg5 (K1_13.extend (s γ)) Q = 0) :
    (Γ.card : ℚ) ≤ MvPolynomial.affineDegree P * (Q.totalDegree : ℚ) := by
  classical
  let J := P ⊔ Ideal.span {Q}
  have hinj := jetPoint5Alg_injOn hm
  have hJdim0 : (MvPolynomial.affineHilbertPolynomial J).natDegree = 0 := by
    have hP_nzd : P.colon {Q} = P := by
      apply le_antisymm ?_ Ideal.le_colon
      intro x hx
      rw [Submodule.mem_colon_singleton, smul_eq_mul] at hx
      exact (hP.mem_or_mem hx).resolve_right hQ
    have h0 := (hilbert_nzd_cut (d := 1) le_rfl hdim hP_nzd).1
    exact Nat.eq_zero_of_le_zero h0
  let Ps := J.minimalPrimesFinset
  let part (W : Ideal GeoJets5Alg) :=
    Γ.filter fun γ => jetPoint5Alg (K1_13.extend (s γ)) ∈ MvPolynomial.zeroLocus K1_13_6.GeoField W
  have hcover : Γ ⊆ Ps.biUnion part := by
    intro γ hγ
    have hp : jetPoint5Alg (K1_13.extend (s γ)) ∈ MvPolynomial.zeroLocus K1_13_6.GeoField J :=
      MvPolynomial.mem_zeroLocus_sup_span_singleton_iff.mpr ⟨honP γ hγ, honQ γ hγ⟩
    let M := RingHom.ker (evalAlg5 (K1_13.extend (s γ)))
    have _ : M.IsPrime := RingHom.ker_isPrime _
    have hJM : J ≤ M := fun g hg => hp g hg
    obtain ⟨W, hW, hWM⟩ := Ideal.exists_minimalPrimes_le hJM
    have hγW : jetPoint5Alg (K1_13.extend (s γ)) ∈ MvPolynomial.zeroLocus K1_13_6.GeoField W :=
      fun g hg => hWM hg
    exact Finset.mem_biUnion.mpr ⟨W, Ideal.mem_minimalPrimesFinset.mpr hW,
      Finset.mem_filter.mpr ⟨hγ, hγW⟩⟩
  have hpart (W : Ideal GeoJets5Alg) (hW : W ∈ Ps) :
      ((part W).card : ℚ) ≤
        (Koala6978.Jet4.AlgGeo.cycleWeight J W : ℚ) * MvPolynomial.affineDegree W := by
    have hWmin := Ideal.mem_minimalPrimesFinset.mp hW
    have hW0 : (MvPolynomial.affineHilbertPolynomial W).natDegree = 0 := by
      have := MvPolynomial.natDegree_affineHilbertPolynomial_le_of_le hWmin.1.2
      omega
    have hbound := MvPolynomial.finite_zeroLocus_and_ncard_le_affineDegree
      (K := K1_13_6.GeoField) W hW0
    have hsub : (↑((part W).image fun γ => jetPoint5Alg (K1_13.extend (s γ))) :
        Set (Fin 5 → K1_13_6.GeoField)) ⊆ MvPolynomial.zeroLocus K1_13_6.GeoField W := by
      intro x hx
      obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      exact (Finset.mem_filter.mp hγ).2
    have hcard := Set.ncard_le_ncard hsub hbound.1
    rw [Set.ncard_coe_finset, Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))] at hcard
    have hle_deg : ((part W).card : ℚ) ≤ MvPolynomial.affineDegree W :=
      (Nat.cast_le.mpr hcard).trans hbound.2
    have hcw1 : (1 : ℚ) ≤ (Koala6978.Jet4.AlgGeo.cycleWeight J W : ℚ) := by
      have _ : W.IsPrime := hWmin.1.1
      have hfin := (bezout_proper_cut hP hQ).1 W hWmin
      have hpos : (1 : ℕ∞) ≤ Koala6978.Jet4.AlgGeo.cycleLength J W := by
        unfold Koala6978.Jet4.AlgGeo.cycleLength
        have hle_m : J.map (algebraMap GeoJets5Alg (Localization.AtPrime W)) ≤
            IsLocalRing.maximalIdeal (Localization.AtPrime W) := by
          rw [← Localization.AtPrime.map_eq_maximalIdeal]
          exact Ideal.map_mono hWmin.1.2
        have h1 : (1 : ℕ∞) = Module.length (Localization.AtPrime W)
            (IsLocalRing.ResidueField (Localization.AtPrime W)) := by
          rw [Module.length_eq_of_surjective IsLocalRing.residue_surjective, Module.length_eq_one]
        rw [h1]
        exact Module.length_le_of_surjective (Submodule.factor hle_m) (Submodule.factor_surjective hle_m)
      have hnat : 1 ≤ Koala6978.Jet4.AlgGeo.cycleWeight J W := by
        unfold Koala6978.Jet4.AlgGeo.cycleWeight
        rw [dite_eq_left hWmin.1.1]
        have := ENat.toNat_le_toNat hpos hfin
        simpa using this
      exact_mod_cast hnat
    calc
      ((part W).card : ℚ) ≤ 1 * MvPolynomial.affineDegree W := by simpa using hle_deg
      _ ≤ (Koala6978.Jet4.AlgGeo.cycleWeight J W : ℚ) * MvPolynomial.affineDegree W :=
          mul_le_mul_of_nonneg_right hcw1 (MvPolynomial.affineDegree_nonneg W)
  calc
    (Γ.card : ℚ) ≤ ((∑ W ∈ Ps, (part W).card : ℕ) : ℚ) := by
        exact_mod_cast ((Finset.card_le_card hcover).trans Finset.card_biUnion_le)
    _ = ∑ W ∈ Ps, ((part W).card : ℚ) := by push_cast; rfl
    _ ≤ ∑ W ∈ Ps, (Koala6978.Jet4.AlgGeo.cycleWeight J W : ℚ) * MvPolynomial.affineDegree W :=
        Finset.sum_le_sum hpart
    _ ≤ MvPolynomial.affineDegree P * (Q.totalDegree : ℚ) := bezout_proper_cut_5D_alg hP hQ

/-- **1D Curve Taylor Chart Bound in `GeoJets5Alg`:**
    Exact lift of `Jet4_TaylorChart5.curve_taylor_chart_bound_5D` to `C : Finset (Ideal GeoJets5Alg)`. -/
theorem single_curve_taylor_chart_bound_5D_alg {w Γ s} (hm : Messages6978 w Γ s)
    (f : Row5) (hon : ∀ γ ∈ Γ, K1_13.atJet f (K1_13.extend (s γ)) = 0)
    (hreg : ∀ γ ∈ Γ, RegularAt5 f (K1_13.extend (s γ)))
    (P : Ideal GeoJets5Alg) (hP : P.IsPrime)
    (hdim : (MvPolynomial.affineHilbertPolynomial P).natDegree ≤ 1)
    (hcov : ∀ γ ∈ Γ, jetPoint5Alg (K1_13.extend (s γ)) ∈ MvPolynomial.zeroLocus K1_13_6.GeoField P) :
    (179652 - 133458) * Γ.card ≤
      (262144 - 179652) * (2 * 133459 * f.totalDegree *
        (MvPolynomial.affineDegree P).ceil.toNat) + (179652 - 133458) := by
  classical
  by_cases hf0 : f.totalDegree = 0
  · -- If `f.totalDegree = 0`, `separant5 f = 0`, contradicting `hreg` if `Γ` is nonempty!
    by_cases hemp : Γ = ∅
    · simp [hemp]
    · obtain ⟨γ, hγ⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      exfalso
      have hdeg4 : f.degreeOf 4 = 0 := Nat.eq_zero_of_le_zero ((f.degreeOf_le_totalDegree 4).trans hf0.le)
      have hsep0 : separant5 f = 0 := MvPolynomial.pderiv_eq_zero_of_degreeOf_eq_zero hdeg4
      exact hreg γ hγ (by simp [hsep0, K1_13.atJet])
  have hf1 : 1 ≤ f.totalDegree := Nat.pos_of_ne_zero hf0
  have hcap := section_capacity_6978 hm (2 * 133459 * f.totalDegree * (MvPolynomial.affineDegree P).ceil.toNat)
  apply hcap
  intro i ⟨γ₀, hγ₀, hmiss⟩
  let Γ_i := Γ.filter fun γ => (s γ).eval (K1.node i) = w i
  have hsub : Γ_i ⊆ Γ := Finset.filter_subset _ _
  obtain ⟨D, hDdeg, hDiff⟩ := exists_value_cut_5 (L := 133459) (by decide) (by decide) f hf1 (K1.node i) (w i)
  let Q : GeoJets5Alg := toAlg5 D
  have hQdeg : Q.totalDegree ≤ 2 * 133459 * f.totalDegree := by
    rw [totalDegree_toAlg5]; exact hDdeg
  have hQnotP : Q ∉ P := by
    intro hQP
    have hev0 : evalAlg5 (K1_13.extend (s γ₀)) Q = 0 := hcov γ₀ hγ₀ Q hQP
    have hev0' : evalGeneric5 (K1_13.extend (s γ₀)) D = 0 :=
      genericToAlg_injective (by rw [← evalAlg5_toAlg5, hev0, map_zero])
    have hiff := hDiff (s γ₀) (Nat.lt_succ_of_le (hm.degree γ₀ hγ₀)) (hon γ₀ hγ₀) (hreg γ₀ hγ₀)
    exact hmiss (hiff.mp hev0')
  have hQon : ∀ γ ∈ Γ_i, evalAlg5 (K1_13.extend (s γ)) Q = 0 := by
    intro γ hγ
    have hmem := Finset.mem_filter.mp hγ
    have hiff := hDiff (s γ) (Nat.lt_succ_of_le (hm.degree γ hmem.1)) (hon γ hmem.1) (hreg γ hmem.1)
    rw [evalAlg5_toAlg5, hiff.mpr hmem.2, map_zero]
  have hcard_q := zeroDim_cut_card_le_alg5 (hm.mono hsub) hP hdim hQnotP
    (fun γ hγ => hcov γ (hsub hγ)) hQon
  have hle_ceil : MvPolynomial.affineDegree P ≤ ((MvPolynomial.affineDegree P).ceil.toNat : ℚ) := by
    have hnn : 0 ≤ MvPolynomial.affineDegree P := MvPolynomial.affineDegree_nonneg P
    have h1 : MvPolynomial.affineDegree P ≤ ((MvPolynomial.affineDegree P).ceil : ℚ) := Rat.le_ceil
    have h2 : (0 : ℤ) ≤ (MvPolynomial.affineDegree P).ceil := by
      exact_mod_cast (hnn.trans h1)
    have h3 : (((MvPolynomial.affineDegree P).ceil.toNat : ℕ) : ℚ) = ((MvPolynomial.affineDegree P).ceil : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg h2
    linarith
  have hbound_q : (Γ_i.card : ℚ) ≤
      ((2 * 133459 * f.totalDegree * (MvPolynomial.affineDegree P).ceil.toNat : ℕ) : ℚ) := by
    calc
      (Γ_i.card : ℚ) ≤ MvPolynomial.affineDegree P * (Q.totalDegree : ℚ) := hcard_q
      _ ≤ ((MvPolynomial.affineDegree P).ceil.toNat : ℚ) * ((2 * 133459 * f.totalDegree : ℕ) : ℚ) :=
          mul_le_mul hle_ceil (by exact_mod_cast hQdeg) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      _ = ((2 * 133459 * f.totalDegree * (MvPolynomial.affineDegree P).ceil.toNat : ℕ) : ℚ) := by
          push_cast; ring
  exact_mod_cast hbound_q

theorem curve_taylor_chart_bound_5D_alg {w Γ s} (hm : Messages6978 w Γ s)
    (f : Row5) (hon : ∀ γ ∈ Γ, K1_13.atJet f (K1_13.extend (s γ)) = 0)
    (hreg : ∀ γ ∈ Γ, RegularAt5 f (K1_13.extend (s γ)))
    (C : Finset (Ideal GeoJets5Alg))
    (hC : ∀ P ∈ C, P.IsPrime ∧ (MvPolynomial.affineHilbertPolynomial P).natDegree ≤ 1)
    (hcov : ∀ γ ∈ Γ, ∃ P ∈ C, jetPoint5Alg (K1_13.extend (s γ)) ∈ MvPolynomial.zeroLocus K1_13_6.GeoField P) :
    (179652 - 133458) * Γ.card ≤
      (262144 - 179652) * (2 * 133459 * f.totalDegree *
        (∑ P ∈ C, (MvPolynomial.affineDegree P).ceil.toNat)) + (179652 - 133458) * C.card := by
  classical
  let part (P : Ideal GeoJets5Alg) :=
    Γ.filter fun γ => jetPoint5Alg (K1_13.extend (s γ)) ∈ MvPolynomial.zeroLocus K1_13_6.GeoField P
  have hcover : Γ ⊆ C.biUnion part := by
    intro γ hγ
    obtain ⟨P, hPC, hγP⟩ := hcov γ hγ
    exact Finset.mem_biUnion.mpr ⟨P, hPC, Finset.mem_filter.mpr ⟨hγ, hγP⟩⟩
  calc
    (179652 - 133458) * Γ.card
      ≤ (179652 - 133458) * ∑ P ∈ C, (part P).card :=
        Nat.mul_le_mul_left _ ((Finset.card_le_card hcover).trans Finset.card_biUnion_le)
    _ = ∑ P ∈ C, (179652 - 133458) * (part P).card := Finset.mul_sum _ _ _
    _ ≤ ∑ P ∈ C, ((262144 - 179652) *
          (2 * 133459 * f.totalDegree * (MvPolynomial.affineDegree P).ceil.toNat) +
          (179652 - 133458)) := by
        refine Finset.sum_le_sum fun P hP => ?_
        have hsub : part P ⊆ Γ := Finset.filter_subset _ _
        exact single_curve_taylor_chart_bound_5D_alg (hm.mono hsub) f
          (fun γ hγ => hon γ (hsub hγ)) (fun γ hγ => hreg γ (hsub hγ))
          P (hC P hP).1 (hC P hP).2 (fun γ hγ => (Finset.mem_filter.mp hγ).2)
    _ = (262144 - 179652) * (2 * 133459 * f.totalDegree *
          ∑ P ∈ C, (MvPolynomial.affineDegree P).ceil.toNat) +
        (179652 - 133458) * C.card := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm C.card,
          ← Finset.mul_sum, ← Finset.mul_sum]

end
end CurveTaylorAlg5

/-! ## Section 5: Unmixedness of Filtered Intersections & Complete-Intersection 4-Cut Bound -/

section UnmixedFilterAndCompleteIntersection

noncomputable section

open Ideal MvPolynomial Finset Filter IsLocalRing RingTheory.Sequence
open K1 K1_13 K1_13_6
open Koala6978.Jet4 Koala6978.Jet4.AlgGeo
open scoped BigOperators Pointwise

/-- For any 1D prime `P ⊂ GeoJets5Alg` (`natDegree = 1`), `affineDegree P` is a positive integer
    and `(affineDegree P).ceil.toNat = affineDegree P`. -/
theorem affineDegree_curve_nat_ge_one {P : Ideal GeoJets5Alg} (hP : P.IsPrime)
    (hdim : (MvPolynomial.affineHilbertPolynomial P).natDegree = 1) :
    ∃ d : ℕ, 1 ≤ d ∧ MvPolynomial.affineDegree P = (d : ℚ) ∧
      (MvPolynomial.affineDegree P).ceil.toNat = d := by
  let H := MvPolynomial.affineHilbertPolynomial P
  have hdeg1 : H.natDegree = 1 := hdim
  obtain ⟨N₀, h₀⟩ := MvPolynomial.exists_eval_affineHilbertPolynomial P
  have hN : H.eval (N₀ : ℚ) = (MvPolynomial.affineHilbertFunction P N₀ : ℚ) := h₀ N₀ le_rfl
  have hN1 : H.eval ((N₀ + 1 : ℕ) : ℚ) = (MvPolynomial.affineHilbertFunction P (N₀ + 1) : ℚ) :=
    h₀ (N₀ + 1) (Nat.le_succ N₀)
  have hlin (x : ℚ) : H.eval x = H.coeff 1 * x + H.coeff 0 := by
    rw [Polynomial.eval_eq_sum_range' (n := 2) (by omega)]
    simp [Finset.sum_range_succ]; ring
  have hdiff : H.coeff 1 =
      (MvPolynomial.affineHilbertFunction P (N₀ + 1) : ℚ) -
      (MvPolynomial.affineHilbertFunction P N₀ : ℚ) := by
    have e1 := hlin (N₀ : ℚ)
    have e2 := hlin ((N₀ + 1 : ℕ) : ℚ)
    rw [hN] at e1; rw [hN1] at e2; push_cast at e2; linarith
  have hpos : 0 < H.coeff 1 := by
    have := MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos hP.ne_top
    simpa [H, Polynomial.leadingCoeff, hdeg1] using this
  have hlt : MvPolynomial.affineHilbertFunction P N₀ < MvPolynomial.affineHilbertFunction P (N₀ + 1) := by
    by_contra hge
    have : (MvPolynomial.affineHilbertFunction P (N₀ + 1) : ℚ) ≤
        (MvPolynomial.affineHilbertFunction P N₀ : ℚ) := by exact_mod_cast le_of_not_gt hge
    linarith
  let d := MvPolynomial.affineHilbertFunction P (N₀ + 1) - MvPolynomial.affineHilbertFunction P N₀
  have hd1 : 1 ≤ d := by omega
  have hc1 : H.coeff 1 = (d : ℚ) := by
    rw [hdiff, Nat.cast_sub hlt.le]
  have had : MvPolynomial.affineDegree P = (d : ℚ) := by
    rw [MvPolynomial.affineDegree, hdeg1, Polynomial.leadingCoeff, hdeg1, hc1]
    simp
  refine ⟨d, hd1, had, ?_⟩
  rw [had]
  have hceil : ((d : ℚ)).ceil = (d : ℤ) := by
    have : (d : ℚ) = ((d : ℤ) : ℚ) := by norm_cast
    rw [this]; exact Rat.ceil_intCast (d : ℤ)
  rw [hceil]; exact Int.toNat_natCast d

/-- **Unmixedness of a 3-element regular sequence at a height-4 prime `C` in `GeoJets5Alg`:**
    Every associated prime `P` of `R / (a, b, c)` in `R = Localization.AtPrime C` has `P.height ≤ 3`. -/
theorem unmixed_triple_atPrime {C : Ideal GeoJets5Alg} (hC : C.IsPrime) (hCht : C.height = 4)
    {a b c : Localization.AtPrime C}
    (ha : IsSMulRegular (Localization.AtPrime C) a)
    (hb : IsSMulRegular (QuotSMulTop a (Localization.AtPrime C)) b)
    (hc : IsSMulRegular (QuotSMulTop b (QuotSMulTop a (Localization.AtPrime C))) c)
    {P : Ideal (Localization.AtPrime C)}
    (hPass : P ∈ associatedPrimes (Localization.AtPrime C)
      (Localization.AtPrime C ⧸ span ({a, b, c} : Set (Localization.AtPrime C)))) :
    P.height ≤ 3 := by
  let R := Localization.AtPrime C
  have hPprime : P.IsPrime := hPass.1
  by_contra! hPgt
  have hh : (maximalIdeal R).height = 4 := by
    apply WithBot.coe_inj.mp
    rw [IsLocalRing.maximalIdeal_height_eq_ringKrullDim,
      IsLocalization.AtPrime.ringKrullDim_eq_height C R, hCht]
  have hPeq : P = maximalIdeal R :=
    Ideal.eq_of_le_of_height_le P (IsLocalRing.le_maximalIdeal hPprime.ne_top)
      (by rw [hh]; exact Order.add_one_le_of_lt hPgt)
  obtain ⟨rs, hlen, hmem, hreg⟩ :=
    exists_regular_seq_atPrime_mvPoly 1 5 K1_13_6.GeoField C (by rw [hCht]; decide)
  have hlen4 : rs.length = 4 := by rw [hlen, hCht]; rfl
  obtain ⟨r, hr, hregular⟩ := regular_on_triple_quotient ha hb hc rs hlen4 hmem hreg
  obtain ⟨_, x0, hx0⟩ := isAssociatedPrime_iff.mp hPass
  have hrP : r ∈ P := hPeq.symm ▸ hr
  have hrx : r • x0 = 0 := Submodule.mem_colon_singleton.mp (hx0 ▸ hrP)
  have hx0_ne : x0 ≠ 0 := by
    intro h0
    have htop : P = ⊤ := by
      rw [hx0, h0, eq_top_iff]; intro z _; rw [Submodule.mem_colon_singleton, smul_zero]
      exact Submodule.zero_mem _
    exact hPprime.ne_top htop
  exact hx0_ne (hregular (hrx.trans (smul_zero r).symm))

/-- **Localization of `filterMinimalPrimes` equals localization of `I` whenever `I_C` is unmixed
    and every minimal prime of `I` inside `C` belongs to `good`.** -/
theorem localize_filterMinimalPrimes_eq {I : Ideal GeoJets5Alg}
    {good : Finset (Ideal GeoJets5Alg)} {C : Ideal GeoJets5Alg} [C.IsPrime]
    (hcover : ∀ P ∈ I.minimalPrimes, P ≤ C → P ∈ good)
    (hunmixed : ∀ P_loc ∈ associatedPrimes (Localization.AtPrime C)
      (Localization.AtPrime C ⧸ I.map (algebraMap GeoJets5Alg (Localization.AtPrime C))),
      P_loc ∈ (I.map (algebraMap GeoJets5Alg (Localization.AtPrime C))).minimalPrimes) :
    (filterMinimalPrimes I good).map (algebraMap GeoJets5Alg (Localization.AtPrime C)) =
      I.map (algebraMap GeoJets5Alg (Localization.AtPrime C)) := by
  classical
  let R := Localization.AtPrime C
  let φ := algebraMap GeoJets5Alg R
  let J := filterMinimalPrimes I good
  apply le_antisymm _ (Ideal.map_mono (le_filterMinimalPrimes I good))
  -- Show `M := (J.map φ) / (I.map φ)` is trivial; otherwise it has an associated prime `P_loc`!
  let I_C : Ideal R := I.map φ
  let J_C : Ideal R := J.map φ
  let M : Submodule R (R ⧸ I_C) := Submodule.map (Ideal.Quotient.mkₐ R I_C).toLinearMap (J_C : Submodule R R)
  by_contra hnot
  have hMne : Nontrivial M := by
    obtain ⟨x, hxJ, hxI⟩ := IsConcreteLE.not_le_iff_exists.mp hnot
    refine ⟨⟨⟨Ideal.Quotient.mk I_C x, Submodule.mem_map_of_mem (f := (Ideal.Quotient.mkₐ R I_C).toLinearMap) hxJ⟩, 0, ?_⟩⟩
    intro heq
    have h0 : Ideal.Quotient.mk I_C x = 0 := congrArg Subtype.val heq
    exact hxI (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  obtain ⟨P_loc, hPassM⟩ := associatedPrimes.nonempty R M
  have hPass : P_loc ∈ associatedPrimes R (R ⧸ I_C) := by
    obtain ⟨hPp, ⟨m, hm⟩, hcolon⟩ := isAssociatedPrime_iff.mp hPassM
    refine isAssociatedPrime_iff.mpr ⟨hPp, m, ?_⟩
    rw [hcolon]; ext r
    simp only [Submodule.mem_colon_singleton, Submodule.mem_bot]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  have hPmin : P_loc ∈ I_C.minimalPrimes := hunmixed P_loc hPass
  let P : Ideal GeoJets5Alg := P_loc.comap φ
  have hPprime : P.IsPrime := hPmin.1.1.comap φ
  have hPleC : P ≤ C := fun g hg => by
    by_contra hgC
    exact hPmin.1.1.ne_top (Ideal.eq_top_of_isUnit_mem P_loc hg
      (IsLocalization.map_units R (⟨g, hgC⟩ : C.primeCompl)))
  have hPmin_global : P ∈ I.minimalPrimes := by
    refine ⟨⟨hPprime, Ideal.le_comap_map.trans (Ideal.comap_mono hPmin.1.2)⟩, fun Q hQ hQP => ?_⟩
    have hQleC : Q ≤ C := hQP.trans hPleC
    have hQmap_prime : (Q.map φ).IsPrime := IsLocalization.isPrime_of_isPrime_disjoint C.primeCompl R Q hQ.1
      (Set.disjoint_left.mpr fun s hs hsQ => hs (hQleC hsQ))
    have hQmap_le : Q.map φ ≤ P_loc := by
      rw [← map_comap_loc C.primeCompl R P_loc]; exact Ideal.map_mono hQP
    have hP_le_Qmap : P_loc ≤ Q.map φ := hPmin.2 ⟨hQmap_prime, Ideal.map_mono hQ.2⟩ hQmap_le
    have hQcomap : (Q.map φ).comap φ = Q := comap_map_of_isPrime_disjoint_loc C.primeCompl R hQ.1
      (Set.disjoint_left.mpr fun s hs hsQ => hs (hQleC hsQ))
    exact hQcomap ▸ Ideal.comap_mono hP_le_Qmap
  have hPgood : P ∈ good := hcover P hPmin_global hPleC
  obtain ⟨_, ⟨m, hmM⟩, hcolon⟩ := isAssociatedPrime_iff.mp hPassM
  obtain ⟨x, hxJ, rfl⟩ := Submodule.mem_map.mp hmM
  -- Write `x = φ y / φ s` with `y ∈ J` and `s ∉ C`!
  obtain ⟨⟨y, s⟩, hxs⟩ := (IsLocalization.mem_map_algebraMap_iff C.primeCompl R).mp hxJ
  dsimp only at hxs
  have hy_P : algebraMap GeoJets5Alg (Localization.AtPrime P) y.1 ∈
      I.map (algebraMap GeoJets5Alg (Localization.AtPrime P)) := by
    have := y.2
    simp only [J, filterMinimalPrimes, Ideal.mem_iInf, Ideal.mem_comap] at this
    exact this P hPgood hPprime
  obtain ⟨⟨z, t⟩, hty⟩ := (IsLocalization.mem_map_algebraMap_iff P.primeCompl (Localization.AtPrime P)).mp hy_P
  dsimp only at hty
  rw [← map_mul] at hty
  obtain ⟨⟨c, hcP⟩, hceq⟩ := IsLocalization.exists_of_eq (M := P.primeCompl) hty.symm
  -- `c * t * y = c * z ∈ I`, so `φ (c * t) * (φ s * x) = φ (c * t * y) ∈ I_C`, so `φ (c * t) ∈ P_loc`!
  have hct_mem : φ (c * t.1) ∈ P_loc := by
    have hzero : φ (c * t.1) • (⟨Ideal.Quotient.mk I_C x, hmM⟩ : M) = 0 := by
      apply Subtype.ext
      change Ideal.Quotient.mk I_C (φ (c * t.1) * x) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      have hu : IsUnit (φ s.1) := IsLocalization.map_units R s
      have hmul : φ (c * t.1) * (x * φ s.1) ∈ I_C := by
        have hx_eq : x * φ s.1 = φ y.1 := hxs
        rw [hx_eq, ← map_mul]
        have hcty : c * t.1 * y.1 ∈ I := by
          rw [mul_assoc, mul_comm t.1 y.1, ← hceq]; exact Ideal.mul_mem_left I c z.2
        exact Ideal.mem_map_of_mem φ hcty
      have h2 := Ideal.mul_mem_right (↑hu.unit⁻¹ : R) I_C hmul
      rw [← mul_assoc, mul_assoc (φ (c * t.1) * x), hu.mul_val_inv, mul_one] at h2
      exact h2
    rw [hcolon, Submodule.mem_colon_singleton]
    exact hzero
  exact (P.primeCompl.mul_mem hcP t.2) hct_mem

/-- Exact localization equality `(I₃)_C = (F, Q₁, Q₂, Q₃)_C` at any height-4 prime `C ∈ I₃.minimalPrimes`
    avoiding all bad 3-folds `V ∉ V_good` and bad surfaces `S ∉ S_good`. -/
theorem localize_I3_eq_span_four {F : GeoJets5Alg} (hFirr : Irreducible F)
    {Q₁ Q₂ Q₃ : GeoJets5Alg} (hQ₁ : Q₁ ∉ Ideal.span ({F} : Set GeoJets5Alg))
    (V_good : Finset (Ideal GeoJets5Alg))
    (_hVsub : ∀ V ∈ V_good, V ∈ (Ideal.span ({F} : Set GeoJets5Alg) ⊔ Ideal.span {Q₁}).minimalPrimes)
    (hQ₂ : ∀ V ∈ V_good, Q₂ ∉ V)
    (S_good : Finset (Ideal GeoJets5Alg))
    (_hSsub : ∀ S ∈ S_good,
      S ∈ (filterMinimalPrimes (Ideal.span ({F} : Set GeoJets5Alg) ⊔ Ideal.span {Q₁}) V_good ⊔
        Ideal.span {Q₂}).minimalPrimes)
    (_hQ₃ : ∀ S ∈ S_good, Q₃ ∉ S)
    {C : Ideal GeoJets5Alg} (hC : C.IsPrime) (hCht : C.height = 4)
    (_hCmin : C ∈ (filterMinimalPrimes
      (filterMinimalPrimes (Ideal.span ({F} : Set GeoJets5Alg) ⊔ Ideal.span {Q₁}) V_good ⊔
        Ideal.span {Q₂}) S_good ⊔ Ideal.span {Q₃}).minimalPrimes)
    (hC_V : ∀ V ∈ (Ideal.span ({F} : Set GeoJets5Alg) ⊔ Ideal.span {Q₁}).minimalPrimes, V ≤ C → V ∈ V_good)
    (hC_S : ∀ S ∈ (filterMinimalPrimes (Ideal.span ({F} : Set GeoJets5Alg) ⊔ Ideal.span {Q₁}) V_good ⊔
      Ideal.span {Q₂}).minimalPrimes, S ≤ C → S ∈ S_good) :
    let I₁ := Ideal.span ({F} : Set GeoJets5Alg) ⊔ Ideal.span {Q₁}
    let J₁ := filterMinimalPrimes I₁ V_good
    let I₂ := J₁ ⊔ Ideal.span {Q₂}
    let J₂ := filterMinimalPrimes I₂ S_good
    let I₃ := J₂ ⊔ Ideal.span {Q₃}
    I₃.map (algebraMap GeoJets5Alg (Localization.AtPrime C)) =
      (Ideal.span (Set.range ![F, Q₁, Q₂, Q₃])).map (algebraMap GeoJets5Alg (Localization.AtPrime C)) := by
  intro I₁ J₁ I₂ J₂ I₃
  let R := Localization.AtPrime C
  let φ := algebraMap GeoJets5Alg R
  have hFprime : Prime F := UniqueFactorizationMonoid.irreducible_iff_prime.mp hFirr
  have hFspan_prime : (Ideal.span ({F} : Set GeoJets5Alg)).IsPrime :=
    (Ideal.span_singleton_prime hFirr.ne_zero).mpr hFprime
  -- Step 1: `(φ F, φ Q₁)` is a regular sequence in `R`, so `(I₁)_C` is unmixed of height 2, hence `(J₁)_C = (I₁)_C`!
  have hI₁_eq : I₁.map φ = span ({φ F, φ Q₁} : Set R) := by
    rw [Ideal.map_sup, Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton,
      ← Ideal.span_union, Set.singleton_union]
  have hφF_reg : IsSMulRegular R (φ F) :=
    (IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (by
      intro h0
      exact hFirr.ne_zero (IsLocalization.injective (M := C.primeCompl) R (fun _ hs =>
        mem_nonZeroDivisors_of_ne_zero fun h => hs (h ▸ C.zero_mem)) (h0.trans (map_zero φ).symm)))).isSMulRegular
  have hφQ₁_reg : IsSMulRegular (QuotSMulTop (φ F) R) (φ Q₁) := by
    have hpF : (φ F • (⊤ : Submodule R R) : Submodule R R) = span ({φ F} : Set R) := by
      rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top]
    apply ((Submodule.quotEquivOfEq _ _ hpF).isSMulRegular_congr (φ Q₁)).mpr
    rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
    intro y hy
    obtain ⟨⟨u, s⟩, hus⟩ := IsLocalization.surj C.primeCompl y
    dsimp only at hus
    change y * φ s.1 = φ u at hus
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hy
    obtain ⟨⟨v, t⟩, hvt⟩ := IsLocalization.surj C.primeCompl w
    dsimp only at hvt
    change w * φ t.1 = φ v at hvt
    have hmul : φ (Q₁ * u * t.1) = φ (F * v * s.1) := by
      rw [map_mul, map_mul, map_mul, map_mul, ← hus, ← hvt]
      calc φ Q₁ * (y * φ s.1) * φ t.1 = (φ Q₁ • y) * φ s.1 * φ t.1 := by rw [smul_eq_mul]; ring
        _ = (φ F * w) * φ s.1 * φ t.1 := by rw [hw]
        _ = φ F * (w * φ t.1) * φ s.1 := by ring
    obtain ⟨⟨c, hc⟩, hceq⟩ := IsLocalization.exists_of_eq (M := C.primeCompl) hmul
    have hF_dvd : Q₁ * (c * u * t.1) ∈ Ideal.span ({F} : Set GeoJets5Alg) :=
      Ideal.mem_span_singleton.mpr ⟨c * v * s.1, by linear_combination hceq⟩
    have hmemF := (hFspan_prime.mem_or_mem hF_dvd).resolve_left hQ₁
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmemF
    have hunit_all := (IsLocalization.map_units R (⟨c, hc⟩ : C.primeCompl)).mul
      ((IsLocalization.map_units R s).mul (IsLocalization.map_units R t))
    refine Ideal.mem_span_singleton.mpr ⟨φ q * ↑hunit_all.unit⁻¹, ?_⟩
    have heq2 : φ c * (y * φ s.1) * φ t.1 = φ F * φ q := by
      rw [hus, ← map_mul, ← map_mul, ← map_mul]; exact congrArg φ hq
    apply hunit_all.mul_right_cancel
    calc y * (φ c * (φ s.1 * φ t.1)) = φ c * (y * φ s.1) * φ t.1 := by ring
      _ = φ F * φ q := heq2
      _ = φ F * (φ q * ↑hunit_all.unit⁻¹) * (φ c * (φ s.1 * φ t.1)) := by
          rw [mul_assoc, mul_assoc, hunit_all.val_inv_mul, mul_one]
  have hI₁_ht_ge2 : ∀ P_loc : Ideal R, P_loc.IsPrime → I₁.map φ ≤ P_loc → 2 ≤ P_loc.height := by
    intro P_loc hPp hle
    let V := P_loc.comap φ
    have hVprime : V.IsPrime := hPp.comap φ
    have hVleC : V ≤ C := fun g hg => by
      by_contra hgC
      exact hPp.ne_top (Ideal.eq_top_of_isUnit_mem P_loc hg
        (IsLocalization.map_units R (⟨g, hgC⟩ : C.primeCompl)))
    have hI₁V : I₁ ≤ V := Ideal.le_comap_map.trans (Ideal.comap_mono hle)
    have hF_lt_V : Ideal.span ({F} : Set GeoJets5Alg) < V :=
      lt_of_le_of_ne (le_sup_left.trans hI₁V) fun heq =>
        hQ₁ (heq ▸ hI₁V (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton Q₁))))
    have hbot_lt_F : (⊥ : Ideal GeoJets5Alg) < Ideal.span ({F} : Set GeoJets5Alg) :=
      bot_lt_iff_ne_bot.mpr fun h => hFirr.ne_zero (Ideal.mem_bot.mp (h ▸ Ideal.subset_span (Set.mem_singleton F)))
    have h1 : (1 : ℕ∞) ≤ (Ideal.span ({F} : Set GeoJets5Alg)).height := by
      simpa [Ideal.height_bot] using Ideal.height_add_one_le_of_lt_of_isPrime hbot_lt_F
    have h2 : (2 : ℕ∞) ≤ V.height :=
      (add_le_add_left h1 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime hF_lt_V)
    have hVP : V.height = P_loc.height := by
      rw [← map_comap_loc C.primeCompl R P_loc]
      exact (IsLocalization.height_map_of_disjoint C.primeCompl V
        (Set.disjoint_left.mpr fun s hs hsV => hs (hVleC hsV))).symm
    exact hVP ▸ h2
  have hJ₁_loc : J₁.map φ = I₁.map φ := by
    refine localize_filterMinimalPrimes_eq hC_V fun P_loc hPass => ?_
    have hPprime : P_loc.IsPrime := hPass.1
    have hPass' : P_loc ∈ associatedPrimes R (R ⧸ span ({φ F, φ Q₁} : Set R)) := by
      rwa [← hI₁_eq]
    have hht2 : P_loc.height ≤ 2 := unmixed_pair_atPrime hC hCht hφF_reg hφQ₁_reg hPass'
    obtain ⟨_, x0, hx0⟩ := isAssociatedPrime_iff.mp hPass
    have hI₁_le : I₁.map φ ≤ P_loc := by
      intro z hz; rw [hx0, Submodule.mem_colon_singleton]
      obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective x0
      change Ideal.Quotient.mk (I₁.map φ) (z * u) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right u _ hz)
    refine ⟨⟨hPprime, hI₁_le⟩, fun Q hQ hQP => ?_⟩
    have : Q.IsPrime := hQ.1
    exact (Ideal.eq_of_le_of_height_le Q hQP (hht2.trans (hI₁_ht_ge2 Q hQ.1 hQ.2))).symm.le
  -- Step 2: `(I₂)_C = (F, Q₁, Q₂)_C`, and `φ Q₂` is regular on `R / (φ F, φ Q₁)`!
  have hI₂_eq : I₂.map φ = span ({φ F, φ Q₁, φ Q₂} : Set R) := by
    change (J₁ ⊔ Ideal.span {Q₂}).map φ = _
    rw [Ideal.map_sup, hJ₁_loc, hI₁_eq, Ideal.map_span, Set.image_singleton, ← Ideal.span_union]
    congr 1; ext z
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hφQ₂_quot : IsSMulRegular (R ⧸ span ({φ F, φ Q₁} : Set R)) (φ Q₂) := by
    by_contra hnot
    have hmem_un : φ Q₂ ∈ ⋃ P_loc ∈ associatedPrimes R (R ⧸ span ({φ F, φ Q₁} : Set R)), (P_loc : Set R) := by
      rw [biUnion_associatedPrimes_eq_compl_regular R (R ⧸ span ({φ F, φ Q₁} : Set R))]; exact hnot
    simp only [Set.mem_iUnion, SetLike.mem_coe] at hmem_un
    obtain ⟨P_loc, hPass', hQ₂P⟩ := hmem_un
    have hPass : P_loc ∈ associatedPrimes R (R ⧸ I₁.map φ) := by rwa [hI₁_eq]
    have hPprime : P_loc.IsPrime := hPass.1
    have hht2 : P_loc.height ≤ 2 := unmixed_pair_atPrime hC hCht hφF_reg hφQ₁_reg hPass'
    obtain ⟨_, x0, hx0⟩ := isAssociatedPrime_iff.mp hPass
    have hI₁_le : I₁.map φ ≤ P_loc := by
      intro z hz; rw [hx0, Submodule.mem_colon_singleton]
      obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective x0
      change Ideal.Quotient.mk (I₁.map φ) (z * u) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right u _ hz)
    have hPmin : P_loc ∈ (I₁.map φ).minimalPrimes :=
      ⟨⟨hPprime, hI₁_le⟩, fun Q hQ hQP => by
        have : Q.IsPrime := hQ.1
        exact (Ideal.eq_of_le_of_height_le Q hQP (hht2.trans (hI₁_ht_ge2 Q hQ.1 hQ.2))).symm.le⟩
    let V := P_loc.comap φ
    have hVprime : V.IsPrime := hPprime.comap φ
    have hVleC : V ≤ C := fun g hg => by
      by_contra hgC
      exact hPprime.ne_top (Ideal.eq_top_of_isUnit_mem P_loc hg
        (IsLocalization.map_units R (⟨g, hgC⟩ : C.primeCompl)))
    have hVmin : V ∈ I₁.minimalPrimes := by
      refine ⟨⟨hVprime, Ideal.le_comap_map.trans (Ideal.comap_mono hI₁_le)⟩, fun W hW hWV => ?_⟩
      have hWleC : W ≤ C := hWV.trans hVleC
      have hWmap_p : (W.map φ).IsPrime := IsLocalization.isPrime_of_isPrime_disjoint C.primeCompl R W hW.1
        (Set.disjoint_left.mpr fun s hs hsW => hs (hWleC hsW))
      have hWmap_le : W.map φ ≤ P_loc := by
        rw [← map_comap_loc C.primeCompl R P_loc]; exact Ideal.map_mono hWV
      have hPleW : P_loc ≤ W.map φ := hPmin.2 ⟨hWmap_p, Ideal.map_mono hW.2⟩ hWmap_le
      have hWcom : (W.map φ).comap φ = W := comap_map_of_isPrime_disjoint_loc C.primeCompl R hW.1
        (Set.disjoint_left.mpr fun s hs hsW => hs (hWleC hsW))
      exact hWcom ▸ Ideal.comap_mono hPleW
    exact hQ₂ V (hC_V V hVmin hVleC) hQ₂P
  have e2 : (R ⧸ span ({φ F, φ Q₁} : Set R)) ≃ₗ[R] QuotSMulTop (φ Q₁) (QuotSMulTop (φ F) R) := by
    have hfirst : (Ideal.ofList [φ F, φ Q₁] • (⊤ : Submodule R R)) = span ({φ F, φ Q₁} : Set R) := by
      rw [Ideal.smul_eq_mul, Ideal.mul_top, Ideal.ofList_cons, Ideal.ofList_singleton, Ideal.span_insert]
    have hsecond : (Ideal.ofList [φ Q₁] • (⊤ : Submodule R (QuotSMulTop (φ F) R))) = φ Q₁ • ⊤ := by
      rw [Ideal.ofList_singleton, Submodule.ideal_span_singleton_smul]
    have e' := Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner R (φ F) [φ Q₁]
    rwa [hfirst, hsecond] at e'
  have hφQ₂_reg : IsSMulRegular (QuotSMulTop (φ Q₁) (QuotSMulTop (φ F) R)) (φ Q₂) :=
    (e2.isSMulRegular_congr (φ Q₂)).mp hφQ₂_quot
  -- Step 3: Every prime containing `(I₂)_C` has height `≥ 3`, so by `unmixed_triple_atPrime`, `(I₂)_C` is unmixed, hence `(J₂)_C = (I₂)_C`!
  have hI₂_ht_ge3 : ∀ P_loc : Ideal R, P_loc.IsPrime → I₂.map φ ≤ P_loc → 3 ≤ P_loc.height := by
    intro P_loc hPp hle
    have hI₁_le : I₁.map φ ≤ P_loc := (hJ₁_loc ▸ Ideal.map_mono (le_sup_left : J₁ ≤ I₂)).trans hle
    obtain ⟨V_loc, hVmin, hVleP⟩ := Ideal.exists_minimalPrimes_le hI₁_le
    have hVprime : V_loc.IsPrime := hVmin.1.1
    let V := V_loc.comap φ
    have hV_prime : V.IsPrime := hVprime.comap φ
    have hVleC : V ≤ C := fun g hg => by
      by_contra hgC
      exact hVprime.ne_top (Ideal.eq_top_of_isUnit_mem V_loc hg
        (IsLocalization.map_units R (⟨g, hgC⟩ : C.primeCompl)))
    have hVmin_g : V ∈ I₁.minimalPrimes := by
      refine ⟨⟨hV_prime, Ideal.le_comap_map.trans (Ideal.comap_mono hVmin.1.2)⟩, fun W hW hWV => ?_⟩
      have hWleC : W ≤ C := hWV.trans hVleC
      have hWmap_p : (W.map φ).IsPrime := IsLocalization.isPrime_of_isPrime_disjoint C.primeCompl R W hW.1
        (Set.disjoint_left.mpr fun s hs hsW => hs (hWleC hsW))
      have hWmap_le : W.map φ ≤ V_loc := by
        rw [← map_comap_loc C.primeCompl R V_loc]; exact Ideal.map_mono hWV
      have hVleW : V_loc ≤ W.map φ := hVmin.2 ⟨hWmap_p, Ideal.map_mono hW.2⟩ hWmap_le
      have hWcom : (W.map φ).comap φ = W := comap_map_of_isPrime_disjoint_loc C.primeCompl R hW.1
        (Set.disjoint_left.mpr fun s hs hsW => hs (hWleC hsW))
      exact hWcom ▸ Ideal.comap_mono hVleW
    have hVltP : V_loc < P_loc := lt_of_le_of_ne hVleP fun heq =>
      hQ₂ V (hC_V V hVmin_g hVleC) (by
        change φ Q₂ ∈ V_loc
        rw [heq]
        exact hle (Ideal.mem_map_of_mem φ (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton Q₂)))))
    have hVht : 2 ≤ V_loc.height := hI₁_ht_ge2 V_loc hVprime hVmin.1.2
    exact (add_le_add_left hVht 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime hVltP)
  have hJ₂_loc : J₂.map φ = I₂.map φ := by
    refine localize_filterMinimalPrimes_eq hC_S fun P_loc hPass => ?_
    have hPprime : P_loc.IsPrime := hPass.1
    have hPass' : P_loc ∈ associatedPrimes R (R ⧸ span ({φ F, φ Q₁, φ Q₂} : Set R)) := by
      rwa [← hI₂_eq]
    have hht3 : P_loc.height ≤ 3 := unmixed_triple_atPrime hC hCht hφF_reg hφQ₁_reg hφQ₂_reg hPass'
    obtain ⟨_, x0, hx0⟩ := isAssociatedPrime_iff.mp hPass
    have hI₂_le : I₂.map φ ≤ P_loc := by
      intro z hz; rw [hx0, Submodule.mem_colon_singleton]
      obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective x0
      change Ideal.Quotient.mk (I₂.map φ) (z * u) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right u _ hz)
    refine ⟨⟨hPprime, hI₂_le⟩, fun Q hQ hQP => ?_⟩
    have : Q.IsPrime := hQ.1
    exact (Ideal.eq_of_le_of_height_le Q hQP (hht3.trans (hI₂_ht_ge3 Q hQ.1 hQ.2))).symm.le
  -- Step 4: `(I₃)_C = (J₂ ⊔ (Q₃))_C = (F, Q₁, Q₂, Q₃)_C`!
  change (J₂ ⊔ Ideal.span {Q₃}).map φ = _
  rw [Ideal.map_sup, hJ₂_loc, hI₂_eq, Ideal.map_span, Ideal.map_span, Set.image_singleton,
    ← Ideal.span_union]
  congr 1
  ext z
  constructor
  · rintro ((rfl | rfl | rfl) | rfl)
    · exact ⟨F, ⟨0, rfl⟩, rfl⟩
    · exact ⟨Q₁, ⟨1, rfl⟩, rfl⟩
    · exact ⟨Q₂, ⟨2, rfl⟩, rfl⟩
    · exact ⟨Q₃, ⟨3, rfl⟩, rfl⟩
  · rintro ⟨w, ⟨i, rfl⟩, rfl⟩
    fin_cases i <;> simp [φ, R]

/-- **Master Complete-Intersection 4-Cut Bound (`Jet4` Step 1 + Step 2 + Step 3 combined):**
    Given a regular anchor factor `F ∣ row5ToAlg f`, three proper cuts `Q₁, Q₂, Q₃` with vanishing
    orders `L₁, L₂, L₃ ≥ 1` on `Γ`, and filtered good 3-folds `V_good` and good surfaces `S_good`
    such that every `γ ∈ Γ` avoids all bad 3-folds `V ∉ V_good` and all bad surfaces `S ∉ S_good`,
    bounds `Γ.card` cleanly as `Set A` (0D Hasse cuts) `+ Set B` (1D Taylor chart with `L₁*L₂*L₃`
    multiplicity deflation via `local_length_4_5D`)! -/
theorem complete_intersection_4_bound
    {w : K1.I → K1.K} {Γ : Finset K1.K} {s : K1.K → Polynomial K1.K}
    (hm : Messages6978 w Γ s)
    (f : Row5) (F : GeoJets5Alg) (hFirr : Irreducible F)
    (hon_f : ∀ γ ∈ Γ, K1_13.atJet f (K1_13.extend (s γ)) = 0)
    (hreg_f : ∀ γ ∈ Γ, RegularAt5 f (K1_13.extend (s γ)))
    (hon_F : ∀ γ ∈ Γ, evalAlg5 (K1_13.extend (s γ)) F = 0)
    (Q₁ Q₂ Q₃ : GeoJets5Alg) (hQ₁ : Q₁ ∉ Ideal.span ({F} : Set GeoJets5Alg))
    (L₁ L₂ L₃ : ℕ) (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂) (hL₃ : 1 ≤ L₃)
    (hord₁ : ∀ γ ∈ Γ, OrderAtAlg5 Q₁ (K1_13.extend (s γ)) L₁)
    (hord₂ : ∀ γ ∈ Γ, OrderAtAlg5 Q₂ (K1_13.extend (s γ)) L₂)
    (hord₃ : ∀ γ ∈ Γ, OrderAtAlg5 Q₃ (K1_13.extend (s γ)) L₃)
    (V_good : Finset (Ideal GeoJets5Alg))
    (hVsub : ∀ V ∈ V_good, V ∈ (Ideal.span ({F} : Set GeoJets5Alg) ⊔ Ideal.span {Q₁}).minimalPrimes)
    (hQ₂ : ∀ V ∈ V_good, Q₂ ∉ V)
    (S_good : Finset (Ideal GeoJets5Alg))
    (hSsub : ∀ S ∈ S_good,
      S ∈ (filterMinimalPrimes (Ideal.span ({F} : Set GeoJets5Alg) ⊔ Ideal.span {Q₁}) V_good ⊔
        Ideal.span {Q₂}).minimalPrimes)
    (hQ₃ : ∀ S ∈ S_good, Q₃ ∉ S)
    (havoidV : ∀ γ ∈ Γ, ∀ V ∈ (Ideal.span ({F} : Set GeoJets5Alg) ⊔ Ideal.span {Q₁}).minimalPrimes,
      V ∉ V_good → jetPoint5Alg (K1_13.extend (s γ)) ∉ MvPolynomial.zeroLocus K1_13_6.GeoField V)
    (havoidS : ∀ γ ∈ Γ,
      ∀ S ∈ (filterMinimalPrimes (Ideal.span ({F} : Set GeoJets5Alg) ⊔ Ideal.span {Q₁}) V_good ⊔
        Ideal.span {Q₂}).minimalPrimes,
      S ∉ S_good → jetPoint5Alg (K1_13.extend (s γ)) ∉ MvPolynomial.zeroLocus K1_13_6.GeoField S) :
    let B := F.totalDegree * Q₁.totalDegree * Q₂.totalDegree * Q₃.totalDegree
    let Mmax := max Q₁.totalDegree (max Q₂.totalDegree Q₃.totalDegree)
    let D_B := B / (L₁ * L₂ * L₃)
    Γ.card ≤ B * Mmax + (82492 * (2 * 133459 * f.totalDegree * D_B) + 46194 * D_B) / 46194 := by
  classical
  intro B Mmax D_B
  let I₁ := Ideal.span ({F} : Set GeoJets5Alg) ⊔ Ideal.span {Q₁}
  let J₁ := filterMinimalPrimes I₁ V_good
  let I₂ := J₁ ⊔ Ideal.span {Q₂}
  let J₂ := filterMinimalPrimes I₂ S_good
  let I₃ := J₂ ⊔ Ideal.span {Q₃}
  have hbez := bezout_4cut_filtered hFirr hQ₁ V_good hQ₂ S_good hQ₃
  -- Every `γ ∈ Γ` lies on some minimal prime `C ∈ I₃.minimalPrimesFinset`!
  have hord_eval {Q : GeoJets5Alg} {S : Polynomial K1_13.Geom} {L : ℕ}
      (hord : OrderAtAlg5 Q S L) (α : Fin 5 →₀ ℕ) (hα : multiOrder α < L) :
      evalAlg5 S (hasseDeriv α Q) = 0 := by
    have h0 : (0 : Fin 5 →₀ ℕ) ∉ (shiftPoly (jetPoint5Alg S) (hasseDeriv α Q)).support := by
      intro hm
      rw [shiftPoly_hasseDeriv] at hm
      have hma := mem_support_hasseDeriv hm
      have hle := hord (0 + α) hma
      rw [zero_add] at hle
      omega
    have hc0 : (shiftPoly (jetPoint5Alg S) (hasseDeriv α Q)).coeff 0 = 0 :=
      MvPolynomial.notMem_support_iff.mp h0
    have heval : evalAlg5 S (hasseDeriv α Q) = (shiftPoly (jetPoint5Alg S) (hasseDeriv α Q)).coeff 0 := by
      rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero]
      have hc : (MvPolynomial.eval (0 : Fin 5 → K1_13_6.GeoField)).comp
          (shiftPoly (jetPoint5Alg S)).toRingHom = evalAlg5 S := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [shiftPoly, evalAlg5]
        · intro i; simp [shiftPoly, evalAlg5]
      exact (RingHom.congr_fun hc (hasseDeriv α Q)).symm
    exact heval.trans hc0
  have hγ_on_I₃ (γ : K1.K) (hγ : γ ∈ Γ) :
      jetPoint5Alg (K1_13.extend (s γ)) ∈ MvPolynomial.zeroLocus K1_13_6.GeoField I₃ := by
    let M_γ := RingHom.ker (evalAlg5 (K1_13.extend (s γ)))
    have hMprime : M_γ.IsPrime := RingHom.ker_isPrime _
    have hQ₁0 : evalAlg5 (K1_13.extend (s γ)) Q₁ = 0 := by
      simpa [hasseDeriv_zero] using hord_eval (hord₁ γ hγ) 0 (by simp [multiOrder_zero]; omega)
    have hQ₂0 : evalAlg5 (K1_13.extend (s γ)) Q₂ = 0 := by
      simpa [hasseDeriv_zero] using hord_eval (hord₂ γ hγ) 0 (by simp [multiOrder_zero]; omega)
    have hQ₃0 : evalAlg5 (K1_13.extend (s γ)) Q₃ = 0 := by
      simpa [hasseDeriv_zero] using hord_eval (hord₃ γ hγ) 0 (by simp [multiOrder_zero]; omega)
    have hI₁M : I₁ ≤ M_γ := sup_le
      ((Ideal.span_singleton_le_iff_mem _).mpr (hon_F γ hγ))
      ((Ideal.span_singleton_le_iff_mem _).mpr hQ₁0)
    obtain ⟨V, hVmin, hVM⟩ := Ideal.exists_minimalPrimes_le hI₁M
    have : V.IsPrime := hVmin.1.1
    have hVgood : V ∈ V_good := by
      by_contra hnot
      exact havoidV γ hγ V hVmin hnot (fun g hg => hVM hg)
    have hJ₁M : J₁ ≤ M_γ := by
      intro g hg
      have hgV : g ∈ (I₁.map (algebraMap GeoJets5Alg (Localization.AtPrime V))).comap
          (algebraMap GeoJets5Alg (Localization.AtPrime V)) := by
        simp only [J₁, filterMinimalPrimes, Ideal.mem_iInf] at hg
        exact hg V hVgood hVmin.1.1
      have hIV_le_V : (I₁.map (algebraMap GeoJets5Alg (Localization.AtPrime V))).comap
          (algebraMap GeoJets5Alg (Localization.AtPrime V)) ≤ V := by
        have hle_m : I₁.map (algebraMap GeoJets5Alg (Localization.AtPrime V)) ≤
            maximalIdeal (Localization.AtPrime V) := by
          rw [← Localization.AtPrime.map_eq_maximalIdeal]; exact Ideal.map_mono hVmin.1.2
        exact (Ideal.comap_mono hle_m).trans (by rw [comap_maximalIdeal_atPrime])
      exact hVM (hIV_le_V hgV)
    have hI₂M : I₂ ≤ M_γ := sup_le hJ₁M ((Ideal.span_singleton_le_iff_mem _).mpr hQ₂0)
    obtain ⟨S, hSmin, hSM⟩ := Ideal.exists_minimalPrimes_le hI₂M
    have : S.IsPrime := hSmin.1.1
    have hSgood : S ∈ S_good := by
      by_contra hnot
      exact havoidS γ hγ S hSmin hnot (fun g hg => hSM hg)
    have hJ₂M : J₂ ≤ M_γ := by
      intro g hg
      have hgS : g ∈ (I₂.map (algebraMap GeoJets5Alg (Localization.AtPrime S))).comap
          (algebraMap GeoJets5Alg (Localization.AtPrime S)) := by
        simp only [J₂, filterMinimalPrimes, Ideal.mem_iInf] at hg
        exact hg S hSgood hSmin.1.1
      have hIS_le_S : (I₂.map (algebraMap GeoJets5Alg (Localization.AtPrime S))).comap
          (algebraMap GeoJets5Alg (Localization.AtPrime S)) ≤ S := by
        have hle_m : I₂.map (algebraMap GeoJets5Alg (Localization.AtPrime S)) ≤
            maximalIdeal (Localization.AtPrime S) := by
          rw [← Localization.AtPrime.map_eq_maximalIdeal]; exact Ideal.map_mono hSmin.1.2
        exact (Ideal.comap_mono hle_m).trans (by rw [comap_maximalIdeal_atPrime])
      exact hSM (hIS_le_S hgS)
    have hI₃M : I₃ ≤ M_γ := sup_le hJ₂M ((Ideal.span_singleton_le_iff_mem _).mpr hQ₃0)
    exact fun g hg => hI₃M hg
  -- Active minimal primes `C_all ⊆ I₃.minimalPrimesFinset` that hit at least one `γ ∈ Γ`!
  let hit (C : Ideal GeoJets5Alg) : Finset K1.K :=
    Γ.filter fun γ => jetPoint5Alg (K1_13.extend (s γ)) ∈ MvPolynomial.zeroLocus K1_13_6.GeoField C
  let C_all : Finset (Ideal GeoJets5Alg) :=
    I₃.minimalPrimesFinset.filter fun C => (hit C).Nonempty
  have hcover_all : Γ ⊆ C_all.biUnion hit := by
    intro γ hγ
    let M_γ := RingHom.ker (evalAlg5 (K1_13.extend (s γ)))
    have : M_γ.IsPrime := RingHom.ker_isPrime _
    have hI₃M : I₃ ≤ M_γ := fun g hg => hγ_on_I₃ γ hγ g hg
    obtain ⟨C, hCmin, hCM⟩ := Ideal.exists_minimalPrimes_le hI₃M
    have hγC : γ ∈ hit C := Finset.mem_filter.mpr ⟨hγ, fun g hg => hCM hg⟩
    exact Finset.mem_biUnion.mpr ⟨C, Finset.mem_filter.mpr
      ⟨Ideal.mem_minimalPrimesFinset.mpr hCmin, ⟨γ, hγC⟩⟩, hγC⟩
  -- Every `C ∈ C_all` has `C.height = 4`, `(affineHilbertPolynomial C).natDegree = 1`, `cycleWeight I₃ C ≥ 1`,
  -- AND avoids all `V ∉ V_good` and `S ∉ S_good`!
  have hC_props (C : Ideal GeoJets5Alg) (hC : C ∈ C_all) :
      C ∈ I₃.minimalPrimes ∧ C.height = 4 ∧ (MvPolynomial.affineHilbertPolynomial C).natDegree = 1 ∧
      1 ≤ Koala6978.Jet4.AlgGeo.cycleWeight I₃ C ∧
      (∀ V ∈ I₁.minimalPrimes, V ≤ C → V ∈ V_good) ∧
      (∀ S ∈ I₂.minimalPrimes, S ≤ C → S ∈ S_good) := by
    have hCf := Finset.mem_filter.mp hC
    have hCmin := Ideal.mem_minimalPrimesFinset.mp hCf.1
    have hCp : C.IsPrime := hCmin.1.1
    obtain ⟨γ₀, hγ₀⟩ := hCf.2
    have hγ₀f := Finset.mem_filter.mp hγ₀
    have hCV : ∀ V ∈ I₁.minimalPrimes, V ≤ C → V ∈ V_good := by
      intro V hVmin hVC
      by_contra hnot
      exact havoidV γ₀ hγ₀f.1 V hVmin hnot (fun g hg => hγ₀f.2 g (hVC hg))
    have hCS : ∀ S ∈ I₂.minimalPrimes, S ≤ C → S ∈ S_good := by
      intro S hSmin hSC
      by_contra hnot
      exact havoidS γ₀ hγ₀f.1 S hSmin hnot (fun g hg => hγ₀f.2 g (hSC hg))
    have hFprime : Prime F := UniqueFactorizationMonoid.irreducible_iff_prime.mp hFirr
    have hFsp : (Ideal.span ({F} : Set GeoJets5Alg)).IsPrime :=
      (Ideal.span_singleton_prime hFirr.ne_zero).mpr hFprime
    have hFdim : (MvPolynomial.affineHilbertPolynomial (Ideal.span ({F} : Set GeoJets5Alg))).natDegree = 4 := by
      have hminF : Ideal.span ({F} : Set GeoJets5Alg) ∈ (Ideal.span ({F} : Set GeoJets5Alg)).minimalPrimes :=
        ⟨⟨hFsp, le_rfl⟩, fun _ h _ => h.2⟩
      have h1 := MvPolynomial.natDegree_affineHilbertPolynomial_add_one_of_mem_minimalPrimes_span_singleton
        hFirr.ne_zero hminF
      rw [Nat.card_fin] at h1; omega
    have hJ₂C : J₂ ≤ C := le_sup_left.trans hCmin.1.2
    have hI₂C : I₂ ≤ C := (le_filterMinimalPrimes I₂ S_good).trans hJ₂C
    obtain ⟨S, hSmin, hSC⟩ := Ideal.exists_minimalPrimes_le hI₂C
    have : S.IsPrime := hSmin.1.1
    have hSgood : S ∈ S_good := hCS S hSmin hSC
    have hS_dim : (MvPolynomial.affineHilbertPolynomial S).natDegree = 2 := by
      have hI₁S : I₁ ≤ S := (le_filterMinimalPrimes I₁ V_good).trans (le_sup_left.trans hSmin.1.2)
      obtain ⟨V, hVmin, hVS⟩ := Ideal.exists_minimalPrimes_le hI₁S
      have : V.IsPrime := hVmin.1.1
      have hVgood : V ∈ V_good := hCV V hVmin (hVS.trans hSC)
      have hVdim : (MvPolynomial.affineHilbertPolynomial V).natDegree = 3 := by
        have hdrop := MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one hQ₁ hVmin
        omega
      have hJ₁leV : J₁ ≤ V := by
        intro g hg
        simp only [J₁, filterMinimalPrimes, Ideal.mem_iInf] at hg
        have hgV := hg V hVgood hVmin.1.1
        have hle_m : I₁.map (algebraMap GeoJets5Alg (Localization.AtPrime V)) ≤
            maximalIdeal (Localization.AtPrime V) := by
          rw [← Localization.AtPrime.map_eq_maximalIdeal]; exact Ideal.map_mono hVmin.1.2
        exact (comap_maximalIdeal_atPrime V) ▸ (Ideal.comap_mono hle_m hgV)
      have hSminVQ₂ : S ∈ (V ⊔ Ideal.span {Q₂}).minimalPrimes := by
        refine ⟨⟨hSmin.1.1, sup_le hVS (le_sup_right.trans hSmin.1.2)⟩, fun Q hQ hQS => ?_⟩
        exact hSmin.2 ⟨hQ.1, sup_le (hJ₁leV.trans (le_sup_left.trans hQ.2)) (le_sup_right.trans hQ.2)⟩ hQS
      have hdrop2 := MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one (hQ₂ V hVgood) hSminVQ₂
      omega
    have hJ₂leS : J₂ ≤ S := by
      intro g hg
      simp only [J₂, filterMinimalPrimes, Ideal.mem_iInf] at hg
      have hgS := hg S hSgood hSmin.1.1
      have hle_m : I₂.map (algebraMap GeoJets5Alg (Localization.AtPrime S)) ≤
          maximalIdeal (Localization.AtPrime S) := by
        rw [← Localization.AtPrime.map_eq_maximalIdeal]; exact Ideal.map_mono hSmin.1.2
      exact (comap_maximalIdeal_atPrime S) ▸ (Ideal.comap_mono hle_m hgS)
    have hCminSQ₃ : C ∈ (S ⊔ Ideal.span {Q₃}).minimalPrimes := by
      refine ⟨⟨hCp, sup_le hSC (le_sup_right.trans hCmin.1.2)⟩, fun Q hQ hQC => ?_⟩
      exact hCmin.2 ⟨hQ.1, sup_le (hJ₂leS.trans (le_sup_left.trans hQ.2)) (le_sup_right.trans hQ.2)⟩ hQC
    have hCdim : (MvPolynomial.affineHilbertPolynomial C).natDegree = 1 := by
      have hdrop3 := MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one (hQ₃ S hSgood) hCminSQ₃
      omega
    have hCht4 : C.height = 4 := by
      have h5 := prime_natDegree_add_height_toNat_eq_five C
      have hne := prime_height_ne_top_5D C
      rw [← ENat.natCast_toNat hne]; exact_mod_cast (by omega : C.height.toNat = 4)
    have hcw1 : 1 ≤ Koala6978.Jet4.AlgGeo.cycleWeight I₃ C := by
      have hfin : Koala6978.Jet4.AlgGeo.cycleLength I₃ C ≠ ⊤ :=
        (Koala6978.Jet4.AlgGeo.coefficient_budget_any 1 I₃ hbez.1).1 C hCmin
      have hpos : (1 : ℕ∞) ≤ Koala6978.Jet4.AlgGeo.cycleLength I₃ C := by
        unfold Koala6978.Jet4.AlgGeo.cycleLength
        have hle_m : I₃.map (algebraMap GeoJets5Alg (Localization.AtPrime C)) ≤
            maximalIdeal (Localization.AtPrime C) := by
          rw [← Localization.AtPrime.map_eq_maximalIdeal]; exact Ideal.map_mono hCmin.1.2
        have h1 : (1 : ℕ∞) = Module.length (Localization.AtPrime C)
            (IsLocalRing.ResidueField (Localization.AtPrime C)) := by
          rw [Module.length_eq_of_surjective IsLocalRing.residue_surjective, Module.length_eq_one]
        rw [h1]
        exact Module.length_le_of_surjective (Submodule.factor hle_m) (Submodule.factor_surjective hle_m)
      unfold Koala6978.Jet4.AlgGeo.cycleWeight
      rw [dite_eq_left hCp]
      simpa using ENat.toNat_le_toNat hpos hfin
    exact ⟨hCmin, hCht4, hCdim, hcw1, hCV, hCS⟩
  -- Split `C_all` into `Set B` (all 3 `VanishesTo C Q_i L_i`) and `Set A` (at least one fails `VanishesTo`)!
  let C_B := C_all.filter fun C => VanishesTo C Q₁ L₁ ∧ VanishesTo C Q₂ L₂ ∧ VanishesTo C Q₃ L₃
  let C_A := C_all.filter fun C => ¬ (VanishesTo C Q₁ L₁ ∧ VanishesTo C Q₂ L₂ ∧ VanishesTo C Q₃ L₃)
  let Γ_A := C_A.biUnion hit
  let Γ_B := C_B.biUnion hit
  have hcovAB : Γ ⊆ Γ_A ∪ Γ_B := by
    intro γ hγ
    obtain ⟨C, hCC, hγC⟩ := Finset.mem_biUnion.mp (hcover_all hγ)
    by_cases hv : VanishesTo C Q₁ L₁ ∧ VanishesTo C Q₂ L₂ ∧ VanishesTo C Q₃ L₃
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨C, Finset.mem_filter.mpr ⟨hCC, hv⟩, hγC⟩)
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨C, Finset.mem_filter.mpr ⟨hCC, hv⟩, hγC⟩)
  -- Bound `Γ_A.card ≤ B * Mmax`!
  have hΓA : Γ_A.card ≤ B * Mmax := by
    have hpartA (C : Ideal GeoJets5Alg) (hC : C ∈ C_A) :
        ((hit C).card : ℚ) ≤ (Koala6978.Jet4.AlgGeo.cycleWeight I₃ C : ℚ) *
          (MvPolynomial.affineHilbertPolynomial C).coeff 1 * (Mmax : ℚ) := by
      have hCf := Finset.mem_filter.mp hC
      obtain ⟨hCmin, _, hCdim, hcw1, _, _⟩ := hC_props C hCf.1
      have hCp : C.IsPrime := hCmin.1.1
      have hsub : hit C ⊆ Γ := Finset.filter_subset _ _
      -- Extract a proper Hasse derivative `Q_cut ∉ C` of one of `Q₁, Q₂, Q₃` vanishing on `hit C`!
      have hex_cut : ∃ Q_cut : GeoJets5Alg, Q_cut ∉ C ∧ Q_cut.totalDegree ≤ Mmax ∧
          ∀ γ ∈ hit C, evalAlg5 (K1_13.extend (s γ)) Q_cut = 0 := by
        have hfail := hCf.2
        by_cases h1 : VanishesTo C Q₁ L₁
        · by_cases h2 : VanishesTo C Q₂ L₂
          · have h3 : ¬ VanishesTo C Q₃ L₃ := fun h3 => hfail ⟨h1, h2, h3⟩
            obtain ⟨α, hαlt, hαnot, _⟩ := exists_proper_hasse_cut hCp h3
            exact ⟨hasseDeriv α Q₃, hαnot, (hasseDeriv_totalDegree_le α Q₃).trans
              ((le_max_right _ _).trans (le_max_right _ _)),
              fun γ hγ => hord_eval (hord₃ γ (hsub hγ)) α hαlt⟩
          · obtain ⟨α, hαlt, hαnot, _⟩ := exists_proper_hasse_cut hCp h2
            exact ⟨hasseDeriv α Q₂, hαnot, (hasseDeriv_totalDegree_le α Q₂).trans
              ((le_max_left _ _).trans (le_max_right _ _)),
              fun γ hγ => hord_eval (hord₂ γ (hsub hγ)) α hαlt⟩
        · obtain ⟨α, hαlt, hαnot, _⟩ := exists_proper_hasse_cut hCp h1
          exact ⟨hasseDeriv α Q₁, hαnot, (hasseDeriv_totalDegree_le α Q₁).trans (le_max_left _ _),
            fun γ hγ => hord_eval (hord₁ γ (hsub hγ)) α hαlt⟩
      obtain ⟨Q_cut, hQnot, hQdeg, hQon⟩ := hex_cut
      have hzero := zeroDim_cut_card_le_alg5 (hm.mono hsub) hCp hCdim.le hQnot
        (fun γ hγ => (Finset.mem_filter.mp hγ).2) hQon
      have hc1_eq : (MvPolynomial.affineHilbertPolynomial C).coeff 1 = MvPolynomial.affineDegree C := by
        rw [MvPolynomial.affineDegree, hCdim, Polynomial.leadingCoeff, hCdim]; simp
      have hcw1q : (1 : ℚ) ≤ (Koala6978.Jet4.AlgGeo.cycleWeight I₃ C : ℚ) := by exact_mod_cast hcw1
      calc ((hit C).card : ℚ)
          ≤ MvPolynomial.affineDegree C * (Q_cut.totalDegree : ℚ) := hzero
        _ ≤ MvPolynomial.affineDegree C * (Mmax : ℚ) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hQdeg) (MvPolynomial.affineDegree_nonneg C)
        _ = 1 * (MvPolynomial.affineHilbertPolynomial C).coeff 1 * (Mmax : ℚ) := by rw [hc1_eq]; ring
        _ ≤ (Koala6978.Jet4.AlgGeo.cycleWeight I₃ C : ℚ) *
              (MvPolynomial.affineHilbertPolynomial C).coeff 1 * (Mmax : ℚ) := by
            have hnn : 0 ≤ (MvPolynomial.affineHilbertPolynomial C).coeff 1 := by
              rw [hc1_eq]; exact MvPolynomial.affineDegree_nonneg C
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcw1q hnn) (Nat.cast_nonneg _)
    have hq : (Γ_A.card : ℚ) ≤ ((B * Mmax : ℕ) : ℚ) := by
      calc (Γ_A.card : ℚ)
          ≤ ((∑ C ∈ C_A, (hit C).card : ℕ) : ℚ) := by exact_mod_cast Finset.card_biUnion_le
        _ = ∑ C ∈ C_A, ((hit C).card : ℚ) := by push_cast; rfl
        _ ≤ ∑ C ∈ C_A, (Koala6978.Jet4.AlgGeo.cycleWeight I₃ C : ℚ) *
              (MvPolynomial.affineHilbertPolynomial C).coeff 1 * (Mmax : ℚ) := Finset.sum_le_sum hpartA
        _ = (∑ C ∈ C_A, (Koala6978.Jet4.AlgGeo.cycleWeight I₃ C : ℚ) *
              (MvPolynomial.affineHilbertPolynomial C).coeff 1) * (Mmax : ℚ) := (Finset.sum_mul ..).symm
        _ ≤ (∑ C ∈ I₃.minimalPrimesFinset, (Koala6978.Jet4.AlgGeo.cycleWeight I₃ C : ℚ) *
              (MvPolynomial.affineHilbertPolynomial C).coeff 1) * (Mmax : ℚ) := by
            refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) (Nat.cast_nonneg _)
            · intro C hC; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).1
            · intro C hC _
              have hCm := Ideal.mem_minimalPrimesFinset.mp hC
              have hc1_nn : 0 ≤ (MvPolynomial.affineHilbertPolynomial C).coeff 1 := by
                have hle1 : (MvPolynomial.affineHilbertPolynomial C).natDegree ≤ 1 :=
                  (MvPolynomial.natDegree_affineHilbertPolynomial_le_of_le hCm.1.2).trans hbez.1
                by_cases hd1 : (MvPolynomial.affineHilbertPolynomial C).natDegree = 1
                · have := MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos hCm.1.1.ne_top
                  simpa [Polynomial.leadingCoeff, hd1] using this.le
                · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
              exact mul_nonneg (Nat.cast_nonneg _) hc1_nn
        _ ≤ ((F.totalDegree : ℚ) * (Q₁.totalDegree : ℚ) * (Q₂.totalDegree : ℚ) * (Q₃.totalDegree : ℚ)) *
              (Mmax : ℚ) := mul_le_mul_of_nonneg_right hbez.2 (Nat.cast_nonneg _)
        _ = ((B * Mmax : ℕ) : ℚ) := by simp only [B]; push_cast; ring
    exact_mod_cast hq
  -- Bound `∑_{C ∈ C_B} deg(C) ≤ D_B = B / (L₁ * L₂ * L₃)` using `local_length_4_5D`!
  have hsumB : (∑ C ∈ C_B, (MvPolynomial.affineDegree C).ceil.toNat) ≤ D_B ∧ C_B.card ≤ D_B := by
    have hmult (C : Ideal GeoJets5Alg) (hC : C ∈ C_B) :
        L₁ * L₂ * L₃ ≤ Koala6978.Jet4.AlgGeo.cycleWeight I₃ C ∧
        1 ≤ (MvPolynomial.affineDegree C).ceil.toNat ∧
        ((MvPolynomial.affineDegree C).ceil.toNat : ℚ) =
          (MvPolynomial.affineHilbertPolynomial C).coeff 1 := by
      have hCf := Finset.mem_filter.mp hC
      obtain ⟨hCmin, hCht4, hCdim, _, hCV, hCS⟩ := hC_props C hCf.1
      have hCp : C.IsPrime := hCmin.1.1
      obtain ⟨hV₁, hV₂, hV₃⟩ := hCf.2
      have hloc_eq := localize_I3_eq_span_four hFirr hQ₁ V_good hVsub hQ₂ S_good hSsub hQ₃
        hCp hCht4 hCmin hCV hCS
      let Fvec : Fin 4 → GeoJets5Alg := ![F, Q₁, Q₂, Q₃]
      let avec : Fin 4 → ℕ := ![1, L₁, L₂, L₃]
      have hminFvec : C ∈ (Ideal.span (Set.range Fvec)).minimalPrimes := by
        -- Since `(I₃)_C = (span Fvec)_C`, `C` is minimal over `span Fvec`!
        have hle_C : Ideal.span (Set.range Fvec) ≤ C := by
          apply Ideal.span_le.mpr
          rintro _ ⟨i, rfl⟩
          have hmem_loc : algebraMap GeoJets5Alg (Localization.AtPrime C) (Fvec i) ∈
              maximalIdeal (Localization.AtPrime C) := by
            have h1 : algebraMap GeoJets5Alg (Localization.AtPrime C) (Fvec i) ∈
                (Ideal.span (Set.range Fvec)).map (algebraMap GeoJets5Alg (Localization.AtPrime C)) :=
              Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨i, rfl⟩)
            rw [← hloc_eq] at h1
            have h2 : I₃.map (algebraMap GeoJets5Alg (Localization.AtPrime C)) ≤
                maximalIdeal (Localization.AtPrime C) := by
              rw [← Localization.AtPrime.map_eq_maximalIdeal]; exact Ideal.map_mono hCmin.1.2
            exact h2 h1
          exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime C) C _).mp hmem_loc
        refine ⟨⟨hCp, hle_C⟩, fun Q hQ hQC => ?_⟩
        -- Map `Q ≤ C` to `R_C`: `(I₃)_C = (span Fvec)_C ≤ Q_C ≤ m_C`, so since `C ∈ I₃.minimalPrimes`, `Q_C = m_C`, hence `Q = C`!
        have hQmap_p : (Q.map (algebraMap GeoJets5Alg (Localization.AtPrime C))).IsPrime :=
          IsLocalization.isPrime_of_isPrime_disjoint C.primeCompl _ Q hQ.1
            (Set.disjoint_left.mpr fun s hs hsQ => hs (hQC hsQ))
        have hQmap_ge : I₃.map (algebraMap GeoJets5Alg (Localization.AtPrime C)) ≤
            Q.map (algebraMap GeoJets5Alg (Localization.AtPrime C)) := by
          rw [hloc_eq]; exact Ideal.map_mono hQ.2
        have hQcom : (Q.map (algebraMap GeoJets5Alg (Localization.AtPrime C))).comap
            (algebraMap GeoJets5Alg (Localization.AtPrime C)) = Q :=
          comap_map_of_isPrime_disjoint_loc C.primeCompl _ hQ.1
            (Set.disjoint_left.mpr fun s hs hsQ => hs (hQC hsQ))
        have hI₃leQ : I₃ ≤ Q := hQcom ▸ (Ideal.le_comap_map.trans (Ideal.comap_mono hQmap_ge))
        exact hCmin.2 ⟨hQ.1, hI₃leQ⟩ hQC
      have ha_pos : ∀ i : Fin 4, 0 < avec i := by intro i; fin_cases i <;> simp [avec] <;> omega
      have hv_pow : ∀ i : Fin 4, algebraMap GeoJets5Alg (Localization.AtPrime C) (Fvec i) ∈
          maximalIdeal (Localization.AtPrime C) ^ (avec i) := by
        intro i; fin_cases i
        · change algebraMap GeoJets5Alg (Localization.AtPrime C) F ∈
            maximalIdeal (Localization.AtPrime C) ^ 1
          rw [pow_one]
          have hF_in_C : F ∈ C := (le_sup_left : Ideal.span ({F} : Set GeoJets5Alg) ≤ I₁).trans
            ((le_filterMinimalPrimes I₁ V_good).trans ((le_sup_left : J₁ ≤ I₂).trans
              ((le_filterMinimalPrimes I₂ S_good).trans (le_sup_left.trans hCmin.1.2))))
            (Ideal.subset_span (Set.mem_singleton F))
          exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime C) C F).mpr hF_in_C
        · exact mem_maximalIdeal_pow_of_vanishesTo hV₁
        · exact mem_maximalIdeal_pow_of_vanishesTo hV₂
        · exact mem_maximalIdeal_pow_of_vanishesTo hV₃
      have hlen4 := local_length_4_5D hCp hCht4 Fvec avec hminFvec ha_pos hv_pow
      have hprod_eq : ∏ i : Fin 4, avec i = L₁ * L₂ * L₃ := by
        simp [avec, Fin.prod_univ_four, mul_assoc]
      rw [hprod_eq] at hlen4
      have hcl_eq : Koala6978.Jet4.AlgGeo.cycleLength I₃ C =
          Koala6978.Jet4.AlgGeo.cycleLength (Ideal.span (Set.range Fvec)) C := by
        unfold Koala6978.Jet4.AlgGeo.cycleLength
        rw [hloc_eq]
      have hfin : Koala6978.Jet4.AlgGeo.cycleLength I₃ C ≠ ⊤ :=
        (Koala6978.Jet4.AlgGeo.coefficient_budget_any 1 I₃ hbez.1).1 C hCmin
      have hcw_ge : L₁ * L₂ * L₃ ≤ Koala6978.Jet4.AlgGeo.cycleWeight I₃ C := by
        unfold Koala6978.Jet4.AlgGeo.cycleWeight
        rw [dite_eq_left hCp]
        have h1 : ((L₁ * L₂ * L₃ : ℕ) : ℕ∞) ≤ Koala6978.Jet4.AlgGeo.cycleLength I₃ C := hcl_eq ▸ hlen4
        simpa using ENat.toNat_le_toNat h1 hfin
      obtain ⟨d, hd1, had, hceil⟩ := affineDegree_curve_nat_ge_one hCp hCdim
      have hc1_eq : (MvPolynomial.affineHilbertPolynomial C).coeff 1 = MvPolynomial.affineDegree C := by
        rw [MvPolynomial.affineDegree, hCdim, Polynomial.leadingCoeff, hCdim]; simp
      exact ⟨hcw_ge, hceil ▸ hd1, by rw [hceil, hc1_eq, had]⟩
    have hmul_le : (L₁ * L₂ * L₃) * (∑ C ∈ C_B, (MvPolynomial.affineDegree C).ceil.toNat) ≤ B := by
      have hq : (((L₁ * L₂ * L₃) * (∑ C ∈ C_B, (MvPolynomial.affineDegree C).ceil.toNat) : ℕ) : ℚ) ≤ (B : ℚ) := by
        calc (((L₁ * L₂ * L₃) * (∑ C ∈ C_B, (MvPolynomial.affineDegree C).ceil.toNat) : ℕ) : ℚ)
            = ∑ C ∈ C_B, ((L₁ * L₂ * L₃ : ℕ) : ℚ) * ((MvPolynomial.affineDegree C).ceil.toNat : ℚ) := by
              push_cast; rw [Finset.mul_sum]
          _ ≤ ∑ C ∈ C_B, (Koala6978.Jet4.AlgGeo.cycleWeight I₃ C : ℚ) *
                (MvPolynomial.affineHilbertPolynomial C).coeff 1 := by
              refine Finset.sum_le_sum fun C hC => ?_
              obtain ⟨hcw, _, hdeg⟩ := hmult C hC
              rw [hdeg]
              have hnn : 0 ≤ (MvPolynomial.affineHilbertPolynomial C).coeff 1 := by
                rw [← hdeg]; exact Nat.cast_nonneg _
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcw) hnn
          _ ≤ ∑ C ∈ I₃.minimalPrimesFinset, (Koala6978.Jet4.AlgGeo.cycleWeight I₃ C : ℚ) *
                (MvPolynomial.affineHilbertPolynomial C).coeff 1 := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
              · intro C hC; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).1
              · intro C hC _
                have hCm := Ideal.mem_minimalPrimesFinset.mp hC
                have hle1 : (MvPolynomial.affineHilbertPolynomial C).natDegree ≤ 1 :=
                  (MvPolynomial.natDegree_affineHilbertPolynomial_le_of_le hCm.1.2).trans hbez.1
                have hc1_nn : 0 ≤ (MvPolynomial.affineHilbertPolynomial C).coeff 1 := by
                  by_cases hd1 : (MvPolynomial.affineHilbertPolynomial C).natDegree = 1
                  · have := MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos hCm.1.1.ne_top
                    simpa [Polynomial.leadingCoeff, hd1] using this.le
                  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
                exact mul_nonneg (Nat.cast_nonneg _) hc1_nn
          _ ≤ (F.totalDegree : ℚ) * (Q₁.totalDegree : ℚ) * (Q₂.totalDegree : ℚ) * (Q₃.totalDegree : ℚ) := hbez.2
          _ = (B : ℚ) := by simp only [B]; push_cast; ring
      exact_mod_cast hq
    have hLpos : 0 < L₁ * L₂ * L₃ := by positivity
    have hsum_le : (∑ C ∈ C_B, (MvPolynomial.affineDegree C).ceil.toNat) ≤ D_B :=
      (Nat.le_div_iff_mul_le hLpos).mpr (by simpa [mul_comm] using hmul_le)
    have hcard_le : C_B.card ≤ ∑ C ∈ C_B, (MvPolynomial.affineDegree C).ceil.toNat := by
      calc C_B.card = ∑ _ ∈ C_B, 1 := by simp
        _ ≤ ∑ C ∈ C_B, (MvPolynomial.affineDegree C).ceil.toNat :=
            Finset.sum_le_sum fun C hC => (hmult C hC).2.1
    exact ⟨hsum_le, hcard_le.trans hsum_le⟩
  -- Bound `Γ_B.card` via `curve_taylor_chart_bound_5D_alg`!
  have hΓB_sub : Γ_B ⊆ Γ := Finset.biUnion_subset.mpr fun C _ => Finset.filter_subset _ _
  have hΓB_tay := curve_taylor_chart_bound_5D_alg (hm.mono hΓB_sub) f
    (fun γ hγ => hon_f γ (hΓB_sub hγ)) (fun γ hγ => hreg_f γ (hΓB_sub hγ))
    C_B (fun C hC => by
      obtain ⟨hCm, _, hCd, _, _, _⟩ := hC_props C (Finset.mem_filter.mp hC).1
      exact ⟨hCm.1.1, hCd.le⟩)
    (fun γ hγ => by
      obtain ⟨C, hCB, hγC⟩ := Finset.mem_biUnion.mp hγ
      exact ⟨C, hCB, (Finset.mem_filter.mp hγC).2⟩)
  have hΓB : Γ_B.card ≤ (82492 * (2 * 133459 * f.totalDegree * D_B) + 46194 * D_B) / 46194 := by
    have h1 : 46194 * Γ_B.card ≤ 82492 * (2 * 133459 * f.totalDegree * D_B) + 46194 * D_B := by
      have hmul1 := Nat.mul_le_mul_left (82492 * (2 * 133459 * f.totalDegree)) hsumB.1
      have hmul2 := Nat.mul_le_mul_left 46194 hsumB.2
      have h2 : 46194 * Γ_B.card ≤
          82492 * (2 * 133459 * f.totalDegree * ∑ P ∈ C_B, (MvPolynomial.affineDegree P).ceil.toNat) +
            46194 * C_B.card := hΓB_tay
      calc 46194 * Γ_B.card
          ≤ 82492 * (2 * 133459 * f.totalDegree * ∑ P ∈ C_B, (MvPolynomial.affineDegree P).ceil.toNat) +
              46194 * C_B.card := h2
        _ ≤ 82492 * (2 * 133459 * f.totalDegree * D_B) + 46194 * D_B := by
              have ha : 82492 * (2 * 133459 * f.totalDegree * ∑ P ∈ C_B, (MvPolynomial.affineDegree P).ceil.toNat) ≤
                  82492 * (2 * 133459 * f.totalDegree * D_B) := by
                simpa [mul_assoc] using hmul1
              omega
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 46194)).mpr (by simpa [mul_comm] using h1)
  have htot := (Finset.card_le_card hcovAB).trans (Finset.card_union_le Γ_A Γ_B)
  omega

end
end UnmixedFilterAndCompleteIntersection

end Koala6978.Jet4.Descent

end
