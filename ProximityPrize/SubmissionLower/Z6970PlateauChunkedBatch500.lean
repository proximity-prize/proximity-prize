import ProximityPrize.SubmissionLower.Bundle6970_b40f827c7a689676
import ProximityPrize.SubmissionLower.Z6970PlateauFastPath
set_option Elab.async false

-- merged module Bundle6970_4f8f215cdc98af46
section Merged_Bundle6970_4f8f215cdc98af46

section Pack_Z6970PlateauChunkedBatch180

set_option Elab.async false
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

set_option Elab.async false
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

set_option Elab.async false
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

set_option Elab.async false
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

set_option Elab.async false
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

set_option Elab.async false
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

set_option Elab.async false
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

set_option Elab.async false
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

set_option Elab.async false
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

set_option Elab.async false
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

set_option Elab.async false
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

set_option Elab.async false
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

set_option Elab.async false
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

set_option Elab.async false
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

set_option Elab.async false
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

set_option Elab.async false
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

set_option Elab.async false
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

set_option Elab.async false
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

set_option Elab.async false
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

set_option Elab.async false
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

set_option Elab.async false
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

set_option Elab.async false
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

set_option Elab.async false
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

set_option Elab.async false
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

set_option Elab.async false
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

set_option Elab.async false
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

set_option Elab.async false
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

set_option Elab.async false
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

set_option Elab.async false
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

set_option Elab.async false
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

set_option Elab.async false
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

set_option Elab.async false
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

set_option Elab.async false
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

set_option Elab.async false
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

set_option Elab.async false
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

set_option Elab.async false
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

set_option Elab.async false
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

set_option Elab.async false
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
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 30000
namespace ExpandedPlateauSum6970
theorem priceRow500 : row 500 = 27208296914 := by decide +kernel
end ExpandedPlateauSum6970

end Merged_Z6970PlateauPriceRow500

-- merged module Z6970PlateauLast
section Merged_Z6970PlateauLast

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970

theorem oneChunk500 : chunk 500 1 = 27208296914 := (chunk_one 500).trans priceRow500

end ExpandedPlateauSum6970

end Merged_Z6970PlateauLast

-- merged module Z6970PlateauChunkedBatch500
section Merged_Z6970PlateauChunkedBatch500

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace ExpandedPlateauSum6970


end ExpandedPlateauSum6970

end Merged_Z6970PlateauChunkedBatch500
