import ProximityPrize.SubmissionLower.MiddleClosingRegularCache7045Bundle002
import ProximityPrize.SubmissionLower.MiddleClosingRegularCache7045Bundle003
import ProximityPrize.SubmissionLower.MiddleHighRegularCache7045Bundle001
import ProximityPrize.SubmissionLower.MiddleHighRegularCache7045Bundle002
import ProximityPrize.SubmissionLower.MiddleRegularCache7045Bundle001
import ProximityPrize.SubmissionLower.AnchorStatsTail7034
import ProximityPrize.SubmissionLower.PackedRankData7040Part002
import ProximityPrize.SubmissionLower.PackedRankData7040Part000
import ProximityPrize.SubmissionLower.PackedRankData7040Part001
import ProximityPrize.SubmissionLower.PackedRankData7040Part003

section BundlePiece0

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.UpperRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q0 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_79_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData436
def tailRank_79_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData153
theorem rank_eq_79_42 : buildWUTables 79 42 = (baseRank_79_42, tailRank_79_42) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_79_42
theorem groupStats_241_79_42 : statsWU 241 79 42 = (332100, 46352960, 16987120, 7649770980) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_241_79_42
theorem groupStats_242_79_42 : statsWU 242 79 42 = (333740, 46749840, 17073220, 7745815940) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_242_79_42
theorem groupStats_243_79_42 : statsWU 243 79 42 = (335380, 47148360, 17159320, 7842656300) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_243_79_42
theorem groupStats_244_79_42 : statsWU 244 79 42 = (337020, 47548520, 17245420, 7940295340) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_244_79_42
theorem groupStats_245_79_42 : statsWU 245 79 42 = (338660, 47950320, 17331520, 8038736340) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_245_79_42
theorem groupStats_246_79_42 : statsWU 246 79 42 = (340300, 48353760, 17417620, 8137982580) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_246_79_42
theorem groupStats_247_79_42 : statsWU 247 79 42 = (341940, 48758840, 17503720, 8238037340) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_247_79_42
theorem groupStats_248_79_42 : statsWU 248 79 42 = (343580, 49165560, 17589820, 8338903900) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_248_79_42
theorem groupStats_250_79_42 : statsWU 250 79 42 = (346860, 49983920, 17762020, 8543085540) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_250_79_42
theorem groupStats_251_79_42 : statsWU 251 79 42 = (348500, 50395560, 17848120, 8646407180) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_251_79_42
theorem groupStats_252_79_42 : statsWU 252 79 42 = (350140, 50808840, 17934220, 8750553740) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_252_79_42
theorem groupStats_253_79_42 : statsWU 253 79 42 = (351780, 51223760, 18020320, 8855528500) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_253_79_42
theorem groupStats_257_79_42 : statsWU 257 79 42 = (358340, 52899840, 18364720, 9283775140) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_257_79_42
theorem groupStats_258_79_42 : statsWU 258 79 42 = (359980, 53322960, 18450820, 9392940100) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_258_79_42
theorem groupStats_261_79_42 : statsWU 261 79 42 = (364900, 54602160, 18709120, 9725535380) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_79_42
theorem groupStats_262_79_42 : statsWU 262 79 42 = (366540, 55031840, 18795220, 9838111540) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_79_42
theorem groupStats_263_79_42 : statsWU 263 79 42 = (368180, 55463160, 18881320, 9951548700) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_79_42
theorem groupStats_264_79_42 : statsWU 264 79 42 = (369820, 55896120, 18967420, 10065850140) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_79_42
theorem groupStats_265_79_42 : statsWU 265 79 42 = (371460, 56330720, 19053520, 10181019140) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_79_42
theorem groupStats_271_79_42 : statsWU 271 79 42 = (381300, 58972760, 19570120, 10890435580) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_271_79_42
theorem groupStats_272_79_42 : statsWU 272 79 42 = (382940, 59418840, 19656220, 11011769340) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_272_79_42
theorem groupStats_273_79_42 : statsWU 273 79 42 = (384580, 59866560, 19742320, 11133996900) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_273_79_42
theorem groupStats_274_79_42 : statsWU 274 79 42 = (386220, 60315920, 19828420, 11257121540) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_79_42
theorem groupStats_275_79_42 : statsWU 275 79 42 = (387860, 60766920, 19914520, 11381146540) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_275_79_42
theorem groupStats_276_79_42 : statsWU 276 79 42 = (389500, 61219560, 20000620, 11506075180) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_276_79_42
theorem groupStats_277_79_42 : statsWU 277 79 42 = (391140, 61673840, 20086720, 11631910740) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_277_79_42
theorem groupStats_278_79_42 : statsWU 278 79 42 = (392780, 62129760, 20172820, 11758656500) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_278_79_42
theorem groupStats_279_79_42 : statsWU 279 79 42 = (394420, 62587320, 20258920, 11886315740) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_279_79_42
theorem groupStats_280_79_42 : statsWU 280 79 42 = (396060, 63046520, 20345020, 12014891740) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_280_79_42

def baseRank_80_36 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData437
def tailRank_80_36 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData132
theorem rank_eq_80_36 : buildWUTables 80 36 = (baseRank_80_36, tailRank_80_36) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_80_36
theorem groupStats_217_80_36 : statsWU 217 80 36 = (296370, 37848225, 15217212, 5657636145) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_217_80_36
theorem groupStats_255_80_36 : statsWU 255 80 36 = (359640, 52811580, 18566304, 9204077820) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_255_80_36

def baseRank_80_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData438
def tailRank_80_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData139
theorem rank_eq_80_37 : buildWUTables 80 37 = (baseRank_80_37, tailRank_80_37) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_80_37
theorem groupStats_267_80_37 : statsWU 267 80 37 = (381216, 58281322, 19746776, 10615111254) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_80_37
theorem groupStats_268_80_37 : statsWU 268 80 37 = (382888, 58729418, 19835449, 10735200982) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_80_37
theorem groupStats_269_80_37 : statsWU 269 80 37 = (384560, 59179186, 19924122, 10856188574) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_80_37
theorem groupStats_270_80_37 : statsWU 270 80 37 = (386232, 59630626, 20012795, 10978077374) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_270_80_37
theorem groupStats_271_80_37 : statsWU 271 80 37 = (387904, 60083738, 20101468, 11100870726) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_271_80_37
theorem groupStats_272_80_37 : statsWU 272 80 37 = (389576, 60538522, 20190141, 11224571974) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_272_80_37
theorem groupStats_273_80_37 : statsWU 273 80 37 = (391248, 60994978, 20278814, 11349184462) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_273_80_37
theorem groupStats_274_80_37 : statsWU 274 80 37 = (392920, 61453106, 20367487, 11474711534) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_80_37

def baseRank_80_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData439
def tailRank_80_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData147
theorem rank_eq_80_38 : buildWUTables 80 38 = (baseRank_80_38, tailRank_80_38) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_80_38
theorem groupStats_267_80_38 : statsWU 267 80 38 = (382356, 58456307, 19835686, 10646910209) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_80_38
theorem groupStats_268_80_38 : statsWU 268 80 38 = (384033, 58905743, 19924749, 10767359057) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_80_38
theorem groupStats_269_80_38 : statsWU 269 80 38 = (385710, 59356856, 20013812, 10888708454) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_80_38
theorem groupStats_270_80_38 : statsWU 270 80 38 = (387387, 59809646, 20102875, 11010961754) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_270_80_38
theorem groupStats_271_80_38 : statsWU 271 80 38 = (389064, 60264113, 20191938, 11134122311) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_271_80_38
theorem groupStats_272_80_38 : statsWU 272 80 38 = (390741, 60720257, 20281001, 11258193479) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_272_80_38
theorem groupStats_273_80_38 : statsWU 273 80 38 = (392418, 61178078, 20370064, 11383178612) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_273_80_38
theorem groupStats_274_80_38 : statsWU 274 80 38 = (394095, 61637576, 20459127, 11509081064) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_80_38

def baseRank_80_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData440
def tailRank_80_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData154
theorem rank_eq_80_39 : buildWUTables 80 39 = (baseRank_80_39, tailRank_80_39) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_80_39
theorem groupStats_243_80_39 : statsWU 243 80 39 = (342720, 48259540, 17746520, 8031958060) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_243_80_39
theorem groupStats_244_80_39 : statsWU 244 80 39 = (344400, 48669460, 17835820, 8131978540) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_244_80_39
theorem groupStats_245_80_39 : statsWU 245 80 39 = (346080, 49081060, 17925120, 8232820540) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_245_80_39
theorem groupStats_249_80_39 : statsWU 249 80 39 = (352800, 50744260, 18282320, 8644470940) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_249_80_39
theorem groupStats_257_80_39 : statsWU 257 80 39 = (366240, 54151300, 18996720, 9508226140) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_257_80_39
theorem groupStats_258_80_39 : statsWU 258 80 39 = (367920, 54584740, 19086020, 9620053660) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_258_80_39
theorem groupStats_259_80_39 : statsWU 259 80 39 = (369600, 55019860, 19175320, 9732749740) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_80_39
theorem groupStats_260_80_39 : statsWU 260 80 39 = (371280, 55456660, 19264620, 9846317740) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_260_80_39
theorem groupStats_261_80_39 : statsWU 261 80 39 = (372960, 55895140, 19353920, 9960761020) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_80_39
theorem groupStats_262_80_39 : statsWU 262 80 39 = (374640, 56335300, 19443220, 10076082940) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_80_39
theorem groupStats_265_80_39 : statsWU 265 80 39 = (379680, 57665860, 19711120, 10427354140) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_80_39
theorem groupStats_266_80_39 : statsWU 266 80 39 = (381360, 58112740, 19800420, 10546224220) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_80_39
theorem groupStats_267_80_39 : statsWU 267 80 39 = (383040, 58561300, 19889720, 10665989740) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_80_39
theorem groupStats_268_80_39 : statsWU 268 80 39 = (384720, 59011540, 19979020, 10786654060) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_80_39
theorem groupStats_269_80_39 : statsWU 269 80 39 = (386400, 59463460, 20068320, 10908220540) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_80_39
theorem groupStats_270_80_39 : statsWU 270 80 39 = (388080, 59917060, 20157620, 11030692540) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_270_80_39
theorem groupStats_271_80_39 : statsWU 271 80 39 = (389760, 60372340, 20246920, 11154073420) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_271_80_39
theorem groupStats_272_80_39 : statsWU 272 80 39 = (391440, 60829300, 20336220, 11278366540) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_272_80_39
theorem groupStats_273_80_39 : statsWU 273 80 39 = (393120, 61287940, 20425520, 11403575260) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_273_80_39
theorem groupStats_274_80_39 : statsWU 274 80 39 = (394800, 61748260, 20514820, 11529702940) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_80_39
theorem groupStats_275_80_39 : statsWU 275 80 39 = (396480, 62210260, 20604120, 11656752940) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_275_80_39


end Koala7000.Anchor25QCert.UpperRegularCache7045

end BundlePiece0

section BundlePiece1

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.UpperRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q1 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_80_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData441
def tailRank_80_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData160
theorem rank_eq_80_40 : buildWUTables 80 40 = (baseRank_80_40, tailRank_80_40) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_80_40
theorem groupStats_243_80_40 : statsWU 243 80 40 = (342924, 48288406, 17762840, 8036750054) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_243_80_40
theorem groupStats_244_80_40 : statsWU 244 80 40 = (344605, 48698570, 17852220, 8136830070) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_244_80_40
theorem groupStats_247_80_40 : statsWU 247 80 40 = (349648, 49939148, 18120360, 8442015620) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_247_80_40
theorem groupStats_256_80_40 : statsWU 256 80 40 = (364777, 53751656, 18924780, 9402868496) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_256_80_40
theorem groupStats_257_80_40 : statsWU 257 80 40 = (366458, 54183673, 19014160, 9513896865) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_257_80_40
theorem groupStats_258_80_40 : statsWU 258 80 40 = (368139, 54617371, 19103540, 9625790949) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_258_80_40
theorem groupStats_259_80_40 : statsWU 259 80 40 = (369820, 55052750, 19192920, 9738554110) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_80_40
theorem groupStats_260_80_40 : statsWU 260 80 40 = (371501, 55489810, 19282300, 9852189710) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_260_80_40
theorem groupStats_261_80_40 : statsWU 261 80 40 = (373182, 55928551, 19371680, 9966701111) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_80_40
theorem groupStats_262_80_40 : statsWU 262 80 40 = (374863, 56368973, 19461060, 10082091675) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_80_40
theorem groupStats_263_80_40 : statsWU 263 80 40 = (376544, 56811076, 19550440, 10198364764) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_80_40
theorem groupStats_266_80_40 : statsWU 266 80 40 = (381587, 58147471, 19818580, 10552512801) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_80_40
theorem groupStats_267_80_40 : statsWU 267 80 40 = (383268, 58596298, 19907960, 10672349610) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_80_40
theorem groupStats_268_80_40 : statsWU 268 80 40 = (384949, 59046806, 19997340, 10793085754) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_80_40
theorem groupStats_269_80_40 : statsWU 269 80 40 = (386630, 59498995, 20086720, 10914724595) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_80_40
theorem groupStats_270_80_40 : statsWU 270 80 40 = (388311, 59952865, 20176100, 11037269495) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_270_80_40
theorem groupStats_271_80_40 : statsWU 271 80 40 = (389992, 60408416, 20265480, 11160723816) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_271_80_40
theorem groupStats_272_80_40 : statsWU 272 80 40 = (391673, 60865648, 20354860, 11285090920) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_272_80_40
theorem groupStats_273_80_40 : statsWU 273 80 40 = (393354, 61324561, 20444240, 11410374169) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_273_80_40
theorem groupStats_274_80_40 : statsWU 274 80 40 = (395035, 61785155, 20533620, 11536576925) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_80_40

def baseRank_80_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData441
def tailRank_80_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData160
theorem rank_eq_80_41 : buildWUTables 80 41 = (baseRank_80_41, tailRank_80_41) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_80_41
theorem groupStats_243_80_41 : statsWU 243 80 41 = (342924, 48288406, 17762840, 8036750054) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_243_80_41
theorem groupStats_244_80_41 : statsWU 244 80 41 = (344605, 48698570, 17852220, 8136830070) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_244_80_41
theorem groupStats_246_80_41 : statsWU 246 80 41 = (347967, 49523941, 18030980, 8339459491) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_246_80_41
theorem groupStats_256_80_41 : statsWU 256 80 41 = (364777, 53751656, 18924780, 9402868496) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_256_80_41
theorem groupStats_257_80_41 : statsWU 257 80 41 = (366458, 54183673, 19014160, 9513896865) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_257_80_41
theorem groupStats_258_80_41 : statsWU 258 80 41 = (368139, 54617371, 19103540, 9625790949) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_258_80_41
theorem groupStats_259_80_41 : statsWU 259 80 41 = (369820, 55052750, 19192920, 9738554110) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_80_41
theorem groupStats_260_80_41 : statsWU 260 80 41 = (371501, 55489810, 19282300, 9852189710) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_260_80_41
theorem groupStats_261_80_41 : statsWU 261 80 41 = (373182, 55928551, 19371680, 9966701111) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_80_41
theorem groupStats_262_80_41 : statsWU 262 80 41 = (374863, 56368973, 19461060, 10082091675) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_262_80_41
theorem groupStats_263_80_41 : statsWU 263 80 41 = (376544, 56811076, 19550440, 10198364764) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_80_41
theorem groupStats_264_80_41 : statsWU 264 80 41 = (378225, 57254860, 19639820, 10315523740) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_80_41
theorem groupStats_266_80_41 : statsWU 266 80 41 = (381587, 58147471, 19818580, 10552512801) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_80_41
theorem groupStats_267_80_41 : statsWU 267 80 41 = (383268, 58596298, 19907960, 10672349610) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_80_41
theorem groupStats_268_80_41 : statsWU 268 80 41 = (384949, 59046806, 19997340, 10793085754) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_80_41
theorem groupStats_269_80_41 : statsWU 269 80 41 = (386630, 59498995, 20086720, 10914724595) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_80_41
theorem groupStats_270_80_41 : statsWU 270 80 41 = (388311, 59952865, 20176100, 11037269495) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_270_80_41
theorem groupStats_271_80_41 : statsWU 271 80 41 = (389992, 60408416, 20265480, 11160723816) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_271_80_41
theorem groupStats_272_80_41 : statsWU 272 80 41 = (391673, 60865648, 20354860, 11285090920) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_272_80_41
theorem groupStats_273_80_41 : statsWU 273 80 41 = (393354, 61324561, 20444240, 11410374169) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_273_80_41

def baseRank_80_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData441
def tailRank_80_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData160
theorem rank_eq_80_42 : buildWUTables 80 42 = (baseRank_80_42, tailRank_80_42) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_80_42
theorem groupStats_243_80_42 : statsWU 243 80 42 = (342924, 48288406, 17762840, 8036750054) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_243_80_42
theorem groupStats_244_80_42 : statsWU 244 80 42 = (344605, 48698570, 17852220, 8136830070) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_244_80_42
theorem groupStats_246_80_42 : statsWU 246 80 42 = (347967, 49523941, 18030980, 8339459491) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_246_80_42
theorem groupStats_248_80_42 : statsWU 248 80 42 = (351329, 50356036, 18209740, 8545403844) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_248_80_42
theorem groupStats_255_80_42 : statsWU 255 80 42 = (363096, 53321320, 18835400, 9292702480) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_255_80_42
theorem groupStats_256_80_42 : statsWU 256 80 42 = (364777, 53751656, 18924780, 9402868496) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_256_80_42
theorem groupStats_257_80_42 : statsWU 257 80 42 = (366458, 54183673, 19014160, 9513896865) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_257_80_42
theorem groupStats_258_80_42 : statsWU 258 80 42 = (368139, 54617371, 19103540, 9625790949) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_258_80_42
theorem groupStats_259_80_42 : statsWU 259 80 42 = (369820, 55052750, 19192920, 9738554110) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_80_42
theorem groupStats_260_80_42 : statsWU 260 80 42 = (371501, 55489810, 19282300, 9852189710) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_260_80_42
theorem groupStats_261_80_42 : statsWU 261 80 42 = (373182, 55928551, 19371680, 9966701111) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_80_42
theorem groupStats_262_80_42 : statsWU 262 80 42 = (374863, 56368973, 19461060, 10082091675) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_262_80_42
theorem groupStats_263_80_42 : statsWU 263 80 42 = (376544, 56811076, 19550440, 10198364764) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_80_42
theorem groupStats_264_80_42 : statsWU 264 80 42 = (378225, 57254860, 19639820, 10315523740) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_80_42
theorem groupStats_266_80_42 : statsWU 266 80 42 = (381587, 58147471, 19818580, 10552512801) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_80_42
theorem groupStats_267_80_42 : statsWU 267 80 42 = (383268, 58596298, 19907960, 10672349610) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_80_42
theorem groupStats_268_80_42 : statsWU 268 80 42 = (384949, 59046806, 19997340, 10793085754) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_80_42
theorem groupStats_269_80_42 : statsWU 269 80 42 = (386630, 59498995, 20086720, 10914724595) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_80_42
theorem groupStats_270_80_42 : statsWU 270 80 42 = (388311, 59952865, 20176100, 11037269495) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_270_80_42
theorem groupStats_271_80_42 : statsWU 271 80 42 = (389992, 60408416, 20265480, 11160723816) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_271_80_42
theorem groupStats_272_80_42 : statsWU 272 80 42 = (391673, 60865648, 20354860, 11285090920) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_272_80_42
theorem groupStats_273_80_42 : statsWU 273 80 42 = (393354, 61324561, 20444240, 11410374169) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_273_80_42

def baseRank_81_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData442
def tailRank_81_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData140
theorem rank_eq_81_37 : buildWUTables 81 37 = (baseRank_81_37, tailRank_81_37) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_81_37
theorem groupStats_213_81_37 : statsWU 213 81 37 = (296685, 37357800, 15424751, 5490865290) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_213_81_37
theorem groupStats_237_81_37 : statsWU 237 81 37 = (337725, 46612320, 17626775, 7579726050) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_237_81_37
theorem groupStats_238_81_37 : statsWU 238 81 37 = (339435, 47019300, 17718526, 7676587290) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_238_81_37
theorem groupStats_263_81_37 : statsWU 263 81 37 = (382185, 57749550, 20012301, 10372103040) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_81_37
theorem groupStats_264_81_37 : statsWU 264 81 37 = (383895, 58200990, 20104052, 10491283200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_81_37
theorem groupStats_265_81_37 : statsWU 265 81 37 = (385605, 58654140, 20195803, 10611367950) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_81_37
theorem groupStats_266_81_37 : statsWU 266 81 37 = (387315, 59109000, 20287554, 10732360710) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_81_37
theorem groupStats_267_81_37 : statsWU 267 81 37 = (389025, 59565570, 20379305, 10854264900) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_81_37
theorem groupStats_268_81_37 : statsWU 268 81 37 = (390735, 60023850, 20471056, 10977083940) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_81_37
theorem groupStats_286_81_37 : statsWU 286 81 37 = (421515, 68565300, 22122574, 13348164810) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_286_81_37
theorem groupStats_287_81_37 : statsWU 287 81 37 = (423225, 69056070, 22214325, 13489015800) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_287_81_37
theorem groupStats_288_81_37 : statsWU 288 81 37 = (424935, 69548550, 22306076, 13630850040) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_288_81_37
theorem groupStats_289_81_37 : statsWU 289 81 37 = (426645, 70042740, 22397827, 13773670950) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_289_81_37
theorem groupStats_290_81_37 : statsWU 290 81 37 = (428355, 70538640, 22489578, 13917481950) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_290_81_37
theorem groupStats_291_81_37 : statsWU 291 81 37 = (430065, 71036250, 22581329, 14062286460) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_291_81_37
theorem groupStats_292_81_37 : statsWU 292 81 37 = (431775, 71535570, 22673080, 14208087900) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_292_81_37
theorem groupStats_293_81_37 : statsWU 293 81 37 = (433485, 72036600, 22764831, 14354889690) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_293_81_37
theorem groupStats_294_81_37 : statsWU 294 81 37 = (435195, 72539340, 22856582, 14502695250) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_294_81_37

def baseRank_81_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData443
def tailRank_81_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData148
theorem rank_eq_81_38 : buildWUTables 81 38 = (baseRank_81_38, tailRank_81_38) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_81_38
theorem groupStats_212_81_38 : statsWU 212 81 38 = (296010, 37124230, 15414230, 5432346920) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_212_81_38
theorem groupStats_213_81_38 : statsWU 213 81 38 = (297726, 37489738, 15506452, 5510200124) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_213_81_38
theorem groupStats_237_81_38 : statsWU 237 81 38 = (338910, 46776730, 17719780, 7606390220) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_237_81_38
theorem groupStats_262_81_38 : statsWU 262 81 38 = (381810, 57501730, 20025330, 10289871020) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_81_38
theorem groupStats_263_81_38 : statsWU 263 81 38 = (383526, 57953038, 20117552, 10408565024) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_81_38
theorem groupStats_264_81_38 : statsWU 264 81 38 = (385242, 58406062, 20209774, 10528163360) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_81_38
theorem groupStats_265_81_38 : statsWU 265 81 38 = (386958, 58860802, 20301996, 10648669460) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_81_38
theorem groupStats_266_81_38 : statsWU 266 81 38 = (388674, 59317258, 20394218, 10770086756) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_81_38
theorem groupStats_267_81_38 : statsWU 267 81 38 = (390390, 59775430, 20486440, 10892418680) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_81_38
theorem groupStats_268_81_38 : statsWU 268 81 38 = (392106, 60235318, 20578662, 11015668664) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_81_38
theorem groupStats_269_81_38 : statsWU 269 81 38 = (393822, 60696922, 20670884, 11139840140) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_81_38
theorem groupStats_285_81_38 : statsWU 285 81 38 = (421278, 68315962, 22146436, 13254707180) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_285_81_38
theorem groupStats_286_81_38 : statsWU 286 81 38 = (422994, 68806738, 22238658, 13395069116) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_286_81_38
theorem groupStats_287_81_38 : statsWU 287 81 38 = (424710, 69299230, 22330880, 13536414320) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_287_81_38
theorem groupStats_288_81_38 : statsWU 288 81 38 = (426426, 69793438, 22423102, 13678746224) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_288_81_38
theorem groupStats_289_81_38 : statsWU 289 81 38 = (428142, 70289362, 22515324, 13822068260) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_289_81_38
theorem groupStats_290_81_38 : statsWU 290 81 38 = (429858, 70787002, 22607546, 13966383860) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_290_81_38
theorem groupStats_291_81_38 : statsWU 291 81 38 = (431574, 71286358, 22699768, 14111696456) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_291_81_38
theorem groupStats_292_81_38 : statsWU 292 81 38 = (433290, 71787430, 22791990, 14258009480) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_292_81_38
theorem groupStats_293_81_38 : statsWU 293 81 38 = (435006, 72290218, 22884212, 14405326364) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_293_81_38
theorem groupStats_299_81_38 : statsWU 299 81 38 = (445302, 75342982, 23437544, 15310500920) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_299_81_38


end Koala7000.Anchor25QCert.UpperRegularCache7045

end BundlePiece1

section BundlePiece2

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.UpperRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q2 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_81_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData444
def tailRank_81_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData155
theorem rank_eq_81_39 : buildWUTables 81 39 = (baseRank_81_39, tailRank_81_39) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_81_39
theorem groupStats_212_81_39 : statsWU 212 81 39 = (296700, 37211340, 15469080, 5445055600) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_212_81_39
theorem groupStats_213_81_39 : statsWU 213 81 39 = (298420, 37577700, 15561620, 5523090280) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_213_81_39
theorem groupStats_237_81_39 : statsWU 237 81 39 = (339700, 46886340, 17782580, 7624166600) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_237_81_39
theorem groupStats_262_81_39 : statsWU 262 81 39 = (382700, 57636340, 20096080, 10313902600) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_81_39
theorem groupStats_263_81_39 : statsWU 263 81 39 = (384420, 58088700, 20188620, 10432873280) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_81_39
theorem groupStats_264_81_39 : statsWU 264 81 39 = (386140, 58542780, 20281160, 10552750400) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_81_39
theorem groupStats_265_81_39 : statsWU 265 81 39 = (387860, 58998580, 20373700, 10673537400) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_81_39
theorem groupStats_266_81_39 : statsWU 266 81 39 = (389580, 59456100, 20466240, 10795237720) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_81_39
theorem groupStats_267_81_39 : statsWU 267 81 39 = (391300, 59915340, 20558780, 10917854800) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_81_39
theorem groupStats_284_81_39 : statsWU 284 81 39 = (420540, 67985580, 22131960, 13145942800) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_284_81_39
theorem groupStats_285_81_39 : statsWU 285 81 39 = (422260, 68475780, 22224500, 13285649800) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_285_81_39
theorem groupStats_286_81_39 : statsWU 286 81 39 = (423980, 68967700, 22317040, 13426338920) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_286_81_39
theorem groupStats_287_81_39 : statsWU 287 81 39 = (425700, 69461340, 22409580, 13568013600) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_287_81_39
theorem groupStats_288_81_39 : statsWU 288 81 39 = (427420, 69956700, 22502120, 13710677280) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_288_81_39
theorem groupStats_289_81_39 : statsWU 289 81 39 = (429140, 70453780, 22594660, 13854333400) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_289_81_39
theorem groupStats_290_81_39 : statsWU 290 81 39 = (430860, 70952580, 22687200, 13998985400) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_290_81_39
theorem groupStats_291_81_39 : statsWU 291 81 39 = (432580, 71453100, 22779740, 14144636720) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_291_81_39
theorem groupStats_292_81_39 : statsWU 292 81 39 = (434300, 71955340, 22872280, 14291290800) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_292_81_39

def baseRank_81_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData445
def tailRank_81_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData161
theorem rank_eq_81_40 : buildWUTables 81 40 = (baseRank_81_40, tailRank_81_40) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_81_40
theorem groupStats_237_81_40 : statsWU 237 81 40 = (340095, 46941146, 17814377, 7633054870) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_237_81_40
theorem groupStats_243_81_40 : statsWU 243 81 40 = (350427, 49425992, 18370583, 8230690468) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_243_81_40
theorem groupStats_256_81_40 : statsWU 256 81 40 = (372813, 55022492, 19575696, 9630128872) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_256_81_40
theorem groupStats_257_81_40 : statsWU 257 81 40 = (374535, 55465046, 19668397, 9743865250) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_257_81_40
theorem groupStats_258_81_40 : statsWU 258 81 40 = (376257, 55909322, 19761098, 9858488458) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_258_81_40
theorem groupStats_259_81_40 : statsWU 259 81 40 = (377979, 56355320, 19853799, 9974001940) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_81_40
theorem groupStats_260_81_40 : statsWU 260 81 40 = (379701, 56803040, 19946500, 10090409140) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_260_81_40
theorem groupStats_261_81_40 : statsWU 261 81 40 = (381423, 57252482, 20039201, 10207713502) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_81_40
theorem groupStats_262_81_40 : statsWU 262 81 40 = (383145, 57703646, 20131902, 10325918470) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_81_40
theorem groupStats_263_81_40 : statsWU 263 81 40 = (384867, 58156532, 20224603, 10445027488) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_81_40
theorem groupStats_264_81_40 : statsWU 264 81 40 = (386589, 58611140, 20317304, 10565044000) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_81_40
theorem groupStats_265_81_40 : statsWU 265 81 40 = (388311, 59067470, 20410005, 10685971450) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_81_40
theorem groupStats_266_81_40 : statsWU 266 81 40 = (390033, 59525522, 20502706, 10807813282) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_81_40
theorem groupStats_267_81_40 : statsWU 267 81 40 = (391755, 59985296, 20595407, 10930572940) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_81_40
theorem groupStats_268_81_40 : statsWU 268 81 40 = (393477, 60446792, 20688108, 11054253868) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_81_40
theorem groupStats_269_81_40 : statsWU 269 81 40 = (395199, 60910010, 20780809, 11178859510) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_81_40
theorem groupStats_270_81_40 : statsWU 270 81 40 = (396921, 61374950, 20873510, 11304393310) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_270_81_40
theorem groupStats_277_81_40 : statsWU 277 81 40 = (408975, 64677746, 21522417, 12209407630) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_277_81_40
theorem groupStats_280_81_40 : statsWU 280 81 40 = (414141, 66119060, 21800520, 12611537680) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_280_81_40
theorem groupStats_281_81_40 : statsWU 281 81 40 = (415863, 66602942, 21893221, 12747508522) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_281_81_40
theorem groupStats_284_81_40 : statsWU 284 81 40 = (421029, 68064920, 22171324, 13161251740) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_284_81_40
theorem groupStats_285_81_40 : statsWU 285 81 40 = (422751, 68555690, 22264025, 13301121190) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_285_81_40
theorem groupStats_286_81_40 : statsWU 286 81 40 = (424473, 69048182, 22356726, 13441973902) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_286_81_40
theorem groupStats_287_81_40 : statsWU 287 81 40 = (426195, 69542396, 22449427, 13583813320) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_287_81_40
theorem groupStats_288_81_40 : statsWU 288 81 40 = (427917, 70038332, 22542128, 13726642888) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_288_81_40
theorem groupStats_289_81_40 : statsWU 289 81 40 = (429639, 70535990, 22634829, 13870466050) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_289_81_40
theorem groupStats_290_81_40 : statsWU 290 81 40 = (431361, 71035370, 22727530, 14015286250) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_290_81_40
theorem groupStats_291_81_40 : statsWU 291 81 40 = (433083, 71536472, 22820231, 14161106932) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_291_81_40

def baseRank_81_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData445
def tailRank_81_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData161
theorem rank_eq_81_41 : buildWUTables 81 41 = (baseRank_81_41, tailRank_81_41) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_81_41
theorem groupStats_237_81_41 : statsWU 237 81 41 = (340095, 46941146, 17814377, 7633054870) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_237_81_41
theorem groupStats_242_81_41 : statsWU 242 81 41 = (348705, 49007546, 18277882, 8129008090) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_242_81_41
theorem groupStats_243_81_41 : statsWU 243 81 41 = (350427, 49425992, 18370583, 8230690468) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_243_81_41
theorem groupStats_256_81_41 : statsWU 256 81 41 = (372813, 55022492, 19575696, 9630128872) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_256_81_41
theorem groupStats_257_81_41 : statsWU 257 81 41 = (374535, 55465046, 19668397, 9743865250) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_257_81_41
theorem groupStats_258_81_41 : statsWU 258 81 41 = (376257, 55909322, 19761098, 9858488458) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_258_81_41
theorem groupStats_259_81_41 : statsWU 259 81 41 = (377979, 56355320, 19853799, 9974001940) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_81_41
theorem groupStats_261_81_41 : statsWU 261 81 41 = (381423, 57252482, 20039201, 10207713502) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_81_41
theorem groupStats_262_81_41 : statsWU 262 81 41 = (383145, 57703646, 20131902, 10325918470) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_81_41
theorem groupStats_263_81_41 : statsWU 263 81 41 = (384867, 58156532, 20224603, 10445027488) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_81_41
theorem groupStats_264_81_41 : statsWU 264 81 41 = (386589, 58611140, 20317304, 10565044000) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_81_41
theorem groupStats_265_81_41 : statsWU 265 81 41 = (388311, 59067470, 20410005, 10685971450) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_81_41
theorem groupStats_266_81_41 : statsWU 266 81 41 = (390033, 59525522, 20502706, 10807813282) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_81_41
theorem groupStats_267_81_41 : statsWU 267 81 41 = (391755, 59985296, 20595407, 10930572940) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_81_41
theorem groupStats_268_81_41 : statsWU 268 81 41 = (393477, 60446792, 20688108, 11054253868) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_81_41
theorem groupStats_269_81_41 : statsWU 269 81 41 = (395199, 60910010, 20780809, 11178859510) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_81_41
theorem groupStats_276_81_41 : statsWU 276 81 41 = (407253, 64200752, 21429716, 12077280292) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_276_81_41
theorem groupStats_280_81_41 : statsWU 280 81 41 = (414141, 66119060, 21800520, 12611537680) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_280_81_41
theorem groupStats_281_81_41 : statsWU 281 81 41 = (415863, 66602942, 21893221, 12747508522) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_281_81_41
theorem groupStats_284_81_41 : statsWU 284 81 41 = (421029, 68064920, 22171324, 13161251740) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_284_81_41
theorem groupStats_285_81_41 : statsWU 285 81 41 = (422751, 68555690, 22264025, 13301121190) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_285_81_41
theorem groupStats_286_81_41 : statsWU 286 81 41 = (424473, 69048182, 22356726, 13441973902) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_286_81_41
theorem groupStats_287_81_41 : statsWU 287 81 41 = (426195, 69542396, 22449427, 13583813320) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_287_81_41
theorem groupStats_288_81_41 : statsWU 288 81 41 = (427917, 70038332, 22542128, 13726642888) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_288_81_41
theorem groupStats_289_81_41 : statsWU 289 81 41 = (429639, 70535990, 22634829, 13870466050) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_289_81_41
theorem groupStats_290_81_41 : statsWU 290 81 41 = (431361, 71035370, 22727530, 14015286250) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_290_81_41

def baseRank_81_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData445
def tailRank_81_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData161
theorem rank_eq_81_42 : buildWUTables 81 42 = (baseRank_81_42, tailRank_81_42) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_81_42
theorem groupStats_242_81_42 : statsWU 242 81 42 = (348705, 49007546, 18277882, 8129008090) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_242_81_42
theorem groupStats_256_81_42 : statsWU 256 81 42 = (372813, 55022492, 19575696, 9630128872) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_256_81_42
theorem groupStats_257_81_42 : statsWU 257 81 42 = (374535, 55465046, 19668397, 9743865250) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_257_81_42
theorem groupStats_258_81_42 : statsWU 258 81 42 = (376257, 55909322, 19761098, 9858488458) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_258_81_42
theorem groupStats_259_81_42 : statsWU 259 81 42 = (377979, 56355320, 19853799, 9974001940) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_81_42
theorem groupStats_261_81_42 : statsWU 261 81 42 = (381423, 57252482, 20039201, 10207713502) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_81_42
theorem groupStats_262_81_42 : statsWU 262 81 42 = (383145, 57703646, 20131902, 10325918470) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_81_42
theorem groupStats_263_81_42 : statsWU 263 81 42 = (384867, 58156532, 20224603, 10445027488) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_81_42
theorem groupStats_264_81_42 : statsWU 264 81 42 = (386589, 58611140, 20317304, 10565044000) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_81_42
theorem groupStats_265_81_42 : statsWU 265 81 42 = (388311, 59067470, 20410005, 10685971450) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_81_42
theorem groupStats_266_81_42 : statsWU 266 81 42 = (390033, 59525522, 20502706, 10807813282) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_81_42
theorem groupStats_267_81_42 : statsWU 267 81 42 = (391755, 59985296, 20595407, 10930572940) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_81_42
theorem groupStats_268_81_42 : statsWU 268 81 42 = (393477, 60446792, 20688108, 11054253868) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_81_42
theorem groupStats_276_81_42 : statsWU 276 81 42 = (407253, 64200752, 21429716, 12077280292) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_276_81_42
theorem groupStats_280_81_42 : statsWU 280 81 42 = (414141, 66119060, 21800520, 12611537680) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_280_81_42
theorem groupStats_281_81_42 : statsWU 281 81 42 = (415863, 66602942, 21893221, 12747508522) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_281_81_42
theorem groupStats_284_81_42 : statsWU 284 81 42 = (421029, 68064920, 22171324, 13161251740) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_284_81_42
theorem groupStats_285_81_42 : statsWU 285 81 42 = (422751, 68555690, 22264025, 13301121190) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_285_81_42
theorem groupStats_286_81_42 : statsWU 286 81 42 = (424473, 69048182, 22356726, 13441973902) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_286_81_42
theorem groupStats_287_81_42 : statsWU 287 81 42 = (426195, 69542396, 22449427, 13583813320) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_287_81_42
theorem groupStats_288_81_42 : statsWU 288 81 42 = (427917, 70038332, 22542128, 13726642888) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_288_81_42
theorem groupStats_289_81_42 : statsWU 289 81 42 = (429639, 70535990, 22634829, 13870466050) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_289_81_42

def baseRank_82_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData446
def tailRank_82_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData141
theorem rank_eq_82_37 : buildWUTables 82 37 = (baseRank_82_37, tailRank_82_37) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_82_37
theorem groupStats_239_82_37 : statsWU 239 82 37 = (347852, 48440139, 18360251, 7944820379) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_239_82_37


end Koala7000.Anchor25QCert.UpperRegularCache7045

end BundlePiece2

section BundlePiece3

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.UpperRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q3 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_82_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData447
def tailRank_82_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData149
theorem rank_eq_82_38 : buildWUTables 82 38 = (baseRank_82_38, tailRank_82_38) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_82_38
theorem groupStats_233_82_38 : statsWU 233 82 38 = (338715, 46144800, 17897750, 7387721640) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_233_82_38
theorem groupStats_234_82_38 : statsWU 234 82 38 = (340470, 46555470, 17993170, 7483818420) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_234_82_38
theorem groupStats_235_82_38 : statsWU 235 82 38 = (342225, 46967895, 18088590, 7580738295) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_235_82_38
theorem groupStats_236_82_38 : statsWU 236 82 38 = (343980, 47382075, 18184010, 7678484775) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_236_82_38
theorem groupStats_237_82_38 : statsWU 237 82 38 = (345735, 47798010, 18279430, 7777061370) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_237_82_38
theorem groupStats_257_82_38 : statsWU 257 82 38 = (380835, 56485260, 20187830, 9928322820) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_257_82_38
theorem groupStats_258_82_38 : statsWU 258 82 38 = (382590, 56938050, 20283250, 10045142640) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_258_82_38
theorem groupStats_259_82_38 : statsWU 259 82 38 = (384345, 57392595, 20378670, 10162869795) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_82_38
theorem groupStats_260_82_38 : statsWU 260 82 38 = (386100, 57848895, 20474090, 10281507795) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_260_82_38
theorem groupStats_261_82_38 : statsWU 261 82 38 = (387855, 58306950, 20569510, 10401060150) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_82_38
theorem groupStats_262_82_38 : statsWU 262 82 38 = (389610, 58766760, 20664930, 10521530370) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_82_38
theorem groupStats_280_82_38 : statsWU 280 82 38 = (421200, 67343445, 22382490, 12850950645) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_280_82_38
theorem groupStats_283_82_38 : statsWU 283 82 38 = (426465, 68828175, 22668750, 13269648015) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_283_82_38
theorem groupStats_284_82_38 : statsWU 284 82 38 = (428220, 69326595, 22764170, 13411199295) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_284_82_38
theorem groupStats_285_82_38 : statsWU 285 82 38 = (429975, 69826770, 22859590, 13553749170) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_285_82_38
theorem groupStats_286_82_38 : statsWU 286 82 38 = (431730, 70328700, 22955010, 13697301150) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_286_82_38
theorem groupStats_287_82_38 : statsWU 287 82 38 = (433485, 70832385, 23050430, 13841858745) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_287_82_38
theorem groupStats_288_82_38 : statsWU 288 82 38 = (435240, 71337825, 23145850, 13987425465) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_288_82_38
theorem groupStats_289_82_38 : statsWU 289 82 38 = (436995, 71845020, 23241270, 14134004820) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_289_82_38
theorem groupStats_290_82_38 : statsWU 290 82 38 = (438750, 72353970, 23336690, 14281600320) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_290_82_38
theorem groupStats_291_82_38 : statsWU 291 82 38 = (440505, 72864675, 23432110, 14430215475) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_291_82_38

def baseRank_82_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData448
def tailRank_82_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData156
theorem rank_eq_82_39 : buildWUTables 82 39 = (baseRank_82_39, tailRank_82_39) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_82_39
private theorem baseStats_82_39 : tailBase 82 39 = (72160, 4142600, 3410300, 257617800) := by decide +kernel
private theorem plateStats_82_39 : tailPlate 82 39 = (1760, 95820) := by decide +kernel
theorem groupStats_233_82_39 : statsWU 233 82 39 = (339680, 46277000, 17974940, 7408828680) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_233_82_39
theorem groupStats_234_82_39 : statsWU 234 82 39 = (341440, 46688840, 18070760, 7505199240) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_234_82_39
theorem groupStats_235_82_39 : statsWU 235 82 39 = (343200, 47102440, 18166580, 7602395240) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_235_82_39
theorem groupStats_238_82_39 : statsWU 238 82 39 = (348480, 48353800, 18454040, 7898971080) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_238_82_39
theorem groupStats_248_82_39 : statsWU 248 82 39 = (366080, 52639400, 19412240, 8942659880) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_248_82_39
theorem groupStats_250_82_39 : statsWU 250 82 39 = (369600, 53517640, 19603880, 9161781640) :=
  statsWU_of_cached (by decide) baseStats_82_39 plateStats_82_39 (by decide +kernel)
theorem groupStats_257_82_39 : statsWU 257 82 39 = (381920, 56646920, 20274620, 9956668040) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_257_82_39
theorem groupStats_258_82_39 : statsWU 258 82 39 = (383680, 57101000, 20370440, 10073820680) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_258_82_39
theorem groupStats_259_82_39 : statsWU 259 82 39 = (385440, 57556840, 20466260, 10191883240) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_82_39
theorem groupStats_260_82_39 : statsWU 260 82 39 = (387200, 58014440, 20562080, 10310859240) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_260_82_39
theorem groupStats_261_82_39 : statsWU 261 82 39 = (388960, 58473800, 20657900, 10430752200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_82_39
theorem groupStats_262_82_39 : statsWU 262 82 39 = (390720, 58934920, 20753720, 10551565640) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_82_39
theorem groupStats_280_82_39 : statsWU 280 82 39 = (422400, 67536040, 22478480, 12887622440) :=
  Koala7000.Anchor25QCert.RegularCache7045.groupStats_280_82_39
theorem groupStats_283_82_39 : statsWU 283 82 39 = (427680, 69025000, 22765940, 13307512680) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_283_82_39
theorem groupStats_284_82_39 : statsWU 284 82 39 = (429440, 69524840, 22861760, 13449467240) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_284_82_39
theorem groupStats_285_82_39 : statsWU 285 82 39 = (431200, 70026440, 22957580, 13592423240) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_285_82_39
theorem groupStats_286_82_39 : statsWU 286 82 39 = (432960, 70529800, 23053400, 13736384200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_286_82_39
theorem groupStats_287_82_39 : statsWU 287 82 39 = (434720, 71034920, 23149220, 13881353640) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_287_82_39
theorem groupStats_288_82_39 : statsWU 288 82 39 = (436480, 71541800, 23245040, 14027335080) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_288_82_39
theorem groupStats_289_82_39 : statsWU 289 82 39 = (438240, 72050440, 23340860, 14174332040) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_289_82_39
theorem groupStats_290_82_39 : statsWU 290 82 39 = (440000, 72560840, 23436680, 14322348040) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_290_82_39
theorem groupStats_291_82_39 : statsWU 291 82 39 = (441760, 73073000, 23532500, 14471386600) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_291_82_39

def baseRank_82_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData449
def tailRank_82_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData162
theorem rank_eq_82_40 : buildWUTables 82 40 = (baseRank_82_40, tailRank_82_40) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_82_40
theorem groupStats_232_82_40 : statsWU 232 82 40 = (338496, 45945543, 17925774, 7325781559) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_232_82_40
theorem groupStats_233_82_40 : statsWU 233 82 40 = (340259, 46356322, 18021837, 7421493066) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_233_82_40
theorem groupStats_234_82_40 : statsWU 234 82 40 = (342022, 46768864, 18117900, 7518027894) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_234_82_40
theorem groupStats_235_82_40 : statsWU 235 82 40 = (343785, 47183169, 18213963, 7615389569) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_235_82_40
theorem groupStats_236_82_40 : statsWU 236 82 40 = (345548, 47599237, 18310026, 7713581617) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_236_82_40
theorem groupStats_237_82_40 : statsWU 237 82 40 = (347311, 48017068, 18406089, 7812607564) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_237_82_40
theorem groupStats_247_82_40 : statsWU 247 82 40 = (364941, 52292343, 19366719, 8849507199) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_247_82_40
theorem groupStats_250_82_40 : statsWU 250 82 40 = (370230, 53609304, 19654908, 9177434014) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_250_82_40
theorem groupStats_256_82_40 : statsWU 256 82 40 = (380808, 56290827, 20231286, 9857230947) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_256_82_40
theorem groupStats_257_82_40 : statsWU 257 82 40 = (382571, 56743918, 20327349, 9973675334) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_257_82_40
theorem groupStats_258_82_40 : statsWU 258 82 40 = (384334, 57198772, 20423412, 10091027666) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_258_82_40
theorem groupStats_259_82_40 : statsWU 259 82 40 = (386097, 57655389, 20519475, 10209291469) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_82_40
theorem groupStats_260_82_40 : statsWU 260 82 40 = (387860, 58113769, 20615538, 10328470269) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_260_82_40
theorem groupStats_261_82_40 : statsWU 261 82 40 = (389623, 58573912, 20711601, 10448567592) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_82_40
theorem groupStats_262_82_40 : statsWU 262 82 40 = (391386, 59035818, 20807664, 10569586964) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_82_40
theorem groupStats_263_82_40 : statsWU 263 82 40 = (393149, 59499487, 20903727, 10691531911) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_82_40
theorem groupStats_264_82_40 : statsWU 264 82 40 = (394912, 59964919, 20999790, 10814405959) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_82_40
theorem groupStats_265_82_40 : statsWU 265 82 40 = (396675, 60432114, 21095853, 10938212634) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_82_40
theorem groupStats_269_82_40 : statsWU 269 82 40 = (403727, 62318524, 21480105, 11442836124) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_82_40
theorem groupStats_270_82_40 : statsWU 270 82 40 = (405490, 62794534, 21576168, 11571358824) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_270_82_40
theorem groupStats_271_82_40 : statsWU 271 82 40 = (407253, 63272307, 21672231, 11700835307) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_271_82_40
theorem groupStats_272_82_40 : statsWU 272 82 40 = (409016, 63751843, 21768294, 11831269099) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_272_82_40
theorem groupStats_273_82_40 : statsWU 273 82 40 = (410779, 64233142, 21864357, 11962663726) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_273_82_40
theorem groupStats_274_82_40 : statsWU 274 82 40 = (412542, 64716204, 21960420, 12095022714) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_82_40
theorem groupStats_282_82_40 : statsWU 282 82 40 = (426646, 68644168, 22728924, 13189034734) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_282_82_40
theorem groupStats_283_82_40 : statsWU 283 82 40 = (428409, 69143097, 22824987, 13330231641) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_283_82_40
theorem groupStats_284_82_40 : statsWU 284 82 40 = (430172, 69643789, 22921050, 13472428169) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_284_82_40
theorem groupStats_285_82_40 : statsWU 285 82 40 = (431935, 70146244, 23017113, 13615627844) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_285_82_40
theorem groupStats_286_82_40 : statsWU 286 82 40 = (433698, 70650462, 23113176, 13759834192) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_286_82_40
theorem groupStats_287_82_40 : statsWU 287 82 40 = (435461, 71156443, 23209239, 13905050739) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_287_82_40
theorem groupStats_288_82_40 : statsWU 288 82 40 = (437224, 71664187, 23305302, 14051281011) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_288_82_40
theorem groupStats_289_82_40 : statsWU 289 82 40 = (438987, 72173694, 23401365, 14198528534) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_289_82_40
theorem groupStats_290_82_40 : statsWU 290 82 40 = (440750, 72684964, 23497428, 14346796834) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_290_82_40

def baseRank_82_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData450
def tailRank_82_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData170
theorem rank_eq_82_41 : buildWUTables 82 41 = (baseRank_82_41, tailRank_82_41) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_82_41
theorem groupStats_233_82_41 : statsWU 233 82 41 = (340452, 46382763, 18037663, 7425714555) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_233_82_41
theorem groupStats_234_82_41 : statsWU 234 82 41 = (342216, 46795539, 18133808, 7522304139) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_234_82_41
theorem groupStats_235_82_41 : statsWU 235 82 41 = (343980, 47210079, 18229953, 7619721039) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_235_82_41
theorem groupStats_236_82_41 : statsWU 236 82 41 = (345744, 47626383, 18326098, 7717968783) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_236_82_41
theorem groupStats_249_82_41 : statsWU 249 82 41 = (368676, 53198859, 19575983, 9072401499) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_249_82_41
theorem groupStats_256_82_41 : statsWU 256 82 41 = (381024, 56322903, 20248998, 9862834023) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_256_82_41
theorem groupStats_257_82_41 : statsWU 257 82 41 = (382788, 56776251, 20345143, 9979344459) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_257_82_41
theorem groupStats_258_82_41 : statsWU 258 82 41 = (384552, 57231363, 20441288, 10096763355) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_258_82_41
theorem groupStats_259_82_41 : statsWU 259 82 41 = (386316, 57688239, 20537433, 10215094239) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_82_41
theorem groupStats_260_82_41 : statsWU 260 82 41 = (388080, 58146879, 20633578, 10334340639) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_260_82_41
theorem groupStats_261_82_41 : statsWU 261 82 41 = (389844, 58607283, 20729723, 10454506083) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_82_41
theorem groupStats_262_82_41 : statsWU 262 82 41 = (391608, 59069451, 20825868, 10575594099) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_82_41
theorem groupStats_263_82_41 : statsWU 263 82 41 = (393372, 59533383, 20922013, 10697608215) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_82_41
theorem groupStats_264_82_41 : statsWU 264 82 41 = (395136, 59999079, 21018158, 10820551959) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_82_41
theorem groupStats_265_82_41 : statsWU 265 82 41 = (396900, 60466539, 21114303, 10944428859) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_82_41
theorem groupStats_270_82_41 : statsWU 270 82 41 = (405720, 62830299, 21595028, 11577934179) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_270_82_41
theorem groupStats_271_82_41 : statsWU 271 82 41 = (407484, 63308343, 21691173, 11707484103) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_271_82_41
theorem groupStats_272_82_41 : statsWU 272 82 41 = (409248, 63788151, 21787318, 11837991879) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_272_82_41
theorem groupStats_273_82_41 : statsWU 273 82 41 = (411012, 64269723, 21883463, 11969461035) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_273_82_41
theorem groupStats_282_82_41 : statsWU 282 82 41 = (426888, 68683251, 22748768, 13196527659) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_282_82_41
theorem groupStats_283_82_41 : statsWU 283 82 41 = (428652, 69182463, 22844913, 13337804655) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_283_82_41
theorem groupStats_284_82_41 : statsWU 284 82 41 = (430416, 69683439, 22941058, 13480081839) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_284_82_41
theorem groupStats_285_82_41 : statsWU 285 82 41 = (432180, 70186179, 23037203, 13623362739) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_285_82_41
theorem groupStats_286_82_41 : statsWU 286 82 41 = (433944, 70690683, 23133348, 13767650883) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_286_82_41
theorem groupStats_287_82_41 : statsWU 287 82 41 = (435708, 71196951, 23229493, 13912949799) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_287_82_41
theorem groupStats_288_82_41 : statsWU 288 82 41 = (437472, 71704983, 23325638, 14059263015) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_288_82_41
theorem groupStats_289_82_41 : statsWU 289 82 41 = (439236, 72214779, 23421783, 14206594059) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_289_82_41
theorem groupStats_290_82_41 : statsWU 290 82 41 = (441000, 72726339, 23517928, 14354946459) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_290_82_41

def baseRank_82_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData450
def tailRank_82_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData170
theorem rank_eq_82_42 : buildWUTables 82 42 = (baseRank_82_42, tailRank_82_42) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_82_42
theorem groupStats_233_82_42 : statsWU 233 82 42 = (340452, 46382763, 18037663, 7425714555) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_233_82_42
theorem groupStats_249_82_42 : statsWU 249 82 42 = (368676, 53198859, 19575983, 9072401499) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_249_82_42
theorem groupStats_256_82_42 : statsWU 256 82 42 = (381024, 56322903, 20248998, 9862834023) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_256_82_42
theorem groupStats_257_82_42 : statsWU 257 82 42 = (382788, 56776251, 20345143, 9979344459) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_257_82_42
theorem groupStats_258_82_42 : statsWU 258 82 42 = (384552, 57231363, 20441288, 10096763355) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_258_82_42
theorem groupStats_259_82_42 : statsWU 259 82 42 = (386316, 57688239, 20537433, 10215094239) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_82_42
theorem groupStats_260_82_42 : statsWU 260 82 42 = (388080, 58146879, 20633578, 10334340639) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_260_82_42
theorem groupStats_261_82_42 : statsWU 261 82 42 = (389844, 58607283, 20729723, 10454506083) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_82_42
theorem groupStats_262_82_42 : statsWU 262 82 42 = (391608, 59069451, 20825868, 10575594099) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_82_42
theorem groupStats_263_82_42 : statsWU 263 82 42 = (393372, 59533383, 20922013, 10697608215) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_82_42
theorem groupStats_264_82_42 : statsWU 264 82 42 = (395136, 59999079, 21018158, 10820551959) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_82_42
theorem groupStats_265_82_42 : statsWU 265 82 42 = (396900, 60466539, 21114303, 10944428859) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_82_42
theorem groupStats_266_82_42 : statsWU 266 82 42 = (398664, 60935763, 21210448, 11069242443) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_82_42
theorem groupStats_270_82_42 : statsWU 270 82 42 = (405720, 62830299, 21595028, 11577934179) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_270_82_42
theorem groupStats_271_82_42 : statsWU 271 82 42 = (407484, 63308343, 21691173, 11707484103) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_271_82_42
theorem groupStats_272_82_42 : statsWU 272 82 42 = (409248, 63788151, 21787318, 11837991879) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_272_82_42
theorem groupStats_277_82_42 : statsWU 277 82 42 = (418068, 66213651, 22268043, 12505022019) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_277_82_42
theorem groupStats_282_82_42 : statsWU 282 82 42 = (426888, 68683251, 22748768, 13196527659) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_282_82_42
theorem groupStats_283_82_42 : statsWU 283 82 42 = (428652, 69182463, 22844913, 13337804655) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_283_82_42
theorem groupStats_284_82_42 : statsWU 284 82 42 = (430416, 69683439, 22941058, 13480081839) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_284_82_42
theorem groupStats_285_82_42 : statsWU 285 82 42 = (432180, 70186179, 23037203, 13623362739) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_285_82_42
theorem groupStats_286_82_42 : statsWU 286 82 42 = (433944, 70690683, 23133348, 13767650883) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_286_82_42
theorem groupStats_287_82_42 : statsWU 287 82 42 = (435708, 71196951, 23229493, 13912949799) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_287_82_42
theorem groupStats_288_82_42 : statsWU 288 82 42 = (437472, 71704983, 23325638, 14059263015) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_288_82_42
theorem groupStats_289_82_42 : statsWU 289 82 42 = (439236, 72214779, 23421783, 14206594059) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_289_82_42
theorem groupStats_290_82_42 : statsWU 290 82 42 = (441000, 72726339, 23517928, 14354946459) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_290_82_42


end Koala7000.Anchor25QCert.UpperRegularCache7045

end BundlePiece3

section BundlePiece4

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.UpperRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q4 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_82_43 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData450
def tailRank_82_43 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData170
theorem rank_eq_82_43 : buildWUTables 82 43 = (baseRank_82_43, tailRank_82_43) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_82_43
theorem groupStats_233_82_43 : statsWU 233 82 43 = (340452, 46382763, 18037663, 7425714555) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_233_82_43

def baseRank_83_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData451
def tailRank_83_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData142
theorem rank_eq_83_37 : buildWUTables 83 37 = (baseRank_83_37, tailRank_83_37) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_83_37
theorem groupStats_230_83_37 : statsWU 230 83 37 = (338447, 45672485, 18031589, 7227424953) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_230_83_37
theorem groupStats_292_83_37 : statsWU 292 83 37 = (449179, 74628903, 24108891, 14834990183) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_292_83_37
theorem groupStats_293_83_37 : statsWU 293 83 37 = (450965, 75152201, 24206912, 14988316497) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_293_83_37

def baseRank_83_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData452
def tailRank_83_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData150
theorem rank_eq_83_38 : buildWUTables 83 38 = (baseRank_83_38, tailRank_83_38) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_83_38
theorem groupStats_223_83_38 : statsWU 223 83 38 = (327405, 43027595, 17461470, 6612745295) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_223_83_38
theorem groupStats_232_83_38 : statsWU 232 83 38 = (343551, 46708883, 18349383, 7452186599) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_232_83_38
theorem groupStats_233_83_38 : statsWU 233 83 38 = (345345, 47126885, 18448040, 7549581065) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_233_83_38
theorem groupStats_234_83_38 : statsWU 234 83 38 = (347139, 47546681, 18546697, 7647813329) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_234_83_38
theorem groupStats_235_83_38 : statsWU 235 83 38 = (348933, 47968271, 18645354, 7746886979) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_235_83_38
theorem groupStats_256_83_38 : statsWU 256 83 38 = (386607, 57236075, 20717151, 10028148143) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_256_83_38
theorem groupStats_257_83_38 : statsWU 257 83 38 = (388401, 57697133, 20815808, 10146640049) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_257_83_38
theorem groupStats_258_83_38 : statsWU 258 83 38 = (390195, 58159985, 20914465, 10266055865) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_258_83_38
theorem groupStats_259_83_38 : statsWU 259 83 38 = (391989, 58624631, 21013122, 10386399179) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_259_83_38
theorem groupStats_279_83_38 : statsWU 279 83 38 = (427869, 68294291, 22986262, 12993565559) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_279_83_38
theorem groupStats_280_83_38 : statsWU 280 83 38 = (429663, 68796611, 23084919, 13134215159) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_280_83_38
theorem groupStats_281_83_38 : statsWU 281 83 38 = (431457, 69300725, 23183576, 13275871193) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_281_83_38
theorem groupStats_282_83_38 : statsWU 282 83 38 = (433251, 69806633, 23282233, 13418537249) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_282_83_38
theorem groupStats_283_83_38 : statsWU 283 83 38 = (435045, 70314335, 23380890, 13562216915) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_283_83_38
theorem groupStats_284_83_38 : statsWU 284 83 38 = (436839, 70823831, 23479547, 13706913779) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_284_83_38
theorem groupStats_285_83_38 : statsWU 285 83 38 = (438633, 71335121, 23578204, 13852631429) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_285_83_38

def baseRank_83_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData453
def tailRank_83_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData157
theorem rank_eq_83_39 : buildWUTables 83 39 = (baseRank_83_39, tailRank_83_39) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_83_39
theorem groupStats_231_83_39 : statsWU 231 83 39 = (342900, 46448400, 18342720, 7380300900) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_231_83_39
theorem groupStats_232_83_39 : statsWU 232 83 39 = (344700, 46866000, 18441860, 7477184100) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_232_83_39
theorem groupStats_233_83_39 : statsWU 233 83 39 = (346500, 47285400, 18541000, 7574904300) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_233_83_39
theorem groupStats_234_83_39 : statsWU 234 83 39 = (348300, 47706600, 18640140, 7673465100) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_234_83_39
theorem groupStats_239_83_39 : statsWU 239 83 39 = (357300, 49839600, 19135840, 8179004100) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_239_83_39
theorem groupStats_246_83_39 : statsWU 246 83 39 = (369900, 52901400, 19829820, 8923071900) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_246_83_39
theorem groupStats_250_83_39 : statsWU 250 83 39 = (377100, 54690600, 20226380, 9367697100) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_250_83_39
theorem groupStats_256_83_39 : statsWU 256 83 39 = (387900, 57428400, 20821220, 10061760900) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_256_83_39
theorem groupStats_257_83_39 : statsWU 257 83 39 = (389700, 57891000, 20920360, 10180649100) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_257_83_39
theorem groupStats_258_83_39 : statsWU 258 83 39 = (391500, 58355400, 21019500, 10300464300) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_258_83_39
theorem groupStats_278_83_39 : statsWU 278 83 39 = (427500, 68021400, 23002300, 12896982300) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_278_83_39
theorem groupStats_279_83_39 : statsWU 279 83 39 = (429300, 68523600, 23101440, 13037096100) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_279_83_39
theorem groupStats_280_83_39 : statsWU 280 83 39 = (431100, 69027600, 23200580, 13178216100) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_280_83_39
theorem groupStats_281_83_39 : statsWU 281 83 39 = (432900, 69533400, 23299720, 13320345900) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_281_83_39
theorem groupStats_282_83_39 : statsWU 282 83 39 = (434700, 70041000, 23398860, 13463489100) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_282_83_39
theorem groupStats_283_83_39 : statsWU 283 83 39 = (436500, 70550400, 23498000, 13607649300) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_283_83_39
theorem groupStats_284_83_39 : statsWU 284 83 39 = (438300, 71061600, 23597140, 13752830100) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_284_83_39

def baseRank_83_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData454
def tailRank_83_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData163
theorem rank_eq_83_40 : buildWUTables 83 40 = (baseRank_83_40, tailRank_83_40) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_83_40
private theorem baseStats_83_40 : tailBase 83 40 = (74866, 4351248, 3584384, 273925674) := by decide +kernel
private theorem plateStats_83_40 : tailPlate 83 40 = (1804, 99466) := by decide +kernel
theorem groupStats_231_83_40 : statsWU 231 83 40 = (343662, 46552220, 18404818, 7396750878) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_231_83_40
theorem groupStats_232_83_40 : statsWU 232 83 40 = (345466, 46970748, 18504284, 7493849374) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_232_83_40
theorem groupStats_233_83_40 : statsWU 233 83 40 = (347270, 47391080, 18603750, 7591786730) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_233_83_40
theorem groupStats_234_83_40 : statsWU 234 83 40 = (349074, 47813216, 18703216, 7690566554) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_234_83_40
theorem groupStats_255_83_40 : statsWU 255 83 40 = (386958, 57094796, 20792002, 9965942734) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_255_83_40
theorem groupStats_256_83_40 : statsWU 256 83 40 = (388762, 57556620, 20891468, 10084169678) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_256_83_40
theorem groupStats_257_83_40 : statsWU 257 83 40 = (390566, 58020248, 20990934, 10203322074) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_257_83_40
theorem groupStats_258_83_40 : statsWU 258 83 40 = (392370, 58485680, 21090400, 10323403530) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_258_83_40
theorem groupStats_275_83_40 : statsWU 275 83 40 = (423038, 66674036, 22781322, 12510430614) :=
  statsWU_of_cached (by decide) baseStats_83_40 plateStats_83_40 (by decide +kernel)
theorem groupStats_278_83_40 : statsWU 278 83 40 = (428450, 68173160, 23079720, 12925691570) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_278_83_40
theorem groupStats_279_83_40 : statsWU 279 83 40 = (430254, 68676476, 23179186, 13066116734) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_279_83_40
theorem groupStats_280_83_40 : statsWU 280 83 40 = (432058, 69181596, 23278652, 13207550334) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_280_83_40
theorem groupStats_281_83_40 : statsWU 281 83 40 = (433862, 69688520, 23378118, 13349995978) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_281_83_40
theorem groupStats_282_83_40 : statsWU 282 83 40 = (435666, 70197248, 23477584, 13493457274) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_282_83_40
theorem groupStats_283_83_40 : statsWU 283 83 40 = (437470, 70707780, 23577050, 13637937830) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_283_83_40


end Koala7000.Anchor25QCert.UpperRegularCache7045

end BundlePiece4

section BundlePiece5

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.UpperRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q5 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_83_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData455
def tailRank_83_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData171
theorem rank_eq_83_41 : buildWUTables 83 41 = (baseRank_83_41, tailRank_83_41) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_83_41
theorem groupStats_231_83_41 : statsWU 231 83 41 = (344043, 46604131, 18436250, 7404975949) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_231_83_41
theorem groupStats_232_83_41 : statsWU 232 83 41 = (345849, 47023123, 18535881, 7502182093) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_232_83_41
theorem groupStats_233_83_41 : statsWU 233 83 41 = (347655, 47443921, 18635512, 7600228027) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_233_83_41
theorem groupStats_234_83_41 : statsWU 234 83 41 = (349461, 47866525, 18735143, 7699117363) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_234_83_41
theorem groupStats_246_83_41 : statsWU 246 83 41 = (371133, 53078641, 19930715, 8952889519) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_246_83_41
theorem groupStats_255_83_41 : statsWU 255 83 41 = (387387, 57158395, 20827394, 9977016133) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_255_83_41
theorem groupStats_256_83_41 : statsWU 256 83 41 = (389193, 57620731, 20927025, 10095374149) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_256_83_41
theorem groupStats_257_83_41 : statsWU 257 83 41 = (390999, 58084873, 21026656, 10214658643) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_257_83_41
theorem groupStats_258_83_41 : statsWU 258 83 41 = (392805, 58550821, 21126287, 10334873227) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_258_83_41
theorem groupStats_264_83_41 : statsWU 264 83 41 = (403641, 61384435, 21724073, 11075894893) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_83_41
theorem groupStats_265_83_41 : statsWU 265 83 41 = (405447, 61863025, 21823704, 11202721243) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_83_41
theorem groupStats_266_83_41 : statsWU 266 83 41 = (407253, 62343421, 21923335, 11330506579) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_83_41
theorem groupStats_268_83_41 : statsWU 268 83 41 = (410865, 63309631, 22122597, 11588968657) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_83_41
theorem groupStats_271_83_41 : statsWU 271 83 41 = (416283, 64772491, 22421490, 11983944469) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_271_83_41
theorem groupStats_272_83_41 : statsWU 272 83 41 = (418089, 65263723, 22521121, 12117559573) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_272_83_41
theorem groupStats_278_83_41 : statsWU 278 83 41 = (428925, 68249041, 23118907, 12940046287) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_278_83_41
theorem groupStats_279_83_41 : statsWU 279 83 41 = (430731, 68752915, 23218538, 13080627133) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_279_83_41
theorem groupStats_280_83_41 : statsWU 280 83 41 = (432537, 69258595, 23318169, 13222217533) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_280_83_41
theorem groupStats_281_83_41 : statsWU 281 83 41 = (434343, 69766081, 23417800, 13364821099) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_281_83_41
theorem groupStats_282_83_41 : statsWU 282 83 41 = (436149, 70275373, 23517431, 13508441443) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_282_83_41
theorem groupStats_283_83_41 : statsWU 283 83 41 = (437955, 70786471, 23617062, 13653082177) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_283_83_41

def baseRank_83_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData455
def tailRank_83_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData171
theorem rank_eq_83_42 : buildWUTables 83 42 = (baseRank_83_42, tailRank_83_42) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_83_42
theorem groupStats_238_83_42 : statsWU 238 83 42 = (356685, 49575001, 19133667, 8103180967) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_238_83_42
theorem groupStats_246_83_42 : statsWU 246 83 42 = (371133, 53078641, 19930715, 8952889519) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_246_83_42
theorem groupStats_255_83_42 : statsWU 255 83 42 = (387387, 57158395, 20827394, 9977016133) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_255_83_42
theorem groupStats_256_83_42 : statsWU 256 83 42 = (389193, 57620731, 20927025, 10095374149) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_256_83_42
theorem groupStats_257_83_42 : statsWU 257 83 42 = (390999, 58084873, 21026656, 10214658643) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_257_83_42
theorem groupStats_258_83_42 : statsWU 258 83 42 = (392805, 58550821, 21126287, 10334873227) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_258_83_42
theorem groupStats_264_83_42 : statsWU 264 83 42 = (403641, 61384435, 21724073, 11075894893) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_83_42
theorem groupStats_265_83_42 : statsWU 265 83 42 = (405447, 61863025, 21823704, 11202721243) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_83_42
theorem groupStats_266_83_42 : statsWU 266 83 42 = (407253, 62343421, 21923335, 11330506579) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_83_42
theorem groupStats_268_83_42 : statsWU 268 83 42 = (410865, 63309631, 22122597, 11588968657) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_83_42
theorem groupStats_270_83_42 : statsWU 270 83 42 = (414477, 64283065, 22321859, 11851310023) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_270_83_42
theorem groupStats_271_83_42 : statsWU 271 83 42 = (416283, 64772491, 22421490, 11983944469) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_271_83_42
theorem groupStats_272_83_42 : statsWU 272 83 42 = (418089, 65263723, 22521121, 12117559573) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_272_83_42
theorem groupStats_276_83_42 : statsWU 276 83 42 = (425313, 67246711, 22919645, 12661898809) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_276_83_42
theorem groupStats_277_83_42 : statsWU 277 83 42 = (427119, 67746973, 23019276, 12800471383) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_277_83_42
theorem groupStats_278_83_42 : statsWU 278 83 42 = (428925, 68249041, 23118907, 12940046287) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_278_83_42
theorem groupStats_279_83_42 : statsWU 279 83 42 = (430731, 68752915, 23218538, 13080627133) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_279_83_42
theorem groupStats_280_83_42 : statsWU 280 83 42 = (432537, 69258595, 23318169, 13222217533) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_280_83_42
theorem groupStats_281_83_42 : statsWU 281 83 42 = (434343, 69766081, 23417800, 13364821099) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_281_83_42
theorem groupStats_282_83_42 : statsWU 282 83 42 = (436149, 70275373, 23517431, 13508441443) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_282_83_42
theorem groupStats_283_83_42 : statsWU 283 83 42 = (437955, 70786471, 23617062, 13653082177) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_283_83_42

def baseRank_84_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData456
def tailRank_84_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData151
theorem rank_eq_84_38 : buildWUTables 84 38 = (baseRank_84_38, tailRank_84_38) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_84_38
theorem groupStats_222_84_38 : statsWU 222 84 38 = (331773, 43509310, 17880421, 6662920784) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_222_84_38
theorem groupStats_228_84_38 : statsWU 228 84 38 = (342771, 45989359, 18492019, 7222203911) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_228_84_38
theorem groupStats_267_84_38 : statsWU 267 84 38 = (414258, 63718135, 22467406, 11627995379) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_84_38

def baseRank_84_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData457
def tailRank_84_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData158
theorem rank_eq_84_39 : buildWUTables 84 39 = (baseRank_84_39, tailRank_84_39) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_84_39
theorem groupStats_232_84_39 : statsWU 232 84 39 = (351440, 47862540, 19008020, 7640921540) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_232_84_39
theorem groupStats_233_84_39 : statsWU 233 84 39 = (353280, 48291260, 19110520, 7740813300) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_233_84_39
theorem groupStats_256_84_39 : statsWU 256 84 39 = (395600, 58659660, 21468020, 10282933380) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_256_84_39
theorem groupStats_274_84_39 : statsWU 274 84 39 = (428720, 67453020, 23313020, 12618461940) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_84_39
theorem groupStats_275_84_39 : statsWU 275 84 39 = (430560, 67959020, 23415520, 12757611940) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_275_84_39
theorem groupStats_276_84_39 : statsWU 276 84 39 = (432400, 68466860, 23518020, 12897775780) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_276_84_39
theorem groupStats_277_84_39 : statsWU 277 84 39 = (434240, 68976540, 23620520, 13038957140) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_277_84_39
theorem groupStats_291_84_39 : statsWU 291 84 39 = (460000, 76305260, 25055520, 15124396580) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_291_84_39
theorem groupStats_292_84_39 : statsWU 292 84 39 = (461840, 76842540, 25158020, 15281282340) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_292_84_39
theorem groupStats_293_84_39 : statsWU 293 84 39 = (463680, 77381660, 25260520, 15439244500) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_293_84_39
theorem groupStats_294_84_39 : statsWU 294 84 39 = (465520, 77922620, 25363020, 15598286740) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_294_84_39

def baseRank_84_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData458
def tailRank_84_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData164
theorem rank_eq_84_40 : buildWUTables 84 40 = (baseRank_84_40, tailRank_84_40) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_84_40
theorem groupStats_232_84_40 : statsWU 232 84 40 = (352395, 47993370, 19086320, 7661748720) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_232_84_40
theorem groupStats_233_84_40 : statsWU 233 84 40 = (354240, 48423255, 19189230, 7761911925) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_233_84_40
theorem groupStats_273_84_40 : statsWU 273 84 40 = (428040, 67131555, 23305630, 12514299825) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_273_84_40
theorem groupStats_274_84_40 : statsWU 274 84 40 = (429885, 67637085, 23408540, 12652815045) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_84_40
theorem groupStats_275_84_40 : statsWU 275 84 40 = (431730, 68144460, 23511450, 12792343170) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_275_84_40
theorem groupStats_276_84_40 : statsWU 276 84 40 = (433575, 68653680, 23614360, 12932887890) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_276_84_40
theorem groupStats_277_84_40 : statsWU 277 84 40 = (435420, 69164745, 23717270, 13074452895) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_277_84_40
theorem groupStats_280_84_40 : statsWU 280 84 40 = (440955, 70709010, 24026000, 13505306520) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_280_84_40
theorem groupStats_281_84_40 : statsWU 281 84 40 = (442800, 71227455, 24128910, 13650989565) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_281_84_40
theorem groupStats_282_84_40 : statsWU 282 84 40 = (444645, 71747745, 24231820, 13797711345) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_282_84_40
theorem groupStats_283_84_40 : statsWU 283 84 40 = (446490, 72269880, 24334730, 13945475550) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_283_84_40
theorem groupStats_284_84_40 : statsWU 284 84 40 = (448335, 72793860, 24437640, 14094285870) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_284_84_40
theorem groupStats_285_84_40 : statsWU 285 84 40 = (450180, 73319685, 24540550, 14244145995) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_285_84_40
theorem groupStats_286_84_40 : statsWU 286 84 40 = (452025, 73847355, 24643460, 14395059615) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_286_84_40
theorem groupStats_290_84_40 : statsWU 290 84 40 = (459405, 75976485, 25055100, 15009322845) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_290_84_40
theorem groupStats_291_84_40 : statsWU 291 84 40 = (461250, 76513380, 25158010, 15165559290) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_291_84_40
theorem groupStats_292_84_40 : statsWU 292 84 40 = (463095, 77052120, 25260920, 15322871370) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_292_84_40
theorem groupStats_293_84_40 : statsWU 293 84 40 = (464940, 77592705, 25363830, 15481262775) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_293_84_40
theorem groupStats_294_84_40 : statsWU 294 84 40 = (466785, 78135135, 25466740, 15640737195) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_294_84_40


end Koala7000.Anchor25QCert.UpperRegularCache7045

end BundlePiece5

section BundlePiece6

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.UpperRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q6 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_84_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData459
def tailRank_84_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData172
theorem rank_eq_84_41 : buildWUTables 84 41 = (baseRank_84_41, tailRank_84_41) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_84_41
theorem groupStats_232_84_41 : statsWU 232 84 41 = (352968, 48071870, 19133877, 7674245194) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_232_84_41
theorem groupStats_246_84_41 : statsWU 246 84 41 = (378840, 54268214, 20578103, 9158690002) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_246_84_41
theorem groupStats_254_84_41 : statsWU 254 84 41 = (393624, 57971606, 21403375, 10086467314) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_254_84_41
theorem groupStats_259_84_41 : statsWU 259 84 41 = (402864, 60346286, 21919170, 10696778554) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_84_41
theorem groupStats_267_84_41 : statsWU 267 84 41 = (417648, 64241870, 22744442, 11723342554) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_84_41
theorem groupStats_268_84_41 : statsWU 268 84 41 = (419496, 64737134, 22847601, 11856073306) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_84_41
theorem groupStats_270_84_41 : statsWU 270 84 41 = (423192, 65733206, 23053919, 12124515634) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_270_84_41
theorem groupStats_271_84_41 : statsWU 271 84 41 = (425040, 66234014, 23157078, 12260234602) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_271_84_41
theorem groupStats_272_84_41 : statsWU 272 84 41 = (426888, 66736670, 23260237, 12396957034) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_272_84_41
theorem groupStats_273_84_41 : statsWU 273 84 41 = (428736, 67241174, 23363396, 12534686626) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_273_84_41
theorem groupStats_274_84_41 : statsWU 274 84 41 = (430584, 67747526, 23466555, 12673427074) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_84_41
theorem groupStats_275_84_41 : statsWU 275 84 41 = (432432, 68255726, 23569714, 12813182074) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_275_84_41
theorem groupStats_276_84_41 : statsWU 276 84 41 = (434280, 68765774, 23672873, 12953955322) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_276_84_41
theorem groupStats_277_84_41 : statsWU 277 84 41 = (436128, 69277670, 23776032, 13095750514) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_277_84_41
theorem groupStats_280_84_41 : statsWU 280 84 41 = (441672, 70824446, 24085509, 13527304714) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_280_84_41
theorem groupStats_281_84_41 : statsWU 281 84 41 = (443520, 71343734, 24188668, 13673224642) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_281_84_41
theorem groupStats_282_84_41 : statsWU 282 84 41 = (445368, 71864870, 24291827, 13820184994) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_282_84_41
theorem groupStats_283_84_41 : statsWU 283 84 41 = (447216, 72387854, 24394986, 13968189466) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_283_84_41
theorem groupStats_284_84_41 : statsWU 284 84 41 = (449064, 72912686, 24498145, 14117241754) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_284_84_41
theorem groupStats_285_84_41 : statsWU 285 84 41 = (450912, 73439366, 24601304, 14267345554) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_285_84_41
theorem groupStats_286_84_41 : statsWU 286 84 41 = (452760, 73967894, 24704463, 14418504562) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_286_84_41
theorem groupStats_289_84_41 : statsWU 289 84 41 = (458304, 75564566, 25013940, 14878349794) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_289_84_41
theorem groupStats_290_84_41 : statsWU 290 84 41 = (460152, 76100486, 25117099, 15033766594) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_290_84_41
theorem groupStats_291_84_41 : statsWU 291 84 41 = (462000, 76638254, 25220258, 15190257082) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_291_84_41
theorem groupStats_292_84_41 : statsWU 292 84 41 = (463848, 77177870, 25323417, 15347824954) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_292_84_41
theorem groupStats_293_84_41 : statsWU 293 84 41 = (465696, 77719334, 25426576, 15506473906) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_293_84_41

def baseRank_84_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData460
def tailRank_84_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData180
theorem rank_eq_84_42 : buildWUTables 84 42 = (baseRank_84_42, tailRank_84_42) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_84_42
theorem groupStats_233_84_42 : statsWU 233 84 42 = (355008, 48528854, 19253164, 7778791074) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_233_84_42
theorem groupStats_238_84_42 : statsWU 238 84 42 = (364253, 50710674, 19769379, 8293719084) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_238_84_42
theorem groupStats_246_84_42 : statsWU 246 84 42 = (379045, 54297734, 20595323, 9163658792) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_246_84_42
theorem groupStats_267_84_42 : statsWU 267 84 42 = (417874, 64276787, 22763426, 11729699143) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_84_42
theorem groupStats_268_84_42 : statsWU 268 84 42 = (419723, 64772319, 22866669, 11862501719) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_84_42
theorem groupStats_270_84_42 : statsWU 270 84 42 = (423421, 65768930, 23073155, 12131089308) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_270_84_42
theorem groupStats_271_84_42 : statsWU 271 84 42 = (425270, 66270009, 23176398, 12266881717) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_271_84_42
theorem groupStats_272_84_42 : statsWU 272 84 42 = (427119, 66772937, 23279641, 12403678133) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_272_84_42
theorem groupStats_273_84_42 : statsWU 273 84 42 = (428968, 67277714, 23382884, 12541482254) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_273_84_42
theorem groupStats_274_84_42 : statsWU 274 84 42 = (430817, 67784340, 23486127, 12680297778) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_84_42
theorem groupStats_275_84_42 : statsWU 275 84 42 = (432666, 68292815, 23589370, 12820128403) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_275_84_42
theorem groupStats_276_84_42 : statsWU 276 84 42 = (434515, 68803139, 23692613, 12960977827) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_276_84_42
theorem groupStats_277_84_42 : statsWU 277 84 42 = (436364, 69315312, 23795856, 13102849748) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_277_84_42
theorem groupStats_279_84_42 : statsWU 279 84 42 = (440062, 70345205, 24002342, 13389675873) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_279_84_42
theorem groupStats_280_84_42 : statsWU 280 84 42 = (441911, 70862925, 24105585, 13534637473) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_280_84_42
theorem groupStats_281_84_42 : statsWU 281 84 42 = (443760, 71382494, 24208828, 13680636362) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_281_84_42
theorem groupStats_282_84_42 : statsWU 282 84 42 = (445609, 71903912, 24312071, 13827676238) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_282_84_42
theorem groupStats_283_84_42 : statsWU 283 84 42 = (447458, 72427179, 24415314, 13975760799) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_283_84_42
theorem groupStats_284_84_42 : statsWU 284 84 42 = (449307, 72952295, 24518557, 14124893743) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_284_84_42
theorem groupStats_285_84_42 : statsWU 285 84 42 = (451156, 73479260, 24621800, 14275078768) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_285_84_42
theorem groupStats_289_84_42 : statsWU 289 84 42 = (458552, 75605610, 25034772, 14886413638) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_289_84_42
theorem groupStats_290_84_42 : statsWU 290 84 42 = (460401, 76141820, 25138015, 15041914538) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_290_84_42
theorem groupStats_291_84_42 : statsWU 291 84 42 = (462250, 76679879, 25241258, 15198489707) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_291_84_42
theorem groupStats_292_84_42 : statsWU 292 84 42 = (464099, 77219787, 25344501, 15356142843) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_292_84_42

def baseRank_84_43 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData460
def tailRank_84_43 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData180
theorem rank_eq_84_43 : buildWUTables 84 43 = (baseRank_84_43, tailRank_84_43) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_84_43
theorem groupStats_238_84_43 : statsWU 238 84 43 = (364253, 50710674, 19769379, 8293719084) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_238_84_43
theorem groupStats_280_84_43 : statsWU 280 84 43 = (441911, 70862925, 24105585, 13534637473) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_280_84_43
theorem groupStats_281_84_43 : statsWU 281 84 43 = (443760, 71382494, 24208828, 13680636362) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_281_84_43
theorem groupStats_282_84_43 : statsWU 282 84 43 = (445609, 71903912, 24312071, 13827676238) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_282_84_43
theorem groupStats_283_84_43 : statsWU 283 84 43 = (447458, 72427179, 24415314, 13975760799) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_283_84_43
theorem groupStats_284_84_43 : statsWU 284 84 43 = (449307, 72952295, 24518557, 14124893743) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_284_84_43
theorem groupStats_285_84_43 : statsWU 285 84 43 = (451156, 73479260, 24621800, 14275078768) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_285_84_43

def baseRank_84_44 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData460
def tailRank_84_44 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData180
theorem rank_eq_84_44 : buildWUTables 84 44 = (baseRank_84_44, tailRank_84_44) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_84_44
theorem groupStats_280_84_44 : statsWU 280 84 44 = (441911, 70862925, 24105585, 13534637473) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_280_84_44
theorem groupStats_281_84_44 : statsWU 281 84 44 = (443760, 71382494, 24208828, 13680636362) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_281_84_44
theorem groupStats_282_84_44 : statsWU 282 84 44 = (445609, 71903912, 24312071, 13827676238) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_282_84_44
theorem groupStats_283_84_44 : statsWU 283 84 44 = (447458, 72427179, 24415314, 13975760799) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_283_84_44
theorem groupStats_284_84_44 : statsWU 284 84 44 = (449307, 72952295, 24518557, 14124893743) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_284_84_44
theorem groupStats_285_84_44 : statsWU 285 84 44 = (451156, 73479260, 24621800, 14275078768) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_285_84_44

def baseRank_84_45 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData460
def tailRank_84_45 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData180
theorem rank_eq_84_45 : buildWUTables 84 45 = (baseRank_84_45, tailRank_84_45) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_84_45
theorem groupStats_280_84_45 : statsWU 280 84 45 = (441911, 70862925, 24105585, 13534637473) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_280_84_45
theorem groupStats_281_84_45 : statsWU 281 84 45 = (443760, 71382494, 24208828, 13680636362) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_281_84_45
theorem groupStats_282_84_45 : statsWU 282 84 45 = (445609, 71903912, 24312071, 13827676238) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_282_84_45
theorem groupStats_283_84_45 : statsWU 283 84 45 = (447458, 72427179, 24415314, 13975760799) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_283_84_45
theorem groupStats_284_84_45 : statsWU 284 84 45 = (449307, 72952295, 24518557, 14124893743) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_284_84_45
theorem groupStats_285_84_45 : statsWU 285 84 45 = (451156, 73479260, 24621800, 14275078768) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_285_84_45


end Koala7000.Anchor25QCert.UpperRegularCache7045

end BundlePiece6

section BundlePiece7

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.UpperRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q7 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_84_46 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData460
def tailRank_84_46 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData180
theorem rank_eq_84_46 : buildWUTables 84 46 = (baseRank_84_46, tailRank_84_46) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_84_46
theorem groupStats_280_84_46 : statsWU 280 84 46 = (441911, 70862925, 24105585, 13534637473) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_280_84_46
theorem groupStats_281_84_46 : statsWU 281 84 46 = (443760, 71382494, 24208828, 13680636362) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_281_84_46
theorem groupStats_282_84_46 : statsWU 282 84 46 = (445609, 71903912, 24312071, 13827676238) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_282_84_46
theorem groupStats_283_84_46 : statsWU 283 84 46 = (447458, 72427179, 24415314, 13975760799) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_283_84_46
theorem groupStats_284_84_46 : statsWU 284 84 46 = (449307, 72952295, 24518557, 14124893743) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_284_84_46
theorem groupStats_285_84_46 : statsWU 285 84 46 = (451156, 73479260, 24621800, 14275078768) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_285_84_46

def baseRank_85_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData461
def tailRank_85_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData159
theorem rank_eq_85_39 : buildWUTables 85 39 = (baseRank_85_39, tailRank_85_39) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_85_39
theorem groupStats_253_85_39 : statsWU 253 85 39 = (397620, 58450140, 21801420, 10137189360) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_253_85_39
theorem groupStats_270_85_39 : statsWU 270 85 39 = (429580, 66823660, 23601720, 12331818640) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_270_85_39
theorem groupStats_271_85_39 : statsWU 271 85 39 = (431460, 67333140, 23707620, 12469887720) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_271_85_39
theorem groupStats_272_85_39 : statsWU 272 85 39 = (433340, 67844500, 23813520, 12608977640) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_272_85_39
theorem groupStats_284_85_39 : statsWU 284 85 39 = (455900, 74127460, 25084320, 14359050840) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_284_85_39
theorem groupStats_285_85_39 : statsWU 285 85 39 = (457780, 74663260, 25190220, 14511753840) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_285_85_39
theorem groupStats_286_85_39 : statsWU 286 85 39 = (459660, 75200940, 25296120, 14665530320) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_286_85_39
theorem groupStats_287_85_39 : statsWU 287 85 39 = (461540, 75740500, 25402020, 14820384040) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_287_85_39
theorem groupStats_288_85_39 : statsWU 288 85 39 = (463420, 76281940, 25507920, 14976318760) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_288_85_39

def baseRank_85_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData462
def tailRank_85_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData165
theorem rank_eq_85_40 : buildWUTables 85 40 = (baseRank_85_40, tailRank_85_40) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_85_40
theorem groupStats_251_85_40 : statsWU 251 85 40 = (395117, 57685196, 21693305, 9929131786) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_251_85_40
theorem groupStats_252_85_40 : statsWU 252 85 40 = (397003, 58160468, 21799700, 10048900330) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_252_85_40
theorem groupStats_269_85_40 : statsWU 269 85 40 = (429065, 66528650, 23608415, 12233765320) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_85_40
theorem groupStats_270_85_40 : statsWU 270 85 40 = (430951, 67037870, 23714810, 12371254720) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_270_85_40
theorem groupStats_271_85_40 : statsWU 271 85 40 = (432837, 67548976, 23821205, 12509764446) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_271_85_40
theorem groupStats_272_85_40 : statsWU 272 85 40 = (434723, 68061968, 23927600, 12649298270) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_272_85_40
theorem groupStats_276_85_40 : statsWU 276 85 40 = (442267, 70132796, 24353180, 13217749986) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_276_85_40
theorem groupStats_277_85_40 : statsWU 277 85 40 = (444153, 70655218, 24459575, 13362460880) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_277_85_40
theorem groupStats_278_85_40 : statsWU 278 85 40 = (446039, 71179526, 24565970, 13508218504) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_278_85_40
theorem groupStats_279_85_40 : statsWU 279 85 40 = (447925, 71705720, 24672365, 13655026630) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_279_85_40
theorem groupStats_280_85_40 : statsWU 280 85 40 = (449811, 72233800, 24778760, 13802889030) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_280_85_40
theorem groupStats_281_85_40 : statsWU 281 85 40 = (451697, 72763766, 24885155, 13951809476) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_281_85_40
theorem groupStats_282_85_40 : statsWU 282 85 40 = (453583, 73295618, 24991550, 14101791740) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_282_85_40
theorem groupStats_283_85_40 : statsWU 283 85 40 = (455469, 73829356, 25097945, 14252839594) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_283_85_40
theorem groupStats_284_85_40 : statsWU 284 85 40 = (457355, 74364980, 25204340, 14404956810) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_284_85_40
theorem groupStats_285_85_40 : statsWU 285 85 40 = (459241, 74902490, 25310735, 14558147160) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_285_85_40
theorem groupStats_286_85_40 : statsWU 286 85 40 = (461127, 75441886, 25417130, 14712414416) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_286_85_40
theorem groupStats_287_85_40 : statsWU 287 85 40 = (463013, 75983168, 25523525, 14867762350) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_287_85_40
theorem groupStats_299_85_40 : statsWU 299 85 40 = (485645, 82625660, 26800265, 16817603450) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_299_85_40

def baseRank_85_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData463
def tailRank_85_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData173
theorem rank_eq_85_41 : buildWUTables 85 41 = (baseRank_85_41, tailRank_85_41) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_85_41
theorem groupStats_251_85_41 : statsWU 251 85 41 = (395955, 57808170, 21763273, 9950243310) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_251_85_41
theorem groupStats_252_85_41 : statsWU 252 85 41 = (397845, 58284450, 21870002, 10070265870) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_252_85_41
theorem groupStats_269_85_41 : statsWU 269 85 41 = (429975, 66670380, 23684395, 12259764720) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_85_41
theorem groupStats_270_85_41 : statsWU 270 85 41 = (431865, 67180680, 23791124, 12397545720) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_270_85_41
theorem groupStats_271_85_41 : statsWU 271 85 41 = (433755, 67692870, 23897853, 12536349210) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_271_85_41
theorem groupStats_275_85_41 : statsWU 275 85 41 = (441315, 69760530, 24324769, 13101863670) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_275_85_41
theorem groupStats_276_85_41 : statsWU 276 85 41 = (443205, 70282170, 24431498, 13245836310) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_276_85_41
theorem groupStats_277_85_41 : statsWU 277 85 41 = (445095, 70805700, 24538227, 13390854120) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_277_85_41
theorem groupStats_278_85_41 : statsWU 278 85 41 = (446985, 71331120, 24644956, 13536920880) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_278_85_41
theorem groupStats_279_85_41 : statsWU 279 85 41 = (448875, 71858430, 24751685, 13684040370) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_279_85_41
theorem groupStats_280_85_41 : statsWU 280 85 41 = (450765, 72387630, 24858414, 13832216370) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_280_85_41
theorem groupStats_281_85_41 : statsWU 281 85 41 = (452655, 72918720, 24965143, 13981452660) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_281_85_41
theorem groupStats_283_85_41 : statsWU 283 85 41 = (456435, 73986570, 25178601, 14283121230) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_283_85_41
theorem groupStats_284_85_41 : statsWU 284 85 41 = (458325, 74523330, 25285330, 14435561070) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_284_85_41
theorem groupStats_285_85_41 : statsWU 285 85 41 = (460215, 75061980, 25392059, 14589076320) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_285_85_41
theorem groupStats_286_85_41 : statsWU 286 85 41 = (462105, 75602520, 25498788, 14743670760) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_286_85_41
theorem groupStats_287_85_41 : statsWU 287 85 41 = (463995, 76144950, 25605517, 14899348170) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_287_85_41

def baseRank_85_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData464
def tailRank_85_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData181
theorem rank_eq_85_42 : buildWUTables 85 42 = (baseRank_85_42, tailRank_85_42) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_85_42
theorem groupStats_251_85_42 : statsWU 251 85 42 = (396374, 57869658, 21798678, 9960799156) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_251_85_42
theorem groupStats_252_85_42 : statsWU 252 85 42 = (398266, 58346442, 21905576, 10080948724) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_252_85_42
theorem groupStats_268_85_42 : statsWU 268 85 42 = (428538, 66232298, 23615944, 12135857492) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_85_42
theorem groupStats_269_85_42 : statsWU 269 85 42 = (430430, 66741246, 23722842, 12272764504) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_85_42
theorem groupStats_270_85_42 : statsWU 270 85 42 = (432322, 67252086, 23829740, 12410691304) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_270_85_42
theorem groupStats_271_85_42 : statsWU 271 85 42 = (434214, 67764818, 23936638, 12549641676) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_271_85_42
theorem groupStats_272_85_42 : statsWU 272 85 42 = (436106, 68279442, 24043536, 12689619404) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_272_85_42
theorem groupStats_275_85_42 : statsWU 275 85 42 = (441782, 69834666, 24364230, 13115754564) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_275_85_42
theorem groupStats_276_85_42 : statsWU 276 85 42 = (443674, 70356858, 24471128, 13259879556) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_276_85_42
theorem groupStats_277_85_42 : statsWU 277 85 42 = (445566, 70880942, 24578026, 13405050824) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_277_85_42
theorem groupStats_278_85_42 : statsWU 278 85 42 = (447458, 71406918, 24684924, 13551272152) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_278_85_42
theorem groupStats_279_85_42 : statsWU 279 85 42 = (449350, 71934786, 24791822, 13698547324) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_279_85_42
theorem groupStats_280_85_42 : statsWU 280 85 42 = (451242, 72464546, 24898720, 13846880124) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_280_85_42
theorem groupStats_282_85_42 : statsWU 282 85 42 = (455026, 73529742, 25112516, 14146733744) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_282_85_42
theorem groupStats_283_85_42 : statsWU 283 85 42 = (456918, 74065178, 25219414, 14298262132) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_283_85_42
theorem groupStats_284_85_42 : statsWU 284 85 42 = (458810, 74602506, 25326312, 14450863284) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_284_85_42
theorem groupStats_285_85_42 : statsWU 285 85 42 = (460702, 75141726, 25433210, 14604540984) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_285_85_42
theorem groupStats_286_85_42 : statsWU 286 85 42 = (462594, 75682838, 25540108, 14759299016) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_286_85_42


end Koala7000.Anchor25QCert.UpperRegularCache7045

end BundlePiece7

section BundlePiece8

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.UpperRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q8 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_85_43 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData464
def tailRank_85_43 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData181
theorem rank_eq_85_43 : buildWUTables 85 43 = (baseRank_85_43, tailRank_85_43) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_85_43
theorem groupStats_275_85_43 : statsWU 275 85 43 = (441782, 69834666, 24364230, 13115754564) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_275_85_43
theorem groupStats_276_85_43 : statsWU 276 85 43 = (443674, 70356858, 24471128, 13259879556) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_276_85_43
theorem groupStats_277_85_43 : statsWU 277 85 43 = (445566, 70880942, 24578026, 13405050824) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_277_85_43
theorem groupStats_278_85_43 : statsWU 278 85 43 = (447458, 71406918, 24684924, 13551272152) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_278_85_43
theorem groupStats_279_85_43 : statsWU 279 85 43 = (449350, 71934786, 24791822, 13698547324) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_279_85_43
theorem groupStats_280_85_43 : statsWU 280 85 43 = (451242, 72464546, 24898720, 13846880124) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_280_85_43
theorem groupStats_282_85_43 : statsWU 282 85 43 = (455026, 73529742, 25112516, 14146733744) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_282_85_43
theorem groupStats_283_85_43 : statsWU 283 85 43 = (456918, 74065178, 25219414, 14298262132) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_283_85_43

def baseRank_85_44 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData464
def tailRank_85_44 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData181
theorem rank_eq_85_44 : buildWUTables 85 44 = (baseRank_85_44, tailRank_85_44) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_85_44
theorem groupStats_275_85_44 : statsWU 275 85 44 = (441782, 69834666, 24364230, 13115754564) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_275_85_44
theorem groupStats_276_85_44 : statsWU 276 85 44 = (443674, 70356858, 24471128, 13259879556) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_276_85_44
theorem groupStats_277_85_44 : statsWU 277 85 44 = (445566, 70880942, 24578026, 13405050824) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_277_85_44
theorem groupStats_278_85_44 : statsWU 278 85 44 = (447458, 71406918, 24684924, 13551272152) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_278_85_44
theorem groupStats_279_85_44 : statsWU 279 85 44 = (449350, 71934786, 24791822, 13698547324) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_279_85_44
theorem groupStats_280_85_44 : statsWU 280 85 44 = (451242, 72464546, 24898720, 13846880124) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_280_85_44
theorem groupStats_283_85_44 : statsWU 283 85 44 = (456918, 74065178, 25219414, 14298262132) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_283_85_44

def baseRank_85_45 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData464
def tailRank_85_45 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData181
theorem rank_eq_85_45 : buildWUTables 85 45 = (baseRank_85_45, tailRank_85_45) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_85_45
theorem groupStats_275_85_45 : statsWU 275 85 45 = (441782, 69834666, 24364230, 13115754564) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_275_85_45
theorem groupStats_276_85_45 : statsWU 276 85 45 = (443674, 70356858, 24471128, 13259879556) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_276_85_45
theorem groupStats_277_85_45 : statsWU 277 85 45 = (445566, 70880942, 24578026, 13405050824) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_277_85_45
theorem groupStats_278_85_45 : statsWU 278 85 45 = (447458, 71406918, 24684924, 13551272152) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_278_85_45
theorem groupStats_279_85_45 : statsWU 279 85 45 = (449350, 71934786, 24791822, 13698547324) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_279_85_45
theorem groupStats_280_85_45 : statsWU 280 85 45 = (451242, 72464546, 24898720, 13846880124) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_280_85_45
theorem groupStats_283_85_45 : statsWU 283 85 45 = (456918, 74065178, 25219414, 14298262132) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_283_85_45

def baseRank_85_46 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData464
def tailRank_85_46 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData181
theorem rank_eq_85_46 : buildWUTables 85 46 = (baseRank_85_46, tailRank_85_46) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_85_46
theorem groupStats_275_85_46 : statsWU 275 85 46 = (441782, 69834666, 24364230, 13115754564) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_275_85_46
theorem groupStats_276_85_46 : statsWU 276 85 46 = (443674, 70356858, 24471128, 13259879556) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_276_85_46
theorem groupStats_277_85_46 : statsWU 277 85 46 = (445566, 70880942, 24578026, 13405050824) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_277_85_46
theorem groupStats_278_85_46 : statsWU 278 85 46 = (447458, 71406918, 24684924, 13551272152) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_278_85_46
theorem groupStats_279_85_46 : statsWU 279 85 46 = (449350, 71934786, 24791822, 13698547324) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_279_85_46
theorem groupStats_280_85_46 : statsWU 280 85 46 = (451242, 72464546, 24898720, 13846880124) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_280_85_46
theorem groupStats_283_85_46 : statsWU 283 85 46 = (456918, 74065178, 25219414, 14298262132) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_283_85_46

def baseRank_85_47 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData464
def tailRank_85_47 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData181
theorem rank_eq_85_47 : buildWUTables 85 47 = (baseRank_85_47, tailRank_85_47) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_85_47
theorem groupStats_283_85_47 : statsWU 283 85 47 = (456918, 74065178, 25219414, 14298262132) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_283_85_47


end Koala7000.Anchor25QCert.UpperRegularCache7045

end BundlePiece8

section BundlePiece9

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.UpperRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q9 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_86_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData465
def tailRank_86_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData166
theorem rank_eq_86_40 : buildWUTables 86 40 = (baseRank_86_40, tailRank_86_40) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_86_40
theorem groupStats_265_86_40 : statsWU 265 86 40 = (429721, 65864860, 23888035, 11945492270) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_86_40
theorem groupStats_266_86_40 : statsWU 266 86 40 = (431648, 66377442, 23997956, 12081839082) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_86_40
theorem groupStats_271_86_40 : statsWU 271 86 40 = (441283, 68969257, 24547561, 12779056587) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_271_86_40
theorem groupStats_272_86_40 : statsWU 272 86 40 = (443210, 69493401, 24657482, 12921623755) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_272_86_40
theorem groupStats_273_86_40 : statsWU 273 86 40 = (445137, 70019472, 24767403, 13065241138) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_273_86_40
theorem groupStats_274_86_40 : statsWU 274 86 40 = (447064, 70547470, 24877324, 13209912590) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_86_40
theorem groupStats_275_86_40 : statsWU 275 86 40 = (448991, 71077395, 24987245, 13355641965) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_275_86_40
theorem groupStats_276_86_40 : statsWU 276 86 40 = (450918, 71609247, 25097166, 13502433117) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_276_86_40
theorem groupStats_277_86_40 : statsWU 277 86 40 = (452845, 72143026, 25207087, 13650289900) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_277_86_40
theorem groupStats_279_86_40 : statsWU 279 86 40 = (456699, 73216365, 25426929, 13949215775) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_279_86_40
theorem groupStats_280_86_40 : statsWU 280 86 40 = (458626, 73755925, 25536850, 14100292575) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_280_86_40
theorem groupStats_281_86_40 : statsWU 281 86 40 = (460553, 74297412, 25646771, 14252450422) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_281_86_40
theorem groupStats_292_86_40 : statsWU 292 86 40 = (481750, 80380951, 26855902, 15998638085) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_292_86_40

def baseRank_86_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData466
def tailRank_86_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData174
theorem rank_eq_86_41 : buildWUTables 86 41 = (baseRank_86_41, tailRank_86_41) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_86_41
theorem groupStats_264_86_41 : statsWU 264 86 41 = (428904, 65524585, 23871344, 11840881045) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_86_41
theorem groupStats_265_86_41 : statsWU 265 86 41 = (430836, 66036565, 23981685, 11976555745) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_86_41
theorem groupStats_271_86_41 : statsWU 271 86 41 = (442428, 69149017, 24643731, 12812282917) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_271_86_41
theorem groupStats_272_86_41 : statsWU 272 86 41 = (444360, 69674521, 24754072, 12955220005) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_272_86_41
theorem groupStats_273_86_41 : statsWU 273 86 41 = (446292, 70201957, 24864413, 13099210033) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_273_86_41
theorem groupStats_274_86_41 : statsWU 274 86 41 = (448224, 70731325, 24974754, 13244256865) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_86_41
theorem groupStats_275_86_41 : statsWU 275 86 41 = (450156, 71262625, 25085095, 13390364365) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_275_86_41
theorem groupStats_276_86_41 : statsWU 276 86 41 = (452088, 71795857, 25195436, 13537536397) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_276_86_41
theorem groupStats_279_86_41 : statsWU 279 86 41 = (457884, 73407145, 25526459, 13985478325) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_279_86_41
theorem groupStats_280_86_41 : statsWU 280 86 41 = (459816, 73948105, 25636800, 14136947125) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_280_86_41
theorem groupStats_290_86_41 : statsWU 290 86 41 = (479136, 79463965, 26740210, 15711884545) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_290_86_41
theorem groupStats_291_86_41 : statsWU 291 86 41 = (481068, 80026177, 26850551, 15875488237) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_291_86_41

def baseRank_86_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData467
def tailRank_86_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData182
theorem rank_eq_86_42 : buildWUTables 86 42 = (baseRank_86_42, tailRank_86_42) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_86_42
theorem groupStats_264_86_42 : statsWU 264 86 42 = (429570, 65626815, 23927952, 11859308625) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_86_42
theorem groupStats_265_86_42 : statsWU 265 86 42 = (431505, 66139590, 24038548, 11995194000) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_86_42
theorem groupStats_270_86_42 : statsWU 270 86 42 = (441180, 68732490, 24591528, 12690110550) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_270_86_42
theorem groupStats_271_86_42 : statsWU 271 86 42 = (443115, 69256875, 24702124, 12832218885) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_271_86_42
theorem groupStats_272_86_42 : statsWU 272 86 42 = (445050, 69783195, 24812720, 12975377925) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_272_86_42
theorem groupStats_273_86_42 : statsWU 273 86 42 = (446985, 70311450, 24923316, 13119591540) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_273_86_42
theorem groupStats_274_86_42 : statsWU 274 86 42 = (448920, 70841640, 25033912, 13264863600) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_86_42
theorem groupStats_275_86_42 : statsWU 275 86 42 = (450855, 71373765, 25144508, 13411197975) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_275_86_42
theorem groupStats_276_86_42 : statsWU 276 86 42 = (452790, 71907825, 25255104, 13558598535) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_276_86_42
theorem groupStats_277_86_42 : statsWU 277 86 42 = (454725, 72443820, 25365700, 13707069150) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_277_86_42
theorem groupStats_278_86_42 : statsWU 278 86 42 = (456660, 72981750, 25476296, 13856613690) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_278_86_42
theorem groupStats_279_86_42 : statsWU 279 86 42 = (458595, 73521615, 25586892, 14007236025) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_279_86_42
theorem groupStats_280_86_42 : statsWU 280 86 42 = (460530, 74063415, 25697488, 14158940025) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_280_86_42
theorem groupStats_290_86_42 : statsWU 290 86 42 = (479880, 79587840, 26803448, 15736323000) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_290_86_42
theorem groupStats_291_86_42 : statsWU 291 86 42 = (481815, 80150925, 26914044, 15900180735) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_291_86_42

def baseRank_86_43 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData468
def tailRank_86_43 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData190
theorem rank_eq_86_43 : buildWUTables 86 43 = (baseRank_86_43, tailRank_86_43) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_86_43
theorem groupStats_270_86_43 : statsWU 270 86 43 = (441408, 68768172, 24611136, 12696682460) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_270_86_43
theorem groupStats_271_86_43 : statsWU 271 86 43 = (443344, 69292828, 24721818, 12838864236) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_271_86_43
theorem groupStats_272_86_43 : statsWU 272 86 43 = (445280, 69819420, 24832500, 12982097260) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_272_86_43
theorem groupStats_273_86_43 : statsWU 273 86 43 = (447216, 70347948, 24943182, 13126385404) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_273_86_43
theorem groupStats_274_86_43 : statsWU 274 86 43 = (449152, 70878412, 25053864, 13271732540) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_86_43
theorem groupStats_275_86_43 : statsWU 275 86 43 = (451088, 71410812, 25164546, 13418142540) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_275_86_43
theorem groupStats_276_86_43 : statsWU 276 86 43 = (453024, 71945148, 25275228, 13565619276) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_276_86_43
theorem groupStats_277_86_43 : statsWU 277 86 43 = (454960, 72481420, 25385910, 13714166620) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_277_86_43
theorem groupStats_278_86_43 : statsWU 278 86 43 = (456896, 73019628, 25496592, 13863788444) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_278_86_43

def baseRank_86_44 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData468
def tailRank_86_44 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData190
theorem rank_eq_86_44 : buildWUTables 86 44 = (baseRank_86_44, tailRank_86_44) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_86_44
theorem groupStats_270_86_44 : statsWU 270 86 44 = (441408, 68768172, 24611136, 12696682460) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_270_86_44
theorem groupStats_271_86_44 : statsWU 271 86 44 = (443344, 69292828, 24721818, 12838864236) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_271_86_44
theorem groupStats_272_86_44 : statsWU 272 86 44 = (445280, 69819420, 24832500, 12982097260) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_272_86_44
theorem groupStats_273_86_44 : statsWU 273 86 44 = (447216, 70347948, 24943182, 13126385404) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_273_86_44
theorem groupStats_274_86_44 : statsWU 274 86 44 = (449152, 70878412, 25053864, 13271732540) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_86_44
theorem groupStats_275_86_44 : statsWU 275 86 44 = (451088, 71410812, 25164546, 13418142540) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_275_86_44
theorem groupStats_276_86_44 : statsWU 276 86 44 = (453024, 71945148, 25275228, 13565619276) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_276_86_44
theorem groupStats_277_86_44 : statsWU 277 86 44 = (454960, 72481420, 25385910, 13714166620) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_277_86_44
theorem groupStats_278_86_44 : statsWU 278 86 44 = (456896, 73019628, 25496592, 13863788444) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_278_86_44


end Koala7000.Anchor25QCert.UpperRegularCache7045

end BundlePiece9

section BundlePiece10

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.UpperRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q10 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_86_45 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData468
def tailRank_86_45 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData190
theorem rank_eq_86_45 : buildWUTables 86 45 = (baseRank_86_45, tailRank_86_45) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_86_45
theorem groupStats_270_86_45 : statsWU 270 86 45 = (441408, 68768172, 24611136, 12696682460) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_270_86_45
theorem groupStats_271_86_45 : statsWU 271 86 45 = (443344, 69292828, 24721818, 12838864236) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_271_86_45
theorem groupStats_272_86_45 : statsWU 272 86 45 = (445280, 69819420, 24832500, 12982097260) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_272_86_45
theorem groupStats_273_86_45 : statsWU 273 86 45 = (447216, 70347948, 24943182, 13126385404) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_273_86_45
theorem groupStats_274_86_45 : statsWU 274 86 45 = (449152, 70878412, 25053864, 13271732540) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_86_45
theorem groupStats_275_86_45 : statsWU 275 86 45 = (451088, 71410812, 25164546, 13418142540) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_275_86_45
theorem groupStats_276_86_45 : statsWU 276 86 45 = (453024, 71945148, 25275228, 13565619276) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_276_86_45
theorem groupStats_277_86_45 : statsWU 277 86 45 = (454960, 72481420, 25385910, 13714166620) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_277_86_45
theorem groupStats_278_86_45 : statsWU 278 86 45 = (456896, 73019628, 25496592, 13863788444) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_278_86_45

def baseRank_86_46 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData468
def tailRank_86_46 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData190
theorem rank_eq_86_46 : buildWUTables 86 46 = (baseRank_86_46, tailRank_86_46) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_86_46
theorem groupStats_270_86_46 : statsWU 270 86 46 = (441408, 68768172, 24611136, 12696682460) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_270_86_46
theorem groupStats_271_86_46 : statsWU 271 86 46 = (443344, 69292828, 24721818, 12838864236) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_271_86_46
theorem groupStats_272_86_46 : statsWU 272 86 46 = (445280, 69819420, 24832500, 12982097260) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_272_86_46
theorem groupStats_273_86_46 : statsWU 273 86 46 = (447216, 70347948, 24943182, 13126385404) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_273_86_46
theorem groupStats_274_86_46 : statsWU 274 86 46 = (449152, 70878412, 25053864, 13271732540) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_86_46
theorem groupStats_275_86_46 : statsWU 275 86 46 = (451088, 71410812, 25164546, 13418142540) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_275_86_46
theorem groupStats_276_86_46 : statsWU 276 86 46 = (453024, 71945148, 25275228, 13565619276) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_276_86_46
theorem groupStats_277_86_46 : statsWU 277 86 46 = (454960, 72481420, 25385910, 13714166620) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_277_86_46
theorem groupStats_278_86_46 : statsWU 278 86 46 = (456896, 73019628, 25496592, 13863788444) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_278_86_46

def baseRank_86_47 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData468
def tailRank_86_47 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData190
theorem rank_eq_86_47 : buildWUTables 86 47 = (baseRank_86_47, tailRank_86_47) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_86_47
theorem groupStats_275_86_47 : statsWU 275 86 47 = (451088, 71410812, 25164546, 13418142540) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_275_86_47
theorem groupStats_276_86_47 : statsWU 276 86 47 = (453024, 71945148, 25275228, 13565619276) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_276_86_47
theorem groupStats_277_86_47 : statsWU 277 86 47 = (454960, 72481420, 25385910, 13714166620) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_277_86_47
theorem groupStats_278_86_47 : statsWU 278 86 47 = (456896, 73019628, 25496592, 13863788444) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_278_86_47

def baseRank_87_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData469
def tailRank_87_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData167
theorem rank_eq_87_40 : buildWUTables 87 40 = (baseRank_87_40, tailRank_87_40) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_87_40
theorem groupStats_260_87_40 : statsWU 260 87 40 = (428040, 64628464, 24030428, 11516222024) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_260_87_40
theorem groupStats_261_87_40 : statsWU 261 87 40 = (430008, 65142112, 24143916, 11650284152) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_87_40
theorem groupStats_262_87_40 : statsWU 262 87 40 = (431976, 65657728, 24257404, 11785375544) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_87_40

def baseRank_87_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData470
def tailRank_87_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData175
theorem rank_eq_87_41 : buildWUTables 87 41 = (baseRank_87_41, tailRank_87_41) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_87_41
theorem groupStats_260_87_41 : statsWU 260 87 41 = (429345, 64826489, 24140683, 11551417339) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_260_87_41
theorem groupStats_261_87_41 : statsWU 261 87 41 = (431319, 65341703, 24254678, 11685888193) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_87_41
theorem groupStats_266_87_41 : statsWU 266 87 41 = (441189, 67947383, 24824653, 12373807453) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_87_41
theorem groupStats_267_87_41 : statsWU 267 87 41 = (443163, 68474441, 24938648, 12514531939) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_87_41
theorem groupStats_268_87_41 : statsWU 268 87 41 = (445137, 69003473, 25052643, 12656312515) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_87_41
theorem groupStats_269_87_41 : statsWU 269 87 41 = (447111, 69534479, 25166638, 12799153129) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_87_41
theorem groupStats_270_87_41 : statsWU 270 87 41 = (449085, 70067459, 25280633, 12943057729) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_270_87_41
theorem groupStats_271_87_41 : statsWU 271 87 41 = (451059, 70602413, 25394628, 13088030263) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_271_87_41
theorem groupStats_273_87_41 : statsWU 273 87 41 = (455007, 71678243, 25622618, 13381194925) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_273_87_41
theorem groupStats_274_87_41 : statsWU 274 87 41 = (456981, 72219119, 25736613, 13529394949) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_87_41


end Koala7000.Anchor25QCert.UpperRegularCache7045

end BundlePiece10

section BundlePiece11

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.UpperRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q11 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_87_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData471
def tailRank_87_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData183
theorem rank_eq_87_42 : buildWUTables 87 42 = (baseRank_87_42, tailRank_87_42) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_87_42
theorem groupStats_259_87_42 : statsWU 259 87 42 = (428237, 64444229, 24100726, 11441168369) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_87_42
theorem groupStats_260_87_42 : statsWU 260 87 42 = (430215, 64958509, 24215063, 11574881169) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_260_87_42
theorem groupStats_266_87_42 : statsWU 266 87 42 = (442083, 68085727, 24901085, 12398937727) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_87_42
theorem groupStats_267_87_42 : statsWU 267 87 42 = (444061, 68613853, 25015422, 12539947369) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_87_42
theorem groupStats_268_87_42 : statsWU 268 87 42 = (446039, 69143957, 25129759, 12682015241) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_87_42
theorem groupStats_269_87_42 : statsWU 269 87 42 = (448017, 69676039, 25244096, 12825145299) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_87_42
theorem groupStats_270_87_42 : statsWU 270 87 42 = (449995, 70210099, 25358433, 12969341499) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_270_87_42
theorem groupStats_271_87_42 : statsWU 271 87 42 = (451973, 70746137, 25472770, 13114607797) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_271_87_42
theorem groupStats_273_87_42 : statsWU 273 87 42 = (455929, 71824147, 25701444, 13408366511) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_273_87_42
theorem groupStats_274_87_42 : statsWU 274 87 42 = (457907, 72366119, 25815781, 13556866839) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_87_42

def baseRank_87_43 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData472
def tailRank_87_43 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData191
theorem rank_eq_87_43 : buildWUTables 87 43 = (baseRank_87_43, tailRank_87_43) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_87_43
theorem groupStats_266_87_43 : statsWU 266 87 43 = (442530, 68154900, 24939750, 12411502950) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_87_43
theorem groupStats_267_87_43 : statsWU 267 87 43 = (444510, 68683560, 25054260, 12552655170) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_87_43
theorem groupStats_268_87_43 : statsWU 268 87 43 = (446490, 69214200, 25168770, 12694866690) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_87_43
theorem groupStats_269_87_43 : statsWU 269 87 43 = (448470, 69746820, 25283280, 12838141470) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_87_43
theorem groupStats_270_87_43 : statsWU 270 87 43 = (450450, 70281420, 25397790, 12982483470) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_270_87_43
theorem groupStats_273_87_43 : statsWU 273 87 43 = (456390, 71897100, 25741320, 13421952390) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_273_87_43

def baseRank_87_44 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData472
def tailRank_87_44 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData191
theorem rank_eq_87_44 : buildWUTables 87 44 = (baseRank_87_44, tailRank_87_44) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_87_44
theorem groupStats_266_87_44 : statsWU 266 87 44 = (442530, 68154900, 24939750, 12411502950) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_87_44
theorem groupStats_267_87_44 : statsWU 267 87 44 = (444510, 68683560, 25054260, 12552655170) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_87_44
theorem groupStats_268_87_44 : statsWU 268 87 44 = (446490, 69214200, 25168770, 12694866690) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_87_44
theorem groupStats_269_87_44 : statsWU 269 87 44 = (448470, 69746820, 25283280, 12838141470) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_87_44
theorem groupStats_270_87_44 : statsWU 270 87 44 = (450450, 70281420, 25397790, 12982483470) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_270_87_44
theorem groupStats_273_87_44 : statsWU 273 87 44 = (456390, 71897100, 25741320, 13421952390) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_273_87_44

def baseRank_87_45 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData472
def tailRank_87_45 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData191
theorem rank_eq_87_45 : buildWUTables 87 45 = (baseRank_87_45, tailRank_87_45) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_87_45
theorem groupStats_266_87_45 : statsWU 266 87 45 = (442530, 68154900, 24939750, 12411502950) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_87_45
theorem groupStats_267_87_45 : statsWU 267 87 45 = (444510, 68683560, 25054260, 12552655170) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_87_45
theorem groupStats_268_87_45 : statsWU 268 87 45 = (446490, 69214200, 25168770, 12694866690) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_87_45
theorem groupStats_269_87_45 : statsWU 269 87 45 = (448470, 69746820, 25283280, 12838141470) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_87_45
theorem groupStats_270_87_45 : statsWU 270 87 45 = (450450, 70281420, 25397790, 12982483470) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_270_87_45
theorem groupStats_273_87_45 : statsWU 273 87 45 = (456390, 71897100, 25741320, 13421952390) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_273_87_45

def baseRank_87_46 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData472
def tailRank_87_46 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData191
theorem rank_eq_87_46 : buildWUTables 87 46 = (baseRank_87_46, tailRank_87_46) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_87_46
theorem groupStats_266_87_46 : statsWU 266 87 46 = (442530, 68154900, 24939750, 12411502950) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_87_46
theorem groupStats_267_87_46 : statsWU 267 87 46 = (444510, 68683560, 25054260, 12552655170) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_87_46
theorem groupStats_268_87_46 : statsWU 268 87 46 = (446490, 69214200, 25168770, 12694866690) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_87_46
theorem groupStats_269_87_46 : statsWU 269 87 46 = (448470, 69746820, 25283280, 12838141470) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_87_46
theorem groupStats_270_87_46 : statsWU 270 87 46 = (450450, 70281420, 25397790, 12982483470) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_270_87_46
theorem groupStats_273_87_46 : statsWU 273 87 46 = (456390, 71897100, 25741320, 13421952390) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_273_87_46


end Koala7000.Anchor25QCert.UpperRegularCache7045

end BundlePiece11

section BundlePiece12

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.UpperRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q12 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_87_47 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData472
def tailRank_87_47 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData191
theorem rank_eq_87_47 : buildWUTables 87 47 = (baseRank_87_47, tailRank_87_47) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_87_47
theorem groupStats_273_87_47 : statsWU 273 87 47 = (456390, 71897100, 25741320, 13421952390) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_273_87_47

def baseRank_88_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData473
def tailRank_88_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData168
theorem rank_eq_88_40 : buildWUTables 88 40 = (baseRank_88_40, tailRank_88_40) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_88_40
theorem groupStats_239_88_40 : statsWU 239 88 40 = (393764, 55376076, 22267756, 9114865144) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_239_88_40

def baseRank_88_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData474
def tailRank_88_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData176
theorem rank_eq_88_41 : buildWUTables 88 41 = (baseRank_88_41, tailRank_88_41) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_88_41
theorem groupStats_262_88_41 : statsWU 262 88 41 = (441504, 67208568, 25091241, 12069997128) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_88_41
theorem groupStats_263_88_41 : statsWU 263 88 41 = (443520, 67738776, 25208932, 12209441832) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_88_41
theorem groupStats_264_88_41 : statsWU 264 88 41 = (445536, 68271000, 25326623, 12349948968) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_88_41
theorem groupStats_265_88_41 : statsWU 265 88 41 = (447552, 68805240, 25444314, 12491522568) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_88_41
theorem groupStats_266_88_41 : statsWU 266 88 41 = (449568, 69341496, 25562005, 12634166664) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_88_41
theorem groupStats_267_88_41 : statsWU 267 88 41 = (451584, 69879768, 25679696, 12777885288) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_88_41
theorem groupStats_291_88_41 : statsWU 291 88 41 = (499968, 83403096, 28504280, 16559973864) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_291_88_41
theorem groupStats_292_88_41 : statsWU 292 88 41 = (501984, 83991768, 28621971, 16731866088) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_292_88_41
theorem groupStats_293_88_41 : statsWU 293 88 41 = (504000, 84582456, 28739662, 16904937672) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_293_88_41
theorem groupStats_318_88_41 : statsWU 318 88 41 = (554400, 100004856, 31681937, 21626812872) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_318_88_41
theorem groupStats_319_88_41 : statsWU 319 88 41 = (556416, 100647960, 31799628, 21831963048) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_319_88_41

def baseRank_88_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData475
def tailRank_88_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData184
theorem rank_eq_88_42 : buildWUTables 88 42 = (baseRank_88_42, tailRank_88_42) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_88_42
theorem groupStats_262_88_42 : statsWU 262 88 42 = (442599, 67376098, 25185401, 12100005898) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_88_42
theorem groupStats_263_88_42 : statsWU 263 88 42 = (444620, 67907621, 25303522, 12239796447) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_88_42
theorem groupStats_264_88_42 : statsWU 264 88 42 = (446641, 68441165, 25421643, 12380652063) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_88_42
theorem groupStats_265_88_42 : statsWU 265 88 42 = (448662, 68976730, 25539764, 12522576788) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_88_42
theorem groupStats_266_88_42 : statsWU 266 88 42 = (450683, 69514316, 25657885, 12665574664) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_88_42
theorem groupStats_269_88_42 : statsWU 269 88 42 = (456746, 71139200, 26012248, 13101047618) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_88_42
theorem groupStats_290_88_42 : statsWU 290 88 42 = (499187, 83022680, 28492789, 16429978188) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_290_88_42
theorem groupStats_291_88_42 : statsWU 291 88 42 = (501208, 83610791, 28610910, 16601118489) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_291_88_42
theorem groupStats_292_88_42 : statsWU 292 88 42 = (503229, 84200923, 28729031, 16773437033) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_292_88_42
theorem groupStats_317_88_42 : statsWU 317 88 42 = (553754, 99611048, 31682056, 21476152458) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_317_88_42
theorem groupStats_318_88_42 : statsWU 318 88 42 = (555775, 100253726, 31800177, 21680524062) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_318_88_42
theorem groupStats_319_88_42 : statsWU 319 88 42 = (557796, 100898425, 31918298, 21886183043) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_319_88_42
theorem groupStats_320_88_42 : statsWU 320 88 42 = (559817, 101545145, 32036419, 22093133443) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_320_88_42

def baseRank_88_43 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData476
def tailRank_88_43 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData192
theorem rank_eq_88_43 : buildWUTables 88 43 = (baseRank_88_43, tailRank_88_43) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_88_43
theorem groupStats_261_88_43 : statsWU 261 88 43 = (441232, 66946330, 25124176, 11979075878) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_88_43
theorem groupStats_262_88_43 : statsWU 262 88 43 = (443256, 67476618, 25242558, 12118011334) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_88_43
theorem groupStats_263_88_43 : statsWU 263 88 43 = (445280, 68008930, 25360940, 12258009390) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_88_43
theorem groupStats_264_88_43 : statsWU 264 88 43 = (447304, 68543266, 25479322, 12399074094) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_88_43
theorem groupStats_265_88_43 : statsWU 265 88 43 = (449328, 69079626, 25597704, 12541209494) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_88_43
theorem groupStats_266_88_43 : statsWU 266 88 43 = (451352, 69618010, 25716086, 12684419638) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_88_43
theorem groupStats_268_88_43 : statsWU 268 88 43 = (455400, 70700850, 25952850, 12974080350) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_88_43
theorem groupStats_269_88_43 : statsWU 269 88 43 = (457424, 71245306, 26071232, 13120539014) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_88_43
theorem groupStats_284_88_43 : statsWU 284 88 43 = (487784, 79655026, 27846962, 15450598174) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_284_88_43
theorem groupStats_289_88_43 : statsWU 289 88 43 = (497904, 82559466, 28438872, 16284192694) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_289_88_43
theorem groupStats_290_88_43 : statsWU 290 88 43 = (499928, 83146426, 28557254, 16454411094) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_290_88_43
theorem groupStats_291_88_43 : statsWU 291 88 43 = (501952, 83735410, 28675636, 16625805438) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_291_88_43
theorem groupStats_317_88_43 : statsWU 317 88 43 = (554576, 99759418, 31753568, 21508075974) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_317_88_43
theorem groupStats_318_88_43 : statsWU 318 88 43 = (556600, 100403050, 31871950, 21712750950) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_318_88_43
theorem groupStats_319_88_43 : statsWU 319 88 43 = (558624, 101048706, 31990332, 21918715214) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_319_88_43
theorem groupStats_320_88_43 : statsWU 320 88 43 = (560648, 101696386, 32108714, 22125972814) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_320_88_43


end Koala7000.Anchor25QCert.UpperRegularCache7045

end BundlePiece12

section BundlePiece13

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.UpperRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q13 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_88_44 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData477
def tailRank_88_44 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData198
theorem rank_eq_88_44 : buildWUTables 88 44 = (baseRank_88_44, tailRank_88_44) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_88_44
theorem groupStats_261_88_44 : statsWU 261 88 44 = (441450, 66979575, 25143360, 11985009075) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_88_44
theorem groupStats_262_88_44 : statsWU 262 88 44 = (443475, 67510125, 25261830, 12124013175) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_88_44
theorem groupStats_263_88_44 : statsWU 263 88 44 = (445500, 68042700, 25380300, 12264080400) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_88_44
theorem groupStats_264_88_44 : statsWU 264 88 44 = (447525, 68577300, 25498770, 12405214800) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_88_44
theorem groupStats_265_88_44 : statsWU 265 88 44 = (449550, 69113925, 25617240, 12547420425) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_88_44
theorem groupStats_268_88_44 : statsWU 268 88 44 = (455625, 70735950, 25972650, 12980505150) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_88_44
theorem groupStats_269_88_44 : statsWU 269 88 44 = (457650, 71280675, 26091120, 13127036175) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_88_44
theorem groupStats_289_88_44 : statsWU 289 88 44 = (498150, 82600425, 28460520, 16292252925) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_289_88_44
theorem groupStats_290_88_44 : statsWU 290 88 44 = (500175, 83187675, 28578990, 16462555425) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_290_88_44
theorem groupStats_291_88_44 : statsWU 291 88 44 = (502200, 83776950, 28697460, 16634034450) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_291_88_44
theorem groupStats_317_88_44 : statsWU 317 88 44 = (554850, 99808875, 31777680, 21518717175) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_317_88_44
theorem groupStats_318_88_44 : statsWU 318 88 44 = (556875, 100452825, 31896150, 21723493275) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_318_88_44
theorem groupStats_319_88_44 : statsWU 319 88 44 = (558900, 101098800, 32014620, 21929559300) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_319_88_44
theorem groupStats_320_88_44 : statsWU 320 88 44 = (560925, 101746800, 32133090, 22136919300) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_320_88_44

def baseRank_88_45 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData477
def tailRank_88_45 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData198
theorem rank_eq_88_45 : buildWUTables 88 45 = (baseRank_88_45, tailRank_88_45) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_88_45
theorem groupStats_261_88_45 : statsWU 261 88 45 = (441450, 66979575, 25143360, 11985009075) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_88_45
theorem groupStats_262_88_45 : statsWU 262 88 45 = (443475, 67510125, 25261830, 12124013175) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_88_45
theorem groupStats_263_88_45 : statsWU 263 88 45 = (445500, 68042700, 25380300, 12264080400) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_88_45
theorem groupStats_264_88_45 : statsWU 264 88 45 = (447525, 68577300, 25498770, 12405214800) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_88_45
theorem groupStats_265_88_45 : statsWU 265 88 45 = (449550, 69113925, 25617240, 12547420425) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_88_45
theorem groupStats_268_88_45 : statsWU 268 88 45 = (455625, 70735950, 25972650, 12980505150) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_88_45
theorem groupStats_269_88_45 : statsWU 269 88 45 = (457650, 71280675, 26091120, 13127036175) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_88_45
theorem groupStats_289_88_45 : statsWU 289 88 45 = (498150, 82600425, 28460520, 16292252925) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_289_88_45
theorem groupStats_290_88_45 : statsWU 290 88 45 = (500175, 83187675, 28578990, 16462555425) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_290_88_45
theorem groupStats_291_88_45 : statsWU 291 88 45 = (502200, 83776950, 28697460, 16634034450) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_291_88_45
theorem groupStats_317_88_45 : statsWU 317 88 45 = (554850, 99808875, 31777680, 21518717175) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_317_88_45
theorem groupStats_318_88_45 : statsWU 318 88 45 = (556875, 100452825, 31896150, 21723493275) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_318_88_45
theorem groupStats_319_88_45 : statsWU 319 88 45 = (558900, 101098800, 32014620, 21929559300) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_319_88_45
theorem groupStats_320_88_45 : statsWU 320 88 45 = (560925, 101746800, 32133090, 22136919300) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_320_88_45

def baseRank_88_46 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData477
def tailRank_88_46 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData198
theorem rank_eq_88_46 : buildWUTables 88 46 = (baseRank_88_46, tailRank_88_46) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_88_46
theorem groupStats_261_88_46 : statsWU 261 88 46 = (441450, 66979575, 25143360, 11985009075) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_88_46
theorem groupStats_262_88_46 : statsWU 262 88 46 = (443475, 67510125, 25261830, 12124013175) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_88_46
theorem groupStats_263_88_46 : statsWU 263 88 46 = (445500, 68042700, 25380300, 12264080400) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_88_46
theorem groupStats_264_88_46 : statsWU 264 88 46 = (447525, 68577300, 25498770, 12405214800) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_88_46
theorem groupStats_265_88_46 : statsWU 265 88 46 = (449550, 69113925, 25617240, 12547420425) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_88_46
theorem groupStats_268_88_46 : statsWU 268 88 46 = (455625, 70735950, 25972650, 12980505150) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_88_46
theorem groupStats_269_88_46 : statsWU 269 88 46 = (457650, 71280675, 26091120, 13127036175) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_88_46
theorem groupStats_289_88_46 : statsWU 289 88 46 = (498150, 82600425, 28460520, 16292252925) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_289_88_46
theorem groupStats_290_88_46 : statsWU 290 88 46 = (500175, 83187675, 28578990, 16462555425) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_290_88_46
theorem groupStats_291_88_46 : statsWU 291 88 46 = (502200, 83776950, 28697460, 16634034450) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_291_88_46
theorem groupStats_317_88_46 : statsWU 317 88 46 = (554850, 99808875, 31777680, 21518717175) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_317_88_46
theorem groupStats_318_88_46 : statsWU 318 88 46 = (556875, 100452825, 31896150, 21723493275) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_318_88_46
theorem groupStats_319_88_46 : statsWU 319 88 46 = (558900, 101098800, 32014620, 21929559300) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_319_88_46
theorem groupStats_320_88_46 : statsWU 320 88 46 = (560925, 101746800, 32133090, 22136919300) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_320_88_46

def baseRank_88_47 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData477
def tailRank_88_47 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData198
theorem rank_eq_88_47 : buildWUTables 88 47 = (baseRank_88_47, tailRank_88_47) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_88_47
theorem groupStats_268_88_47 : statsWU 268 88 47 = (455625, 70735950, 25972650, 12980505150) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_88_47
theorem groupStats_269_88_47 : statsWU 269 88 47 = (457650, 71280675, 26091120, 13127036175) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_88_47

def baseRank_89_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData478
def tailRank_89_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData169
theorem rank_eq_89_40 : buildWUTables 89 40 = (baseRank_89_40, tailRank_89_40) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_89_40
theorem groupStats_306_89_40 : statsWU 306 89 40 = (538125, 93949450, 30981650, 19585755350) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_306_89_40
theorem groupStats_315_89_40 : statsWU 315 89 40 = (556575, 99687400, 32068355, 21370380800) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_315_89_40
theorem groupStats_316_89_40 : statsWU 316 89 40 = (558625, 100335200, 32189100, 21575085600) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_316_89_40
theorem groupStats_317_89_40 : statsWU 317 89 40 = (560675, 100985050, 32309845, 21781088050) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_317_89_40
theorem groupStats_318_89_40 : statsWU 318 89 40 = (562725, 101636950, 32430590, 21988392250) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_318_89_40


end Koala7000.Anchor25QCert.UpperRegularCache7045

end BundlePiece13

section BundlePiece14

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.UpperRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q14 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_89_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData479
def tailRank_89_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData177
theorem rank_eq_89_41 : buildWUTables 89 41 = (baseRank_89_41, tailRank_89_41) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_89_41
theorem groupStats_315_89_41 : statsWU 315 89 41 = (558747, 100077796, 32254019, 21453898144) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_315_89_41
theorem groupStats_316_89_41 : statsWU 316 89 41 = (560805, 100728124, 32375448, 21659401792) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_316_89_41
theorem groupStats_317_89_41 : statsWU 317 89 41 = (562863, 101380510, 32496877, 21866208154) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_317_89_41
theorem groupStats_318_89_41 : statsWU 318 89 41 = (564921, 102034954, 32618306, 22074321346) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_318_89_41

def baseRank_89_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData480
def tailRank_89_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData185
theorem rank_eq_89_42 : buildWUTables 89 42 = (baseRank_89_42, tailRank_89_42) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_89_42
theorem groupStats_260_89_42 : statsWU 260 89 42 = (446856, 67676840, 25687770, 12072126848) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_260_89_42
theorem groupStats_261_89_42 : statsWU 261 89 42 = (448920, 68215544, 25809718, 12212728592) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_89_42
theorem groupStats_264_89_42 : statsWU 264 89 42 = (455112, 69844040, 26175562, 12641027168) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_89_42
theorem groupStats_265_89_42 : statsWU 265 89 42 = (457176, 70391000, 26297510, 12785971568) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_89_42
theorem groupStats_285_89_42 : statsWU 285 89 42 = (498456, 81763640, 28736470, 15920506448) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_285_89_42
theorem groupStats_286_89_42 : statsWU 286 89 42 = (500520, 82353944, 28858418, 16089333392) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_286_89_42
theorem groupStats_287_89_42 : statsWU 287 89 42 = (502584, 82946312, 28980366, 16259343008) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_287_89_42
theorem groupStats_314_89_42 : statsWU 314 89 42 = (558312, 99720440, 32272962, 21311736368) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_314_89_42
theorem groupStats_315_89_42 : statsWU 315 89 42 = (560376, 100370600, 32394910, 21516536768) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_315_89_42
theorem groupStats_316_89_42 : statsWU 316 89 42 = (562440, 101022824, 32516858, 21722639552) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_316_89_42
theorem groupStats_317_89_42 : statsWU 317 89 42 = (564504, 101677112, 32638806, 21930048848) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_317_89_42
theorem groupStats_318_89_42 : statsWU 318 89 42 = (566568, 102333464, 32760754, 22138768784) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_318_89_42

def baseRank_89_43 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData481
def tailRank_89_43 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData193
theorem rank_eq_89_43 : buildWUTables 89 43 = (baseRank_89_43, tailRank_89_43) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_89_43
theorem groupStats_260_89_43 : statsWU 260 89 43 = (447722, 67808686, 25763540, 12095583104) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_260_89_43
theorem groupStats_261_89_43 : statsWU 261 89 43 = (449790, 68348434, 25885838, 12236457332) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_89_43
theorem groupStats_264_89_43 : statsWU 264 89 43 = (455994, 69980086, 26252732, 12665585944) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_89_43
theorem groupStats_265_89_43 : statsWU 265 89 43 = (458062, 70528106, 26375030, 12810811244) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_89_43
theorem groupStats_284_89_43 : statsWU 284 89 43 = (497354, 81333406, 28698692, 15783447504) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_284_89_43
theorem groupStats_285_89_43 : statsWU 285 89 43 = (499422, 81922786, 28820990, 15951420804) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_285_89_43
theorem groupStats_286_89_43 : statsWU 286 89 43 = (501490, 82514234, 28943288, 16120574932) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_286_89_43
theorem groupStats_287_89_43 : statsWU 287 89 43 = (503558, 83107750, 29065586, 16290914024) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_287_89_43
theorem groupStats_314_89_43 : statsWU 314 89 43 = (559394, 99914386, 32367632, 21353098844) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_314_89_43
theorem groupStats_315_89_43 : statsWU 315 89 43 = (561462, 100565806, 32489930, 21558296144) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_315_89_43
theorem groupStats_316_89_43 : statsWU 316 89 43 = (563530, 101219294, 32612228, 21764798352) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_316_89_43
theorem groupStats_317_89_43 : statsWU 317 89 43 = (565598, 101874850, 32734526, 21972609604) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_317_89_43
theorem groupStats_318_89_43 : statsWU 318 89 43 = (567666, 102532474, 32856824, 22181734036) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_318_89_43
theorem groupStats_342_89_43 : statsWU 342 89 43 = (617298, 118935850, 35791976, 27605428004) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_342_89_43

def baseRank_89_44 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData482
def tailRank_89_44 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData199
theorem rank_eq_89_44 : buildWUTables 89 44 = (baseRank_89_44, tailRank_89_44) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_89_44
theorem groupStats_260_89_44 : statsWU 260 89 44 = (448155, 67874610, 25801860, 12107311320) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_260_89_44
theorem groupStats_263_89_44 : statsWU 263 89 44 = (454365, 69501630, 26169285, 12533594700) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_89_44
theorem groupStats_264_89_44 : statsWU 264 89 44 = (456435, 70048110, 26291760, 12677865420) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_89_44
theorem groupStats_284_89_44 : statsWU 284 89 44 = (497835, 81412410, 28741260, 15798742320) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_284_89_44
theorem groupStats_285_89_44 : statsWU 285 89 44 = (499905, 82002360, 28863735, 15966878070) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_285_89_44
theorem groupStats_286_89_44 : statsWU 286 89 44 = (501975, 82594380, 28986210, 16136195790) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_286_89_44
theorem groupStats_314_89_44 : statsWU 314 89 44 = (559935, 100011360, 32415510, 21373780170) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_314_89_44
theorem groupStats_315_89_44 : statsWU 315 89 44 = (562005, 100663410, 32537985, 21579175920) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_315_89_44
theorem groupStats_316_89_44 : statsWU 316 89 44 = (564075, 101317530, 32660460, 21785877840) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_316_89_44
theorem groupStats_317_89_44 : statsWU 317 89 44 = (566145, 101973720, 32782935, 21993890070) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_317_89_44
theorem groupStats_318_89_44 : statsWU 318 89 44 = (568215, 102631980, 32905410, 22203216750) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_318_89_44

def baseRank_89_45 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData482
def tailRank_89_45 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData199
theorem rank_eq_89_45 : buildWUTables 89 45 = (baseRank_89_45, tailRank_89_45) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_89_45
private theorem baseStats_89_45 : tailBase 89 45 = (92115, 5745630, 4736160, 388076700) := by decide +kernel
private theorem plateStats_89_45 : tailPlate 89 45 = (2070, 122475) := by decide +kernel
theorem groupStats_260_89_45 : statsWU 260 89 45 = (448155, 67874610, 25801860, 12107311320) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_260_89_45
theorem groupStats_263_89_45 : statsWU 263 89 45 = (454365, 69501630, 26169285, 12533594700) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_89_45
theorem groupStats_264_89_45 : statsWU 264 89 45 = (456435, 70048110, 26291760, 12677865420) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_89_45
theorem groupStats_284_89_45 : statsWU 284 89 45 = (497835, 81412410, 28741260, 15798742320) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_284_89_45
theorem groupStats_285_89_45 : statsWU 285 89 45 = (499905, 82002360, 28863735, 15966878070) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_285_89_45
theorem groupStats_286_89_45 : statsWU 286 89 45 = (501975, 82594380, 28986210, 16136195790) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_286_89_45
theorem groupStats_292_89_45 : statsWU 292 89 45 = (514395, 86189970, 29721060, 17177155320) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_292_89_45
theorem groupStats_314_89_45 : statsWU 314 89 45 = (559935, 100011360, 32415510, 21373780170) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_314_89_45
theorem groupStats_315_89_45 : statsWU 315 89 45 = (562005, 100663410, 32537985, 21579175920) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_315_89_45
theorem groupStats_316_89_45 : statsWU 316 89 45 = (564075, 101317530, 32660460, 21785877840) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_316_89_45
theorem groupStats_317_89_45 : statsWU 317 89 45 = (566145, 101973720, 32782935, 21993890070) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_317_89_45
theorem groupStats_318_89_45 : statsWU 318 89 45 = (568215, 102631980, 32905410, 22203216750) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_318_89_45
theorem groupStats_332_89_45 : statsWU 332 89 45 = (597195, 112064970, 34620060, 25274125920) :=
  statsWU_of_cached (by decide) baseStats_89_45 plateStats_89_45 (by decide +kernel)


end Koala7000.Anchor25QCert.UpperRegularCache7045

end BundlePiece14

section BundlePiece15

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.UpperRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q15 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_89_46 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData482
def tailRank_89_46 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData199
theorem rank_eq_89_46 : buildWUTables 89 46 = (baseRank_89_46, tailRank_89_46) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_89_46
private theorem baseStats_89_46 : tailBase 89 46 = (92115, 5745630, 4736160, 388076700) := by decide +kernel
private theorem plateStats_89_46 : tailPlate 89 46 = (2070, 122475) := by decide +kernel
theorem groupStats_260_89_46 : statsWU 260 89 46 = (448155, 67874610, 25801860, 12107311320) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_260_89_46
theorem groupStats_263_89_46 : statsWU 263 89 46 = (454365, 69501630, 26169285, 12533594700) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_89_46
theorem groupStats_264_89_46 : statsWU 264 89 46 = (456435, 70048110, 26291760, 12677865420) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_89_46
theorem groupStats_284_89_46 : statsWU 284 89 46 = (497835, 81412410, 28741260, 15798742320) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_284_89_46
theorem groupStats_285_89_46 : statsWU 285 89 46 = (499905, 82002360, 28863735, 15966878070) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_285_89_46
theorem groupStats_286_89_46 : statsWU 286 89 46 = (501975, 82594380, 28986210, 16136195790) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_286_89_46
theorem groupStats_292_89_46 : statsWU 292 89 46 = (514395, 86189970, 29721060, 17177155320) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_292_89_46
theorem groupStats_314_89_46 : statsWU 314 89 46 = (559935, 100011360, 32415510, 21373780170) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_314_89_46
theorem groupStats_315_89_46 : statsWU 315 89 46 = (562005, 100663410, 32537985, 21579175920) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_315_89_46
theorem groupStats_316_89_46 : statsWU 316 89 46 = (564075, 101317530, 32660460, 21785877840) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_316_89_46
theorem groupStats_317_89_46 : statsWU 317 89 46 = (566145, 101973720, 32782935, 21993890070) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_317_89_46
theorem groupStats_318_89_46 : statsWU 318 89 46 = (568215, 102631980, 32905410, 22203216750) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_318_89_46
theorem groupStats_332_89_46 : statsWU 332 89 46 = (597195, 112064970, 34620060, 25274125920) :=
  statsWU_of_cached (by decide) baseStats_89_46 plateStats_89_46 (by decide +kernel)

def baseRank_89_47 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData482
def tailRank_89_47 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData199
theorem rank_eq_89_47 : buildWUTables 89 47 = (baseRank_89_47, tailRank_89_47) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_89_47
theorem groupStats_263_89_47 : statsWU 263 89 47 = (454365, 69501630, 26169285, 12533594700) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_89_47
theorem groupStats_264_89_47 : statsWU 264 89 47 = (456435, 70048110, 26291760, 12677865420) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_89_47
theorem groupStats_292_89_47 : statsWU 292 89 47 = (514395, 86189970, 29721060, 17177155320) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_292_89_47

def baseRank_90_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData483
def tailRank_90_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData178
theorem rank_eq_90_41 : buildWUTables 90 41 = (baseRank_90_41, tailRank_90_41) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_90_41
theorem groupStats_314_90_41 : statsWU 314 90 41 = (567000, 101403575, 33060580, 21680169175) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_314_90_41

def baseRank_90_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData484
def tailRank_90_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData186
theorem rank_eq_90_42 : buildWUTables 90 42 = (baseRank_90_42, tailRank_90_42) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_90_42
theorem groupStats_279_90_42 : statsWU 279 90 42 = (495145, 79840551, 28821352, 15240051099) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_279_90_42
theorem groupStats_280_90_42 : statsWU 280 90 42 = (497252, 80430511, 28947170, 15405239899) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_280_90_42
theorem groupStats_281_90_42 : statsWU 281 90 42 = (499359, 81022578, 29072988, 15571610726) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_281_90_42
theorem groupStats_282_90_42 : statsWU 282 90 42 = (501466, 81616752, 29198806, 15739167794) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_282_90_42
theorem groupStats_283_90_42 : statsWU 283 90 42 = (503573, 82213033, 29324624, 15907915317) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_283_90_42

def baseRank_90_43 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData485
def tailRank_90_43 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData194
theorem rank_eq_90_43 : buildWUTables 90 43 = (baseRank_90_43, tailRank_90_43) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_90_43
theorem groupStats_278_90_43 : statsWU 278 90 43 = (494208, 79441648, 28798484, 15111894512) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_278_90_43
theorem groupStats_280_90_43 : statsWU 280 90 43 = (498432, 80622256, 29051000, 15441875504) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_280_90_43
theorem groupStats_281_90_43 : statsWU 281 90 43 = (500544, 81215728, 29177258, 15608641136) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_281_90_43
theorem groupStats_282_90_43 : statsWU 282 90 43 = (502656, 81811312, 29303516, 15776595824) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_282_90_43
theorem groupStats_288_90_43 : statsWU 288 90 43 = (515328, 85429168, 30061064, 16809530672) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_288_90_43
theorem groupStats_313_90_43 : statsWU 313 90 43 = (568128, 101321968, 33217514, 21596009072) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_313_90_43


end Koala7000.Anchor25QCert.UpperRegularCache7045

end BundlePiece15

section BundlePiece16

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.UpperRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q16 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_90_44 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData486
def tailRank_90_44 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData200
theorem rank_eq_90_44 : buildWUTables 90 44 = (baseRank_90_44, tailRank_90_44) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_90_44
theorem groupStats_259_90_44 : statsWU 259 90 44 = (454725, 68745255, 26456985, 12224374995) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_90_44
theorem groupStats_264_90_44 : statsWU 264 90 44 = (465300, 71515905, 27089610, 12950306445) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_90_44
theorem groupStats_278_90_44 : statsWU 278 90 44 = (494910, 79555020, 28860960, 15133407330) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_278_90_44
theorem groupStats_279_90_44 : statsWU 279 90 44 = (497025, 80145105, 28987485, 15298041045) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_279_90_44
theorem groupStats_280_90_44 : statsWU 280 90 44 = (499140, 80737305, 29114010, 15463857045) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_280_90_44
theorem groupStats_281_90_44 : statsWU 281 90 44 = (501255, 81331620, 29240535, 15630859560) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_281_90_44
theorem groupStats_282_90_44 : statsWU 282 90 44 = (503370, 81928050, 29367060, 15799052820) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_282_90_44
theorem groupStats_313_90_44 : statsWU 313 90 44 = (568935, 101466420, 33289335, 21626732280) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_313_90_44

def baseRank_90_45 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData487
def tailRank_90_45 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData208
theorem rank_eq_90_45 : buildWUTables 90 45 = (baseRank_90_45, tailRank_90_45) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_90_45
theorem groupStats_279_90_45 : statsWU 279 90 45 = (497260, 80183175, 29008635, 15305289855) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_279_90_45
theorem groupStats_280_90_45 : statsWU 280 90 45 = (499376, 80775655, 29135250, 15471184255) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_280_90_45
theorem groupStats_281_90_45 : statsWU 281 90 45 = (501492, 81370251, 29261865, 15638265731) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_281_90_45
theorem groupStats_282_90_45 : statsWU 282 90 45 = (503608, 81966963, 29388480, 15806538515) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_282_90_45
theorem groupStats_287_90_45 : statsWU 287 90 45 = (514188, 84982263, 30021555, 16665920175) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_287_90_45

def baseRank_90_46 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData487
def tailRank_90_46 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData208
theorem rank_eq_90_46 : buildWUTables 90 46 = (baseRank_90_46, tailRank_90_46) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_90_46
theorem groupStats_279_90_46 : statsWU 279 90 46 = (497260, 80183175, 29008635, 15305289855) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_279_90_46
theorem groupStats_280_90_46 : statsWU 280 90 46 = (499376, 80775655, 29135250, 15471184255) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_280_90_46
theorem groupStats_281_90_46 : statsWU 281 90 46 = (501492, 81370251, 29261865, 15638265731) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_281_90_46
theorem groupStats_282_90_46 : statsWU 282 90 46 = (503608, 81966963, 29388480, 15806538515) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_282_90_46
theorem groupStats_287_90_46 : statsWU 287 90 46 = (514188, 84982263, 30021555, 16665920175) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_287_90_46

def baseRank_90_47 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData487
def tailRank_90_47 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData208
theorem rank_eq_90_47 : buildWUTables 90 47 = (baseRank_90_47, tailRank_90_47) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_90_47
theorem groupStats_287_90_47 : statsWU 287 90 47 = (514188, 84982263, 30021555, 16665920175) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_287_90_47

def baseRank_91_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData488
def tailRank_91_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData179
theorem rank_eq_91_41 : buildWUTables 91 41 = (baseRank_91_41, tailRank_91_41) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_91_41
private theorem baseStats_91_41 : tailBase 91 41 = (97461, 6213585, 5092115, 429112215) := by decide +kernel
private theorem plateStats_91_41 : tailPlate 91 41 = (2142, 129031) := by decide +kernel
theorem groupStats_247_91_41 : statsWU 247 91 41 = (433755, 63047271, 25349982, 10724753025) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_247_91_41
theorem groupStats_249_91_41 : statsWU 249 91 41 = (438039, 64111845, 25608044, 10989300735) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_249_91_41
theorem groupStats_250_91_41 : statsWU 250 91 41 = (440181, 64647345, 25737075, 11123175735) :=
  statsWU_of_cached (by decide) baseStats_91_41 plateStats_91_41 (by decide +kernel)
theorem groupStats_255_91_41 : statsWU 255 91 41 = (450891, 67356975, 26382230, 11808733545) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_255_91_41


end Koala7000.Anchor25QCert.UpperRegularCache7045

end BundlePiece16

section BundlePiece17

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.UpperRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q17 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_91_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData489
def tailRank_91_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData187
theorem rank_eq_91_42 : buildWUTables 91 42 = (baseRank_91_42, tailRank_91_42) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_91_42
theorem groupStats_249_91_42 : statsWU 249 91 42 = (439675, 64352725, 25751152, 11030472875) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_249_91_42
theorem groupStats_274_91_42 : statsWU 274 91 42 = (493425, 78435225, 28994427, 14722882875) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_91_42

def baseRank_91_43 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData490
def tailRank_91_43 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData195
theorem rank_eq_91_43 : buildWUTables 91 43 = (baseRank_91_43, tailRank_91_43) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_91_43
theorem groupStats_246_91_43 : statsWU 246 91 43 = (434434, 62929328, 25468938, 10663540426) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_246_91_43
theorem groupStats_262_91_43 : statsWU 262 91 43 = (468930, 71708560, 27553130, 12898588010) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_262_91_43
theorem groupStats_274_91_43 : statsWU 274 91 43 = (494802, 78655192, 29116274, 14764067010) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_91_43
theorem groupStats_275_91_43 : statsWU 275 91 43 = (496958, 79248092, 29246536, 14927114510) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_275_91_43
theorem groupStats_276_91_43 : statsWU 276 91 43 = (499114, 79843148, 29376798, 15091349966) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_276_91_43
theorem groupStats_277_91_43 : statsWU 277 91 43 = (501270, 80440360, 29507060, 15256777690) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_277_91_43
theorem groupStats_278_91_43 : statsWU 278 91 43 = (503426, 81039728, 29637322, 15423401994) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_278_91_43

def baseRank_91_44 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData491
def tailRank_91_44 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData201
theorem rank_eq_91_44 : buildWUTables 91 44 = (baseRank_91_44, tailRank_91_44) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_91_44
theorem groupStats_246_91_44 : statsWU 246 91 44 = (435240, 63046800, 25541070, 10683389160) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_246_91_44
theorem groupStats_259_91_44 : statsWU 259 91 44 = (463320, 70151040, 27239130, 12481155000) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_91_44
theorem groupStats_261_91_44 : statsWU 261 91 44 = (467640, 71276400, 27500370, 12774312360) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_91_44
theorem groupStats_275_91_44 : statsWU 275 91 44 = (497880, 79395840, 29329050, 14954873400) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_275_91_44
theorem groupStats_276_91_44 : statsWU 276 91 44 = (500040, 79992000, 29459670, 15119413560) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_276_91_44
theorem groupStats_277_91_44 : statsWU 277 91 44 = (502200, 80590320, 29590290, 15285148200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_277_91_44
theorem groupStats_282_91_44 : statsWU 282 91 44 = (513000, 83614320, 30243390, 16131889800) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_282_91_44
theorem groupStats_283_91_44 : statsWU 283 91 44 = (515160, 84225600, 30374010, 16304882040) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_283_91_44

def baseRank_91_45 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData492
def tailRank_91_45 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData209
theorem rank_eq_91_45 : buildWUTables 91 45 = (baseRank_91_45, tailRank_91_45) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_91_45
theorem groupStats_246_91_45 : statsWU 246 91 45 = (435643, 63105537, 25577541, 10693313617) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_246_91_45
theorem groupStats_261_91_45 : statsWU 261 91 45 = (468073, 71342757, 27539556, 12786172857) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_91_45
theorem groupStats_275_91_45 : statsWU 275 91 45 = (498341, 79469715, 29370770, 14968752935) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_275_91_45
theorem groupStats_276_91_45 : statsWU 276 91 45 = (500503, 80066427, 29501571, 15133445447) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_276_91_45
theorem groupStats_277_91_45 : statsWU 277 91 45 = (502665, 80665301, 29632372, 15299333545) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_277_91_45
theorem groupStats_282_91_45 : statsWU 282 91 45 = (513475, 83692101, 30286377, 16146859165) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_282_91_45

def baseRank_91_46 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData492
def tailRank_91_46 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData209
theorem rank_eq_91_46 : buildWUTables 91 46 = (baseRank_91_46, tailRank_91_46) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_91_46
theorem groupStats_261_91_46 : statsWU 261 91 46 = (468073, 71342757, 27539556, 12786172857) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_91_46
theorem groupStats_275_91_46 : statsWU 275 91 46 = (498341, 79469715, 29370770, 14968752935) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_275_91_46
theorem groupStats_276_91_46 : statsWU 276 91 46 = (500503, 80066427, 29501571, 15133445447) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_276_91_46
theorem groupStats_277_91_46 : statsWU 277 91 46 = (502665, 80665301, 29632372, 15299333545) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_277_91_46
theorem groupStats_282_91_46 : statsWU 282 91 46 = (513475, 83692101, 30286377, 16146859165) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_282_91_46


end Koala7000.Anchor25QCert.UpperRegularCache7045

end BundlePiece17

section BundlePiece18

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.UpperRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q18 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_91_47 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData492
def tailRank_91_47 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData209
theorem rank_eq_91_47 : buildWUTables 91 47 = (baseRank_91_47, tailRank_91_47) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_91_47
theorem groupStats_282_91_47 : statsWU 282 91 47 = (513475, 83692101, 30286377, 16146859165) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_282_91_47

def baseRank_91_48 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData492
def tailRank_91_48 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData209
theorem rank_eq_91_48 : buildWUTables 91 48 = (baseRank_91_48, tailRank_91_48) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_91_48
theorem groupStats_304_91_48 : statsWU 304 91 48 = (561039, 97652135, 33163999, 20246043595) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_304_91_48

def baseRank_91_49 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData492
def tailRank_91_49 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData209
theorem rank_eq_91_49 : buildWUTables 91 49 = (baseRank_91_49, tailRank_91_49) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_91_49
theorem groupStats_304_91_49 : statsWU 304 91 49 = (561039, 97652135, 33163999, 20246043595) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_304_91_49

def baseRank_92_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData493
def tailRank_92_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData188
theorem rank_eq_92_42 : buildWUTables 92 42 = (baseRank_92_42, tailRank_92_42) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_92_42
theorem groupStats_325_92_42 : statsWU 325 92 42 = (614040, 113497984, 36619488, 25103961064) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_325_92_42
theorem groupStats_326_92_42 : statsWU 326 92 42 = (616233, 114212902, 36753175, 25337024332) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_326_92_42

def baseRank_92_43 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData494
def tailRank_92_43 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData196
theorem rank_eq_92_43 : buildWUTables 92 43 = (baseRank_92_43, tailRank_92_43) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_92_43
theorem groupStats_271_92_43 : statsWU 271 92 43 = (497200, 78399750, 29541160, 14570003250) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_271_92_43
theorem groupStats_272_92_43 : statsWU 272 92 43 = (499400, 78998150, 29675470, 14732768050) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_272_92_43
theorem groupStats_273_92_43 : statsWU 273 92 43 = (501600, 79598750, 29809780, 14896731850) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_273_92_43
theorem groupStats_274_92_43 : statsWU 274 92 43 = (503800, 80201550, 29944090, 15061899050) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_92_43
theorem groupStats_286_92_43 : statsWU 286 92 43 = (530200, 87606750, 31555810, 17139372250) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_286_92_43
theorem groupStats_287_92_43 : statsWU 287 92 43 = (532400, 88238150, 31690120, 17320584050) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_287_92_43
theorem groupStats_288_92_43 : statsWU 288 92 43 = (534600, 88871750, 31824430, 17503060850) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_288_92_43
theorem groupStats_300_92_43 : statsWU 300 92 43 = (561000, 96646550, 33436150, 19793054050) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_300_92_43


end Koala7000.Anchor25QCert.UpperRegularCache7045

end BundlePiece18

section BundlePiece19

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.UpperRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q19 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_92_44 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData495
def tailRank_92_44 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData202
theorem rank_eq_92_44 : buildWUTables 92 44 = (baseRank_92_44, tailRank_92_44) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_92_44
theorem groupStats_270_92_44 : statsWU 270 92 44 = (496125, 77981295, 29508090, 14441263095) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_270_92_44
theorem groupStats_271_92_44 : statsWU 271 92 44 = (498330, 78578850, 29642850, 14603200500) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_271_92_44
theorem groupStats_272_92_44 : statsWU 272 92 44 = (500535, 79178610, 29777610, 14766335220) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_272_92_44
theorem groupStats_273_92_44 : statsWU 273 92 44 = (502740, 79780575, 29912370, 14930671665) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_273_92_44
theorem groupStats_278_92_44 : statsWU 278 92 44 = (513765, 82823475, 30586170, 15770534115) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_278_92_44
theorem groupStats_286_92_44 : statsWU 286 92 44 = (531405, 87806775, 31664250, 17178408975) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_286_92_44
theorem groupStats_287_92_44 : statsWU 287 92 44 = (533610, 88439610, 31799010, 17360032620) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_287_92_44
theorem groupStats_346_92_44 : statsWU 346 92 44 = (663705, 129679725, 39749850, 30470876625) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_346_92_44

def baseRank_92_45 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData496
def tailRank_92_45 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData210
theorem rank_eq_92_45 : buildWUTables 92 45 = (baseRank_92_45, tailRank_92_45) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_92_45
theorem groupStats_270_92_45 : statsWU 270 92 45 = (496800, 78087944, 29569513, 14460961304) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_270_92_45
theorem groupStats_271_92_45 : statsWU 271 92 45 = (499008, 78686312, 29704546, 14623119032) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_271_92_45
theorem groupStats_272_92_45 : statsWU 272 92 45 = (501216, 79286888, 29839579, 14786475704) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_272_92_45
theorem groupStats_277_92_45 : statsWU 277 92 45 = (512256, 82322888, 30514744, 15621397784) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_277_92_45
theorem groupStats_278_92_45 : statsWU 278 92 45 = (514464, 82936712, 30649777, 15792040856) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_278_92_45
theorem groupStats_285_92_45 : statsWU 285 92 45 = (529920, 87295304, 31595008, 17021225624) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_285_92_45
theorem groupStats_286_92_45 : statsWU 286 92 45 = (532128, 87926792, 31730041, 17201831192) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_286_92_45
theorem groupStats_287_92_45 : statsWU 287 92 45 = (534336, 88560488, 31865074, 17383701944) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_287_92_45

def baseRank_92_46 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData497
def tailRank_92_46 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData217
theorem rank_eq_92_46 : buildWUTables 92 46 = (baseRank_92_46, tailRank_92_46) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_92_46
theorem groupStats_270_92_46 : statsWU 270 92 46 = (497025, 78123494, 29590213, 14467527404) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_270_92_46
theorem groupStats_271_92_46 : statsWU 271 92 46 = (499234, 78722133, 29725338, 14629758573) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_271_92_46
theorem groupStats_276_92_46 : statsWU 276 92 46 = (510279, 81748463, 30400963, 15458995083) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_276_92_46
theorem groupStats_277_92_46 : statsWU 277 92 46 = (512488, 82360356, 30536088, 15628489444) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_277_92_46
theorem groupStats_278_92_46 : statsWU 278 92 46 = (514697, 82974458, 30671213, 15799209800) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_278_92_46
theorem groupStats_285_92_46 : statsWU 285 92 46 = (530160, 87335024, 31617088, 17028951264) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_285_92_46
theorem groupStats_286_92_46 : statsWU 286 92 46 = (532369, 87966798, 31752213, 17209638628) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_286_92_46
theorem groupStats_287_92_46 : statsWU 287 92 46 = (534578, 88600781, 31887338, 17391591749) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_287_92_46

def baseRank_92_47 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData497
def tailRank_92_47 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData217
theorem rank_eq_92_47 : buildWUTables 92 47 = (baseRank_92_47, tailRank_92_47) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_92_47
theorem groupStats_277_92_47 : statsWU 277 92 47 = (512488, 82360356, 30536088, 15628489444) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_277_92_47
theorem groupStats_278_92_47 : statsWU 278 92 47 = (514697, 82974458, 30671213, 15799209800) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_278_92_47

def baseRank_93_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData498
def tailRank_93_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData189
theorem rank_eq_93_42 : buildWUTables 93 42 = (baseRank_93_42, tailRank_93_42) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_93_42
theorem groupStats_326_93_42 : statsWU 326 93 42 = (627198, 116391626, 37772920, 25830191504) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_326_93_42
theorem groupStats_328_93_42 : statsWU 328 93 42 = (631670, 117856206, 38048292, 26309842572) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_328_93_42


end Koala7000.Anchor25QCert.UpperRegularCache7045

end BundlePiece19

section BundlePiece20

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.UpperRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q20 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_93_43 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData499
def tailRank_93_43 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData197
theorem rank_eq_93_43 : buildWUTables 93 43 = (baseRank_93_43, tailRank_93_43) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_93_43
theorem groupStats_300_93_43 : statsWU 300 93 43 = (571098, 98518706, 34375264, 20185283404) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_300_93_43
theorem groupStats_325_93_43 : statsWU 325 93 43 = (627198, 116078006, 37835314, 25684261504) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_325_93_43
theorem groupStats_326_93_43 : statsWU 326 93 43 = (629442, 116809550, 37973716, 25922744848) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_326_93_43
theorem groupStats_327_93_43 : statsWU 327 93 43 = (631686, 117543338, 38112118, 26162693524) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_327_93_43

def baseRank_93_44 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData500
def tailRank_93_44 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData203
theorem rank_eq_93_44 : buildWUTables 93 44 = (baseRank_93_44, tailRank_93_44) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_93_44
theorem groupStats_265_93_44 : statsWU 265 93 44 = (493875, 76497000, 29650365, 13924317000) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_265_93_44
theorem groupStats_266_93_44 : statsWU 266 93 44 = (496125, 77095500, 29789310, 14083518000) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_93_44
theorem groupStats_267_93_44 : statsWU 267 93 44 = (498375, 77696250, 29928255, 14243918250) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_93_44
theorem groupStats_268_93_44 : statsWU 268 93 44 = (500625, 78299250, 30067200, 14405522250) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_93_44
theorem groupStats_274_93_44 : statsWU 274 93 44 = (514125, 81964500, 30900870, 15400677000) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_93_44
theorem groupStats_281_93_44 : statsWU 281 93 44 = (529875, 86343000, 31873485, 16617963000) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_281_93_44
theorem groupStats_282_93_44 : statsWU 282 93 44 = (532125, 86977500, 32012430, 16796892000) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_282_93_44
theorem groupStats_283_93_44 : statsWU 283 93 44 = (534375, 87614250, 32151375, 16977092250) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_283_93_44
theorem groupStats_287_93_44 : statsWU 287 93 44 = (543375, 90183750, 32707155, 17710695750) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_287_93_44
theorem groupStats_325_93_44 : statsWU 325 93 44 = (628875, 116389500, 37987065, 25753039500) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_325_93_44
theorem groupStats_326_93_44 : statsWU 326 93 44 = (631125, 117123000, 38126010, 25992160500) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_326_93_44

def baseRank_93_45 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData501
def tailRank_93_45 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData211
theorem rank_eq_93_45 : buildWUTables 93 45 = (baseRank_93_45, tailRank_93_45) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_93_45
theorem groupStats_243_93_45 : statsWU 243 93 45 = (445165, 64013600, 26665855, 10735317390) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_243_93_45
theorem groupStats_265_93_45 : statsWU 265 93 45 = (494753, 76633746, 29730697, 13949140464) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_93_45
theorem groupStats_266_93_45 : statsWU 266 93 45 = (497007, 77233310, 29870008, 14108624488) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_93_45
theorem groupStats_267_93_45 : statsWU 267 93 45 = (499261, 77835128, 30009319, 14269309894) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_93_45
theorem groupStats_274_93_45 : statsWU 274 93 45 = (515039, 82110966, 30984496, 15428125104) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_93_45
theorem groupStats_281_93_45 : statsWU 281 93 45 = (530817, 86497250, 31959673, 16647575168) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_281_93_45
theorem groupStats_282_93_45 : statsWU 282 93 45 = (533071, 87132878, 32098984, 16826822264) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_282_93_45
theorem groupStats_283_93_45 : statsWU 283 93 45 = (535325, 87770760, 32238295, 17007342870) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_283_93_45
theorem groupStats_287_93_45 : statsWU 287 93 45 = (544341, 90344828, 32795539, 17742250554) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_287_93_45
theorem groupStats_325_93_45 : statsWU 325 93 45 = (629993, 116597166, 38089357, 25798891804) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_325_93_45
theorem groupStats_326_93_45 : statsWU 326 93 45 = (632247, 117331970, 38228668, 26038437908) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_326_93_45

def baseRank_93_46 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData502
def tailRank_93_46 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData218
theorem rank_eq_93_46 : buildWUTables 93 46 = (baseRank_93_46, tailRank_93_46) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_93_46
theorem groupStats_265_93_46 : statsWU 265 93 46 = (495192, 76702120, 29771304, 13961552288) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_93_46
theorem groupStats_266_93_46 : statsWU 266 93 46 = (497448, 77302216, 29910800, 14121177824) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_93_46
theorem groupStats_280_93_46 : statsWU 280 93 46 = (529032, 85940440, 31863744, 16484245328) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_280_93_46
theorem groupStats_281_93_46 : statsWU 281 93 46 = (531288, 86574376, 32003240, 16662381344) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_281_93_46
theorem groupStats_282_93_46 : statsWU 282 93 46 = (533544, 87210568, 32142736, 16841787488) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_282_93_46
theorem groupStats_283_93_46 : statsWU 283 93 46 = (535800, 87849016, 32282232, 17022468272) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_283_93_46
theorem groupStats_287_93_46 : statsWU 287 93 46 = (544824, 90425368, 32840216, 17758028048) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_287_93_46
theorem groupStats_288_93_46 : statsWU 288 93 46 = (547080, 91075096, 32979712, 17945149712) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_288_93_46
theorem groupStats_325_93_46 : statsWU 325 93 46 = (630552, 116701000, 38141064, 25821818048) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_325_93_46

def baseRank_93_47 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData502
def tailRank_93_47 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData218
theorem rank_eq_93_47 : buildWUTables 93 47 = (baseRank_93_47, tailRank_93_47) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_93_47
theorem groupStats_273_93_47 : statsWU 273 93 47 = (513240, 81566056, 30887272, 15272477792) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_273_93_47


end Koala7000.Anchor25QCert.UpperRegularCache7045

end BundlePiece20

section BundlePiece21

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.UpperRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q21 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_94_44 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData503
def tailRank_94_44 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData204
theorem rank_eq_94_44 : buildWUTables 94 44 = (baseRank_94_44, tailRank_94_44) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_94_44
theorem groupStats_264_94_44 : statsWU 264 94 44 = (500310, 77356035, 30327810, 14037851745) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_94_44
theorem groupStats_265_94_44 : statsWU 265 94 44 = (502605, 77964210, 30470985, 14199018120) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_94_44
theorem groupStats_278_94_44 : statsWU 278 94 44 = (532440, 86079330, 32332260, 16406748450) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_278_94_44
theorem groupStats_279_94_44 : statsWU 279 94 44 = (534735, 86719635, 32475435, 16585393545) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_279_94_44
theorem groupStats_280_94_44 : statsWU 280 94 44 = (537030, 87362235, 32618610, 16765321545) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_280_94_44
theorem groupStats_281_94_44 : statsWU 281 94 44 = (539325, 88007130, 32761785, 16946537040) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_281_94_44
theorem groupStats_287_94_44 : statsWU 287 94 44 = (553095, 91924695, 33620835, 18061124445) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_287_94_44

def baseRank_94_45 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData504
def tailRank_94_45 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData212
theorem rank_eq_94_45 : buildWUTables 94 45 = (baseRank_94_45, tailRank_94_45) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_94_45
theorem groupStats_269_94_45 : statsWU 269 94 45 = (512900, 80596025, 31146255, 14888370925) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_94_45
theorem groupStats_277_94_45 : statsWU 277 94 45 = (531300, 85628425, 32295335, 16264828925) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_277_94_45
theorem groupStats_278_94_45 : statsWU 278 94 45 = (533600, 86267825, 32438970, 16442582125) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_278_94_45
theorem groupStats_279_94_45 : statsWU 279 94 45 = (535900, 86909525, 32582605, 16621616425) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_279_94_45
theorem groupStats_280_94_45 : statsWU 280 94 45 = (538200, 87553525, 32726240, 16801936425) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_280_94_45
theorem groupStats_281_94_45 : statsWU 281 94 45 = (540500, 88199825, 32869875, 16983546725) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_281_94_45
theorem groupStats_287_94_45 : statsWU 287 94 45 = (554300, 92125925, 33731685, 18100562425) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_287_94_45

def baseRank_94_46 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData505
def tailRank_94_46 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData219
theorem rank_eq_94_46 : buildWUTables 94 46 = (baseRank_94_46, tailRank_94_46) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_94_46
theorem groupStats_269_94_46 : statsWU 269 94 46 = (513569, 80701726, 31208470, 14907844084) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_94_46
theorem groupStats_277_94_46 : statsWU 277 94 46 = (531993, 85740690, 32359782, 16286097464) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_277_94_46
theorem groupStats_278_94_46 : statsWU 278 94 46 = (534296, 86380924, 32503696, 16464082516) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_278_94_46
theorem groupStats_279_94_46 : statsWU 279 94 46 = (536599, 87023461, 32647610, 16643350339) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_279_94_46
theorem groupStats_280_94_46 : statsWU 280 94 46 = (538902, 87668301, 32791524, 16823905539) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_280_94_46

def baseRank_94_47 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData506
def tailRank_94_47 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData224
theorem rank_eq_94_47 : buildWUTables 94 47 = (baseRank_94_47, tailRank_94_47) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_94_47
theorem groupStats_268_94_47 : statsWU 268 94 47 = (511488, 80117184, 31085424, 14747615424) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_94_47
theorem groupStats_269_94_47 : statsWU 269 94 47 = (513792, 80736960, 31229432, 14914335168) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_94_47
theorem groupStats_318_94_47 : statsWU 318 94 47 = (626688, 113928384, 38285824, 24695193024) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_318_94_47

def baseRank_94_49 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData506
def tailRank_94_49 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData224
theorem rank_eq_94_49 : buildWUTables 94 49 = (baseRank_94_49, tailRank_94_49) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_94_49
theorem groupStats_317_94_49 : statsWU 317 94 49 = (624384, 113195712, 38141816, 24462203328) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_317_94_49


end Koala7000.Anchor25QCert.UpperRegularCache7045

end BundlePiece21

section BundlePiece22

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.UpperRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q22 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_95_44 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData507
def tailRank_95_44 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData205
theorem rank_eq_95_44 : buildWUTables 95 44 = (baseRank_95_44, tailRank_95_44) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_95_44
theorem groupStats_333_95_44 : statsWU 333 95 44 = (670410, 127084620, 41322660, 28807883130) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_333_95_44

def baseRank_95_45 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData508
def tailRank_95_45 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData213
theorem rank_eq_95_45 : buildWUTables 95 45 = (baseRank_95_45, tailRank_95_45) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_95_45
theorem groupStats_278_95_45 : statsWU 278 95 45 = (543099, 87928471, 33341375, 16767491119) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_278_95_45
theorem groupStats_284_95_45 : statsWU 284 95 45 = (557175, 91890865, 34229405, 17882946085) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_284_95_45
theorem groupStats_332_95_45 : statsWU 332 95 45 = (669783, 126630433, 41333645, 28621714165) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_332_95_45
theorem groupStats_333_95_45 : statsWU 333 95 45 = (672129, 127411651, 41481650, 28881859759) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_333_95_45

def baseRank_95_46 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData509
def tailRank_95_46 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData220
theorem rank_eq_95_46 : buildWUTables 95 46 = (baseRank_95_46, tailRank_95_46) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_95_46
theorem groupStats_284_95_46 : statsWU 284 95 46 = (558125, 92048325, 34318225, 17913510675) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_284_95_46
theorem groupStats_332_95_46 : statsWU 332 95 46 = (670925, 126847125, 41440417, 28670588675) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_332_95_46
theorem groupStats_333_95_46 : statsWU 333 95 46 = (673275, 127629675, 41588796, 28931177825) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_333_95_46

def baseRank_96_44 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData511
def tailRank_96_44 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData206
theorem rank_eq_96_44 : buildWUTables 96 44 = (baseRank_96_44, tailRank_96_44) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_96_44
theorem groupStats_253_96_44 : statsWU 253 96 44 = (491310, 73461975, 30304260, 12820072215) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_253_96_44

def baseRank_96_45 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData512
def tailRank_96_45 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData214
theorem rank_eq_96_45 : buildWUTables 96 45 = (baseRank_96_45, tailRank_96_45) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_96_45
theorem groupStats_253_96_45 : statsWU 253 96 45 = (492752, 73678982, 30438338, 12857831818) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_253_96_45
theorem groupStats_285_96_45 : statsWU 285 96 45 = (569296, 94307590, 35315810, 18423767050) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_285_96_45
theorem groupStats_286_96_45 : statsWU 286 96 45 = (571688, 94991702, 35468231, 18619423082) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_286_96_45


end Koala7000.Anchor25QCert.UpperRegularCache7045

end BundlePiece22

section BundlePiece23

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.UpperRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q23 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_97_44 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData516
def tailRank_97_44 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData207
theorem rank_eq_97_44 : buildWUTables 97 44 = (baseRank_97_44, tailRank_97_44) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_97_44
theorem groupStats_316_97_44 : statsWU 316 97 44 = (652455, 118409850, 40922100, 25543017900) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_316_97_44
theorem groupStats_317_97_44 : statsWU 317 97 44 = (654885, 119180160, 41078235, 25787206170) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_317_97_44
theorem groupStats_318_97_44 : statsWU 318 97 44 = (657315, 119952900, 41234370, 26032937490) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_318_97_44
theorem groupStats_336_97_44 : statsWU 336 97 44 = (701055, 134277750, 44044800, 30725503200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_336_97_44

def baseRank_97_45 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData517
def tailRank_97_45 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData215
theorem rank_eq_97_45 : buildWUTables 97 45 = (baseRank_97_45, tailRank_97_45) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_97_45
theorem groupStats_315_97_45 : statsWU 315 97 45 = (652165, 118030894, 40966013, 25383817244) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_315_97_45
theorem groupStats_316_97_45 : statsWU 316 97 45 = (654603, 118801302, 41122896, 25627266172) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_316_97_45
theorem groupStats_317_97_45 : statsWU 317 97 45 = (657041, 119574148, 41279779, 25872258354) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_317_97_45
theorem groupStats_341_97_45 : statsWU 341 97 45 = (715553, 138853852, 45044971, 32227724522) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_341_97_45

def baseRank_97_46 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData518
def tailRank_97_46 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData222
theorem rank_eq_97_46 : buildWUTables 97 46 = (baseRank_97_46, tailRank_97_46) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_97_46
theorem groupStats_243_97_46 : statsWU 243 97 46 = (477802, 69139538, 29781268, 11623737320) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_243_97_46
theorem groupStats_315_97_46 : statsWU 315 97 46 = (653770, 118322594, 41117668, 25446404984) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_315_97_46
theorem groupStats_316_97_46 : statsWU 316 97 46 = (656214, 119094898, 41275118, 25690453048) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_316_97_46
theorem groupStats_340_97_46 : statsWU 340 97 46 = (714870, 138363394, 45053918, 32022964584) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_340_97_46
theorem groupStats_341_97_46 : statsWU 341 97 46 = (717314, 139196798, 45211368, 32307155348) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_341_97_46

def baseRank_97_47 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData519
def tailRank_97_47 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData227
theorem rank_eq_97_47 : buildWUTables 97 47 = (baseRank_97_47, tailRank_97_47) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_97_47
theorem groupStats_243_97_47 : statsWU 243 97 47 = (478584, 69253512, 29855944, 11642839776) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_243_97_47
theorem groupStats_315_97_47 : statsWU 315 97 47 = (654840, 118517064, 41219848, 25488130464) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_315_97_47
theorem groupStats_316_97_47 : statsWU 316 97 47 = (657288, 119290632, 41377680, 25732577952) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_316_97_47

def baseRank_97_48 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData520
def tailRank_97_48 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData235
theorem rank_eq_97_48 : buildWUTables 97 48 = (baseRank_97_48, tailRank_97_48) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_97_48
theorem groupStats_315_97_48 : statsWU 315 97 48 = (655375, 118614300, 41271475, 25508993300) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_315_97_48
theorem groupStats_316_97_48 : statsWU 316 97 48 = (657825, 119388500, 41429500, 25753640500) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_316_97_48


end Koala7000.Anchor25QCert.UpperRegularCache7045

end BundlePiece23
