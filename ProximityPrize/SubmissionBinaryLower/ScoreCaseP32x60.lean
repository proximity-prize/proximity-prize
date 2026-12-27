import ProximityPrize.SubmissionBinaryLower.LocalPay71PriceProofF6463x64
import ProximityPrize.SubmissionBinaryLower.BranchA32Cert0x66
import ProximityPrize.SubmissionBinaryLower.LocalPay71PriceProofG25663x97y0r12
import ProximityPrize.SubmissionBinaryLower.LocalPay71ScoreCaseP32x60x828p2r0
import ProximityPrize.SubmissionBinaryLower.JoinRanges70
import ProximityPrize.SubmissionBinaryLower.AlignPay73
import ProximityPrize.SubmissionBinaryLower.Strong53
import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.RationalRows
set_option Elab.async false

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
private def zqmScoreCaseP32x60R0 : FQ.R := .le (.k 0) (.v 2)
private def zqmScoreCaseP32x60R1 : FQ.R := .le (.k 0) (.v 14)
private def zqmScoreCaseP32x60R2 : FQ.R := .le (.v 11) (.v 13)
private def zqmScoreCaseP32x60R3 : FQ.R := .le (.add (.add (.v 10) (.v 14)) (.k 5)) (.mul 2 (.v 13))
private def zqmScoreCaseP32x60R4 : FQ.R := .le (.v 4) (.v 9)
private def zqmScoreCaseP32x60R5 : FQ.R := .eq (.v 15) (.add (.sub (.add (.add (.mul 2 (.v 3)) (.mul 2 (.v 16))) (.v 7)) (.v 9)) (.mul 2 (.v 6)))
private def zqmScoreCaseP32x60R6 : FQ.R := .le (.add (.add (.add (.v 11) (.sub (.v 3) (.mul 2 (.v 4)))) (.mul 4 (.sub (.add (.v 10) (.v 6)) (.add (.k 524288) (.v 5))))) (.k 2097176)) (.mul 9 (.v 13))
private def zqmScoreCaseP32x60R7 : FQ.R := .le (.add (.add (.k 52) (.mul 8 (.v 15))) (.mul 16 (.v 7))) (.add (.add (.add (.mul 17 (.v 13)) (.mul 7 (.v 11))) (.mul 4 (.v 14))) (.mul 16 (.v 16)))
private def zqmScoreCaseP32x60R8 : FQ.R := .le (.v 19) (.sub (.v 3) (.mul 2 (.v 4)))
private def zqmScoreCaseP32x60R9 : FQ.R := .le (.mul 4 (.v 20)) (.add (.mul 4 (.v 5)) (.sub (.v 3) (.mul 2 (.v 4))))
private def zqmScoreCaseP32x60R10 : FQ.R := .le (.mul 4 (.v 21)) (.add (.mul 8 (.v 5)) (.sub (.v 3) (.mul 2 (.v 4))))
private def zqmScoreCaseP32x60R11 : FQ.R := .le (.mul 2 (.v 22)) (.add (.add (.mul 28 (.v 5)) (.mul 5 (.sub (.sub (.v 3) (.mul 2 (.v 4))) (.mul 4 (.v 5))))) (.mul 2 (.k 0)))
private def zqmScoreCaseP32x60R12 : FQ.R := .le (.add (.mul 1000 (.v 13)) (.mul 1278 (.add (.mul 2 (.v 0)) (.v 1)))) (.add (.k 315050000) (.mul 1210 (.v 2)))
private def zqmScoreCaseP32x60R13 : FQ.R := .le (.k 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 208886676 (.sub (.add (.v 0) (.v 1)) (.v 1))) (.mul 109817879 (.v 1))) (.mul (-415363707) (.v 2))) (.mul 100737469 (.sub (.sub (.v 8) (.mul 2 (.k 0))) (.k 0)))) (.mul 106944434 (.sub (.sub (.sub (.sub (.add (.v 7) (.v 3)) (.v 4)) (.k 0)) (.k 0)) (.k 0)))) (.mul (-97864184) (.sub (.v 3) (.mul 2 (.v 4))))) (.mul (-64681041) (.sub (.add (.sub (.add (.k 524288) (.v 5)) (.v 6)) (.k 0)) (.k 0)))) (.mul 0 (.sub (.sub (.v 11) (.v 12)) (.mul 0 (.k 0))))) (.mul 6327776 (.v 20))) (.mul 44851929 (.v 19))) (.mul 0 (.v 23))) (.mul 5000000000 (.mul 2 (.k 0)))) (.mul (-52198629) (.add (.k 524288) (.v 5)))) (.mul 13765039 (.v 5))) (.mul 3525289 (.k (-32)))) (.mul 1745602 (.v 21))) (.mul 5476782 (.v 22)))
private def zqmScoreCaseP32x60R14 : FQ.R := .le (.k 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 151304885 (.sub (.add (.v 0) (.v 1)) (.v 1))) (.mul 119959276 (.v 1))) (.mul (-302609309) (.v 2))) (.mul 71572176 (.sub (.sub (.v 8) (.mul 2 (.k 0))) (.k 0)))) (.mul 79732529 (.sub (.sub (.sub (.sub (.add (.v 7) (.v 3)) (.v 4)) (.k 0)) (.k 0)) (.k 0)))) (.mul (-151304665) (.sub (.v 3) (.mul 2 (.v 4))))) (.mul (-42853124) (.sub (.add (.sub (.add (.k 524288) (.v 5)) (.v 6)) (.k 0)) (.k 0)))) (.mul 0 (.sub (.sub (.v 11) (.v 12)) (.mul 0 (.k 0))))) (.mul 1588771 (.v 20))) (.mul 0 (.v 19))) (.mul 0 (.v 23))) (.mul 5000000000 (.mul 2 (.k 0)))) (.mul (-39939497) (.add (.k 524288) (.v 5)))) (.mul 1948290 (.v 5))) (.mul 3364455 (.k (-32)))) (.mul 1363816 (.v 21))) (.mul 3933651 (.v 22)))
private def zqmScoreCaseP32x60R15 : FQ.R := .le (.k 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 100000360 (.sub (.add (.v 0) (.v 1)) (.v 1))) (.mul 350 (.v 1))) (.mul (-93793538) (.v 2))) (.mul 40168130 (.sub (.sub (.v 8) (.mul 2 (.k 0))) (.k 0)))) (.mul 37411939 (.sub (.sub (.sub (.sub (.add (.v 7) (.v 3)) (.v 4)) (.k 0)) (.k 0)) (.k 0)))) (.mul (-18425859) (.sub (.v 3) (.mul 2 (.v 4))))) (.mul (-25410020) (.sub (.add (.sub (.add (.k 524288) (.v 5)) (.v 6)) (.k 0)) (.k 0)))) (.mul 0 (.sub (.sub (.v 11) (.v 12)) (.mul 0 (.k 0))))) (.mul 2699190 (.v 20))) (.mul 50 (.v 19))) (.mul 0 (.v 23))) (.mul 150000500 (.mul 2 (.k 0)))) (.mul (-18088661) (.add (.k 524288) (.v 5)))) (.mul 0 (.v 5))) (.mul 1234611 (.k (-32)))) (.mul 165093 (.v 21))) (.mul 2142625 (.v 22)))
private def zqmScoreCaseP32x60R16 : FQ.R := .lt (.k 19000) (.add (.v 0) (.v 1))
private def zqmScoreCaseP32x60R17 : FQ.R := .eq (.mulr (.v 5) 2) (.sub (.v 9) (.v 4))
private def zqmScoreCaseP32x60R18 : FQ.R := .eq (.mulr (.v 8) 2) (.v 10)
private def zqmScoreCaseP32x60R19 : FQ.R := .le (.add (.mul 1000 (.v 13)) (.mul 1266 (.add (.mul 2 (.v 0)) (.v 1)))) (.add (.k 315435000) (.mul 1186 (.v 2)))
private def zqmScoreCaseP32x60R20 : FQ.R := .le (.k 0) (.v 0)
private def zqmScoreCaseP32x60R21 : FQ.R := .le (.k 0) (.v 1)
private def zqmScoreCaseP32x60R22 : FQ.R := .le (.add (.mul 4 (.v 5)) (.k 64)) (.sub (.v 3) (.mul 2 (.v 4)))
private def zqmScoreCaseP32x60R23 : FQ.R := .le (.sub (.v 3) (.mul 2 (.v 4))) (.k 2432)
private def zqmScoreCaseP32x60R24 : FQ.R := .le (.k 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 11603378527 (.sub (.add (.v 0) (.v 1)) (.v 1))) (.mul 801690764 (.v 1))) (.mul (-10210967464) (.v 2))) (.mul 2589478744 (.sub (.sub (.v 8) (.mul 2 (.k 0))) (.k 0)))) (.mul 2516006888 (.sub (.sub (.sub (.sub (.add (.v 7) (.v 3)) (.v 4)) (.k 0)) (.k 0)) (.k 0)))) (.mul (-5105485232) (.sub (.v 3) (.mul 2 (.v 4))))) (.mul (-1718838845) (.sub (.add (.sub (.add (.k 524288) (.v 5)) (.v 6)) (.k 0)) (.k 0)))) (.mul 0 (.sub (.sub (.v 11) (.v 12)) (.mul 0 (.k 0))))) (.mul 318592034 (.v 20))) (.mul 6996732661 (.v 19))) (.mul 0 (.v 23))) (.mul 20000000200 (.mul 2 (.k 0)))) (.mul (-1225842646) (.add (.k 524288) (.v 5)))) (.mul 316709592 (.v 5))) (.mul 85007750 (.k (-32)))) (.mul 19747575 (.v 21))) (.mul 137761520 (.v 22)))
private def zqmScoreCaseP32x60R25 : FQ.R := .lt (.k 20400) (.v 2)
private def zqmScoreCaseP32x60R26 : FQ.R := .le (.add (.mul 1000 (.v 13)) (.mul 1275 (.add (.mul 2 (.v 0)) (.v 1)))) (.add (.k 315140000) (.mul 1200 (.v 2)))
private def zqmScoreCaseP32x60R27 : FQ.R := .le (.add (.v 17) (.k 2)) (.v 13)
private def zqmScoreCaseP32x60R28 : FQ.R := .le (.add (.add (.mul 2 (.v 7)) (.v 3)) (.k 1)) (.add (.v 11) (.v 17))
private def zqmScoreCaseP32x60R29 : FQ.R := .le (.mul 4 (.v 19)) (.add (.mul 4 (.v 5)) (.sub (.v 3) (.mul 2 (.v 4))))
private def zqmScoreCaseP32x60R30 : FQ.R := .le (.mul 4 (.v 20)) (.add (.mul 8 (.v 5)) (.sub (.v 3) (.mul 2 (.v 4))))
private def zqmScoreCaseP32x60R31 : FQ.R := .le (.mul 2 (.v 21)) (.add (.add (.mul 28 (.v 5)) (.mul 5 (.sub (.sub (.v 3) (.mul 2 (.v 4))) (.mul 4 (.v 5))))) (.mul 2 (.k 0)))
private def zqmScoreCaseP32x60R32 : FQ.R := .le (.k 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 11603378527 (.sub (.add (.v 0) (.v 1)) (.v 1))) (.mul 801690764 (.v 1))) (.mul (-10210967464) (.v 2))) (.mul 2589478744 (.sub (.sub (.v 8) (.mul 2 (.k 0))) (.k 0)))) (.mul 2516006888 (.sub (.sub (.sub (.sub (.add (.v 7) (.v 3)) (.v 4)) (.k 0)) (.k 0)) (.k 0)))) (.mul (-5105485232) (.sub (.v 3) (.mul 2 (.v 4))))) (.mul (-1718838845) (.sub (.add (.sub (.add (.k 524288) (.v 5)) (.v 6)) (.k 0)) (.k 0)))) (.mul 0 (.sub (.sub (.v 11) (.v 12)) (.mul 0 (.k 0))))) (.mul 318592034 (.v 19))) (.mul 6996732661 (.v 22))) (.mul 0 (.v 23))) (.mul 20000000200 (.mul 2 (.k 0)))) (.mul (-1225842646) (.add (.k 524288) (.v 5)))) (.mul 316709592 (.v 5))) (.mul 85007750 (.k (-32)))) (.mul 19747575 (.v 20))) (.mul 137761520 (.v 21)))
private def zqmScoreCaseP32x60R33 : FQ.R := .le (.sub (.v 3) (.mul 2 (.v 4))) (.k 7040)
private def zqmScoreCaseP32x60R34 : FQ.R := .le (.mul 4 (.v 22)) (.mul 3 (.sub (.v 3) (.mul 2 (.v 4))))
private def zqmScoreCaseP32x60R35 : FQ.R := .le (.k 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 35266273 (.sub (.add (.v 0) (.v 1)) (.v 1))) (.mul 2633261 (.v 1))) (.mul (-30632811) (.v 2))) (.mul 7771427 (.sub (.sub (.v 8) (.mul 2 (.k 0))) (.k 0)))) (.mul 7545578 (.sub (.sub (.sub (.sub (.add (.v 7) (.v 3)) (.v 4)) (.k 0)) (.k 0)) (.k 0)))) (.mul (-3762993) (.sub (.v 3) (.mul 2 (.v 4))))) (.mul (-4777243) (.sub (.add (.sub (.add (.k 524288) (.v 5)) (.v 6)) (.k 0)) (.k 0)))) (.mul 0 (.sub (.sub (.v 11) (.v 12)) (.mul 0 (.k 0))))) (.mul 434234 (.v 19))) (.mul 50 (.v 22))) (.mul 0 (.v 23))) (.mul 5000000000 (.mul 2 (.k 0)))) (.mul (-3836951) (.add (.k 524288) (.v 5)))) (.mul 20 (.v 5))) (.mul 298273 (.k (-32)))) (.mul 25436 (.v 20))) (.mul 427934 (.v 21)))
private def zqmScoreCaseP32x60R36 : FQ.R := .le (.k 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 55502320 (.sub (.add (.v 0) (.v 1)) (.v 1))) (.mul 95342122 (.v 1))) (.mul (-143797368) (.v 2))) (.mul 34764203 (.sub (.sub (.v 8) (.mul 2 (.k 0))) (.k 0)))) (.mul 37135081 (.sub (.sub (.sub (.sub (.add (.v 7) (.v 3)) (.v 4)) (.k 0)) (.k 0)) (.k 0)))) (.mul (-71898684) (.sub (.v 3) (.mul 2 (.v 4))))) (.mul (-20737866) (.sub (.add (.sub (.add (.k 524288) (.v 5)) (.v 6)) (.k 0)) (.k 0)))) (.mul 0 (.sub (.sub (.v 11) (.v 12)) (.mul 0 (.k 0))))) (.mul 2292444 (.v 19))) (.mul 64318174 (.v 22))) (.mul 0 (.v 23))) (.mul 5000000000 (.mul 2 (.k 0)))) (.mul (-20320583) (.add (.k 524288) (.v 5)))) (.mul 20 (.v 5))) (.mul 1728489 (.k (-32)))) (.mul 518347 (.v 20))) (.mul 1975273 (.v 21)))
private def zqmScoreCaseP32x60R37 : FQ.R := .lt (.k 7040) (.sub (.v 3) (.mul 2 (.v 4)))
private def zqmScoreCaseP32x60R38 : FQ.R := .le (.mul 20 (.v 22)) (.mul 11 (.sub (.v 3) (.mul 2 (.v 4))))
private def zqmScoreCaseP32x60R39 : FQ.R := .le (.k 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 151304885 (.sub (.add (.v 0) (.v 1)) (.v 1))) (.mul 119959276 (.v 1))) (.mul (-302609309) (.v 2))) (.mul 71572176 (.sub (.sub (.v 8) (.mul 2 (.k 0))) (.k 0)))) (.mul 79732529 (.sub (.sub (.sub (.sub (.add (.v 7) (.v 3)) (.v 4)) (.k 0)) (.k 0)) (.k 0)))) (.mul (-151304665) (.sub (.v 3) (.mul 2 (.v 4))))) (.mul (-42853124) (.sub (.add (.sub (.add (.k 524288) (.v 5)) (.v 6)) (.k 0)) (.k 0)))) (.mul 0 (.sub (.sub (.v 11) (.v 12)) (.mul 0 (.k 0))))) (.mul 1588771 (.v 19))) (.mul 0 (.v 22))) (.mul 0 (.v 23))) (.mul 5000000000 (.mul 2 (.k 0)))) (.mul (-39939497) (.add (.k 524288) (.v 5)))) (.mul 1948290 (.v 5))) (.mul 3364455 (.k (-32)))) (.mul 1363816 (.v 20))) (.mul 3933651 (.v 21)))
private def zqmScoreCaseP32x60R40 : FQ.R := .le (.k 32768) (.sub (.v 3) (.mul 2 (.v 4)))
private def zqmScoreCaseP32x60R41 : FQ.R := .lt (.sub (.sub (.add (.add (.mul 1000000 (.v 13)) (.mul 2244772 (.v 0))) (.mul 1122289 (.v 1))) (.mul 1101832 (.v 2))) (.mul 109671 (.v 12))) (.k 281528000000)
private def zqmScoreCaseP32x60R42 : FQ.R := .le (.k 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1520269646 (.sub (.add (.v 0) (.v 1)) (.v 1))) (.mul 1086464867 (.v 1))) (.mul (-1276942795) (.v 2))) (.mul 439809118 (.sub (.sub (.v 8) (.mul 2 (.k 0))) (.k 0)))) (.mul 623376032 (.sub (.sub (.sub (.sub (.add (.v 7) (.v 3)) (.v 4)) (.k 0)) (.k 0)) (.k 0)))) (.mul (-278787106) (.sub (.v 3) (.mul 2 (.v 4))))) (.mul (-393115467) (.sub (.add (.sub (.add (.k 524288) (.v 5)) (.v 6)) (.k 0)) (.k 0)))) (.mul (-115130273) (.sub (.sub (.v 11) (.v 12)) (.mul 1 (.k 0))))) (.mul 62319272 (.v 20))) (.mul 0 (.v 19))) (.mul 0 (.v 23))) (.mul 5000000000 (.mul 2 (.k 0)))) (.mul (-205974338) (.add (.k 524288) (.v 5)))) (.mul 22407424 (.v 5))) (.mul 6025724 (.k (-32)))) (.mul 25981638 (.v 21))) (.mul 17321092 (.v 22)))
private def zqmScoreCaseP32x60R43 : FQ.R := .lt (.v 12) (.k 195350)
private def zqmScoreCaseP32x60R44 : FQ.R := .le (.k 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 55502320 (.sub (.add (.v 0) (.v 1)) (.v 1))) (.mul 95342122 (.v 1))) (.mul (-143797368) (.v 2))) (.mul 34764203 (.sub (.sub (.v 8) (.mul 2 (.k 0))) (.k 0)))) (.mul 37135081 (.sub (.sub (.sub (.sub (.add (.v 7) (.v 3)) (.v 4)) (.k 0)) (.k 0)) (.k 0)))) (.mul (-71898684) (.sub (.v 3) (.mul 2 (.v 4))))) (.mul (-20737866) (.sub (.add (.sub (.add (.k 524288) (.v 5)) (.v 6)) (.k 0)) (.k 0)))) (.mul 0 (.sub (.sub (.v 11) (.v 12)) (.mul 0 (.k 0))))) (.mul 2292444 (.v 19))) (.mul 64318174 (.v 20))) (.mul 0 (.v 21))) (.mul 5000000000 (.mul 2 (.k 0)))) (.mul (-20320583) (.add (.k 524288) (.v 5)))) (.mul 20 (.v 5))) (.mul 1728489 (.k (-32)))) (.mul 518347 (.v 22))) (.mul 1975273 (.v 23)))
private def zqmScoreCaseP32x60R45 : FQ.R := .le (.k 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 11603378527 (.sub (.add (.v 0) (.v 1)) (.v 1))) (.mul 801690764 (.v 1))) (.mul (-10210967464) (.v 2))) (.mul 2589478744 (.sub (.sub (.v 8) (.mul 2 (.k 0))) (.k 0)))) (.mul 2516006888 (.sub (.sub (.sub (.sub (.add (.v 7) (.v 3)) (.v 4)) (.k 0)) (.k 0)) (.k 0)))) (.mul (-5105485232) (.sub (.v 3) (.mul 2 (.v 4))))) (.mul (-1718838845) (.sub (.add (.sub (.add (.k 524288) (.v 5)) (.v 6)) (.k 0)) (.k 0)))) (.mul 0 (.sub (.sub (.v 11) (.v 12)) (.mul 0 (.k 0))))) (.mul 318592034 (.v 19))) (.mul 6996732661 (.v 20))) (.mul 0 (.v 21))) (.mul 20000000200 (.mul 2 (.k 0)))) (.mul (-1225842646) (.add (.k 524288) (.v 5)))) (.mul 316709592 (.v 5))) (.mul 85007750 (.k (-32)))) (.mul 19747575 (.v 22))) (.mul 137761520 (.v 23)))
private def zqmScoreCaseP32x60R46 : FQ.R := .le (.v 12) (.v 11)
private def zqmScoreCaseP32x60R47 : FQ.R := .le (.mul 2 (.v 23)) (.add (.add (.mul 28 (.v 5)) (.mul 5 (.sub (.sub (.v 3) (.mul 2 (.v 4))) (.mul 4 (.v 5))))) (.mul 2 (.k 0)))
private def zqmScoreCaseP32x60R48 : FQ.R := .le (.mul 4 (.v 22)) (.add (.mul 8 (.v 5)) (.sub (.v 3) (.mul 2 (.v 4))))
private def zqmScoreCaseP32x60R49 : FQ.R := .le (.k 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 208886676 (.sub (.add (.v 0) (.v 1)) (.v 1))) (.mul 109817879 (.v 1))) (.mul (-415363707) (.v 2))) (.mul 100737469 (.sub (.sub (.v 8) (.mul 2 (.k 0))) (.k 0)))) (.mul 106944434 (.sub (.sub (.sub (.sub (.add (.v 7) (.v 3)) (.v 4)) (.k 0)) (.k 0)) (.k 0)))) (.mul (-97864184) (.sub (.v 3) (.mul 2 (.v 4))))) (.mul (-64681041) (.sub (.add (.sub (.add (.k 524288) (.v 5)) (.v 6)) (.k 0)) (.k 0)))) (.mul 0 (.sub (.sub (.v 11) (.v 12)) (.mul 0 (.k 0))))) (.mul 6327776 (.v 19))) (.mul 44851929 (.v 20))) (.mul 0 (.v 21))) (.mul 5000000000 (.mul 2 (.k 0)))) (.mul (-52198629) (.add (.k 524288) (.v 5)))) (.mul 13765039 (.v 5))) (.mul 3525289 (.k (-32)))) (.mul 1745602 (.v 22))) (.mul 5476782 (.v 23)))
private def zqmScoreCaseP32x60R50 : FQ.R := .le (.v 20) (.sub (.v 3) (.mul 2 (.v 4)))
private def zqmScoreCaseP32x60R51 : FQ.R := .lt (.v 24) (.k 290683)
private def zqmScoreCaseP32x60R52 : FQ.R := .lt (.k 23300) (.add (.add (.v 0) (.v 1)) (.v 2))
private def zqmScoreCaseP32x60R53 : FQ.R := .eq (.mulr (.v 24) 1000000) (.sub (.sub (.add (.add (.mul 1000000 (.v 13)) (.mul 2387812 (.v 0))) (.mul 1193814 (.v 1))) (.mul 1107063 (.v 2))) (.mul 79247 (.v 12)))
private def zqmScoreCaseP32x60R54 : FQ.R := .le (.mul 2 (.v 19)) (.add (.add (.mul 28 (.v 5)) (.mul 5 (.sub (.sub (.v 3) (.mul 2 (.v 4))) (.mul 4 (.v 5))))) (.mul 2 (.k 0)))
private def zqmScoreCaseP32x60R55 : FQ.R := .le (.k 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 151304885 (.sub (.add (.v 0) (.v 1)) (.v 1))) (.mul 119959276 (.v 1))) (.mul (-302609309) (.v 2))) (.mul 71572176 (.sub (.sub (.v 8) (.mul 2 (.k 0))) (.k 0)))) (.mul 79732529 (.sub (.sub (.sub (.sub (.add (.v 7) (.v 3)) (.v 4)) (.k 0)) (.k 0)) (.k 0)))) (.mul (-151304665) (.sub (.v 3) (.mul 2 (.v 4))))) (.mul (-42853124) (.sub (.add (.sub (.add (.k 524288) (.v 5)) (.v 6)) (.k 0)) (.k 0)))) (.mul 0 (.sub (.sub (.v 11) (.v 12)) (.mul 0 (.k 0))))) (.mul 1588771 (.v 20))) (.mul 0 (.v 21))) (.mul 0 (.v 22))) (.mul 5000000000 (.mul 2 (.k 0)))) (.mul (-39939497) (.add (.k 524288) (.v 5)))) (.mul 1948290 (.v 5))) (.mul 3364455 (.k (-32)))) (.mul 1363816 (.v 23))) (.mul 3933651 (.v 19)))
private def zqmScoreCaseP32x60R56 : FQ.R := .le (.k 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 313513874 (.sub (.add (.v 0) (.v 1)) (.v 1))) (.mul 156757107 (.v 1))) (.mul (-245700146) (.v 2))) (.mul 59354617 (.sub (.sub (.v 8) (.mul 2 (.k 0))) (.k 0)))) (.mul 63496056 (.sub (.sub (.sub (.sub (.add (.v 7) (.v 3)) (.v 4)) (.k 0)) (.k 0)) (.k 0)))) (.mul (-28343495) (.sub (.v 3) (.mul 2 (.v 4))))) (.mul (-34990237) (.sub (.add (.sub (.add (.k 524288) (.v 5)) (.v 6)) (.k 0)) (.k 0)))) (.mul 0 (.sub (.sub (.v 11) (.v 12)) (.mul 0 (.k 0))))) (.mul 3129308 (.v 20))) (.mul 50 (.v 21))) (.mul 0 (.v 22))) (.mul 150000500 (.mul 2 (.k 0)))) (.mul (-34793326) (.add (.k 524288) (.v 5)))) (.mul 0 (.v 5))) (.mul 2985078 (.k (-32)))) (.mul 853988 (.v 23))) (.mul 3381850 (.v 19)))
private def zqmScoreCaseP32x60R57 : FQ.R := .le (.v 21) (.sub (.v 3) (.mul 2 (.v 4)))
private def zqmScoreCaseP32x60R58 : FQ.R := .le (.k 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 35266273 (.sub (.add (.v 0) (.v 1)) (.v 1))) (.mul 2633261 (.v 1))) (.mul (-30632811) (.v 2))) (.mul 7771427 (.sub (.sub (.v 8) (.mul 2 (.k 0))) (.k 0)))) (.mul 7545578 (.sub (.sub (.sub (.sub (.add (.v 7) (.v 3)) (.v 4)) (.k 0)) (.k 0)) (.k 0)))) (.mul (-3762993) (.sub (.v 3) (.mul 2 (.v 4))))) (.mul (-4777243) (.sub (.add (.sub (.add (.k 524288) (.v 5)) (.v 6)) (.k 0)) (.k 0)))) (.mul 0 (.sub (.sub (.v 11) (.v 12)) (.mul 0 (.k 0))))) (.mul 434234 (.v 20))) (.mul 50 (.v 21))) (.mul 0 (.v 22))) (.mul 5000000000 (.mul 2 (.k 0)))) (.mul (-3836951) (.add (.k 524288) (.v 5)))) (.mul 20 (.v 5))) (.mul 298273 (.k (-32)))) (.mul 25436 (.v 23))) (.mul 427934 (.v 19)))
private def zqmScoreCaseP32x60R59 : FQ.R := .le (.mul 4 (.v 23)) (.add (.mul 8 (.v 5)) (.sub (.v 3) (.mul 2 (.v 4))))
private def zqmScoreCaseP32x60R60 : FQ.R := .le (.k 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 21154794155 (.sub (.add (.v 0) (.v 1)) (.v 1))) (.mul 5577398577 (.v 1))) (.mul (-24570021570) (.v 2))) (.mul 6091435566 (.sub (.sub (.v 8) (.mul 2 (.k 0))) (.k 0)))) (.mul 6193592719 (.sub (.sub (.sub (.sub (.add (.v 7) (.v 3)) (.v 4)) (.k 0)) (.k 0)) (.k 0)))) (.mul (-3125109000) (.sub (.v 3) (.mul 2 (.v 4))))) (.mul (-3668396288) (.sub (.add (.sub (.add (.k 524288) (.v 5)) (.v 6)) (.k 0)) (.k 0)))) (.mul 0 (.sub (.sub (.v 11) (.v 12)) (.mul 0 (.k 0))))) (.mul 321572142 (.v 20))) (.mul 5000 (.v 21))) (.mul 0 (.v 22))) (.mul 6000 (.mul 2 (.k 0)))) (.mul (-3268964386) (.add (.k 524288) (.v 5)))) (.mul 1482053253 (.v 5))) (.mul 267738187 (.k (-32)))) (.mul 50818005 (.v 23))) (.mul 340927270 (.v 19)))
private def zqmScoreCaseP32x60R61 : FQ.R := .le (.mul 20 (.v 19)) (.mul 11 (.sub (.v 3) (.mul 2 (.v 4))))
private def zqmScoreCaseP32x60R62 : FQ.R := .le (.sub (.sub (.add (.mul 8 (.v 5)) (.mul 2 (.v 10))) (.mul 4 (.sub (.add (.v 7) (.v 3)) (.v 4)))) (.mul 4 (.v 6))) (.k 0)
private def zqmScoreCaseP32x60R63 : FQ.R := .le (.k 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 11603378527 (.sub (.add (.v 0) (.v 1)) (.v 1))) (.mul 801690764 (.v 1))) (.mul (-10210967464) (.v 2))) (.mul 2589478744 (.sub (.sub (.v 8) (.mul 2 (.k 0))) (.k 0)))) (.mul 2516006888 (.sub (.sub (.sub (.sub (.add (.v 7) (.v 3)) (.v 4)) (.k 0)) (.k 0)) (.k 0)))) (.mul (-5105485232) (.sub (.v 3) (.mul 2 (.v 4))))) (.mul (-1718838845) (.sub (.add (.sub (.add (.k 524288) (.v 5)) (.v 6)) (.k 0)) (.k 0)))) (.mul 0 (.sub (.sub (.v 11) (.v 12)) (.mul 0 (.k 0))))) (.mul 318592034 (.v 20))) (.mul 6996732661 (.v 19))) (.mul 0 (.v 21))) (.mul 20000000200 (.mul 2 (.k 0)))) (.mul (-1225842646) (.add (.k 524288) (.v 5)))) (.mul 316709592 (.v 5))) (.mul 85007750 (.k (-32)))) (.mul 19747575 (.v 22))) (.mul 137761520 (.v 23)))
private def zqmScoreCaseP32x60R64 : FQ.R := .le (.k 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 313513874 (.sub (.add (.v 0) (.v 1)) (.v 1))) (.mul 156757107 (.v 1))) (.mul (-245700146) (.v 2))) (.mul 59354617 (.sub (.sub (.v 8) (.mul 2 (.k 0))) (.k 0)))) (.mul 63496056 (.sub (.sub (.sub (.sub (.add (.v 7) (.v 3)) (.v 4)) (.k 0)) (.k 0)) (.k 0)))) (.mul (-28343495) (.sub (.v 3) (.mul 2 (.v 4))))) (.mul (-34990237) (.sub (.add (.sub (.add (.k 524288) (.v 5)) (.v 6)) (.k 0)) (.k 0)))) (.mul 0 (.sub (.sub (.v 11) (.v 12)) (.mul 0 (.k 0))))) (.mul 3129308 (.v 20))) (.mul 50 (.v 19))) (.mul 0 (.v 21))) (.mul 150000500 (.mul 2 (.k 0)))) (.mul (-34793326) (.add (.k 524288) (.v 5)))) (.mul 0 (.v 5))) (.mul 2985078 (.k (-32)))) (.mul 853988 (.v 22))) (.mul 3381850 (.v 23)))
private def zqmScoreCaseP32x60R65 : FQ.R := .le (.k 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 21154794155 (.sub (.add (.v 0) (.v 1)) (.v 1))) (.mul 5577398577 (.v 1))) (.mul (-24570021570) (.v 2))) (.mul 6091435566 (.sub (.sub (.v 8) (.mul 2 (.k 0))) (.k 0)))) (.mul 6193592719 (.sub (.sub (.sub (.sub (.add (.v 7) (.v 3)) (.v 4)) (.k 0)) (.k 0)) (.k 0)))) (.mul (-3125109000) (.sub (.v 3) (.mul 2 (.v 4))))) (.mul (-3668396288) (.sub (.add (.sub (.add (.k 524288) (.v 5)) (.v 6)) (.k 0)) (.k 0)))) (.mul 0 (.sub (.sub (.v 11) (.v 12)) (.mul 0 (.k 0))))) (.mul 321572142 (.v 20))) (.mul 5000 (.v 19))) (.mul 0 (.v 21))) (.mul 6000 (.mul 2 (.k 0)))) (.mul (-3268964386) (.add (.k 524288) (.v 5)))) (.mul 1482053253 (.v 5))) (.mul 267738187 (.k (-32)))) (.mul 50818005 (.v 22))) (.mul 340927270 (.v 23)))
private def zqmScoreCaseP32x60R66 : FQ.R := .le (.k 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 55502320 (.sub (.add (.v 0) (.v 1)) (.v 1))) (.mul 95342122 (.v 1))) (.mul (-143797368) (.v 2))) (.mul 34764203 (.sub (.sub (.v 8) (.mul 2 (.k 0))) (.k 0)))) (.mul 37135081 (.sub (.sub (.sub (.sub (.add (.v 7) (.v 3)) (.v 4)) (.k 0)) (.k 0)) (.k 0)))) (.mul (-71898684) (.sub (.v 3) (.mul 2 (.v 4))))) (.mul (-20737866) (.sub (.add (.sub (.add (.k 524288) (.v 5)) (.v 6)) (.k 0)) (.k 0)))) (.mul 0 (.sub (.sub (.v 11) (.v 12)) (.mul 0 (.k 0))))) (.mul 2292444 (.v 20))) (.mul 64318174 (.v 19))) (.mul 0 (.v 21))) (.mul 5000000000 (.mul 2 (.k 0)))) (.mul (-20320583) (.add (.k 524288) (.v 5)))) (.mul 20 (.v 5))) (.mul 1728489 (.k (-32)))) (.mul 518347 (.v 22))) (.mul 1975273 (.v 23)))
private def zqmScoreCaseP32x60R67 : FQ.R := .le (.k 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 313513874 (.sub (.add (.v 0) (.v 1)) (.v 1))) (.mul 156757107 (.v 1))) (.mul (-245700146) (.v 2))) (.mul 59354617 (.sub (.sub (.v 8) (.mul 2 (.k 0))) (.k 0)))) (.mul 63496056 (.sub (.sub (.sub (.sub (.add (.v 7) (.v 3)) (.v 4)) (.k 0)) (.k 0)) (.k 0)))) (.mul (-28343495) (.sub (.v 3) (.mul 2 (.v 4))))) (.mul (-34990237) (.sub (.add (.sub (.add (.k 524288) (.v 5)) (.v 6)) (.k 0)) (.k 0)))) (.mul 0 (.sub (.sub (.v 11) (.v 12)) (.mul 0 (.k 0))))) (.mul 3129308 (.v 20))) (.mul 50 (.v 19))) (.mul 0 (.v 23))) (.mul 150000500 (.mul 2 (.k 0)))) (.mul (-34793326) (.add (.k 524288) (.v 5)))) (.mul 0 (.v 5))) (.mul 2985078 (.k (-32)))) (.mul 853988 (.v 21))) (.mul 3381850 (.v 22)))
private def zqmScoreCaseP32x60R68 : FQ.R := .le (.k 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 35266273 (.sub (.add (.v 0) (.v 1)) (.v 1))) (.mul 2633261 (.v 1))) (.mul (-30632811) (.v 2))) (.mul 7771427 (.sub (.sub (.v 8) (.mul 2 (.k 0))) (.k 0)))) (.mul 7545578 (.sub (.sub (.sub (.sub (.add (.v 7) (.v 3)) (.v 4)) (.k 0)) (.k 0)) (.k 0)))) (.mul (-3762993) (.sub (.v 3) (.mul 2 (.v 4))))) (.mul (-4777243) (.sub (.add (.sub (.add (.k 524288) (.v 5)) (.v 6)) (.k 0)) (.k 0)))) (.mul 0 (.sub (.sub (.v 11) (.v 12)) (.mul 0 (.k 0))))) (.mul 434234 (.v 20))) (.mul 50 (.v 19))) (.mul 0 (.v 23))) (.mul 5000000000 (.mul 2 (.k 0)))) (.mul (-3836951) (.add (.k 524288) (.v 5)))) (.mul 20 (.v 5))) (.mul 298273 (.k (-32)))) (.mul 25436 (.v 21))) (.mul 427934 (.v 22)))
private def zqmScoreCaseP32x60R69 : FQ.R := .lt (.add (.k 1048577) (.v 12)) (.add (.mul 4 (.v 13)) (.mul 5 (.add (.v 0) (.v 1))))
private def zqmScoreCaseP32x60R70 : FQ.R := .lt (.add (.k 106850) (.v 12)) (.add (.v 13) (.add (.v 0) (.v 1)))
private def zqmScoreCaseP32x60R71 : FQ.R := .le (.add (.mul 3 (.v 12)) (.k 32500)) (.add (.mul 2 (.v 13)) (.mul 4 (.add (.v 0) (.v 1))))
private def zqmScoreCaseP32x60R72 : FQ.R := .lt (.k 343800) (.add (.v 13) (.mul 3 (.add (.v 0) (.v 1))))
private def zqmScoreCaseP32x60R73 : FQ.R := .le (.k 0) (.v 5)
private def zqmScoreCaseP32x60R74 : FQ.R := .le (.k 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 208886676 (.sub (.add (.v 0) (.v 1)) (.v 1))) (.mul 109817879 (.v 1))) (.mul (-415363707) (.v 2))) (.mul 100737469 (.sub (.sub (.v 8) (.mul 2 (.k 0))) (.k 0)))) (.mul 106944434 (.sub (.sub (.sub (.sub (.add (.v 7) (.v 3)) (.v 4)) (.k 0)) (.k 0)) (.k 0)))) (.mul (-97864184) (.sub (.v 3) (.mul 2 (.v 4))))) (.mul (-64681041) (.sub (.add (.sub (.add (.k 524288) (.v 5)) (.v 6)) (.k 0)) (.k 0)))) (.mul 0 (.sub (.sub (.v 11) (.v 12)) (.mul 0 (.k 0))))) (.mul 6327776 (.v 19))) (.mul 44851929 (.v 22))) (.mul 0 (.v 23))) (.mul 5000000000 (.mul 2 (.k 0)))) (.mul (-52198629) (.add (.k 524288) (.v 5)))) (.mul 13765039 (.v 5))) (.mul 3525289 (.k (-32)))) (.mul 1745602 (.v 20))) (.mul 5476782 (.v 21)))
private def zqmScoreCaseP32x60R75 : FQ.R := .le (.k 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 100000360 (.sub (.add (.v 0) (.v 1)) (.v 1))) (.mul 350 (.v 1))) (.mul (-93793538) (.v 2))) (.mul 40168130 (.sub (.sub (.v 8) (.mul 2 (.k 0))) (.k 0)))) (.mul 37411939 (.sub (.sub (.sub (.sub (.add (.v 7) (.v 3)) (.v 4)) (.k 0)) (.k 0)) (.k 0)))) (.mul (-18425859) (.sub (.v 3) (.mul 2 (.v 4))))) (.mul (-25410020) (.sub (.add (.sub (.add (.k 524288) (.v 5)) (.v 6)) (.k 0)) (.k 0)))) (.mul 0 (.sub (.sub (.v 11) (.v 12)) (.mul 0 (.k 0))))) (.mul 2699190 (.v 19))) (.mul 50 (.v 22))) (.mul 0 (.v 23))) (.mul 150000500 (.mul 2 (.k 0)))) (.mul (-18088661) (.add (.k 524288) (.v 5)))) (.mul 0 (.v 5))) (.mul 1234611 (.k (-32)))) (.mul 165093 (.v 20))) (.mul 2142625 (.v 21)))
private def zqmScoreCaseP32x60R76 : FQ.R := .eq (.v 18) (.add (.v 3) (.mul 2 (.v 16)))
private def zqmScoreCaseP32x60R77 : FQ.R := .le (.add (.add (.add (.add (.add (.add (.k 108) (.mul 2 (.v 11))) (.mul 8 (.v 10))) (.mul 14 (.v 15))) (.mul 4 (.v 6))) (.mul 7 (.v 7))) (.mul 7 (.v 9))) (.add (.mul 39 (.v 13)) (.mul 14 (.v 18)))
private def zqmScoreCaseP32x60R78 : FQ.R := .lt (.add (.k 4380000) (.mul 8 (.v 2))) (.add (.add (.add (.add (.mul 4 (.sub (.v 11) (.v 12))) (.mul 6 (.sub (.v 3) (.mul 2 (.v 4))))) (.mul 8 (.v 6))) (.mul 8 (.add (.v 0) (.v 1)))) (.mul 12 (.add (.add (.v 13) (.v 0)) (.v 1))))
private def zqmScoreCaseP32x60R79 : FQ.R := .le (.add (.add (.add (.k 9) (.mul 2 (.v 15))) (.v 7)) (.v 9)) (.add (.add (.mul 3 (.v 13)) (.v 14)) (.mul 2 (.v 18)))
private def zqmScoreCaseP32x60R80 : FQ.R := .lt (.sub (.sub (.add (.add (.mul 1000000 (.v 13)) (.mul 2350477 (.v 0))) (.mul 1175133 (.v 1))) (.mul 1103560 (.v 2))) (.mul 85519 (.v 12))) (.k 288293000000)
private def zqmScoreCaseP32x60R81 : FQ.R := .lt (.k 145000) (.add (.add (.add (.mul 2 (.v 6)) (.mul 3 (.sub (.v 3) (.mul 2 (.v 4))))) (.mul 2 (.v 0))) (.mul 2 (.v 1)))
private def zqmScoreCaseP32x60R82 : FQ.R := .le (.add (.mul 4 (.v 2)) (.v 2)) (.add (.add (.sub (.add (.add (.mul 2 (.v 10)) (.mul 4 (.sub (.add (.v 7) (.v 3)) (.v 4)))) (.v 6)) (.mul 5 (.add (.k 524288) (.v 5)))) (.mul 4 (.v 5))) (.mul 10 (.add (.v 0) (.v 1))))
private def zqmScoreCaseP32x60R83 : FQ.R := .le (.mul 20 (.v 20)) (.mul 11 (.sub (.v 3) (.mul 2 (.v 4))))
private def zqmScoreCaseP32x60R84 : FQ.R := .le (.mul 4 (.v 21)) (.add (.mul 4 (.v 5)) (.sub (.v 3) (.mul 2 (.v 4))))
private def zqmScoreCaseP32x60R85 : FQ.R := .le (.k 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 151304885 (.sub (.add (.v 0) (.v 1)) (.v 1))) (.mul 119959276 (.v 1))) (.mul (-302609309) (.v 2))) (.mul 71572176 (.sub (.sub (.v 8) (.mul 2 (.k 0))) (.k 0)))) (.mul 79732529 (.sub (.sub (.sub (.sub (.add (.v 7) (.v 3)) (.v 4)) (.k 0)) (.k 0)) (.k 0)))) (.mul (-151304665) (.sub (.v 3) (.mul 2 (.v 4))))) (.mul (-42853124) (.sub (.add (.sub (.add (.k 524288) (.v 5)) (.v 6)) (.k 0)) (.k 0)))) (.mul 0 (.sub (.sub (.v 11) (.v 12)) (.mul 0 (.k 0))))) (.mul 1588771 (.v 21))) (.mul 0 (.v 22))) (.mul 0 (.v 23))) (.mul 5000000000 (.mul 2 (.k 0)))) (.mul (-39939497) (.add (.k 524288) (.v 5)))) (.mul 1948290 (.v 5))) (.mul 3364455 (.k (-32)))) (.mul 1363816 (.v 20))) (.mul 3933651 (.v 19)))
private def zqmScoreCaseP32x60R86 : FQ.R := .le (.mul 20 (.v 21)) (.mul 11 (.sub (.v 3) (.mul 2 (.v 4))))
private def zqmScoreCaseP32x60R87 : FQ.R := .le (.k 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 11603378527 (.sub (.add (.v 0) (.v 1)) (.v 1))) (.mul 801690764 (.v 1))) (.mul (-10210967464) (.v 2))) (.mul 2589478744 (.sub (.sub (.v 8) (.mul 2 (.k 0))) (.k 0)))) (.mul 2516006888 (.sub (.sub (.sub (.sub (.add (.v 7) (.v 3)) (.v 4)) (.k 0)) (.k 0)) (.k 0)))) (.mul (-5105485232) (.sub (.v 3) (.mul 2 (.v 4))))) (.mul (-1718838845) (.sub (.add (.sub (.add (.k 524288) (.v 5)) (.v 6)) (.k 0)) (.k 0)))) (.mul 0 (.sub (.sub (.v 11) (.v 12)) (.mul 0 (.k 0))))) (.mul 318592034 (.v 20))) (.mul 6996732661 (.v 21))) (.mul 0 (.v 22))) (.mul 20000000200 (.mul 2 (.k 0)))) (.mul (-1225842646) (.add (.k 524288) (.v 5)))) (.mul 316709592 (.v 5))) (.mul 85007750 (.k (-32)))) (.mul 19747575 (.v 23))) (.mul 137761520 (.v 19)))
private def zqmScoreCaseP32x60R88 : FQ.R := .le (.k 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 55502320 (.sub (.add (.v 0) (.v 1)) (.v 1))) (.mul 95342122 (.v 1))) (.mul (-143797368) (.v 2))) (.mul 34764203 (.sub (.sub (.v 8) (.mul 2 (.k 0))) (.k 0)))) (.mul 37135081 (.sub (.sub (.sub (.sub (.add (.v 7) (.v 3)) (.v 4)) (.k 0)) (.k 0)) (.k 0)))) (.mul (-71898684) (.sub (.v 3) (.mul 2 (.v 4))))) (.mul (-20737866) (.sub (.add (.sub (.add (.k 524288) (.v 5)) (.v 6)) (.k 0)) (.k 0)))) (.mul 0 (.sub (.sub (.v 11) (.v 12)) (.mul 0 (.k 0))))) (.mul 2292444 (.v 20))) (.mul 64318174 (.v 21))) (.mul 0 (.v 22))) (.mul 5000000000 (.mul 2 (.k 0)))) (.mul (-20320583) (.add (.k 524288) (.v 5)))) (.mul 20 (.v 5))) (.mul 1728489 (.k (-32)))) (.mul 518347 (.v 23))) (.mul 1975273 (.v 19)))
private def zqmScoreCaseP32x60R89 : FQ.R := .le (.sub (.v 3) (.mul 2 (.v 4))) (.k 15744)
private def zqmScoreCaseP32x60R90 : FQ.R := .le (.mul 128 (.v 20)) (.add (.k 24576) (.mul 65 (.sub (.v 3) (.mul 2 (.v 4)))))
private def zqmScoreCaseP32x60R91 : FQ.R := .le (.k 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 55502320 (.sub (.add (.v 0) (.v 1)) (.v 1))) (.mul 95342122 (.v 1))) (.mul (-143797368) (.v 2))) (.mul 34764203 (.sub (.sub (.v 8) (.mul 2 (.k 0))) (.k 0)))) (.mul 37135081 (.sub (.sub (.sub (.sub (.add (.v 7) (.v 3)) (.v 4)) (.k 0)) (.k 0)) (.k 0)))) (.mul (-71898684) (.sub (.v 3) (.mul 2 (.v 4))))) (.mul (-20737866) (.sub (.add (.sub (.add (.k 524288) (.v 5)) (.v 6)) (.k 0)) (.k 0)))) (.mul 0 (.sub (.sub (.v 11) (.v 12)) (.mul 0 (.k 0))))) (.mul 2292444 (.v 19))) (.mul 64318174 (.v 20))) (.mul 0 (.v 22))) (.mul 5000000000 (.mul 2 (.k 0)))) (.mul (-20320583) (.add (.k 524288) (.v 5)))) (.mul 20 (.v 5))) (.mul 1728489 (.k (-32)))) (.mul 518347 (.v 23))) (.mul 1975273 (.v 21)))
private def zqmScoreCaseP32x60R92 : FQ.R := .le (.k 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 151304885 (.sub (.add (.v 0) (.v 1)) (.v 1))) (.mul 119959276 (.v 1))) (.mul (-302609309) (.v 2))) (.mul 71572176 (.sub (.sub (.v 8) (.mul 2 (.k 0))) (.k 0)))) (.mul 79732529 (.sub (.sub (.sub (.sub (.add (.v 7) (.v 3)) (.v 4)) (.k 0)) (.k 0)) (.k 0)))) (.mul (-151304665) (.sub (.v 3) (.mul 2 (.v 4))))) (.mul (-42853124) (.sub (.add (.sub (.add (.k 524288) (.v 5)) (.v 6)) (.k 0)) (.k 0)))) (.mul 0 (.sub (.sub (.v 11) (.v 12)) (.mul 0 (.k 0))))) (.mul 1588771 (.v 19))) (.mul 0 (.v 20))) (.mul 0 (.v 22))) (.mul 5000000000 (.mul 2 (.k 0)))) (.mul (-39939497) (.add (.k 524288) (.v 5)))) (.mul 1948290 (.v 5))) (.mul 3364455 (.k (-32)))) (.mul 1363816 (.v 23))) (.mul 3933651 (.v 21)))
private def zqmScoreCaseP32x60R93 : FQ.R := .lt (.add (.k 4194303) (.mul 8 (.v 2))) (.add (.add (.add (.add (.mul 4 (.sub (.v 11) (.v 12))) (.mul 6 (.sub (.v 3) (.mul 2 (.v 4))))) (.mul 8 (.v 6))) (.mul 8 (.add (.v 0) (.v 1)))) (.mul 12 (.add (.add (.v 13) (.v 0)) (.v 1))))
private def zqmScoreCaseP32x60R94 : FQ.R := .le (.mul 2 (.v 22)) (.add (.add (.mul 28 (.v 5)) (.mul 5 (.sub (.sub (.v 3) (.mul 2 (.v 4))) (.mul 4 (.v 5))))) (.mul 2 (.sub (.sub (.add (.mul 8 (.v 5)) (.mul 2 (.v 10))) (.mul 4 (.sub (.add (.v 7) (.v 3)) (.v 4)))) (.mul 4 (.v 6)))))
private def zqmScoreCaseP32x60R95 : FQ.R := .le (.k 0) (.sub (.sub (.add (.mul 8 (.v 5)) (.mul 2 (.v 10))) (.mul 4 (.sub (.add (.v 7) (.v 3)) (.v 4)))) (.mul 4 (.v 6)))
private def zqmScoreCaseP32x60R96 : FQ.R := .le (.k 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 55502320 (.sub (.add (.v 0) (.v 1)) (.v 1))) (.mul 95342122 (.v 1))) (.mul (-143797368) (.v 2))) (.mul 34764203 (.sub (.sub (.v 8) (.mul 2 (.k 0))) (.k 0)))) (.mul 37135081 (.sub (.sub (.sub (.sub (.add (.v 7) (.v 3)) (.v 4)) (.k 0)) (.k 0)) (.k 0)))) (.mul (-71898684) (.sub (.v 3) (.mul 2 (.v 4))))) (.mul (-20737866) (.sub (.add (.sub (.add (.k 524288) (.v 5)) (.v 6)) (.k 0)) (.k 0)))) (.mul 0 (.sub (.sub (.v 11) (.v 12)) (.mul 0 (.k 0))))) (.mul 2292444 (.v 20))) (.mul 64318174 (.v 19))) (.mul 0 (.v 23))) (.mul 5000000000 (.mul 2 (.k 0)))) (.mul (-20320583) (.add (.k 524288) (.v 5)))) (.mul 20 (.v 5))) (.mul 1728489 (.k (-32)))) (.mul 518347 (.v 21))) (.mul 1975273 (.v 22)))
private def zqmScoreCaseP32x60R97 : FQ.R := .le (.mul 2 (.v 21)) (.add (.add (.mul 28 (.v 5)) (.mul 5 (.sub (.sub (.v 3) (.mul 2 (.v 4))) (.mul 4 (.v 5))))) (.mul 2 (.sub (.sub (.add (.mul 8 (.v 5)) (.mul 2 (.v 10))) (.mul 4 (.sub (.add (.v 7) (.v 3)) (.v 4)))) (.mul 4 (.v 6)))))
private def zqmScoreCaseP32x60R98 : FQ.R := .le (.add (.mul 2 (.v 19)) (.k 64)) (.sub (.v 3) (.mul 2 (.v 4)))
private def zqmScoreCaseP32x60R99 : FQ.R := .le (.add (.mul 4 (.v 22)) (.k 192)) (.mul 3 (.sub (.v 3) (.mul 2 (.v 4))))
private def zqmScoreCaseP32x60R100 : FQ.R := .le (.mul 2 (.v 23)) (.add (.add (.mul 28 (.v 5)) (.mul 5 (.sub (.sub (.v 3) (.mul 2 (.v 4))) (.mul 4 (.v 5))))) (.mul 2 (.sub (.sub (.add (.mul 8 (.v 5)) (.mul 2 (.v 10))) (.mul 4 (.sub (.add (.v 7) (.v 3)) (.v 4)))) (.mul 4 (.v 6)))))
private def zqmScoreCaseP32x60R101 : FQ.R := .le (.k 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 151304885 (.sub (.add (.v 0) (.v 1)) (.v 1))) (.mul 119959276 (.v 1))) (.mul (-302609309) (.v 2))) (.mul 71572176 (.sub (.sub (.v 8) (.mul 2 (.k 0))) (.k 0)))) (.mul 79732529 (.sub (.sub (.sub (.sub (.add (.v 7) (.v 3)) (.v 4)) (.k 0)) (.k 0)) (.k 0)))) (.mul (-151304665) (.sub (.v 3) (.mul 2 (.v 4))))) (.mul (-42853124) (.sub (.add (.sub (.add (.k 524288) (.v 5)) (.v 6)) (.k 0)) (.k 0)))) (.mul 0 (.sub (.sub (.v 11) (.v 12)) (.mul 0 (.k 0))))) (.mul 1588771 (.v 19))) (.mul 0 (.v 20))) (.mul 0 (.v 21))) (.mul 5000000000 (.mul 2 (.k 0)))) (.mul (-39939497) (.add (.k 524288) (.v 5)))) (.mul 1948290 (.v 5))) (.mul 3364455 (.k (-32)))) (.mul 1363816 (.v 22))) (.mul 3933651 (.v 23)))
private def zqmScoreCaseP32x60R102 : FQ.R := .le (.k 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 35266273 (.sub (.add (.v 0) (.v 1)) (.v 1))) (.mul 2633261 (.v 1))) (.mul (-30632811) (.v 2))) (.mul 7771427 (.sub (.sub (.v 8) (.mul 2 (.k 0))) (.k 0)))) (.mul 7545578 (.sub (.sub (.sub (.sub (.add (.v 7) (.v 3)) (.v 4)) (.k 0)) (.k 0)) (.k 0)))) (.mul (-3762993) (.sub (.v 3) (.mul 2 (.v 4))))) (.mul (-4777243) (.sub (.add (.sub (.add (.k 524288) (.v 5)) (.v 6)) (.k 0)) (.k 0)))) (.mul 0 (.sub (.sub (.v 11) (.v 12)) (.mul 0 (.k 0))))) (.mul 434234 (.v 19))) (.mul 50 (.v 20))) (.mul 0 (.v 21))) (.mul 5000000000 (.mul 2 (.k 0)))) (.mul (-3836951) (.add (.k 524288) (.v 5)))) (.mul 20 (.v 5))) (.mul 298273 (.k (-32)))) (.mul 25436 (.v 22))) (.mul 427934 (.v 23)))
private def zqmScoreCaseP32x60R103 : FQ.R := .le (.k 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 21154794155 (.sub (.add (.v 0) (.v 1)) (.v 1))) (.mul 5577398577 (.v 1))) (.mul (-24570021570) (.v 2))) (.mul 6091435566 (.sub (.sub (.v 8) (.mul 2 (.k 0))) (.k 0)))) (.mul 6193592719 (.sub (.sub (.sub (.sub (.add (.v 7) (.v 3)) (.v 4)) (.k 0)) (.k 0)) (.k 0)))) (.mul (-3125109000) (.sub (.v 3) (.mul 2 (.v 4))))) (.mul (-3668396288) (.sub (.add (.sub (.add (.k 524288) (.v 5)) (.v 6)) (.k 0)) (.k 0)))) (.mul 0 (.sub (.sub (.v 11) (.v 12)) (.mul 0 (.k 0))))) (.mul 321572142 (.v 19))) (.mul 5000 (.v 20))) (.mul 0 (.v 21))) (.mul 6000 (.mul 2 (.k 0)))) (.mul (-3268964386) (.add (.k 524288) (.v 5)))) (.mul 1482053253 (.v 5))) (.mul 267738187 (.k (-32)))) (.mul 50818005 (.v 22))) (.mul 340927270 (.v 23)))
private def zqmScoreCaseP32x60R104 : FQ.R := .le (.k 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 313513874 (.sub (.add (.v 0) (.v 1)) (.v 1))) (.mul 156757107 (.v 1))) (.mul (-245700146) (.v 2))) (.mul 59354617 (.sub (.sub (.v 8) (.mul 2 (.k 0))) (.k 0)))) (.mul 63496056 (.sub (.sub (.sub (.sub (.add (.v 7) (.v 3)) (.v 4)) (.k 0)) (.k 0)) (.k 0)))) (.mul (-28343495) (.sub (.v 3) (.mul 2 (.v 4))))) (.mul (-34990237) (.sub (.add (.sub (.add (.k 524288) (.v 5)) (.v 6)) (.k 0)) (.k 0)))) (.mul 0 (.sub (.sub (.v 11) (.v 12)) (.mul 0 (.k 0))))) (.mul 3129308 (.v 19))) (.mul 50 (.v 20))) (.mul 0 (.v 21))) (.mul 150000500 (.mul 2 (.k 0)))) (.mul (-34793326) (.add (.k 524288) (.v 5)))) (.mul 0 (.v 5))) (.mul 2985078 (.k (-32)))) (.mul 853988 (.v 22))) (.mul 3381850 (.v 23)))
private def zqmScoreCaseP32x60R105 : FQ.R := .le (.add (.mul 2 (.v 20)) (.k 64)) (.sub (.v 3) (.mul 2 (.v 4)))
private def zqmScoreCaseP32x60R106 : FQ.R := .le (.k 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 208886676 (.sub (.add (.v 0) (.v 1)) (.v 1))) (.mul 109817879 (.v 1))) (.mul (-415363707) (.v 2))) (.mul 100737469 (.sub (.sub (.v 8) (.mul 2 (.k 0))) (.k 0)))) (.mul 106944434 (.sub (.sub (.sub (.sub (.add (.v 7) (.v 3)) (.v 4)) (.k 0)) (.k 0)) (.k 0)))) (.mul (-97864184) (.sub (.v 3) (.mul 2 (.v 4))))) (.mul (-64681041) (.sub (.add (.sub (.add (.k 524288) (.v 5)) (.v 6)) (.k 0)) (.k 0)))) (.mul 0 (.sub (.sub (.v 11) (.v 12)) (.mul 0 (.k 0))))) (.mul 6327776 (.v 20))) (.mul 44851929 (.v 19))) (.mul 0 (.v 21))) (.mul 5000000000 (.mul 2 (.k 0)))) (.mul (-52198629) (.add (.k 524288) (.v 5)))) (.mul 13765039 (.v 5))) (.mul 3525289 (.k (-32)))) (.mul 1745602 (.v 22))) (.mul 5476782 (.v 23)))
private def zqmScoreCaseP32x60R107 : FQ.R := .le (.add (.mul 4 (.v 5)) (.mul 2 (.k 32))) (.sub (.v 3) (.mul 2 (.v 4)))
private def zqmScoreCaseP32x60R108 : FQ.R := .le (.add (.add (.add (.k 70) (.mul 16 (.v 15))) (.mul 9 (.v 7))) (.mul 3 (.v 9))) (.add (.add (.add (.add (.mul 22 (.v 13)) (.mul 3 (.v 11))) (.mul 15 (.v 14))) (.mul 13 (.v 18))) (.mul 6 (.v 16)))
end ProximityPrize.SubmissionBinaryLower
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem siteP32x0x60:Rules53 .p 32 ⟨208886676,109817879,-415363707,100737469,106944434,-97864184,-64681041,0,6327776,44851929,0,5000000000,-52198629,13765039,3525289,1745602,5476782⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.q.hc
  have D:=h.q.hv.2
  have F:=h.q.hr
  have I:=h.q.hL
  have J:=h.bi
  have K:=h.so
  have M:=h.q.hX
  have N:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
  ·rcases step53 e 0 with s0|s0
   ·rcases step53 w (0) with s1|s1
    ·linarith only[J,F,K,A,un,B,N,ezr,erz,t,l,x,y,s1]
    ·linarith only[J,F,K,A,B,N,ez,ezr,erz,t,l,x,y,s1]
   ·linarith only[J,re,K,A,B,N,ez,ezr,erz,kz,l,x,y,s0]
  ·linarith only[lev,J,D,F,K,A,cm,ez,ezr,erz,kz,l,x,qz,y]
  ·linarith only[lev,J,D,F,h.q.he.1,A,ut,B,N,I,M,ezr,erz,t,y]
  ·linarith only[lev,J,D,F,re,K,A,B,I,M,ezr,erz,kz,qz,y]
  ·linarith only[lev,J,D,F,h.q.he.1,K,A,B,N,I,M,ezr,erz,t,y]
  ·linarith only[lev,J,K,A,B,N,I,ez,ezr,erz,kz,kwz,t,x,y]
  ·linarith only[lev,J,D,F,re,K,A,B,I,M,ezr,erz,kz,qz,y]
  ·rcases splitGap53 h.q.hp (by decide) (7) with s0|s0
   ·linarith only[lev,J,h.q.he.2,K,A,ut,B,N,I,M,ez,kwz,t,y,s0]
   ·linarith only[lev,h.q.hi,J,A,ut,uv,B,N,I,M,ez,kz,t,y,s0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.q.hv.2
  have D:=h.oddLimit
  have F:=h.q.hX
  have I:=h.q.hc
  have J:=h.q.hL
  have K:=h.q.hi
  have M:=h.bi
  have N:=h.cz
  have Q:=h.so
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·linarith only[lev,M,B,h.q.hK,Q,A,un,uv,yn,I,N,J,F,her,y,D,s0]
   ·linarith only[lev,M,B,h.q.ha,Q,A,un,uv,yn,cm,N,J,F,her,t,y,D,s0]
  ·rcases hf with s0|s0
   ·linarith only[lev,K,M,B,Q,A,uv,yn,I,N,J,F,her,j,y,D,s0]
   ·linarith only[lev,K,M,B,h.q.ha,Q,A,uv,yn,I,N,J,F,her,j,y,D,s0]
  ·rcases hf with s0|s0
   ·linarith only[lev,K,M,B,Q,A,uv,yn,I,N,F,her,t,l,y,D,s0]
   ·linarith only[lev,K,M,B,h.q.he.2,Q,A,un,av,I,N,F,hg,t,l,y,s0]
  ·linarith only[lev,K,M,B,A,uv,cm,N,J,F,hw,ef,gr,her,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.q.hv.2
  have D:=h.q.he.2
  have F:=h.q.hc
  have I:=h.bi
  have J:=h.so
  have K:=h.cz
  have N:=h.q.ha
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hi;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0
    ·linarith only[lev,I,B,N,D,J,A,uv,F,K,hg,hs,rv,lmu,xmu,t,y,s0]
    ·linarith only[lev,I,B,D,J,A,un,uv,F,K,hg,hs,lmu,xmu,t,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,I,B,N,D,J,A,uv,F,K,hg,hs,rv,xmu,t,l,y,s0]
    ·linarith only[lev,I,B,D,J,A,uv,F,K,hg,hs,rv,xmu,t,l,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,I,B,N,D,re,J,A,uv,cm,K,hs,rv,lmu,x,y,g,s0]
    ·linarith only[lev,I,B,D,J,A,uv,F,K,hg,hs,rv,lmu,xmu,t,y,s0]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[lev,I,re,J,A,ut,cm,K,ie,hk,rv,l,x,y,g,s0]
    ·have s06:1≤e:=by have:=h.q.hi;omega
     have s07:=hv s0
     rcases splitGap53 h.q.hp (by decide) (0) with s1|s1
     ·exfalso;linarith only[D,s07,s1]
     ·linarith only[lev,I,B,J,A,un,uv,cm,K,hs,rv,l,x,y,g,s1]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[lev,I,B,N,D,J,A,uv,F,K,h.q.hL,h.q.hX,hg,hs,rv,y,h.limit,s0]
   ·linarith only[lev,I,B,D,re,J,A,uv,F,K,hs,rv,lmu,xmu,g,y,s0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.hv.2
  have D:=h.q.he.2
  have F:=h.q.hL
  have I:=h.cz
  have J:=h.q.hX
  have K:=h.q.hi
  have M:=h.so
  have N:=h.q.hc
  have Q:=h.bi
  have R:=h.b0
  have S:=h.vCases
  have U:=h.q.hp
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high
  have hw:r+1≤w:=high.hw
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g|⟨g,cg⟩|⟨g,cg⟩|⟨g,cg⟩
  ·specialize one g
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y⟩|⟨t,y⟩|⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y,_⟩|⟨t,y⟩
   ·linarith only[lev,R,B,M,A,uv,N,I,hg,high.eq,hw,high.w2,la,y,t,l,x]
   ·linarith only[lev,R,B,M,A,uv,N,I,F,hg,high.eq,hw,high.w2,la,y,t,x]
   ·linarith only[lev,R,B,M,A,uv,N,I,J,hg,ie,high.eq,hw,la,y,t,l]
   ·linarith only[lev,K,R,B,M,A,uv,N,I,F,J,hg,ie,high.eq,la,y,t]
   ·linarith only[lev,R,B,M,A,un,uv,N,I,hg,ie,high.eq,la,y,t,l,x]
   ·rcases splitGap53 U (by decide) (11) with s0|s0
    ·rcases S with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases splitGap53 U (by decide) (10) with s2|s2
      ·linarith only[lev,B,h.q.ha,D,M,A,ut,N,I,F,hg,high.eq,la,y,t,x,s2]
      ·linarith only[lev,M,A,ut,N,I,F,hg,ie,high.eq,high.w2,la,y,t,x,s1,s2]
     ·have s16:1≤e:=by have:=K;omega
      exfalso;linarith only[lev,D,hg,high.eq,t,s0,s11,s13]
    ·linarith only[lev,K,Q,B,M,A,uv,cm,I,F,ie,g,y,t,x,s0]
   ·linarith only[lev,Q,B,D,M,A,ut,cm,I,J,high.w2,high.w5,g,y,t,l]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases S with s0|⟨s0,s01,s02,s03,s04,s05⟩
     ·linarith only[lev,Q,B,D,A,ut,cm,I,F,J,high.eq,high.w2,lm,g,y7,eq7,s0]
     ·have s06:1≤e:=by have:=K;omega
      linarith only[lev,Q,B,D,A,ut,cm,I,F,J,high.eq,high.w2,g,y7,eq7,s0,s01]
    ·linarith only[lev,Q,B,D,M,A,uv,cm,I,F,J,high.w2,high.w5,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·linarith only[lev,K,R,B,M,A,uv,I,F,J,high.eq,high.w2,la,g,cg,y,s0]
   ·linarith only[lev,K,R,B,M,A,uv,I,J,high.eq,high.w2,la,g,cg,y,s0,s02]
   ·rcases S with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·linarith only[lev,Q,B,D,A,ut,I,F,J,high.eq,high.w2,lm,g,cg,y,s0,s1]
    ·have s16:1≤e:=by have:=K;omega
     linarith only[lev,K,Q,D,A,ut,I,F,J,high.eq,high.w2,g,cg,y,s0,s11,s13]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·linarith only[lev,K,R,B,M,A,uv,I,F,J,high.eq,high.w2,la,g,cg,y,s0]
   ·rcases S with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·rcases splitGap53 U (by decide) (31) with s2|s2
     ·linarith only[lev,B,D,A,av,I,high.eq,high.w2,lm,la,g,cg,y,s0,s02,s03,s2]
     ·linarith only[lev,Q,M,A,ut,cm,I,ie,high.eq,lm,la,y,s0,s02,s03,s1,s2]
    ·have s16:1≤e:=by have:=K;omega
     rcases splitGap53 U (by decide) (32) with s2|s2
     ·linarith only[lev,Q,D,A,ut,cm,I,high.eq,high.w2,y,s0,s02,s03,s1,s11,s13,s2]
     ·linarith only[lev,K,Q,M,A,un,uv,cm,I,ie,high.w2,g,y,s02,s03,s2]
   ·linarith only[lev,Q,B,D,M,A,ut,cm,I,F,J,high.eq,high.w2,lm,g,y,s0]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[lev,Q,B,D,M,A,uv,I,F,J,hg,high.eq,high.w2,lm,la,cg,y]
theorem siteP32x1x60:Rules53 .p 32 ⟨1520269646,1086464867,-1276942795,439809118,623376032,-278787106,-393115467,-115130273,62319272,0,0,5000000000,-205974338,22407424,6025724,25981638,17321092⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.hc
  have F:=h.q.hL
  have I:=h.q.hi
  have J:=h.q.hX
  have K:=h.bi
  have M:=h.q.he.2
  have N:=h.so
  have Q:=h.cz
  have R:=h.q.he.1
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
  ·linarith only[I,K,h.q.hs,N,A,ue,yn,D,Q,erz,kwz,l,x,y,B]
  ·linarith only[lev,I,K,h.q.hs,N,A,ue,yn,D,erz,kwz,l,x,qz,y,B]
  ·linarith only[lev,I,K,h.q.hv.1,R,A,ur,yn,D,Q,F,J,erz,t,y,B]
  ·linarith only[lev,K,h.q.hr,R,N,A,ur,D,F,J,erz,az,ar,t,qz,y,B]
  ·linarith only[lev,K,h.q.hr,R,N,A,ur,D,Q,F,J,erz,az,ar,t,y,B]
  ·linarith only[lev,I,K,M,N,A,ue,D,Q,F,ez,kwz,t,x,y,B]
  ·linarith only[lev,I,K,M,N,A,ue,D,F,J,ez,kwz,t,qz,y,B]
  ·rcases splitGap53 h.q.hp (by decide) (7) with s0|s0
   ·linarith only[lev,K,h.q.hK,M,A,uk,D,Q,F,J,ez,kwz,t,y,B,s0]
   ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (-3) with s2|s2
     ·linarith only[lev,I,K,N,A,D,Q,F,J,ezr,erz,y,B,s0,s1,s2]
     ·rcases step53 w (0) with s3|s3
      ·linarith only[lev,I,K,N,A,ut,D,Q,F,J,t,y,B,s0,s1,s3]
      ·linarith only[lev,I,K,M,N,A,ut,D,Q,F,J,t,y,B,s0,s3]
    ·obtain ⟨s16,s17,s18,_⟩:=hz.hv s1
     linarith only[lev,I,K,N,A,uv,ya,D,Q,F,J,kz,t,y,B,s0,s11]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.hi
  have F:=h.q.hX
  have I:=h.q.hc
  have J:=h.q.hL
  have K:=h.q.he.2
  have M:=h.q.hv.2
  have N:=h.bi
  have Q:=h.cz
  have R:=h.so
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·linarith only[lev,D,N,K,R,A,un,uv,I,Q,J,F,her,t,y,B,s0]
   ·linarith only[lev,D,N,h.q.ha,R,A,un,uv,ya,cm,Q,J,F,her,t,y,B,s0]
  ·rcases hf with s0|s0
   ·linarith only[lev,D,N,M,K,R,A,uv,I,Q,J,F,hg,j,y,B,s0]
   ·linarith only[lev,D,N,M,h.q.ha,R,A,uv,ya,cm,Q,J,F,her,j,y,B,s0]
  ·rcases hf with s0|s0
   ·linarith only[lev,D,N,M,K,R,A,uv,I,Q,F,hg,ef,l,y,B,s0]
   ·linarith only[lev,D,N,M,h.q.ha,R,A,uv,ya,I,Q,F,her,t,l,y,B,s0]
  ·rcases hf with s0|s0
   ·linarith only[lev,D,N,K,R,A,un,uv,I,Q,J,F,hg,ef,y,B,s0]
   ·linarith only[lev,D,N,A,un,uv,ya,I,Q,J,F,ie,hw,ef,her,y,B,s0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.he.2
  have F:=h.q.hi
  have I:=h.bi
  have J:=h.so
  have K:=h.cz
  have N:=h.q.hc
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=F;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0
    ·linarith only[lev,F,I,h.q.ha,D,h.q.hs,J,A,ue,ya,N,K,hg,hs,lmu,xmu,t,y,s0]
    ·linarith only[lev,I,D,J,A,un,uv,N,K,hg,hs,rv,lmu,xmu,t,y,B,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,F,I,h.q.ha,re,J,A,ue,ya,N,K,hg,hs,lmu,xmu,l,y,B,s0]
    ·linarith only[lev,F,I,D,J,A,ue,N,K,hg,hs,rv,xmu,t,l,y,B,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,F,I,re,J,A,ue,ya,cm,K,hs,rv,lmu,xmu,x,y,g,B,s0]
    ·linarith only[lev,F,I,D,J,A,ue,N,K,hg,hs,rv,lmu,xmu,t,y,B,s0]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases step53 i 0 with s1|s1
     ·rcases step53 w (0) with s2|s2
      ·linarith only[lev,I,re,J,A,un,ue,cm,K,hs,l,x,y,g,B,s0,s2]
      ·linarith only[lev,I,D,re,J,A,un,ue,cm,K,hs,l,x,y,g,B,s2]
     ·linarith only[lev,I,D,re,J,A,ue,cm,K,hs,rv,l,x,y,g,B,s1]
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     linarith only[lev,F,I,D,J,A,ue,cm,K,hs,rv,l,x,y,g,B,s07]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[lev,F,I,h.q.hK,h.q.ha,D,J,A,un,ue,ya,N,K,h.q.hL,hg,hs,hX,y,s0]
   ·linarith only[lev,F,I,D,J,A,un,ue,N,K,hs,rv,lmu,xmu,g,y,B,s0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.hi
  have D:=h.q.he.2
  have F:=h.q.hL
  have I:=h.cz
  have J:=h.q.hX
  have K:=h.so
  have M:=h.q.hc
  have N:=h.bi
  have Q:=h.vCases
  have R:=h.q.hv.1
  have S:=h.oddLimit
  have U:=h.b0
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high
  have hw:r+1≤w:=high.hw
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g|⟨g,cg⟩|⟨g,cg⟩|⟨g,cg⟩
  ·specialize one g
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y⟩|⟨t,y⟩|⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y,_⟩|⟨t,y⟩
   ·linarith only[lev,B,D,K,A,ue,ya,M,I,hg,high.eq,high.w2,lm,la,y,t,l,x]
   ·linarith only[lev,B,D,K,A,uv,ya,M,I,F,hg,high.eq,high.w2,lm,la,y,t,x]
   ·linarith only[lev,B,U,D,h.q.hs,K,A,ut,ya,M,I,J,hg,high.eq,la,y,t,l]
   ·linarith only[lev,B,U,D,h.q.hs,K,A,ut,ya,M,I,F,J,hg,high.eq,la,y,t]
   ·linarith only[lev,B,U,R,D,K,A,ut,ya,M,I,hg,high.eq,la,y,t,l,x]
   ·rcases splitGap53 h.q.hp (by decide) (11) with s0|s0
    ·rcases Q with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases splitGap53 h.q.hp (by decide) (10) with s2|s2
      ·linarith only[lev,U,R,D,K,A,ut,ya,M,I,F,hg,high.eq,la,y,t,x,s2]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s3|s3
       ·linarith only[lev,B,U,R,K,A,ut,M,I,F,hg,high.eq,la,y,t,x,s0,s3]
       ·linarith only[lev,B,N,R,D,K,A,ut,ya,M,I,F,hg,high.eq,y,t,x,s3]
     ·have s16:1≤e:=by have:=B;omega
      linarith only[lev,B,U,K,A,ut,ya,M,I,F,hg,high.eq,la,y,t,x,s11,s13]
    ·linarith only[lev,B,N,K,A,uv,ya,M,I,F,high.eq,high.w2,lm,la,y,t,x,s0]
   ·rcases Q with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[lev,B,N,A,ut,ya,cm,I,J,ie,high.eq,high.w2,lm,g,y,t,l,s0]
    ·have s06:1≤e:=by have:=B;omega
     linarith only[lev,B,N,D,A,ut,ya,cm,I,J,high.eq,high.w2,g,y,t,l,s0,s01]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases Q with s0|⟨s0,s01,s02,s03,s04,s05⟩
     ·linarith only[lev,B,N,A,ut,ya,cm,I,F,J,ie,high.eq,high.w2,lm,g,y7,eq7,s0]
     ·have s06:1≤e:=by have:=B;omega
      linarith only[lev,B,N,D,A,ut,ya,cm,I,F,J,high.eq,high.w2,g,y7,eq7,s0,s01]
    ·linarith only[lev,B,N,K,A,un,uv,ya,cm,I,F,J,high.w2,high.w5,lm,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·linarith only[lev,B,N,D,K,A,uv,ya,I,F,J,high.w2,lm,la,g,cg,y,s0]
   ·linarith only[lev,B,N,D,K,A,ut,ya,I,J,high.w2,lm,la,g,cg,y,s0,s02]
   ·rcases Q with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·linarith only[lev,B,N,K,A,ut,ya,I,F,J,high.w2,high.w5,lm,g,cg,y,s0,s1]
    ·have s16:1≤e:=by have:=B;omega
     linarith only[lev,B,N,D,A,ut,ya,I,F,J,high.eq,high.w2,la,cg,y,s0,s11,s13]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·linarith only[lev,B,D,K,A,uv,ya,I,F,J,high.eq,high.w2,lm,la,g,cg,y,s0]
   ·rcases Q with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·linarith only[lev,B,N,K,A,ut,ya,cm,I,high.eq,lm,la,g,y,s0,s02,s03,s1]
    ·have s16:1≤e:=by have:=B;omega
     linarith only[lev,B,N,D,A,ut,ya,I,high.w2,lm,la,g,cg,y,s02,s03,s11,s13]
   ·linarith only[lev,B,N,D,K,A,ut,ya,cm,I,F,J,high.w2,high.w5,lm,g,y,s0]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[lev,B,N,D,K,A,uv,ya,cm,I,F,J,high.w2,high.w5,lm,la,cg,y]
theorem siteP32x2x60:Rules53 .p 32 ⟨151304885,119959276,-302609309,71572176,79732529,-151304665,-42853124,0,1588771,0,0,5000000000,-39939497,1948290,3364455,1363816,3933651⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.q.hi
  have D:=h.q.hc
  have F:=h.q.hL
  have I:=h.q.hX
  have J:=h.q.he.2
  have K:=h.bi
  have M:=h.cz
  have N:=h.so
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
  ·linarith only[B,K,A,un,ue,D,M,ezr,erz,kwz,t,l,x,y]
  ·linarith only[lev,B,K,A,D,ez,ezr,erz,kz,kwz,t,l,x,qz,y]
  ·linarith only[lev,B,K,A,un,ue,yn,D,M,F,I,ezr,erz,t,y,h.oddLimit]
  ·linarith only[lev,B,K,A,cm,F,I,ez,ezr,erz,kz,kwz,t,qz,y]
  ·linarith only[lev,B,K,A,un,D,M,F,I,ez,ezr,erz,kwz,t,y]
  ·linarith only[lev,B,K,J,A,uv,D,M,F,ez,kz,kwz,t,x,y]
  ·linarith only[lev,B,N,A,ue,D,F,I,ez,ezr,erz,kwz,t,qz,y]
  ·rcases splitGap53 h.q.hp (by decide) (7) with s0|s0
   ·linarith only[lev,J,N,A,ut,D,M,F,I,ez,kz,kwz,t,y,s0]
   ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (-3) with s2|s2
     ·linarith only[lev,B,K,J,A,uv,D,M,F,I,ez,kz,y,s0,s2]
     ·rcases step53 w (0) with s3|s3
      ·linarith only[lev,B,J,N,A,ut,D,M,F,I,y,s0,s1,s2,s3]
      ·linarith only[lev,B,h.b0,J,N,A,ut,D,M,F,I,y,s0,s1,s3]
    ·obtain ⟨s16,s17,s18,_⟩:=hz.hv s1
     linarith only[lev,B,K,A,uv,D,M,F,I,ez,kz,t,y,s0,s16]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.q.hX
  have I:=h.q.hv.2
  have J:=h.q.hL
  have K:=h.cz
  have M:=h.so
  have N:=h.b0
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·linarith only[lev,D,h.bi,h.q.hK,B,M,A,un,uv,cm,K,J,F,her,y,s0]
   ·linarith only[lev,D,N,h.q.ha,B,M,A,un,uv,cm,K,J,F,ef,her,y,s0]
  ·rcases hf with s0|s0
   ·linarith only[lev,D,N,I,B,M,A,uv,cm,K,J,F,ef,her,y,s0]
   ·linarith only[lev,D,N,I,h.q.ha,B,M,A,uv,cm,K,J,F,her,j,y,s0]
  ·rcases hf with s0|s0
   ·linarith only[lev,D,N,I,B,M,A,uv,cm,K,J,F,ef,her,y,s0]
   ·linarith only[lev,D,N,I,B,M,A,un,av,h.q.hc,K,F,hg,t,l,y,s0]
  ·linarith only[lev,D,h.bi,I,B,A,uv,cm,K,J,F,hw,ef,gr,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.q.hv.2
  have I:=h.so
  have J:=h.cz
  have K:=h.b0
  have N:=h.q.hc
  have Q:=h.q.ha
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=D;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0
    ·linarith only[lev,D,K,F,Q,B,I,A,uv,N,J,hg,hs,lmu,xmu,t,y,s0]
    ·linarith only[lev,K,F,B,I,A,un,uv,N,J,hg,hs,lmu,xmu,t,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,D,K,F,Q,B,I,A,uv,N,J,hg,hs,xmu,t,l,y,s0]
    ·linarith only[lev,D,K,F,B,I,A,uv,N,J,hg,hs,xmu,t,l,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,D,K,Q,B,I,A,uv,ue,cm,J,hs,rv,lmu,x,y,g,s0]
    ·linarith only[lev,D,K,F,B,I,A,uv,N,J,hg,hs,lmu,xmu,t,y,s0]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases step53 i 0 with s1|s1
     ·rcases step53 w (0) with s2|s2
      ·linarith only[lev,h.bi,re,I,A,un,ue,cm,J,hk,l,x,y,g,s0,s2]
      ·linarith only[lev,K,B,re,I,A,ut,cm,J,hs,l,x,y,g,s1,s2]
     ·rcases step53 w (1) with s2|s2
      ·linarith only[lev,K,B,re,I,A,ut,cm,J,l,x,y,g,s0,s1,s2]
      ·linarith only[lev,K,B,re,I,A,ut,cm,J,hs,l,x,y,g,s0,s2]
    ·have s06:1≤e:=by have:=D;omega
     have s07:=hv s0
     rcases splitGap53 h.q.hp (by decide) (0) with s1|s1
     ·exfalso;linarith only[B,s07,s1]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
      ·rcases step53 w (0) with s3|s3
       ·linarith only[lev,D,h.bi,F,I,A,uv,cm,J,hk,l,x,y,g,s1,s3]
       ·linarith only[lev,h.bi,F,B,I,A,ut,cm,J,hs,l,x,y,g,s03,s3]
      ·exfalso;linarith only[ya,s01,s2]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[lev,D,K,Q,B,I,A,un,uv,N,J,h.q.hL,h.q.hX,hg,hs,rv,y,s0]
   ·linarith only[lev,D,K,B,I,A,un,uv,cm,J,hs,rv,lmu,xmu,g,y,s0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hv.2
  have F:=h.q.hL
  have I:=h.q.hX
  have J:=h.cz
  have K:=h.q.hi
  have M:=h.so
  have N:=h.b0
  have Q:=h.bi
  have R:=h.q.hc
  have S:=h.q.hp
  have U:=h.vCases
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high
  have hw:r+1≤w:=high.hw
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g|⟨g,cg⟩|⟨g,cg⟩|⟨g,cg⟩
  ·specialize one g
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y⟩|⟨t,y⟩|⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y,_⟩|⟨t,y⟩
   ·linarith only[lev,N,D,B,M,A,uv,R,J,hg,high.eq,hw,la,y,t,l,x]
   ·linarith only[lev,N,D,B,M,A,uv,R,J,F,hg,high.eq,hw,la,y,t,x]
   ·linarith only[lev,N,D,B,M,A,uv,R,J,I,hg,high.eq,hw,la,y,t,l]
   ·linarith only[lev,K,N,D,B,M,A,uv,R,J,F,I,hg,high.eq,la,y,t]
   ·linarith only[lev,N,D,B,M,A,un,uv,R,J,hg,high.eq,la,y,t,l,x]
   ·rcases splitGap53 S (by decide) (11) with s0|s0
    ·rcases U with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases splitGap53 S (by decide) (10) with s2|s2
      ·exfalso;linarith only[lev,N,h.q.hv.1,D,h.q.ha,B,M,hg,high.eq,t,s2]
      ·linarith only[lev,N,B,M,A,ut,cm,J,F,high.eq,la,g,y,t,x,s1,s2]
     ·have s16:1≤e:=by have:=K;omega
      exfalso;linarith only[lev,B,hg,high.eq,t,s0,s11,s13]
    ·linarith only[lev,K,N,D,B,M,A,uv,cm,J,F,g,y,t,x,s0]
   ·linarith only[lev,K,Q,B,M,A,ut,cm,J,I,high.w2,lm,la,g,y,t,l]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases U with s0|⟨s0,s01,s02,s03,s04,s05⟩
     ·linarith only[lev,Q,B,A,ut,av,cm,J,F,I,high.eq,high.w2,lm,g,y7,eq7,s0]
     ·have s06:1≤e:=by have:=K;omega
      linarith only[lev,K,Q,B,A,ut,cm,J,F,I,high.eq,high.w2,g,y7,eq7,s0,s01]
    ·linarith only[lev,K,Q,B,A,un,uv,cm,J,F,I,high.w2,high.w5,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·linarith only[lev,K,N,D,B,M,A,uv,J,F,I,high.eq,la,g,cg,y,s0]
   ·rcases splitGap53 S (by decide) (22) with s1|s1
    ·linarith only[lev,N,D,B,M,A,ut,J,I,high.eq,la,g,cg,y,s0,s02,s1]
    ·linarith only[lev,N,D,B,M,A,un,uv,J,I,high.eq,la,cg,y,s0,s02,s1]
   ·rcases U with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·rcases splitGap53 S (by decide) (20) with s2|s2
     ·linarith only[lev,Q,D,h.q.ha,B,A,ut,J,F,I,high.w2,high.w5,lm,cg,y,s0,s2]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s3|s3
      ·rcases step53 e 0 with s4|s4
       ·linarith only[lev,K,Q,A,ut,J,F,I,high.w2,high.w5,g,cg,y,s0,s1,s4]
       ·rcases step53 i 0 with s5|s5
        ·rcases step53 a (0) with s6|s6
         ·linarith only[lev,K,Q,A,ut,J,F,I,high.eq,lm,g,cg,y,s0,s1,s2,s6]
         ·linarith only[lev,Q,B,A,ut,J,F,I,high.eq,lm,g,cg,y,s0,s1,s5,s6]
        ·linarith only[lev,Q,A,ut,ay,J,F,I,high.eq,lm,g,cg,y,s0,s1,s2,s3,s5]
      ·linarith only[lev,Q,D,B,A,ut,ya,J,F,I,high.eq,lm,g,cg,y,s0,s1,s3]
    ·have s16:1≤e:=by have:=K;omega
     rcases splitGap53 S (by decide) (21) with s2|s2
     ·linarith only[lev,K,Q,B,A,ut,J,F,I,high.w2,g,cg,y,s0,s1,s2]
     ·linarith only[lev,K,Q,B,A,uv,J,F,I,high.eq,high.w2,g,cg,y,s0,s11,s2]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·linarith only[lev,K,N,D,B,M,A,uv,J,F,I,high.eq,la,g,cg,y,s0]
   ·linarith only[lev,K,N,B,M,A,uv,cm,J,high.eq,high.w2,la,g,y,s0,s02,s03]
   ·linarith only[lev,K,B,M,A,ut,uv,cm,J,F,I,high.eq,high.w2,la,g,y,s0]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[lev,N,D,B,M,A,uv,J,F,I,high.eq,hw,high.w2,la,g,cg,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 36000000
set_option maxRecDepth 6600
variable {x:ℕ→ℚ} {z back:ℚ}
theorem caseP32x60 (gate:StableGuard63 x z) (b:Plain53 x z) (ri:wall1RowI x) (le:lossE x)
  (w:Witness53 .p 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have sharedQuote8 := prices ⟨55502320,95342122,-143797368,34764203,37135081,-71898684,-20737866,0,2292444,64318174,0,5000000000,-20320583,20,1728489,518347,1975273⟩
  have rpay71ScoreCaseP32x60x824:=prices ⟨21154794155,5577398577,-24570021570,6091435566,6193592719,-3125109000,-3668396288,0,321572142,5000,0,6000,-3268964386,1482053253,267738187,50818005,340927270⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71ScoreCaseP32x60x824⟩
  have rpay71ScoreCaseP32x60x828p2r0:=prices ⟨11603378527,801690764,-10210967464,2589478744,2516006888,-5105485232,-1718838845,0,318592034,6996732661,0,20000000200,-1225842646,316709592,85007750,19747575,137761520⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71ScoreCaseP32x60x828p2r0⟩
  have mn:=band.mn
  norm_num at mn
  have p0:=prices ⟨208886676,109817879,-415363707,100737469,106944434,-97864184,-64681041,0,6327776,44851929,0,5000000000,-52198629,13765039,3525289,1745602,5476782⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteP32x0x60⟩
  have p1:=prices ⟨1520269646,1086464867,-1276942795,439809118,623376032,-278787106,-393115467,-115130273,62319272,0,0,5000000000,-205974338,22407424,6025724,25981638,17321092⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteP32x1x60⟩
  have p2:=prices ⟨151304885,119959276,-302609309,71572176,79732529,-151304665,-42853124,0,1588771,0,0,5000000000,-39939497,1948290,3364455,1363816,3933651⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteP32x2x60⟩
  have c0:=prices ⟨100000360,350,-93793538,40168130,37411939,-18425859,-25410020,0,2699190,50,0,150000500,-18088661,0,1234611,165093,2142625⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stableP32_0_63⟩
  have c1:=prices ⟨313513874,156757107,-245700146,59354617,63496056,-28343495,-34990237,0,3129308,50,0,150000500,-34793326,0,2985078,853988,3381850⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stableP32_1_63⟩
  have fresh:=prices ⟨35266273,2633261,-30632811,7771427,7545578,-3762993,-4777243,0,434234,50,0,5000000000,-3836951,20,298273,25436,427934⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stP32rangex65⟩
  simp only[Fee53] at fee
  rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  · rw[max_eq_left cut] at fee
    have P32variationi0b268:=sharedQuote8 ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact priceP32variationi0b2x68⟩
    constructor
    · apply le_of_not_gt; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,0,0,joint,cr,xr,sr,back] 24 3785008218710461597988632837326289 [zqmScoreCaseP32x60R0,zqmScoreCaseP32x60R1,zqmScoreCaseP32x60R2,zqmScoreCaseP32x60R3,zqmScoreCaseP32x60R4,zqmScoreCaseP32x60R5,zqmScoreCaseP32x60R6,zqmScoreCaseP32x60R7,zqmScoreCaseP32x60R8,zqmScoreCaseP32x60R9,zqmScoreCaseP32x60R10,zqmScoreCaseP32x60R11,zqmScoreCaseP32x60R12,zqmScoreCaseP32x60R13,zqmScoreCaseP32x60R14,zqmScoreCaseP32x60R15,zqmScoreCaseP32x60R16,zqmScoreCaseP32x60R17,zqmScoreCaseP32x60R18] [8988096039344609596570398115728,28307319063372633662460016,504146190239657128191802344,406969712784359264666391755,739006173876543661465983860,121077610745849613900983616,-469719967273773066548363032,4035258580192168563425898,58714995909221633318545379,8532239823221768812112344,25350857808020693151620534,1615184468876404199632544,40290451767999102039459916,2919454318215943871084464,190189896058780536,96068491536680,37122173519287697168,3710151850620147626501689368,-590797578019622680449346648,755147208197312335719687452] rfl (by decide +kernel) ⟨b.n3,b.p8,b.p9,b.p11,b.p14,b.p16,b.p17,b.r0,band.cap,band.cc,band.xx,fee,gate.short41b,p0,p2,c0,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · rcases band.layer32 rfl with next69|next69|next69
      · rcases rangeJoin32x70 band with u70a|⟨u70a,u70b,u70c⟩|u70a|⟨u70a,u70b⟩
        ·apply le_of_not_gt; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,0,0,joint,cr,xr,sr,back] 24 9966454549975515915 [zqmScoreCaseP32x60R19,zqmScoreCaseP32x60R20,zqmScoreCaseP32x60R21,zqmScoreCaseP32x60R1,zqmScoreCaseP32x60R2,zqmScoreCaseP32x60R3,zqmScoreCaseP32x60R5,zqmScoreCaseP32x60R6,zqmScoreCaseP32x60R7,zqmScoreCaseP32x60R8,zqmScoreCaseP32x60R9,zqmScoreCaseP32x60R10,zqmScoreCaseP32x60R11,zqmScoreCaseP32x60R22,zqmScoreCaseP32x60R23,zqmScoreCaseP32x60R24,zqmScoreCaseP32x60R25,zqmScoreCaseP32x60R17,zqmScoreCaseP32x60R18] [15824018932044300,7658228448,1985566639836,8492781069168,1250855956500,1085190168625,1879857678500,-1258003444000,15562844875,157250430500,10495098991500,119472012750,7405340625,103321140000,78750,4722794874750,1500,6233792256672,-1258003444000,1942109058000] rfl (by decide +kernel) ⟨gate.short63,b.n0,b.n1,b.p8,b.p9,b.p11,b.p16,b.p17,b.r0,band.cap,band.cc,band.xx,fee,mn,u70a,rpay71ScoreCaseP32x60x828p2r0,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
        · apply le_of_not_gt; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,cr,xr,sr,joint,back] 24 4480802577238779183 [zqmScoreCaseP32x60R26,zqmScoreCaseP32x60R20,zqmScoreCaseP32x60R21,zqmScoreCaseP32x60R2,zqmScoreCaseP32x60R27,zqmScoreCaseP32x60R3,zqmScoreCaseP32x60R28,zqmScoreCaseP32x60R5,zqmScoreCaseP32x60R6,zqmScoreCaseP32x60R7,zqmScoreCaseP32x60R29,zqmScoreCaseP32x60R30,zqmScoreCaseP32x60R31,zqmScoreCaseP32x60R32,zqmScoreCaseP32x60R22,zqmScoreCaseP32x60R33,zqmScoreCaseP32x60R34,zqmScoreCaseP32x60R25,zqmScoreCaseP32x60R17,zqmScoreCaseP32x60R18] [4201580573882500,2552742816,707804917300,2853901708400,396476055000,416951985500,70683245500,416951985500,-141366491000,144171610125,17670811375,39824004250,2468446875,34440380000,500,26250,699673375625,874591582625,2042192352800,-141366491000,647369686000] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,band.cc,band.xx,fee,rpay71ScoreCaseP32x60x828p2r0,mn,next69,u70c,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
        · linarith only[u70a,next69]
        · apply le_of_not_gt; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,cr,xr,sr,joint,back] 24 6485399041660660645399965 [zqmScoreCaseP32x60R20,zqmScoreCaseP32x60R1,zqmScoreCaseP32x60R2,zqmScoreCaseP32x60R27,zqmScoreCaseP32x60R3,zqmScoreCaseP32x60R4,zqmScoreCaseP32x60R28,zqmScoreCaseP32x60R5,zqmScoreCaseP32x60R7,zqmScoreCaseP32x60R12,zqmScoreCaseP32x60R29,zqmScoreCaseP32x60R30,zqmScoreCaseP32x60R31,zqmScoreCaseP32x60R35,zqmScoreCaseP32x60R36,zqmScoreCaseP32x60R37,zqmScoreCaseP32x60R38,zqmScoreCaseP32x60R25,zqmScoreCaseP32x60R17,zqmScoreCaseP32x60R18] [9756597538809021465016,8746362077900717248,863796485455806928,850609449090972163,206884453228155456,1231639340234559332,319346985634980284,206884453228155456,-735685709557504808,91960713694688101,5084104715597944,40338499127478392,8869645444545258,69886526726876604,13819348192,67767485560,1185909308955107390,217934080937898852,4016344834941221552,-1055032695192485092,1231639340234559332] rfl (by decide +kernel) ⟨b.n0,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,gate.short41b,band.cc,band.xx,fee,fresh,P32variationi0b268,u70a,u70b,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      · apply le_of_not_gt; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,cr,xr,sr,joint,back] 24 41070911647984427 [zqmScoreCaseP32x60R20,zqmScoreCaseP32x60R21,zqmScoreCaseP32x60R1,zqmScoreCaseP32x60R2,zqmScoreCaseP32x60R27,zqmScoreCaseP32x60R3,zqmScoreCaseP32x60R4,zqmScoreCaseP32x60R28,zqmScoreCaseP32x60R5,zqmScoreCaseP32x60R7,zqmScoreCaseP32x60R12,zqmScoreCaseP32x60R29,zqmScoreCaseP32x60R30,zqmScoreCaseP32x60R31,zqmScoreCaseP32x60R39,zqmScoreCaseP32x60R40,zqmScoreCaseP32x60R25,zqmScoreCaseP32x60R17,zqmScoreCaseP32x60R18] [366747599132700,47085988196,14681627398,5014561400,5294932650,1545284300,7157217600,1794020000,1545284300,-4285312400,535664050,30260941,79438550,68190800,393365100,200,22315881450,23906123190,-6079332400,7157217600] rfl (by decide +kernel) ⟨b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,gate.short41b,band.cc,band.xx,fee,p2,next69,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      · apply le_of_not_gt; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,cr,xr,sr,joint,back] 24 10678225527152505942834413157 [zqmScoreCaseP32x60R26,zqmScoreCaseP32x60R20,zqmScoreCaseP32x60R21,zqmScoreCaseP32x60R2,zqmScoreCaseP32x60R27,zqmScoreCaseP32x60R3,zqmScoreCaseP32x60R28,zqmScoreCaseP32x60R5,zqmScoreCaseP32x60R6,zqmScoreCaseP32x60R7,zqmScoreCaseP32x60R29,zqmScoreCaseP32x60R30,zqmScoreCaseP32x60R31,zqmScoreCaseP32x60R32,zqmScoreCaseP32x60R22,zqmScoreCaseP32x60R36,zqmScoreCaseP32x60R38,zqmScoreCaseP32x60R25,zqmScoreCaseP32x60R17,zqmScoreCaseP32x60R18] [21656100396472257405291000,6056837858161991628,1679394889575049865400,6771389966337784847700,940710215575810693375,989293034668891866000,167708601639979932500,989293034668891866000,-335417203279959865000,342072871963046054500,41927150409994983125,94489549314903696000,5856831485241867750,81715947535615399500,1186339038000,32414237840250,13143000,415024896976384050000,4845465778425477302400,-335417203279959865000,1536000089492164150500] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,band.cc,band.xx,fee,rpay71ScoreCaseP32x60x828p2r0,mn,P32variationi0b268,next69,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · apply le_of_not_gt; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,joint,cr,xr,sr,back] 24 67193000446520690392133812284387838389 [zqmScoreCaseP32x60R20,zqmScoreCaseP32x60R0,zqmScoreCaseP32x60R1,zqmScoreCaseP32x60R2,zqmScoreCaseP32x60R27,zqmScoreCaseP32x60R3,zqmScoreCaseP32x60R4,zqmScoreCaseP32x60R28,zqmScoreCaseP32x60R5,zqmScoreCaseP32x60R7,zqmScoreCaseP32x60R8,zqmScoreCaseP32x60R9,zqmScoreCaseP32x60R10,zqmScoreCaseP32x60R11,zqmScoreCaseP32x60R41,zqmScoreCaseP32x60R42,zqmScoreCaseP32x60R14,zqmScoreCaseP32x60R15,zqmScoreCaseP32x60R43,zqmScoreCaseP32x60R17,zqmScoreCaseP32x60R18] [218249313071302049451737874612791352,32488480241069287693790909862272,12149645727702620809298716719824,6485402005385269427679110551420,3963046103842021770592654294627,868416815884889640529309508908,11662455699938348920260065286400,43389612099195708057744570568,868416815884889640529309508908,-10354107389106158985161909469960,1294263423638269873145238683745,668682200792708157855200,816257544459960810490029672032,337096936675493144813029596788,463054022097812438525219009864,50158852521454197095111152,51812738058136603063152,34957160637914144,13373644015854163157104,11466186192391160231571261151488,-10397497001205354693219654040528,11662455699938348920260065286400] rfl (by decide +kernel) ⟨b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,band.cap,band.cc,band.xx,fee,gate.cross3,p1,p2,c0,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    ·rcases band.price32x73 rfl with extra73x0y0|extra73x0y1|⟨extra73x0y2c0,extra73x0y2c1⟩
     ·apply le_of_not_gt; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,cr,joint,back,xr,sr,((1000000 * x 1 + 2387812 * x 4 + 1193814 * x 5 - 1107063 * x 6 - 79247 * z) / 1000000)] 25 910276314811728155230517210676592089565 [zqmScoreCaseP32x60R33,zqmScoreCaseP32x60R44,zqmScoreCaseP32x60R28,zqmScoreCaseP32x60R6,zqmScoreCaseP32x60R3,zqmScoreCaseP32x60R45,zqmScoreCaseP32x60R46,zqmScoreCaseP32x60R29,zqmScoreCaseP32x60R5,zqmScoreCaseP32x60R47,zqmScoreCaseP32x60R4,zqmScoreCaseP32x60R48,zqmScoreCaseP32x60R49,zqmScoreCaseP32x60R50,zqmScoreCaseP32x60R51,zqmScoreCaseP32x60R7,zqmScoreCaseP32x60R2,zqmScoreCaseP32x60R27,zqmScoreCaseP32x60R52,zqmScoreCaseP32x60R18,zqmScoreCaseP32x60R17,zqmScoreCaseP32x60R53] [443703273158302008666006175405705200,238523481335834473222467173969202,1997827630999072531570424,92230507090187024936175344672552,29247540827246110008100404737556,12492921336355384399703059995244,68495920757984410902080,44616127486289507988478760792496,6791254245991823907887105395688,-24985842672710768799406119990488,7021309305410559086717291215692,9484767187221044847624489830812,649659974276074869616574046370,120556464587270881807376,613151461095422833106186452948960,563000838975475513123257168000000,3123230334088846099925764998811,129461706087852345616034055719169,92230507090187024936175344672552,413489355566919088917167752894400,129483084645339824432104678945468,-34470609859931813647030609821300,-563000838975475513123257168] rfl (by decide +kernel) ⟨extra73x0y0,P32variationi0b268,b.p15,b.p17,b.p11,rpay71ScoreCaseP32x60x828p2r0,b.hz,band.cc,b.p16,fee,b.p14,band.xx,p0,band.cap,b.op1,b.r0,b.p9,b.p10,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (1000000 * x 1 + 2387812 * x 4 + 1193814 * x 5 - 1107063 * x 6 - 79247 * z) (by decide : (1000000:ℚ) ≠ 0)),trivial⟩
     ·apply le_of_not_gt; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,sr,cr,joint,back,xr,((1000000 * x 1 + 2387812 * x 4 + 1193814 * x 5 - 1107063 * x 6 - 79247 * z) / 1000000)] 25 863960614814396562191139899995763436007941989989625 [zqmScoreCaseP32x60R54,zqmScoreCaseP32x60R55,zqmScoreCaseP32x60R56,zqmScoreCaseP32x60R28,zqmScoreCaseP32x60R6,zqmScoreCaseP32x60R3,zqmScoreCaseP32x60R40,zqmScoreCaseP32x60R46,zqmScoreCaseP32x60R9,zqmScoreCaseP32x60R5,zqmScoreCaseP32x60R57,zqmScoreCaseP32x60R58,zqmScoreCaseP32x60R59,zqmScoreCaseP32x60R60,zqmScoreCaseP32x60R4,zqmScoreCaseP32x60R51,zqmScoreCaseP32x60R7,zqmScoreCaseP32x60R2,zqmScoreCaseP32x60R27,zqmScoreCaseP32x60R52,zqmScoreCaseP32x60R17,zqmScoreCaseP32x60R18,zqmScoreCaseP32x60R53] [0,6834460427593698761332266794282773682791164,252903474926060524374406657743768504,268421473639877456252960665824891096,99853076223717990710168649089309735149096920,28501378894441876114889294875109283104727362,8385920585984278406578407313703782419702004,27114833582968650885471526152348071632488768,42586639455320385552389704765138977762371232,3116615943681818381350394773943704390299882,-16771841171968556813156814627407564839404008,366565959217200814233088804169574087600,4130030130586676798994562209668989056,542404690724901350065205378422786616234652,29328675801174620294142532078976016,7860188663830277736304650552382089568888416,537391187746165603144468620454262972256000000,2096480146496069601644601828425945604925501,128613697810068987359181271778321049041219297,99853076223717990710168649089309735149096920,394676870043058154147980212175706680864241160,-24632029835798834549461465179789654408292424,122391436163751782866135586814140914838611452,-537391187746165603144468620454262972256] rfl (by decide +kernel) ⟨fee,p2,c1,b.p15,b.p17,b.p11,extra73x0y1,b.hz,band.cc,b.p16,band.cap,fresh,band.xx,rpay71ScoreCaseP32x60x824,b.p14,b.op1,b.r0,b.p9,b.p10,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (1000000 * x 1 + 2387812 * x 4 + 1193814 * x 5 - 1107063 * x 6 - 79247 * z) (by decide : (1000000:ℚ) ≠ 0)),trivial⟩
     ·apply le_of_not_gt; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,joint,cr,back,xr,sr,((1000000 * x 1 + 2387812 * x 4 + 1193814 * x 5 - 1107063 * x 6 - 79247 * z) / 1000000)] 25 588289517982055752856985019219137684931727072599317637 [zqmScoreCaseP32x60R61,zqmScoreCaseP32x60R62,zqmScoreCaseP32x60R46,zqmScoreCaseP32x60R27,zqmScoreCaseP32x60R28,zqmScoreCaseP32x60R6,zqmScoreCaseP32x60R3,zqmScoreCaseP32x60R63,zqmScoreCaseP32x60R5,zqmScoreCaseP32x60R47,zqmScoreCaseP32x60R64,zqmScoreCaseP32x60R51,zqmScoreCaseP32x60R48,zqmScoreCaseP32x60R65,zqmScoreCaseP32x60R4,zqmScoreCaseP32x60R66,zqmScoreCaseP32x60R7,zqmScoreCaseP32x60R2,zqmScoreCaseP32x60R9,zqmScoreCaseP32x60R52,zqmScoreCaseP32x60R17,zqmScoreCaseP32x60R18,zqmScoreCaseP32x60R53] [0,3765375614500744509065740592514377258992677093,3112048130817046978542750040657608417917797212,30301418032420017042301685624549971101402671520,57167052334209037107580381137943267765947690792,57167052334209037107580381137943267765947690792,17127485068790853968209186984456484573772179878,12588918651455181882393294837858680764085563484,8792842915829401281554658665304112020,-25177837302910363764786589675717361528171126968,4863632704033010598479318369633806602503964390,155513918794055672545395697827052013100,382366752462806378062282302478957829336160000000,386354569770285900089562795089919256957503405,22194285326475636615539515329139576980,8475698614224563072074655966556154277586742104,214344118828160019742155144869101228860,3147229662863795470598323709464670191021390871,92371592937884768475861145744289445630727918531,2729104105281752691351212511422072360487702120,280825330736606251265359642227802541626427030880,-33653535917134926836861245642273515805757869072,87322955188252691712315542856999835895009877420,-382366752462806378062282302478957829336160] rfl (by decide +kernel) ⟨extra73x0y2c0,cut,b.hz,b.p10,b.p15,b.p17,b.p11,rpay71ScoreCaseP32x60x828p2r0,b.p16,fee,c1,b.op1,band.xx,rpay71ScoreCaseP32x60x824,b.p14,P32variationi0b268,b.r0,b.p9,band.cc,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (1000000 * x 1 + 2387812 * x 4 + 1193814 * x 5 - 1107063 * x 6 - 79247 * z) (by decide : (1000000:ℚ) ≠ 0)),trivial⟩
    · apply le_of_not_gt; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,joint,cr,xr,sr,back] 24 6120333343254315905967332022506262547535810295 [zqmScoreCaseP32x60R20,zqmScoreCaseP32x60R2,zqmScoreCaseP32x60R27,zqmScoreCaseP32x60R3,zqmScoreCaseP32x60R4,zqmScoreCaseP32x60R28,zqmScoreCaseP32x60R5,zqmScoreCaseP32x60R6,zqmScoreCaseP32x60R7,zqmScoreCaseP32x60R8,zqmScoreCaseP32x60R9,zqmScoreCaseP32x60R10,zqmScoreCaseP32x60R11,zqmScoreCaseP32x60R41,zqmScoreCaseP32x60R42,zqmScoreCaseP32x60R14,zqmScoreCaseP32x60R67,zqmScoreCaseP32x60R68,zqmScoreCaseP32x60R69,zqmScoreCaseP32x60R17,zqmScoreCaseP32x60R18] [1290632344967972763850494094231159984154610,1504422641049011436407910620047067284800,432360627200818138445928602846890539847,506878531924765826617496543276657081754,40476773433702215507576640664218405272,151728782154150606327809920271136008184,506878531924765826617496543276657081754,-80953546867404431015153281328436810544,138525320526738360880708790978282121265,10119193358425553876894160166054601318,2433473648425432307153912186539200,16172249883467245955195666422522053387,3874822991227610122012531848121237914,33355374578938663457193288788204390022,4393700925417449133159630852380688,59297502978979337859454833516,532966934293433942590422645588,14475639623486948185705711859208,34193833345021697957372531871576,488688511897645268311868145825309063516,-232682329021555037342963201599572818728,594578055540655659030411804577346890332] rfl (by decide +kernel) ⟨b.n0,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.r0,band.cap,band.cc,band.xx,fee,gate.cross3,p1,p2,c1,fresh,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · apply le_of_not_gt; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,joint,cr,xr,sr,back] 24 896750034007878335293472095021814498837 [zqmScoreCaseP32x60R20,zqmScoreCaseP32x60R21,zqmScoreCaseP32x60R1,zqmScoreCaseP32x60R2,zqmScoreCaseP32x60R27,zqmScoreCaseP32x60R3,zqmScoreCaseP32x60R4,zqmScoreCaseP32x60R28,zqmScoreCaseP32x60R5,zqmScoreCaseP32x60R7,zqmScoreCaseP32x60R8,zqmScoreCaseP32x60R9,zqmScoreCaseP32x60R10,zqmScoreCaseP32x60R11,zqmScoreCaseP32x60R41,zqmScoreCaseP32x60R42,zqmScoreCaseP32x60R14,zqmScoreCaseP32x60R67,zqmScoreCaseP32x60R70,zqmScoreCaseP32x60R17,zqmScoreCaseP32x60R18] [2438305683751669038652942578887044488,566379667093067341174716600761424,1015216732582334402333074971584,81106070647861311304761852358652,51261259449062312405526463339443,11918871973162597380870039325340,144542069426345199656276484913536,2108278465504107353016962139344,11918871973162597380870039325340,-126871997556967776703029265109768,15858999694620972087878658138721,12337011131175787235841600,9895348693872052030070048653244,4099281313925816323740768459416,5826425442314257392367815651000,778968084236185639447194064,622517505768852729034128,9083030933946404857424,246740222623515744716832,157100819152713804854307403149888,-128980276022471884056046227249112,144542069426345199656276484913536] rfl (by decide +kernel) ⟨b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,band.cap,band.cc,band.xx,fee,gate.cross3,p1,p2,c1,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · apply lt_of_not_ge; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,joint,cr,xr,sr,back] 24 95258219662971805530038844982016848515 [zqmScoreCaseP32x60R20,zqmScoreCaseP32x60R0,zqmScoreCaseP32x60R2,zqmScoreCaseP32x60R27,zqmScoreCaseP32x60R3,zqmScoreCaseP32x60R4,zqmScoreCaseP32x60R28,zqmScoreCaseP32x60R5,zqmScoreCaseP32x60R6,zqmScoreCaseP32x60R7,zqmScoreCaseP32x60R8,zqmScoreCaseP32x60R9,zqmScoreCaseP32x60R10,zqmScoreCaseP32x60R11,zqmScoreCaseP32x60R41,zqmScoreCaseP32x60R42,zqmScoreCaseP32x60R14,zqmScoreCaseP32x60R15,zqmScoreCaseP32x60R71,zqmScoreCaseP32x60R17,zqmScoreCaseP32x60R18] [207488194336034136644116952973885750,40320444650377793745630972406128,3132805886850903101667686198580,5438777209609221438522358993546,8355055713149359164931099278018,3104084764602989126542256307980,323717433473049110149075351986,8355055713149359164931099278018,-6208169529205978253084512615960,2511951733956335091829471771105,776021191150747281635564076995,4988840976709660509430200,857140806010647199859111971284,333399935173267192835438368413,545934973699882367824117550298,64401567951427648644486252,50694530253038083267884,258547506651932568,99776819534193210188604,4299819822146685086839222931808,-6531886962679027363233587967946,13151891700428329493860143392400] rfl (by decide +kernel) ⟨b.n0,b.n3,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.r0,band.cap,band.cc,band.xx,fee,gate.cross3,p1,p2,c0,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    ·rcases band.layer32 rfl with step710|step710|step710
     ·apply le_of_not_gt; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,joint,cr,xr,sr,back] 24 6480241443995364097896424556362914489 [zqmScoreCaseP32x60R12,zqmScoreCaseP32x60R2,zqmScoreCaseP32x60R27,zqmScoreCaseP32x60R3,zqmScoreCaseP32x60R4,zqmScoreCaseP32x60R28,zqmScoreCaseP32x60R5,zqmScoreCaseP32x60R6,zqmScoreCaseP32x60R7,zqmScoreCaseP32x60R8,zqmScoreCaseP32x60R9,zqmScoreCaseP32x60R10,zqmScoreCaseP32x60R11,zqmScoreCaseP32x60R24,zqmScoreCaseP32x60R13,zqmScoreCaseP32x60R15,zqmScoreCaseP32x60R33,zqmScoreCaseP32x60R72,zqmScoreCaseP32x60R17,zqmScoreCaseP32x60R18] [4251626838508587186793386140256408,4138208415317847238708286076,389414068399922705699893518943,409641914111652489584252134800,69347714678913110305775646044,414254253711949460391916092,409641914111652489584252134800,-138695429357826220611551292088,141586346399827726919465996434,17336928669728277576443911511,3418578942556988142042973777896,39011087970833693897470849836,2426311761989793080359668822,33820912404792220055667771372,488439048951319651968,24558380440423759512,102312865177515399048,1537864961940525601989435546852,1631452098464615561737848666576,-139109683611538170071943208180,635693100278224017983639631780] rfl (by decide +kernel) ⟨gate.short41b,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.r0,band.cap,band.cc,band.xx,fee,rpay71ScoreCaseP32x60x828p2r0,p0,c0,step710,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
     ·apply le_of_not_gt; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,cr,xr,sr,joint,back] 24 1100298198087489213 [zqmScoreCaseP32x60R12,zqmScoreCaseP32x60R20,zqmScoreCaseP32x60R0,zqmScoreCaseP32x60R2,zqmScoreCaseP32x60R27,zqmScoreCaseP32x60R3,zqmScoreCaseP32x60R28,zqmScoreCaseP32x60R5,zqmScoreCaseP32x60R6,zqmScoreCaseP32x60R7,zqmScoreCaseP32x60R29,zqmScoreCaseP32x60R30,zqmScoreCaseP32x60R73,zqmScoreCaseP32x60R31,zqmScoreCaseP32x60R39,zqmScoreCaseP32x60R40,zqmScoreCaseP32x60R72,zqmScoreCaseP32x60R17,zqmScoreCaseP32x60R18] [2138427330821374,667909678,745634291088,234015749816,98374635842,112960542954,8112957328,112960542954,-16225914656,28783582436,2028239332,1367931831,1174245576,61786048800,6773747022,3444,384279478569,146816273980,-16225914656,123247287072] rfl (by decide +kernel) ⟨gate.short41b,b.n0,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,band.cc,band.xx,band.zn,fee,p2,step710,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
     ·apply le_of_not_gt; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,cr,xr,sr,joint,back] 24 32617599852278078395864292468421531713 [zqmScoreCaseP32x60R12,zqmScoreCaseP32x60R2,zqmScoreCaseP32x60R27,zqmScoreCaseP32x60R3,zqmScoreCaseP32x60R4,zqmScoreCaseP32x60R28,zqmScoreCaseP32x60R5,zqmScoreCaseP32x60R6,zqmScoreCaseP32x60R7,zqmScoreCaseP32x60R29,zqmScoreCaseP32x60R30,zqmScoreCaseP32x60R31,zqmScoreCaseP32x60R32,zqmScoreCaseP32x60R22,zqmScoreCaseP32x60R74,zqmScoreCaseP32x60R75,zqmScoreCaseP32x60R38,zqmScoreCaseP32x60R72,zqmScoreCaseP32x60R17,zqmScoreCaseP32x60R18] [75391139432756675223812630799496824,20691042076589236193541430380,1947070341999613528499467594715,2048209570558262447921260674000,346738573394565551528878230220,7026893369750366600986112472,2048209570558262447921260674000,-693477146789131103057756460440,707931731999138634597329982170,86684643348641387882219557555,195055439854168469487354249180,12131558809948965401798344110,169104562023961100278338856860,2442195244756598259840,2477811050595309649513266006,122791902202118797560,511564325887576995240,854644735639247035510743444474,8157260492323077808689243332880,-700504040158881469658742572912,3178465501391120089918198158900] rfl (by decide +kernel) ⟨gate.short41b,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.r0,band.cc,band.xx,fee,rpay71ScoreCaseP32x60x828p2r0,mn,p0,c0,step710,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · apply le_of_not_gt; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,0,x 13,joint,cr,xr,sr,back] 24 1623461831648767608674266063262834422495 [zqmScoreCaseP32x60R20,zqmScoreCaseP32x60R21,zqmScoreCaseP32x60R2,zqmScoreCaseP32x60R3,zqmScoreCaseP32x60R76,zqmScoreCaseP32x60R4,zqmScoreCaseP32x60R5,zqmScoreCaseP32x60R6,zqmScoreCaseP32x60R7,zqmScoreCaseP32x60R77,zqmScoreCaseP32x60R8,zqmScoreCaseP32x60R9,zqmScoreCaseP32x60R10,zqmScoreCaseP32x60R11,zqmScoreCaseP32x60R41,zqmScoreCaseP32x60R42,zqmScoreCaseP32x60R14,zqmScoreCaseP32x60R67,zqmScoreCaseP32x60R78,zqmScoreCaseP32x60R17,zqmScoreCaseP32x60R18] [9083904987605963482565443985182985976,1266956175503658661162014269278284,8700182574375536717346316197552,114087822557026739857494277550569,1858512139918687760485718696108,239175280203771255420235448240672,1673452601900562263847088739292,-242892304483608630941206885632888,3313750068908075805686232262256,464628034979671940121429674027,17083948585983661101445389160048,25628084906836057290106800,5174277465244141178045319517698,2501556468687450566553366276072,7523613541598001738517071355692,1352381883570355283395075092,247920295779975486179136,2292925847382029040260472,512561698136721145802136,44215051222108439985583233749715,-124978116983623565494936250251844,151785101103420279794793761025516] rfl (by decide +kernel) ⟨b.n0,b.n1,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.r0,b.r3,band.cap,band.cc,band.xx,fee,gate.cross3,p1,p2,c1,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · apply le_of_not_gt; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,0,x 13,joint,cr,xr,sr,back] 24 29421110180094128555741406723485 [zqmScoreCaseP32x60R46,zqmScoreCaseP32x60R20,zqmScoreCaseP32x60R0,zqmScoreCaseP32x60R3,zqmScoreCaseP32x60R76,zqmScoreCaseP32x60R5,zqmScoreCaseP32x60R6,zqmScoreCaseP32x60R79,zqmScoreCaseP32x60R77,zqmScoreCaseP32x60R22,zqmScoreCaseP32x60R8,zqmScoreCaseP32x60R9,zqmScoreCaseP32x60R10,zqmScoreCaseP32x60R11,zqmScoreCaseP32x60R12,zqmScoreCaseP32x60R80,zqmScoreCaseP32x60R14,zqmScoreCaseP32x60R15,zqmScoreCaseP32x60R81,zqmScoreCaseP32x60R17,zqmScoreCaseP32x60R18] [169836577112812711132545697912,589776824280432865251028,21512680787607582986814748,15860213809056891845826988,2481878166018375102793236,7166563410874959306248184,-7166563410874959306248184,275090098732117279442212,2481878166018375102793236,157343362774157792904408,13492431668425375145037,245520209928763400,55949425181843249444524,45385818145917361249405,265903864200380539888478,14125150856554525740218,6896442010318559212,132519782157794056,4910404198575268,5129600270810100561133272,-3583281705437479653124092,4840985463140106563797348] rfl (by decide +kernel) ⟨b.hz,b.n0,b.n3,b.p11,b.p13,b.p16,b.p17,b.r2,b.r3,mn,band.cap,band.cc,band.xx,fee,gate.short41b,gate.cross15,p2,c0,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · rcases band.layer32 rfl with short|tall|step
      · rcases rangeJoin32x70 band with u70a|⟨u70a,u70b,u70c⟩|u70a|⟨u70a,u70b⟩
        ·apply lt_of_not_ge; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,joint,cr,xr,sr,back] 24 143044062404235779621 [zqmScoreCaseP32x60R19,zqmScoreCaseP32x60R20,zqmScoreCaseP32x60R21,zqmScoreCaseP32x60R1,zqmScoreCaseP32x60R2,zqmScoreCaseP32x60R27,zqmScoreCaseP32x60R3,zqmScoreCaseP32x60R28,zqmScoreCaseP32x60R5,zqmScoreCaseP32x60R7,zqmScoreCaseP32x60R8,zqmScoreCaseP32x60R9,zqmScoreCaseP32x60R10,zqmScoreCaseP32x60R11,zqmScoreCaseP32x60R22,zqmScoreCaseP32x60R23,zqmScoreCaseP32x60R24,zqmScoreCaseP32x60R82,zqmScoreCaseP32x60R17,zqmScoreCaseP32x60R18] [112692458982020048,112320623104,97126661952016,51884702463040,22310021500460,20496528530631,10110269569924,28245026620864,10110269569924,-11870010240808,1483751280101,62802672365136,714920524296,44313558300,618273701760,471240,42806719796072,8976,8311723008896,-11870010240808,11621580603072] rfl (by decide +kernel) ⟨gate.short63,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,band.cap,band.cc,band.xx,fee,mn,u70a,rpay71ScoreCaseP32x60x828p2r0,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
        ·apply lt_of_not_ge; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,cr,xr,sr,joint,back] 24 48222546041900979103 [zqmScoreCaseP32x60R26,zqmScoreCaseP32x60R20,zqmScoreCaseP32x60R21,zqmScoreCaseP32x60R1,zqmScoreCaseP32x60R2,zqmScoreCaseP32x60R27,zqmScoreCaseP32x60R3,zqmScoreCaseP32x60R28,zqmScoreCaseP32x60R6,zqmScoreCaseP32x60R29,zqmScoreCaseP32x60R30,zqmScoreCaseP32x60R31,zqmScoreCaseP32x60R32,zqmScoreCaseP32x60R22,zqmScoreCaseP32x60R33,zqmScoreCaseP32x60R34,zqmScoreCaseP32x60R82,zqmScoreCaseP32x60R18] [7435584569505100,28080155776,24494703088700,13536386329200,1066763564900,5478912202725,6977792626800,1066763564900,6977792626800,1498880424075,183190419550,11354855625,158425748000,2300,120750,6792334145275,4023121280075,2042192352800,2977900555600] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,band.cc,band.xx,fee,rpay71ScoreCaseP32x60x828p2r0,mn,short,u70c,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
        · linarith only[u70a,short]
        · apply lt_of_not_ge; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,cr,xr,sr,joint,back] 24 48313127422146123743 [zqmScoreCaseP32x60R26,zqmScoreCaseP32x60R20,zqmScoreCaseP32x60R21,zqmScoreCaseP32x60R1,zqmScoreCaseP32x60R2,zqmScoreCaseP32x60R27,zqmScoreCaseP32x60R3,zqmScoreCaseP32x60R28,zqmScoreCaseP32x60R6,zqmScoreCaseP32x60R29,zqmScoreCaseP32x60R30,zqmScoreCaseP32x60R31,zqmScoreCaseP32x60R32,zqmScoreCaseP32x60R22,zqmScoreCaseP32x60R33,zqmScoreCaseP32x60R38,zqmScoreCaseP32x60R82,zqmScoreCaseP32x60R18] [30093803618887500,28080155776,24494703088700,13536386329200,1066763564900,5478912202725,6977792626800,1066763564900,6977792626800,1498880424075,183190419550,11354855625,158425748000,2300,120750,3573837121215,804624256015,2042192352800,2977900555600] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,band.cc,band.xx,fee,rpay71ScoreCaseP32x60x828p2r0,mn,short,u70b,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      · apply lt_of_not_ge; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,cr,xr,sr,joint,back] 24 619537698640663087 [zqmScoreCaseP32x60R20,zqmScoreCaseP32x60R21,zqmScoreCaseP32x60R1,zqmScoreCaseP32x60R2,zqmScoreCaseP32x60R27,zqmScoreCaseP32x60R3,zqmScoreCaseP32x60R4,zqmScoreCaseP32x60R28,zqmScoreCaseP32x60R6,zqmScoreCaseP32x60R29,zqmScoreCaseP32x60R30,zqmScoreCaseP32x60R31,zqmScoreCaseP32x60R12,zqmScoreCaseP32x60R39,zqmScoreCaseP32x60R40,zqmScoreCaseP32x60R82,zqmScoreCaseP32x60R17,zqmScoreCaseP32x60R18] [532246370833140,522370666496,82294430908,19212641660,76803231265,94585633280,19212641660,9328904000,94585633280,17782402015,413080460,354592160,2045498520,369855766,1040,69558455115,26562359100,-9328904000,37217531520] rfl (by decide +kernel) ⟨b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p17,band.cc,band.xx,fee,gate.short41b,p2,tall,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      · rcases band.price32x73 rfl with extra73x0y0|extra73x0y1|⟨extra73x0y2c0,extra73x0y2c1⟩
        ·apply lt_of_not_ge; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,cr,joint,back,xr,sr] 24 48313128435014511743 [zqmScoreCaseP32x60R27,zqmScoreCaseP32x60R29,zqmScoreCaseP32x60R28,zqmScoreCaseP32x60R6,zqmScoreCaseP32x60R83,zqmScoreCaseP32x60R45,zqmScoreCaseP32x60R47,zqmScoreCaseP32x60R2,zqmScoreCaseP32x60R48,zqmScoreCaseP32x60R1,zqmScoreCaseP32x60R21,zqmScoreCaseP32x60R26,zqmScoreCaseP32x60R62,zqmScoreCaseP32x60R33,zqmScoreCaseP32x60R3,zqmScoreCaseP32x60R20,zqmScoreCaseP32x60R82,zqmScoreCaseP32x60R18] [30093803611159500,6977792868300,183190419550,6977792868300,1498880544825,804624256015,2300,158425748000,5478912323475,11354855625,1066762840400,13536386329200,28080155776,120750,3573837121215,1066762840400,24494703088700,2042192352800,2977900555600] rfl (by decide +kernel) ⟨b.p10,band.cc,b.p15,b.p17,step,rpay71ScoreCaseP32x60x828p2r0,fee,b.p9,band.xx,b.p8,b.n1,gate.wr72,cut,extra73x0y0,b.p11,b.n0,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
        ·apply lt_of_not_ge; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,sr,xr,cr,joint,back] 24 619537698640663087 [zqmScoreCaseP32x60R27,zqmScoreCaseP32x60R54,zqmScoreCaseP32x60R30,zqmScoreCaseP32x60R28,zqmScoreCaseP32x60R6,zqmScoreCaseP32x60R84,zqmScoreCaseP32x60R1,zqmScoreCaseP32x60R12,zqmScoreCaseP32x60R85,zqmScoreCaseP32x60R20,zqmScoreCaseP32x60R4,zqmScoreCaseP32x60R2,zqmScoreCaseP32x60R21,zqmScoreCaseP32x60R3,zqmScoreCaseP32x60R40,zqmScoreCaseP32x60R82,zqmScoreCaseP32x60R17,zqmScoreCaseP32x60R18] [532246370833140,94585633280,2045498520,354592160,94585633280,17782402015,413080460,19212641660,369855766,1040,522370666496,9328904000,76803231265,82294430908,19212641660,69558455115,26562359100,-9328904000,37217531520] rfl (by decide +kernel) ⟨b.p10,fee,band.xx,b.p15,b.p17,band.cc,b.p8,gate.short41b,p2,b.n0,b.p14,b.p9,b.n1,b.p11,extra73x0y1,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
        ·rcases extra73x0y2c1 with extra73x1y0|extra73x1y1
         ·apply lt_of_not_ge; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,sr,cr,joint,back,xr] 24 7886913055378149414080996367 [zqmScoreCaseP32x60R2,zqmScoreCaseP32x60R54,zqmScoreCaseP32x60R9,zqmScoreCaseP32x60R28,zqmScoreCaseP32x60R6,zqmScoreCaseP32x60R86,zqmScoreCaseP32x60R87,zqmScoreCaseP32x60R26,zqmScoreCaseP32x60R88,zqmScoreCaseP32x60R1,zqmScoreCaseP32x60R59,zqmScoreCaseP32x60R27,zqmScoreCaseP32x60R4,zqmScoreCaseP32x60R89,zqmScoreCaseP32x60R3,zqmScoreCaseP32x60R20,zqmScoreCaseP32x60R82,zqmScoreCaseP32x60R17,zqmScoreCaseP32x60R18] [1458128809737355749918060,967539383404857500325,27108693067145347600,15944275017850010750,1196033107404201314400,228493723999343814075,88945971362919287135,5380815100,4720341526994193008,27072772658400,250162760095519933300,3534837134728011825,1196033107404201314400,123050258784090038100,126999247485960270585,250162760095519933300,7038887464598630100700,343294610347369722400,-123050258784090038100,477548435398155744800] rfl (by decide +kernel) ⟨b.p9,fee,band.cc,b.p15,b.p17,step,rpay71ScoreCaseP32x60x828p2r0,gate.wr72,P32variationi0b268,b.p8,band.xx,b.p10,b.p14,extra73x1y0,b.p11,b.n0,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
         ·apply lt_of_not_ge; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,cr,joint,sr,back,xr] 24 11213889433939379271540710043 [zqmScoreCaseP32x60R29,zqmScoreCaseP32x60R6,zqmScoreCaseP32x60R90,zqmScoreCaseP32x60R27,zqmScoreCaseP32x60R28,zqmScoreCaseP32x60R31,zqmScoreCaseP32x60R91,zqmScoreCaseP32x60R4,zqmScoreCaseP32x60R92,zqmScoreCaseP32x60R3,zqmScoreCaseP32x60R26,zqmScoreCaseP32x60R2,zqmScoreCaseP32x60R59,zqmScoreCaseP32x60R20,zqmScoreCaseP32x60R1,zqmScoreCaseP32x60R0,zqmScoreCaseP32x60R82,zqmScoreCaseP32x60R17,zqmScoreCaseP32x60R18] [1866428297976759170640700,22247458261561740200,326182465220232757275,19293621895310550475,1701929783267606295400,1701929783267606295400,39120396732084338800,38396357499200,179984988160107216800,609485996000,349196572311222823500,6711712432919520296,1375747318047373538125,5183465868439639600,10068031922540139971800,349196572311222823500,63441191821208603900,482352965211574817900,-179984988160107216800,689220502769004216800] rfl (by decide +kernel) ⟨band.cc,b.p17,extra73x1y1,b.p10,b.p15,fee,P32variationi0b268,b.p14,p2,b.p11,gate.wr72,b.p9,band.xx,b.n0,b.p8,b.n3,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · left
      apply le_of_not_gt; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,0,x 13,joint,cr,xr,sr,back] 24 1557777012714432640834243265201867811655 [zqmScoreCaseP32x60R20,zqmScoreCaseP32x60R21,zqmScoreCaseP32x60R2,zqmScoreCaseP32x60R3,zqmScoreCaseP32x60R76,zqmScoreCaseP32x60R4,zqmScoreCaseP32x60R5,zqmScoreCaseP32x60R6,zqmScoreCaseP32x60R7,zqmScoreCaseP32x60R77,zqmScoreCaseP32x60R8,zqmScoreCaseP32x60R9,zqmScoreCaseP32x60R10,zqmScoreCaseP32x60R11,zqmScoreCaseP32x60R41,zqmScoreCaseP32x60R42,zqmScoreCaseP32x60R14,zqmScoreCaseP32x60R67,zqmScoreCaseP32x60R93,zqmScoreCaseP32x60R17,zqmScoreCaseP32x60R18] [873302620814092502562594227562159621,1266956175503658661162014269278284,8700182574375536717346316197552,114087822557026739857494277550569,1858512139918687760485718696108,239175280203771255420235448240672,1673452601900562263847088739292,-242892304483608630941206885632888,3313750068908075805686232262256,464628034979671940121429674027,17083948585983661101445389160048,25628084906836057290106800,5174277465244141178045319517698,2501556468687450566553366276072,7523613541598001738517071355692,1352381883570355283395075092,247920295779975486179136,2292925847382029040260472,512561698136721145802136,44215051222108439985583233749715,-124978116983623565494936250251844,151785101103420279794793761025516] rfl (by decide +kernel) ⟨b.n0,b.n1,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.r0,b.r3,band.cap,band.cc,band.xx,fee,gate.cross3,p1,p2,c1,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
  · rw[max_eq_right cut] at fee
    have P32variationi0b268:=sharedQuote8 ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact priceP32variationi0b2x68⟩
    constructor
    · apply le_of_not_gt; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,joint,cr,xr,sr,back] 24 26420449644532795834791361 [zqmScoreCaseP32x60R0,zqmScoreCaseP32x60R1,zqmScoreCaseP32x60R2,zqmScoreCaseP32x60R27,zqmScoreCaseP32x60R3,zqmScoreCaseP32x60R4,zqmScoreCaseP32x60R28,zqmScoreCaseP32x60R22,zqmScoreCaseP32x60R8,zqmScoreCaseP32x60R9,zqmScoreCaseP32x60R10,zqmScoreCaseP32x60R94,zqmScoreCaseP32x60R95,zqmScoreCaseP32x60R12,zqmScoreCaseP32x60R15,zqmScoreCaseP32x60R96,zqmScoreCaseP32x60R16,zqmScoreCaseP32x60R17,zqmScoreCaseP32x60R18] [63478043109988443112788,76222902483131640,8685744272298980242,1594959434800197758,1594959434800197758,8685744272298980242,823317295401982568,1594959434800197758,1662844051549931641,109699047782215864,178755580573776036,11094602514240691,283926029053215314,1114583299530759086,20561407414198356,263454173904,1705363636,26114793478546756976,-823317295401982568,5320873557024600814] rfl (by decide +kernel) ⟨b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,mn,band.cap,band.cc,band.xx,fee,cut,gate.short41b,c0,P32variationi0b268,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · rcases rangeJoin32x70 band with u70a|⟨u70a,u70b,u70c⟩|u70a|⟨u70a,u70b⟩
      · apply le_of_not_gt; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,joint,cr,xr,sr,back] 24 3275929302316042683 [zqmScoreCaseP32x60R26,zqmScoreCaseP32x60R20,zqmScoreCaseP32x60R21,zqmScoreCaseP32x60R1,zqmScoreCaseP32x60R2,zqmScoreCaseP32x60R27,zqmScoreCaseP32x60R3,zqmScoreCaseP32x60R28,zqmScoreCaseP32x60R8,zqmScoreCaseP32x60R9,zqmScoreCaseP32x60R10,zqmScoreCaseP32x60R94,zqmScoreCaseP32x60R24,zqmScoreCaseP32x60R22,zqmScoreCaseP32x60R95,zqmScoreCaseP32x60R23,zqmScoreCaseP32x60R25,zqmScoreCaseP32x60R18] [5312419470578500,2552742816,707804917300,2853901708400,1077079397250,199292010750,199292010750,1077079397250,199292010750,3498366330500,39824004250,2468446875,34440380000,500,214854881875,145974095625,1574264958250,2042192352800,647369686000] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.cap,band.cc,band.xx,fee,rpay71ScoreCaseP32x60x828p2r0,mn,cut,u70a,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      · apply le_of_not_gt; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,cr,xr,sr,joint,back] 24 3271523457740646183 [zqmScoreCaseP32x60R26,zqmScoreCaseP32x60R20,zqmScoreCaseP32x60R21,zqmScoreCaseP32x60R1,zqmScoreCaseP32x60R2,zqmScoreCaseP32x60R27,zqmScoreCaseP32x60R3,zqmScoreCaseP32x60R28,zqmScoreCaseP32x60R29,zqmScoreCaseP32x60R30,zqmScoreCaseP32x60R97,zqmScoreCaseP32x60R32,zqmScoreCaseP32x60R22,zqmScoreCaseP32x60R95,zqmScoreCaseP32x60R33,zqmScoreCaseP32x60R34,zqmScoreCaseP32x60R25,zqmScoreCaseP32x60R18] [4215331284642500,2552742816,707804917300,2853901708400,1077079397250,199292010750,199292010750,1077079397250,199292010750,39824004250,2468446875,34440380000,500,214854881875,145974095625,699673375625,874591582625,2042192352800,647369686000] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.cc,band.xx,fee,rpay71ScoreCaseP32x60x828p2r0,mn,cut,u70b,u70c,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      · apply le_of_not_gt; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,cr,xr,sr,joint,back] 24 41306702750198627 [zqmScoreCaseP32x60R20,zqmScoreCaseP32x60R21,zqmScoreCaseP32x60R1,zqmScoreCaseP32x60R2,zqmScoreCaseP32x60R27,zqmScoreCaseP32x60R3,zqmScoreCaseP32x60R28,zqmScoreCaseP32x60R12,zqmScoreCaseP32x60R29,zqmScoreCaseP32x60R30,zqmScoreCaseP32x60R97,zqmScoreCaseP32x60R22,zqmScoreCaseP32x60R39,zqmScoreCaseP32x60R95,zqmScoreCaseP32x60R40,zqmScoreCaseP32x60R25,zqmScoreCaseP32x60R18] [396220544169500,47085988196,14681627398,11442530000,3687940500,3687940500,11442530000,3687940500,30260941,79438550,68190800,393365100,1245646200,200,1355926000,23212891450,23906123190,7157217600] rfl (by decide +kernel) ⟨b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,band.cc,band.xx,fee,mn,p2,cut,u70a,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      · apply le_of_not_gt; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,cr,xr,sr,joint,back] 24 3247249746851798301581969 [zqmScoreCaseP32x60R20,zqmScoreCaseP32x60R1,zqmScoreCaseP32x60R2,zqmScoreCaseP32x60R27,zqmScoreCaseP32x60R3,zqmScoreCaseP32x60R28,zqmScoreCaseP32x60R12,zqmScoreCaseP32x60R29,zqmScoreCaseP32x60R30,zqmScoreCaseP32x60R97,zqmScoreCaseP32x60R22,zqmScoreCaseP32x60R35,zqmScoreCaseP32x60R95,zqmScoreCaseP32x60R36,zqmScoreCaseP32x60R37,zqmScoreCaseP32x60R38,zqmScoreCaseP32x60R25,zqmScoreCaseP32x60R18] [5447010883704836424732,4373181038950358624,983662524896032070,287363654003453930,287363654003453930,983662524896032070,287363654003453930,2542052357798972,20169249563739196,4434822722272629,34943263363438302,104084680980631131,6909674096,114034900662499598,33883742780,672791400886298766,108967040468949426,2008172417470610776,615819670117279666] rfl (by decide +kernel) ⟨b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,band.cc,band.xx,fee,mn,fresh,cut,P32variationi0b268,u70a,u70b,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · apply le_of_not_gt; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,joint,cr,xr,sr,back] 24 451667042106313724140687552303 [zqmScoreCaseP32x60R20,zqmScoreCaseP32x60R0,zqmScoreCaseP32x60R1,zqmScoreCaseP32x60R2,zqmScoreCaseP32x60R27,zqmScoreCaseP32x60R3,zqmScoreCaseP32x60R4,zqmScoreCaseP32x60R28,zqmScoreCaseP32x60R22,zqmScoreCaseP32x60R8,zqmScoreCaseP32x60R9,zqmScoreCaseP32x60R10,zqmScoreCaseP32x60R94,zqmScoreCaseP32x60R95,zqmScoreCaseP32x60R41,zqmScoreCaseP32x60R42,zqmScoreCaseP32x60R15,zqmScoreCaseP32x60R43,zqmScoreCaseP32x60R17,zqmScoreCaseP32x60R18] [1469225348947144899381410906,218376498450535941544600,81665762360784554012180,147987852336891989055070,539448932612462649144,40635596508519051240716,147987852336891989055070,291596132617224847810,40635596508519051240716,34798369187632963038779,4494661429309400,5486606051378705135882,2265851072637450971229,3112491588704015314894,28573412228095410844599,337150750114915492,348267632231764,89893228586188,77071807491759485514704,-291596132617224847810,78391061525885106106296] rfl (by decide +kernel) ⟨b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,p1,c0,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    ·obtain ⟨cc73,xx73⟩:=band.cut32x73 rfl
     rcases band.price32x73 rfl with extra73x0y0|extra73x0y1|⟨extra73x0y2c0,extra73x0y2c1⟩
     ·apply le_of_not_gt; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,cr,joint,back,xr,sr,((1000000 * x 1 + 2387812 * x 4 + 1193814 * x 5 - 1107063 * x 6 - 79247 * z) / 1000000)] 25 448709279237305712119352058982241443265 [zqmScoreCaseP32x60R1,zqmScoreCaseP32x60R3,zqmScoreCaseP32x60R46,zqmScoreCaseP32x60R28,zqmScoreCaseP32x60R6,zqmScoreCaseP32x60R98,zqmScoreCaseP32x60R45,zqmScoreCaseP32x60R33,zqmScoreCaseP32x60R22,zqmScoreCaseP32x60R2,zqmScoreCaseP32x60R49,zqmScoreCaseP32x60R99,zqmScoreCaseP32x60R100,zqmScoreCaseP32x60R50,zqmScoreCaseP32x60R27,zqmScoreCaseP32x60R51,zqmScoreCaseP32x60R44,zqmScoreCaseP32x60R52,zqmScoreCaseP32x60R18,zqmScoreCaseP32x60R53] [239080543604259355089690222347738872,23388473827930277920749157301286,23388473827930277920749157301286,22308063743144753994239380396248,50812016938805470894207679897758,13848921776390188117184441150708,6791254245991823907887105395688,34247960378992205451040,116890548871111975399327464526898,604830411333311051251042013775,59271158905560036771262619143298,60278232293635440903688,324829987138037434808287023185,3510654652705279543358645607846,306575730547711416553093226474480,50812016938805470894207679897758,281500419487737756561628584000000,998913815499536265785212,206744677783459544458583876447200,64741542322669912216052339472734,-281500419487737756561628584] rfl (by decide +kernel) ⟨b.p8,b.p11,b.hz,b.p15,b.p17,cc73,rpay71ScoreCaseP32x60x828p2r0,extra73x0y0,mn,b.p9,p0,xx73,fee,band.cap,b.p10,b.op1,P32variationi0b268,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (1000000 * x 1 + 2387812 * x 4 + 1193814 * x 5 - 1107063 * x 6 - 79247 * z) (by decide : (1000000:ℚ) ≠ 0)),trivial⟩
     ·apply le_of_not_gt; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,cr,joint,back,xr,sr,((1000000 * x 1 + 2387812 * x 4 + 1193814 * x 5 - 1107063 * x 6 - 79247 * z) / 1000000)] 25 31478759681442501007892336797400784682814341060779 [zqmScoreCaseP32x60R1,zqmScoreCaseP32x60R3,zqmScoreCaseP32x60R46,zqmScoreCaseP32x60R28,zqmScoreCaseP32x60R6,zqmScoreCaseP32x60R98,zqmScoreCaseP32x60R101,zqmScoreCaseP32x60R100,zqmScoreCaseP32x60R22,zqmScoreCaseP32x60R2,zqmScoreCaseP32x60R50,zqmScoreCaseP32x60R102,zqmScoreCaseP32x60R99,zqmScoreCaseP32x60R103,zqmScoreCaseP32x60R40,zqmScoreCaseP32x60R27,zqmScoreCaseP32x60R51,zqmScoreCaseP32x60R104,zqmScoreCaseP32x60R52,zqmScoreCaseP32x60R18,zqmScoreCaseP32x60R53] [0,2188483455046130629245683892961563903760358,2188483455046130629245683892961563903760358,1635798914755011729992787646895914517858096,3749348023054319172096670978479663047898558,891289411377352809273685456938666693353009,241507020188566714981325000160035323750902,7598948818656639827761037535137892,262763136670478255210718868075003067993122,232573477334730182639128255736691580701917,4493857526431978092815773168436910872403645,13085736812402148585950605733783813800,132940352367967135296489385426577088,20685514248609626239908353435252568288306,1184899315687691228379890570465528,936422437914591903131153493698214264425928,3749348023054319172096670978479663047898558,20641777161974733806866981045287701968000000,10284452311306713584533672202546388,15159994768377066907151668328629708832482620,4702588553873628845497550248416218405199906,-20641777161974733806866981045287701968] rfl (by decide +kernel) ⟨b.p8,b.p11,b.hz,b.p15,b.p17,cc73,p2,fee,mn,b.p9,band.cap,fresh,xx73,rpay71ScoreCaseP32x60x824,extra73x0y1,b.p10,b.op1,c1,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (1000000 * x 1 + 2387812 * x 4 + 1193814 * x 5 - 1107063 * x 6 - 79247 * z) (by decide : (1000000:ℚ) ≠ 0)),trivial⟩
     ·apply le_of_not_gt; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,joint,cr,back,xr,sr,((1000000 * x 1 + 2387812 * x 4 + 1193814 * x 5 - 1107063 * x 6 - 79247 * z) / 1000000)] 25 73214806467809406349256227889592497814379107778348965 [zqmScoreCaseP32x60R8,zqmScoreCaseP32x60R27,zqmScoreCaseP32x60R2,zqmScoreCaseP32x60R28,zqmScoreCaseP32x60R6,zqmScoreCaseP32x60R3,zqmScoreCaseP32x60R63,zqmScoreCaseP32x60R105,zqmScoreCaseP32x60R61,zqmScoreCaseP32x60R46,zqmScoreCaseP32x60R106,zqmScoreCaseP32x60R64,zqmScoreCaseP32x60R99,zqmScoreCaseP32x60R65,zqmScoreCaseP32x60R1,zqmScoreCaseP32x60R100,zqmScoreCaseP32x60R51,zqmScoreCaseP32x60R22,zqmScoreCaseP32x60R52,zqmScoreCaseP32x60R18,zqmScoreCaseP32x60R53] [0,1384146439228854355734589048063350662827854616,8654191654925314107287429761823212725215565762,10284031131013878857182193070111216584751373032,8654191654925314107287429761823212725215565762,2137754791358368528372870520800687936923053378,4682202738101255419767472567222450215754790402,1364395665026505344710085769918925692,710261226315429702890770349168323508663268360,472010334588131039706796296704091502354892973,3767594267446933278267633829088691796458860648,28494400905173130699860355431869182216,35571798887901342302526573689741805060,54192018964915848160840063784962391037330288,2158817480877584284440313691322709388,4682202738101255419767472567222450215754790402,600158540463309647215483545048096083854326256,47542421384367020559360402653585521173784000000,542925285527408687386913707787846407888828781,34917072338378954770757364578738573495476121328,10832587741681490944397020470232817628029698890,-47542421384367020559360402653585521173784] rfl (by decide +kernel) ⟨band.cap,b.p10,b.p9,b.p15,b.p17,b.p11,rpay71ScoreCaseP32x60x828p2r0,cc73,extra73x0y2c0,b.hz,p0,c1,xx73,rpay71ScoreCaseP32x60x824,b.p8,fee,b.op1,mn,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (1000000 * x 1 + 2387812 * x 4 + 1193814 * x 5 - 1107063 * x 6 - 79247 * z) (by decide : (1000000:ℚ) ≠ 0)),trivial⟩
    · apply le_of_not_gt; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,joint,cr,xr,sr,back] 24 262808016226053171116821137786234641783774945 [zqmScoreCaseP32x60R20,zqmScoreCaseP32x60R1,zqmScoreCaseP32x60R2,zqmScoreCaseP32x60R27,zqmScoreCaseP32x60R3,zqmScoreCaseP32x60R28,zqmScoreCaseP32x60R22,zqmScoreCaseP32x60R8,zqmScoreCaseP32x60R9,zqmScoreCaseP32x60R10,zqmScoreCaseP32x60R94,zqmScoreCaseP32x60R95,zqmScoreCaseP32x60R41,zqmScoreCaseP32x60R42,zqmScoreCaseP32x60R67,zqmScoreCaseP32x60R68,zqmScoreCaseP32x60R96,zqmScoreCaseP32x60R69,zqmScoreCaseP32x60R18] [118840758711024808743847552662263543837456,84677942588563393208905537364239723092,50505251665073586899717546516194232834,13851184242980704454728798868743741214,14212462655945994165194166717604384750,50505251665073586899717546516194232834,14212462655945994165194166717604384750,5489755480521813598871960065012642137,5602262662807084172298901387773435608,883427353763063504129457934720255124,200420697171555136244103382052370659,1768769288076137802380421748643297122,5957536162924888681737971592759543862,232523683417068159933476918552436,3137996667177968999216807632,732331420769752889080806286720,1950074719137448115241954936176,87100242343635079134066916292,25862383296998571878529714983424852092,31515102186919258326719916336101956622] rfl (by decide +kernel) ⟨b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,p1,c1,fresh,P32variationi0b268,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · apply le_of_not_gt; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,joint,cr,xr,sr,back] 24 223123445311613383386405908389047445691 [zqmScoreCaseP32x60R20,zqmScoreCaseP32x60R21,zqmScoreCaseP32x60R1,zqmScoreCaseP32x60R2,zqmScoreCaseP32x60R27,zqmScoreCaseP32x60R3,zqmScoreCaseP32x60R28,zqmScoreCaseP32x60R22,zqmScoreCaseP32x60R8,zqmScoreCaseP32x60R9,zqmScoreCaseP32x60R10,zqmScoreCaseP32x60R94,zqmScoreCaseP32x60R95,zqmScoreCaseP32x60R41,zqmScoreCaseP32x60R42,zqmScoreCaseP32x60R14,zqmScoreCaseP32x60R67,zqmScoreCaseP32x60R70,zqmScoreCaseP32x60R18] [611308587692289745140259361801253218,140368202794835973501905815074084,87380732421561788965668365160,67521918735310730701304102943270,914536204677828194135179404608,18744096999481698930958994771580,67521918735310730701304102943270,18744096999481698930958994771580,15517631041959399262109917916759,3208227483652193377520000,2462954208688522953194054663797,1019605573070844873871733744178,1449706550334272433152536300434,12881752749478867814931965583309,193784580160350678529539300,154864227541646415941564,174290746703465980,64164549673043867550400,39082109485569690001836919937272,35959587035015905338830026574916] rfl (by decide +kernel) ⟨b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,p1,p2,c1,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · apply lt_of_not_ge; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,joint,cr,xr,sr,back] 24 1329804631411197958670350952859 [zqmScoreCaseP32x60R20,zqmScoreCaseP32x60R0,zqmScoreCaseP32x60R1,zqmScoreCaseP32x60R2,zqmScoreCaseP32x60R27,zqmScoreCaseP32x60R3,zqmScoreCaseP32x60R4,zqmScoreCaseP32x60R28,zqmScoreCaseP32x60R22,zqmScoreCaseP32x60R8,zqmScoreCaseP32x60R9,zqmScoreCaseP32x60R10,zqmScoreCaseP32x60R94,zqmScoreCaseP32x60R95,zqmScoreCaseP32x60R41,zqmScoreCaseP32x60R42,zqmScoreCaseP32x60R15,zqmScoreCaseP32x60R71,zqmScoreCaseP32x60R17,zqmScoreCaseP32x60R18] [3725559965727940601466232430,722720353741008221008072,56153200967675394835036,437068526899248657474890,10732394989424644927864,115347896581802537092948,437068526899248657474890,5801382631988325323990,115347896581802537092948,100663712162879289504593,89422252866840200,15363761817791075887134,5976003002092974893319,9785567628328466365418,81093094001235660638893,1154360960353243468,908670663817308,1788445057336804,77071807491759485514704,-5801382631988325323990,235740068383463470735432] rfl (by decide +kernel) ⟨b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,p1,c0,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    ·rcases band.layer32 rfl with step710|step710|step710
     ·apply le_of_not_gt; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,joint,cr,xr,sr,back] 24 882108769230849530378573833353552011 [zqmScoreCaseP32x60R12,zqmScoreCaseP32x60R1,zqmScoreCaseP32x60R2,zqmScoreCaseP32x60R27,zqmScoreCaseP32x60R3,zqmScoreCaseP32x60R28,zqmScoreCaseP32x60R8,zqmScoreCaseP32x60R9,zqmScoreCaseP32x60R10,zqmScoreCaseP32x60R94,zqmScoreCaseP32x60R24,zqmScoreCaseP32x60R22,zqmScoreCaseP32x60R13,zqmScoreCaseP32x60R15,zqmScoreCaseP32x60R95,zqmScoreCaseP32x60R33,zqmScoreCaseP32x60R72,zqmScoreCaseP32x60R18] [711095256209095646682274768117316,689701402552974539784714346,176260203739284282072353819456,32636155998485024341849297996,32636155998485024341849297996,176260203739284282072353819456,32636155998485024341849297996,569763157092831357007162296316,6501847995138948982911808306,404385293664965513393278137,5636818734132036675944628562,81406508158553275328,35121155658647477082507614072,4093063406737293252,17052144196252566508,23882039378192732852317683289,256276305802278271209873264801,271908683077435926956308111096,105948850046370669663939938630] rfl (by decide +kernel) ⟨gate.short41b,b.p8,b.p9,b.p10,b.p11,b.p15,band.cap,band.cc,band.xx,fee,rpay71ScoreCaseP32x60x828p2r0,mn,p0,c0,cut,step710,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
     ·apply le_of_not_gt; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,cr,xr,sr,joint,back] 24 862905700680238853 [zqmScoreCaseP32x60R12,zqmScoreCaseP32x60R20,zqmScoreCaseP32x60R0,zqmScoreCaseP32x60R1,zqmScoreCaseP32x60R2,zqmScoreCaseP32x60R27,zqmScoreCaseP32x60R3,zqmScoreCaseP32x60R28,zqmScoreCaseP32x60R29,zqmScoreCaseP32x60R30,zqmScoreCaseP32x60R97,zqmScoreCaseP32x60R39,zqmScoreCaseP32x60R95,zqmScoreCaseP32x60R107,zqmScoreCaseP32x60R40,zqmScoreCaseP32x60R72,zqmScoreCaseP32x60R18] [2645951444355070,667909678,745634291088,234015749816,197040366600,63506335410,63506335410,197040366600,63506335410,1367931831,1174245576,6773747022,3444,23349045720,21450027564,399725990769,146816273980,123247287072] rfl (by decide +kernel) ⟨gate.short41b,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,band.cc,band.xx,fee,p2,cut,band.mn,step710,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
     ·apply le_of_not_gt; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,cr,xr,sr,joint,back] 24 4446604522328053794577601142140248903 [zqmScoreCaseP32x60R12,zqmScoreCaseP32x60R1,zqmScoreCaseP32x60R2,zqmScoreCaseP32x60R27,zqmScoreCaseP32x60R3,zqmScoreCaseP32x60R4,zqmScoreCaseP32x60R28,zqmScoreCaseP32x60R29,zqmScoreCaseP32x60R30,zqmScoreCaseP32x60R97,zqmScoreCaseP32x60R32,zqmScoreCaseP32x60R22,zqmScoreCaseP32x60R74,zqmScoreCaseP32x60R75,zqmScoreCaseP32x60R95,zqmScoreCaseP32x60R38,zqmScoreCaseP32x60R72,zqmScoreCaseP32x60R17,zqmScoreCaseP32x60R18] [12576439722050312048620784687514964,3448507012764872698923571730,881301018696421410361769097280,163180779992425121709246489980,163180779992425121709246489980,881301018696421410361769097280,1171148894958394433497685412,163180779992425121709246489980,32509239975694744914559041530,2021926468324827566966390685,28184093670660183379723142810,407032540792766376640,176191352740716582629286913066,20465317033686466260,85260720981262832540,119410196890963664261588416445,142440789273207839251790574079,1359543415387179634781540555480,-1171148894958394433497685412,529744250231853348319699693150] rfl (by decide +kernel) ⟨gate.short41b,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,band.cc,band.xx,fee,rpay71ScoreCaseP32x60x828p2r0,mn,p0,c0,cut,step710,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · apply le_of_not_gt; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,0,0,joint,cr,xr,sr,back] 24 222079920992756259294258799612519684033 [zqmScoreCaseP32x60R20,zqmScoreCaseP32x60R21,zqmScoreCaseP32x60R1,zqmScoreCaseP32x60R2,zqmScoreCaseP32x60R3,zqmScoreCaseP32x60R6,zqmScoreCaseP32x60R22,zqmScoreCaseP32x60R8,zqmScoreCaseP32x60R9,zqmScoreCaseP32x60R10,zqmScoreCaseP32x60R94,zqmScoreCaseP32x60R95,zqmScoreCaseP32x60R41,zqmScoreCaseP32x60R42,zqmScoreCaseP32x60R14,zqmScoreCaseP32x60R67,zqmScoreCaseP32x60R78,zqmScoreCaseP32x60R18] [1006169066465813234182871978601551302,139797301136792492182507068169880,903041496641991776399873534896,15387532227690830625458402175326,10932694774416011137753059203322,15387532227690830625458402175326,5454666473497384389471388948902,18618744224691001616653195569053,2880665180155982170860800,572150306234361148179171988819,276331593444409396734728130290,831366511470979144273795942414,8554791786879079214222765782653,149422921719628666896667744,27392391355412224842844,252545876943493024172580,57613303603119643417216,4885263685696211250229614992159,16771148502038293177803242635972] rfl (by decide +kernel) ⟨b.n0,b.n1,b.p8,b.p9,b.p11,b.p17,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,p1,p2,c1,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · apply le_of_not_gt; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,0,x 13,joint,cr,xr,sr,back] 24 4281634758346536411576199046503901 [zqmScoreCaseP32x60R46,zqmScoreCaseP32x60R20,zqmScoreCaseP32x60R0,zqmScoreCaseP32x60R3,zqmScoreCaseP32x60R76,zqmScoreCaseP32x60R5,zqmScoreCaseP32x60R6,zqmScoreCaseP32x60R108,zqmScoreCaseP32x60R22,zqmScoreCaseP32x60R8,zqmScoreCaseP32x60R9,zqmScoreCaseP32x60R10,zqmScoreCaseP32x60R94,zqmScoreCaseP32x60R95,zqmScoreCaseP32x60R12,zqmScoreCaseP32x60R80,zqmScoreCaseP32x60R14,zqmScoreCaseP32x60R15,zqmScoreCaseP32x60R81,zqmScoreCaseP32x60R17,zqmScoreCaseP32x60R18] [20991410351400375169961860595348,23137676557771277056915556,2646155613416127844281069500,1952016058294507086763832972,443302588070300389791118860,384195576327593671152303012,-472856093941653749110526784,111798194171831355015139328,29553505871353359319407924,344064605538748873226169417,32141343765104237800,6917709450125703434839844,5592399446997416615534441,32795905516206948128423158,81107458675428122957366896,2272410076316307094821466,270555976540549784924,16324395351473673416,642826875302084756,631908230711156302907728512,-384195576327593671152303012,597096825341941771423249748] rfl (by decide +kernel) ⟨b.hz,b.n0,b.n3,b.p11,b.p13,b.p16,b.p17,b.r1,mn,band.cap,band.cc,band.xx,fee,cut,gate.short41b,gate.cross15,p2,c0,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · rcases band.layer32 rfl with short|tall|step
      · rcases rangeJoin32x70 band with u70a|⟨u70a,u70b,u70c⟩|u70a|⟨u70a,u70b⟩
        ·apply lt_of_not_ge; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,joint,cr,xr,sr,back] 24 35761805822217536979 [zqmScoreCaseP32x60R19,zqmScoreCaseP32x60R20,zqmScoreCaseP32x60R21,zqmScoreCaseP32x60R1,zqmScoreCaseP32x60R2,zqmScoreCaseP32x60R27,zqmScoreCaseP32x60R3,zqmScoreCaseP32x60R28,zqmScoreCaseP32x60R8,zqmScoreCaseP32x60R9,zqmScoreCaseP32x60R10,zqmScoreCaseP32x60R94,zqmScoreCaseP32x60R22,zqmScoreCaseP32x60R95,zqmScoreCaseP32x60R23,zqmScoreCaseP32x60R24,zqmScoreCaseP32x60R82,zqmScoreCaseP32x60R18] [28268074827431476,28080155776,24281665488004,12971175615760,10028759215418,4011318672582,4011318672582,10028759215418,4011318672582,15700668091284,178730131074,11078389575,154568425440,1483751397911,1174614429221,10701679949018,2244,2077930752224,2905395150768] rfl (by decide +kernel) ⟨gate.short63,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.cap,band.cc,band.xx,fee,mn,cut,u70a,rpay71ScoreCaseP32x60x828p2r0,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
        ·apply lt_of_not_ge; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,cr,xr,sr,joint,back] 24 35649882451361620403 [zqmScoreCaseP32x60R26,zqmScoreCaseP32x60R20,zqmScoreCaseP32x60R21,zqmScoreCaseP32x60R1,zqmScoreCaseP32x60R2,zqmScoreCaseP32x60R27,zqmScoreCaseP32x60R3,zqmScoreCaseP32x60R28,zqmScoreCaseP32x60R29,zqmScoreCaseP32x60R30,zqmScoreCaseP32x60R97,zqmScoreCaseP32x60R32,zqmScoreCaseP32x60R22,zqmScoreCaseP32x60R95,zqmScoreCaseP32x60R33,zqmScoreCaseP32x60R34,zqmScoreCaseP32x60R82,zqmScoreCaseP32x60R18] [7531512916645900,28080155776,24494703088700,13536386329200,10060046109350,3980031778650,3980031778650,10060046109350,3980031778650,183190419550,11354855625,158425748000,2300,1498880544825,1182028928075,6792334145275,4023121280075,2042192352800,2977900555600] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.cc,band.xx,fee,rpay71ScoreCaseP32x60x828p2r0,mn,cut,short,u70c,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
        · linarith only[u70a,short]
        · apply lt_of_not_ge; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,cr,xr,sr,joint,back] 24 35740463831606765043 [zqmScoreCaseP32x60R26,zqmScoreCaseP32x60R20,zqmScoreCaseP32x60R21,zqmScoreCaseP32x60R1,zqmScoreCaseP32x60R2,zqmScoreCaseP32x60R27,zqmScoreCaseP32x60R3,zqmScoreCaseP32x60R28,zqmScoreCaseP32x60R29,zqmScoreCaseP32x60R30,zqmScoreCaseP32x60R97,zqmScoreCaseP32x60R32,zqmScoreCaseP32x60R22,zqmScoreCaseP32x60R95,zqmScoreCaseP32x60R33,zqmScoreCaseP32x60R38,zqmScoreCaseP32x60R82,zqmScoreCaseP32x60R18] [30189731966028300,28080155776,24494703088700,13536386329200,10060046109350,3980031778650,3980031778650,10060046109350,3980031778650,183190419550,11354855625,158425748000,2300,1498880544825,1182028928075,3573837121215,804624256015,2042192352800,2977900555600] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.cc,band.xx,fee,rpay71ScoreCaseP32x60x828p2r0,mn,cut,short,u70b,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      · apply lt_of_not_ge; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,cr,xr,sr,joint,back] 24 471598445517960467 [zqmScoreCaseP32x60R20,zqmScoreCaseP32x60R21,zqmScoreCaseP32x60R1,zqmScoreCaseP32x60R2,zqmScoreCaseP32x60R27,zqmScoreCaseP32x60R3,zqmScoreCaseP32x60R28,zqmScoreCaseP32x60R22,zqmScoreCaseP32x60R29,zqmScoreCaseP32x60R30,zqmScoreCaseP32x60R97,zqmScoreCaseP32x60R95,zqmScoreCaseP32x60R12,zqmScoreCaseP32x60R39,zqmScoreCaseP32x60R40,zqmScoreCaseP32x60R82,zqmScoreCaseP32x60R18] [685930682770100,522370666496,82294430908,125907053750,59020829250,59020829250,125907053750,59020829250,13117950015,413080460,354592160,2045498520,13691404975,369855766,1040,74222907115,26562359100,37217531520] rfl (by decide +kernel) ⟨b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,mn,band.cc,band.xx,fee,cut,gate.short41b,p2,tall,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      · apply lt_of_not_ge; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,cr,xr,sr,joint,back] 24 744219901905425065740874109 [zqmScoreCaseP32x60R26,zqmScoreCaseP32x60R20,zqmScoreCaseP32x60R21,zqmScoreCaseP32x60R1,zqmScoreCaseP32x60R2,zqmScoreCaseP32x60R27,zqmScoreCaseP32x60R3,zqmScoreCaseP32x60R28,zqmScoreCaseP32x60R29,zqmScoreCaseP32x60R30,zqmScoreCaseP32x60R97,zqmScoreCaseP32x60R22,zqmScoreCaseP32x60R39,zqmScoreCaseP32x60R95,zqmScoreCaseP32x60R36,zqmScoreCaseP32x60R38,zqmScoreCaseP32x60R82,zqmScoreCaseP32x60R18] [238683619097825414361900,588849708422485629,879876585608399426950,3822972483653129775,201992537132910582000,92432317078332232500,92432317078332232500,201992537132910582000,92432317078332232500,1884363661124524550,450447154068975050,3371747222997636600,20688977729813525200,97042380200,21700034200184267750,3220700931000,10357480144100999700,42825081099599173000,59455317641353154100] rfl (by decide +kernel) ⟨gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.cc,band.xx,fee,mn,p2,cut,P32variationi0b268,step,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · left
      apply le_of_not_gt; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,0,0,joint,cr,xr,sr,back] 24 214822490507614424569987689090928085449 [zqmScoreCaseP32x60R20,zqmScoreCaseP32x60R21,zqmScoreCaseP32x60R1,zqmScoreCaseP32x60R2,zqmScoreCaseP32x60R3,zqmScoreCaseP32x60R6,zqmScoreCaseP32x60R22,zqmScoreCaseP32x60R8,zqmScoreCaseP32x60R9,zqmScoreCaseP32x60R10,zqmScoreCaseP32x60R94,zqmScoreCaseP32x60R95,zqmScoreCaseP32x60R41,zqmScoreCaseP32x60R42,zqmScoreCaseP32x60R14,zqmScoreCaseP32x60R67,zqmScoreCaseP32x60R93,zqmScoreCaseP32x60R18] [98990255823083893648983163402601479,139797301136792492182507068169880,903041496641991776399873534896,15387532227690830625458402175326,10932694774416011137753059203322,15387532227690830625458402175326,5454666473497384389471388948902,18618744224691001616653195569053,2880665180155982170860800,572150306234361148179171988819,276331593444409396734728130290,831366511470979144273795942414,8554791786879079214222765782653,149422921719628666896667744,27392391355412224842844,252545876943493024172580,57613303603119643417216,4885263685696211250229614992159,16771148502038293177803242635972] rfl (by decide +kernel) ⟨b.n0,b.n1,b.p8,b.p9,b.p11,b.p17,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,p1,p2,c1,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
