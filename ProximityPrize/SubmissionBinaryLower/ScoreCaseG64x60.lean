import ProximityPrize.SubmissionBinaryLower.SB73G64x902n0tr
import ProximityPrize.SubmissionBinaryLower.BranchA32Cert0x66
import ProximityPrize.SubmissionBinaryLower.ScoreBands69
import ProximityPrize.SubmissionBinaryLower.StationaryG64Bound64
import ProximityPrize.SubmissionBinaryLower.Strong53
import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.RationalRows
set_option Elab.async false

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
private def zqmScoreCaseG64x60R0 : FQ.R := .le (.k 0) (.v 2)
private def zqmScoreCaseG64x60R1 : FQ.R := .le (.v 11) (.v 13)
private def zqmScoreCaseG64x60R2 : FQ.R := .le (.add (.v 17) (.k 2)) (.v 13)
private def zqmScoreCaseG64x60R3 : FQ.R := .le (.add (.add (.v 10) (.v 14)) (.k 5)) (.mul 2 (.v 13))
private def zqmScoreCaseG64x60R4 : FQ.R := .le (.add (.add (.mul 2 (.v 7)) (.v 3)) (.k 1)) (.add (.v 11) (.v 17))
private def zqmScoreCaseG64x60R5 : FQ.R := .eq (.v 15) (.add (.sub (.add (.add (.mul 2 (.v 3)) (.mul 2 (.v 16))) (.v 7)) (.v 9)) (.mul 2 (.v 6)))
private def zqmScoreCaseG64x60R6 : FQ.R := .le (.add (.add (.add (.v 11) (.sub (.v 3) (.mul 2 (.v 4)))) (.mul 4 (.sub (.add (.v 10) (.v 6)) (.add (.k 524288) (.v 5))))) (.k 2097176)) (.mul 9 (.v 13))
private def zqmScoreCaseG64x60R7 : FQ.R := .le (.add (.add (.k 52) (.mul 8 (.v 15))) (.mul 16 (.v 7))) (.add (.add (.add (.mul 17 (.v 13)) (.mul 7 (.v 11))) (.mul 4 (.v 14))) (.mul 16 (.v 16)))
private def zqmScoreCaseG64x60R8 : FQ.R := .le (.add (.mul 1000 (.v 13)) (.mul 1278 (.add (.mul 2 (.v 0)) (.v 1)))) (.add (.k 315050000) (.mul 1210 (.v 2)))
private def zqmScoreCaseG64x60R9 : FQ.R := .le (.v 19) (.sub (.v 3) (.mul 2 (.v 4)))
private def zqmScoreCaseG64x60R10 : FQ.R := .le (.mul 4 (.v 20)) (.add (.mul 4 (.v 5)) (.sub (.v 3) (.mul 2 (.v 4))))
private def zqmScoreCaseG64x60R11 : FQ.R := .le (.mul 4 (.v 21)) (.add (.mul 8 (.v 5)) (.sub (.v 3) (.mul 2 (.v 4))))
private def zqmScoreCaseG64x60R12 : FQ.R := .le (.mul 4 (.v 22)) (.add (.mul 21 (.add (.mul 8 (.v 5)) (.sub (.sub (.v 3) (.mul 2 (.v 4))) (.mul 4 (.v 5))))) (.mul 12 (.k 0)))
private def zqmScoreCaseG64x60R13 : FQ.R := .le (.add (.mul 4 (.v 5)) (.k 128)) (.sub (.v 3) (.mul 2 (.v 4)))
private def zqmScoreCaseG64x60R14 : FQ.R := .le (.k 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 313270656 (.sub (.add (.v 0) (.v 1)) (.v 1))) (.mul 195836407 (.v 1))) (.mul (-445689955) (.v 2))) (.mul 94608616 (.sub (.sub (.v 8) (.mul 2 (.k 0))) (.k 0)))) (.mul 128457651 (.sub (.sub (.sub (.sub (.add (.v 7) (.v 3)) (.v 4)) (.k 0)) (.k 0)) (.k 0)))) (.mul (-223066227) (.sub (.v 3) (.mul 2 (.v 4))))) (.mul (-62026632) (.sub (.add (.sub (.add (.k 524288) (.v 5)) (.v 6)) (.k 0)) (.k 0)))) (.mul 0 (.sub (.sub (.v 11) (.v 12)) (.mul 0 (.k 0))))) (.mul 3773191 (.v 20))) (.mul 0 (.v 19))) (.mul 0 (.v 23))) (.mul 5000000000 (.mul 2 (.k 0)))) (.mul (-62549610) (.add (.k 524288) (.v 5)))) (.mul 20 (.v 5))) (.mul 5932836 (.k (-64)))) (.mul 234907 (.v 21))) (.mul 4312376 (.v 22)))
private def zqmScoreCaseG64x60R15 : FQ.R := .le (.k 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 10000450 (.sub (.add (.v 0) (.v 1)) (.v 1))) (.mul 350 (.v 1))) (.mul (-9408920) (.v 2))) (.mul 3667621 (.sub (.sub (.v 8) (.mul 2 (.k 0))) (.k 0)))) (.mul 4108979 (.sub (.sub (.sub (.sub (.add (.v 7) (.v 3)) (.v 4)) (.k 0)) (.k 0)) (.k 0)))) (.mul (-2694100) (.sub (.v 3) (.mul 2 (.v 4))))) (.mul (-2220490) (.sub (.add (.sub (.add (.k 524288) (.v 5)) (.v 6)) (.k 0)) (.k 0)))) (.mul 0 (.sub (.sub (.v 11) (.v 12)) (.mul 0 (.k 0))))) (.mul 128771 (.v 20))) (.mul 50 (.v 19))) (.mul 0 (.v 23))) (.mul 5000000000 (.mul 2 (.k 0)))) (.mul (-2114282) (.add (.k 524288) (.v 5)))) (.mul 20 (.v 5))) (.mul 167500 (.k (-64)))) (.mul 14751 (.v 21))) (.mul 156964 (.v 22)))
private def zqmScoreCaseG64x60R16 : FQ.R := .le (.k 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 11400971 (.sub (.add (.v 0) (.v 1)) (.v 1))) (.mul 2506679 (.v 1))) (.mul (-30632811) (.v 2))) (.mul 6922424 (.sub (.sub (.v 8) (.mul 2 (.k 0))) (.k 0)))) (.mul 8394582 (.sub (.sub (.sub (.sub (.add (.v 7) (.v 3)) (.v 4)) (.k 0)) (.k 0)) (.k 0)))) (.mul (-15316406) (.sub (.v 3) (.mul 2 (.v 4))))) (.mul (-4478297) (.sub (.add (.sub (.add (.k 524288) (.v 5)) (.v 6)) (.k 0)) (.k 0)))) (.mul 0 (.sub (.sub (.v 11) (.v 12)) (.mul 0 (.k 0))))) (.mul 391555 (.v 20))) (.mul 17865810 (.v 19))) (.mul 0 (.v 23))) (.mul 5000000000 (.mul 2 (.k 0)))) (.mul (-4189957) (.add (.k 524288) (.v 5)))) (.mul 20 (.v 5))) (.mul 347967 (.k (-64)))) (.mul 0 (.v 21))) (.mul 310904 (.v 22)))
private def zqmScoreCaseG64x60R17 : FQ.R := .lt (.k 19000) (.add (.v 0) (.v 1))
private def zqmScoreCaseG64x60R18 : FQ.R := .eq (.mulr (.v 5) 2) (.sub (.v 9) (.v 4))
private def zqmScoreCaseG64x60R19 : FQ.R := .eq (.mulr (.v 8) 2) (.v 10)
private def zqmScoreCaseG64x60R20 : FQ.R := .le (.k 0) (.v 0)
private def zqmScoreCaseG64x60R21 : FQ.R := .le (.k 0) (.v 14)
private def zqmScoreCaseG64x60R22 : FQ.R := .le (.add (.mul 1000 (.v 13)) (.mul 1266 (.add (.mul 2 (.v 0)) (.v 1)))) (.add (.k 315435000) (.mul 1186 (.v 2)))
private def zqmScoreCaseG64x60R23 : FQ.R := .le (.mul 4 (.v 21)) (.add (.mul 21 (.add (.mul 8 (.v 5)) (.sub (.sub (.v 3) (.mul 2 (.v 4))) (.mul 4 (.v 5))))) (.mul 12 (.k 0)))
private def zqmScoreCaseG64x60R24 : FQ.R := .le (.k 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 11400971 (.sub (.add (.v 0) (.v 1)) (.v 1))) (.mul 2506679 (.v 1))) (.mul (-30632811) (.v 2))) (.mul 6922424 (.sub (.sub (.v 8) (.mul 2 (.k 0))) (.k 0)))) (.mul 8394582 (.sub (.sub (.sub (.sub (.add (.v 7) (.v 3)) (.v 4)) (.k 0)) (.k 0)) (.k 0)))) (.mul (-15316406) (.sub (.v 3) (.mul 2 (.v 4))))) (.mul (-4478297) (.sub (.add (.sub (.add (.k 524288) (.v 5)) (.v 6)) (.k 0)) (.k 0)))) (.mul 0 (.sub (.sub (.v 11) (.v 12)) (.mul 0 (.k 0))))) (.mul 391555 (.v 20))) (.mul 17865810 (.v 19))) (.mul 0 (.v 22))) (.mul 5000000000 (.mul 2 (.k 0)))) (.mul (-4189957) (.add (.k 524288) (.v 5)))) (.mul 20 (.v 5))) (.mul 347967 (.k (-64)))) (.mul 0 (.v 23))) (.mul 310904 (.v 21)))
private def zqmScoreCaseG64x60R25 : FQ.R := .le (.k 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 8757433 (.sub (.add (.v 0) (.v 1)) (.v 1))) (.mul 15626886 (.v 1))) (.mul (-24569925) (.v 2))) (.mul 5229199 (.sub (.sub (.v 8) (.mul 2 (.k 0))) (.k 0)))) (.mul 7056364 (.sub (.sub (.sub (.sub (.add (.v 7) (.v 3)) (.v 4)) (.k 0)) (.k 0)) (.k 0)))) (.mul (-12284962) (.sub (.v 3) (.mul 2 (.v 4))))) (.mul (-3527985) (.sub (.add (.sub (.add (.k 524288) (.v 5)) (.v 6)) (.k 0)) (.k 0)))) (.mul 0 (.sub (.sub (.v 11) (.v 12)) (.mul 0 (.k 0))))) (.mul 412951 (.v 20))) (.mul 14078670 (.v 19))) (.mul 0 (.v 22))) (.mul 5000000000 (.mul 2 (.k 0)))) (.mul (-3516629) (.add (.k 524288) (.v 5)))) (.mul 20 (.v 5))) (.mul 328781 (.k (-64)))) (.mul 0 (.v 23))) (.mul 244617 (.v 21)))
private def zqmScoreCaseG64x60R26 : FQ.R := .le (.sub (.v 3) (.mul 2 (.v 4))) (.k 2304)
private def zqmScoreCaseG64x60R27 : FQ.R := .lt (.k 20400) (.v 2)
private def zqmScoreCaseG64x60R28 : FQ.R := .le (.k 0) (.v 1)
private def zqmScoreCaseG64x60R29 : FQ.R := .le (.mul 4 (.v 19)) (.add (.mul 4 (.v 5)) (.sub (.v 3) (.mul 2 (.v 4))))
private def zqmScoreCaseG64x60R30 : FQ.R := .le (.mul 4 (.v 20)) (.add (.mul 8 (.v 5)) (.sub (.v 3) (.mul 2 (.v 4))))
private def zqmScoreCaseG64x60R31 : FQ.R := .le (.k 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 313270656 (.sub (.add (.v 0) (.v 1)) (.v 1))) (.mul 195836407 (.v 1))) (.mul (-445689955) (.v 2))) (.mul 94608616 (.sub (.sub (.v 8) (.mul 2 (.k 0))) (.k 0)))) (.mul 128457651 (.sub (.sub (.sub (.sub (.add (.v 7) (.v 3)) (.v 4)) (.k 0)) (.k 0)) (.k 0)))) (.mul (-223066227) (.sub (.v 3) (.mul 2 (.v 4))))) (.mul (-62026632) (.sub (.add (.sub (.add (.k 524288) (.v 5)) (.v 6)) (.k 0)) (.k 0)))) (.mul 0 (.sub (.sub (.v 11) (.v 12)) (.mul 0 (.k 0))))) (.mul 3773191 (.v 19))) (.mul 0 (.v 22))) (.mul 0 (.v 23))) (.mul 5000000000 (.mul 2 (.k 0)))) (.mul (-62549610) (.add (.k 524288) (.v 5)))) (.mul 20 (.v 5))) (.mul 5932836 (.k (-64)))) (.mul 234907 (.v 20))) (.mul 4312376 (.v 21)))
private def zqmScoreCaseG64x60R32 : FQ.R := .le (.k 32768) (.sub (.v 3) (.mul 2 (.v 4)))
private def zqmScoreCaseG64x60R33 : FQ.R := .le (.k 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 8757433 (.sub (.add (.v 0) (.v 1)) (.v 1))) (.mul 15626886 (.v 1))) (.mul (-24569925) (.v 2))) (.mul 5229199 (.sub (.sub (.v 8) (.mul 2 (.k 0))) (.k 0)))) (.mul 7056364 (.sub (.sub (.sub (.sub (.add (.v 7) (.v 3)) (.v 4)) (.k 0)) (.k 0)) (.k 0)))) (.mul (-12284962) (.sub (.v 3) (.mul 2 (.v 4))))) (.mul (-3527985) (.sub (.add (.sub (.add (.k 524288) (.v 5)) (.v 6)) (.k 0)) (.k 0)))) (.mul 0 (.sub (.sub (.v 11) (.v 12)) (.mul 0 (.k 0))))) (.mul 412951 (.v 19))) (.mul 14078670 (.v 22))) (.mul 0 (.v 23))) (.mul 5000000000 (.mul 2 (.k 0)))) (.mul (-3516629) (.add (.k 524288) (.v 5)))) (.mul 20 (.v 5))) (.mul 328781 (.k (-64)))) (.mul 0 (.v 20))) (.mul 244617 (.v 21)))
private def zqmScoreCaseG64x60R34 : FQ.R := .le (.mul 20 (.v 22)) (.mul 11 (.sub (.v 3) (.mul 2 (.v 4))))
private def zqmScoreCaseG64x60R35 : FQ.R := .lt (.sub (.sub (.add (.add (.mul 1000000 (.v 13)) (.mul 2244772 (.v 0))) (.mul 1122289 (.v 1))) (.mul 1101832 (.v 2))) (.mul 109671 (.v 12))) (.k 281528000000)
private def zqmScoreCaseG64x60R36 : FQ.R := .le (.k 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1032020498 (.sub (.add (.v 0) (.v 1)) (.v 1))) (.mul 780518103 (.v 1))) (.mul (-943063343) (.v 2))) (.mul 240108907 (.sub (.sub (.v 8) (.mul 2 (.k 0))) (.k 0)))) (.mul 545087536 (.sub (.sub (.sub (.sub (.add (.v 7) (.v 3)) (.v 4)) (.k 0)) (.k 0)) (.k 0)))) (.mul (-271794316) (.sub (.v 3) (.mul 2 (.v 4))))) (.mul (-264720081) (.sub (.add (.sub (.add (.k 524288) (.v 5)) (.v 6)) (.k 0)) (.k 0)))) (.mul (-137844468) (.sub (.sub (.v 11) (.v 12)) (.mul 1 (.k 0))))) (.mul 17637834 (.v 20))) (.mul 0 (.v 19))) (.mul 0 (.v 23))) (.mul 5000000000 (.mul 2 (.k 0)))) (.mul (-171887762) (.add (.k 524288) (.v 5)))) (.mul 20 (.v 5))) (.mul 21392695 (.k (-64)))) (.mul 407122 (.v 21))) (.mul 9455071 (.v 22)))
private def zqmScoreCaseG64x60R37 : FQ.R := .lt (.v 12) (.k 195350)
private def zqmScoreCaseG64x60R38 : FQ.R := .lt (.k 23300) (.add (.add (.v 0) (.v 1)) (.v 2))
private def zqmScoreCaseG64x60R39 : FQ.R := .le (.mul 4 (.v 20)) (.add (.mul 21 (.add (.mul 8 (.v 5)) (.sub (.sub (.v 3) (.mul 2 (.v 4))) (.mul 4 (.v 5))))) (.mul 12 (.k 0)))
private def zqmScoreCaseG64x60R40 : FQ.R := .le (.k 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 11400971 (.sub (.add (.v 0) (.v 1)) (.v 1))) (.mul 2506679 (.v 1))) (.mul (-30632811) (.v 2))) (.mul 6922424 (.sub (.sub (.v 8) (.mul 2 (.k 0))) (.k 0)))) (.mul 8394582 (.sub (.sub (.sub (.sub (.add (.v 7) (.v 3)) (.v 4)) (.k 0)) (.k 0)) (.k 0)))) (.mul (-15316406) (.sub (.v 3) (.mul 2 (.v 4))))) (.mul (-4478297) (.sub (.add (.sub (.add (.k 524288) (.v 5)) (.v 6)) (.k 0)) (.k 0)))) (.mul 0 (.sub (.sub (.v 11) (.v 12)) (.mul 0 (.k 0))))) (.mul 391555 (.v 19))) (.mul 17865810 (.v 21))) (.mul 0 (.v 22))) (.mul 5000000000 (.mul 2 (.k 0)))) (.mul (-4189957) (.add (.k 524288) (.v 5)))) (.mul 20 (.v 5))) (.mul 347967 (.k (-64)))) (.mul 0 (.v 23))) (.mul 310904 (.v 20)))
private def zqmScoreCaseG64x60R41 : FQ.R := .le (.k 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 8757433 (.sub (.add (.v 0) (.v 1)) (.v 1))) (.mul 15626886 (.v 1))) (.mul (-24569925) (.v 2))) (.mul 5229199 (.sub (.sub (.v 8) (.mul 2 (.k 0))) (.k 0)))) (.mul 7056364 (.sub (.sub (.sub (.sub (.add (.v 7) (.v 3)) (.v 4)) (.k 0)) (.k 0)) (.k 0)))) (.mul (-12284962) (.sub (.v 3) (.mul 2 (.v 4))))) (.mul (-3527985) (.sub (.add (.sub (.add (.k 524288) (.v 5)) (.v 6)) (.k 0)) (.k 0)))) (.mul 0 (.sub (.sub (.v 11) (.v 12)) (.mul 0 (.k 0))))) (.mul 412951 (.v 19))) (.mul 14078670 (.v 21))) (.mul 0 (.v 22))) (.mul 5000000000 (.mul 2 (.k 0)))) (.mul (-3516629) (.add (.k 524288) (.v 5)))) (.mul 20 (.v 5))) (.mul 328781 (.k (-64)))) (.mul 0 (.v 23))) (.mul 244617 (.v 20)))
private def zqmScoreCaseG64x60R42 : FQ.R := .le (.k 2432) (.sub (.v 3) (.mul 2 (.v 4)))
private def zqmScoreCaseG64x60R43 : FQ.R := .le (.mul 256 (.v 21)) (.add (.k 9258) (.mul 132 (.sub (.v 3) (.mul 2 (.v 4)))))
private def zqmScoreCaseG64x60R44 : FQ.R := .le (.k 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 31351801 (.sub (.add (.v 0) (.v 1)) (.v 1))) (.mul 15676026 (.v 1))) (.mul (-24569925) (.v 2))) (.mul 5207325 (.sub (.sub (.v 8) (.mul 2 (.k 0))) (.k 0)))) (.mul 7078238 (.sub (.sub (.sub (.sub (.add (.v 7) (.v 3)) (.v 4)) (.k 0)) (.k 0)) (.k 0)))) (.mul (-4487915) (.sub (.v 3) (.mul 2 (.v 4))))) (.mul (-3465380) (.sub (.add (.sub (.add (.k 524288) (.v 5)) (.v 6)) (.k 0)) (.k 0)))) (.mul 0 (.sub (.sub (.v 11) (.v 12)) (.mul 0 (.k 0))))) (.mul 266636 (.v 20))) (.mul 50 (.v 19))) (.mul 0 (.v 23))) (.mul 5000000000 (.mul 2 (.k 0)))) (.mul (-3502015) (.add (.k 524288) (.v 5)))) (.mul 20 (.v 5))) (.mul 327461 (.k (-64)))) (.mul 0 (.v 21))) (.mul 243580 (.v 22)))
private def zqmScoreCaseG64x60R45 : FQ.R := .le (.k 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 246214661 (.sub (.add (.v 0) (.v 1)) (.v 1))) (.mul 109817879 (.v 1))) (.mul (-415363707) (.v 2))) (.mul 89907591 (.sub (.sub (.v 8) (.mul 2 (.k 0))) (.k 0)))) (.mul 117774312 (.sub (.sub (.sub (.sub (.add (.v 7) (.v 3)) (.v 4)) (.k 0)) (.k 0)) (.k 0)))) (.mul (-74978513) (.sub (.v 3) (.mul 2 (.v 4))))) (.mul (-58835977) (.sub (.add (.sub (.add (.k 524288) (.v 5)) (.v 6)) (.k 0)) (.k 0)))) (.mul 0 (.sub (.sub (.v 11) (.v 12)) (.mul 0 (.k 0))))) (.mul 4202724 (.v 20))) (.mul 0 (.v 19))) (.mul 0 (.v 23))) (.mul 5000000000 (.mul 2 (.k 0)))) (.mul (-58425858) (.add (.k 524288) (.v 5)))) (.mul 20 (.v 5))) (.mul 5303352 (.k (-64)))) (.mul 39673 (.v 21))) (.mul 4121495 (.v 22)))
private def zqmScoreCaseG64x60R46 : FQ.R := .lt (.add (.k 1048577) (.v 12)) (.add (.mul 4 (.v 13)) (.mul 5 (.add (.v 0) (.v 1))))
private def zqmScoreCaseG64x60R47 : FQ.R := .le (.k 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 35266273 (.sub (.add (.v 0) (.v 1)) (.v 1))) (.mul 2633261 (.v 1))) (.mul (-30632811) (.v 2))) (.mul 6883357 (.sub (.sub (.v 8) (.mul 2 (.k 0))) (.k 0)))) (.mul 8433648 (.sub (.sub (.sub (.sub (.add (.v 7) (.v 3)) (.v 4)) (.k 0)) (.k 0)) (.k 0)))) (.mul (-5457365) (.sub (.v 3) (.mul 2 (.v 4))))) (.mul (-4396366) (.sub (.add (.sub (.add (.k 524288) (.v 5)) (.v 6)) (.k 0)) (.k 0)))) (.mul 0 (.sub (.sub (.v 11) (.v 12)) (.mul 0 (.k 0))))) (.mul 270375 (.v 20))) (.mul 50 (.v 19))) (.mul 0 (.v 23))) (.mul 5000000000 (.mul 2 (.k 0)))) (.mul (-4176762) (.add (.k 524288) (.v 5)))) (.mul 20 (.v 5))) (.mul 348011 (.k (-64)))) (.mul 0 (.v 21))) (.mul 309419 (.v 22)))
private def zqmScoreCaseG64x60R48 : FQ.R := .lt (.add (.k 106850) (.v 12)) (.add (.v 13) (.add (.v 0) (.v 1)))
private def zqmScoreCaseG64x60R49 : FQ.R := .le (.add (.mul 3 (.v 12)) (.k 32500)) (.add (.mul 2 (.v 13)) (.mul 4 (.add (.v 0) (.v 1))))
private def zqmScoreCaseG64x60R50 : FQ.R := .le (.v 4) (.v 9)
private def zqmScoreCaseG64x60R51 : FQ.R := .le (.mul 2 (.v 21)) (.add (.sub (.v 3) (.mul 2 (.v 4))) (.k 8))
private def zqmScoreCaseG64x60R52 : FQ.R := .lt (.k 343800) (.add (.v 13) (.mul 3 (.add (.v 0) (.v 1))))
private def zqmScoreCaseG64x60R53 : FQ.R := .le (.k 768) (.sub (.v 3) (.mul 2 (.v 4)))
private def zqmScoreCaseG64x60R54 : FQ.R := .le (.mul 256 (.v 21)) (.add (.k 8768) (.mul 129 (.sub (.v 3) (.mul 2 (.v 4)))))
private def zqmScoreCaseG64x60R55 : FQ.R := .le (.k 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 11400971 (.sub (.add (.v 0) (.v 1)) (.v 1))) (.mul 2506679 (.v 1))) (.mul (-30632811) (.v 2))) (.mul 6922424 (.sub (.sub (.v 8) (.mul 2 (.k 0))) (.k 0)))) (.mul 8394582 (.sub (.sub (.sub (.sub (.add (.v 7) (.v 3)) (.v 4)) (.k 0)) (.k 0)) (.k 0)))) (.mul (-15316406) (.sub (.v 3) (.mul 2 (.v 4))))) (.mul (-4478297) (.sub (.add (.sub (.add (.k 524288) (.v 5)) (.v 6)) (.k 0)) (.k 0)))) (.mul 0 (.sub (.sub (.v 11) (.v 12)) (.mul 0 (.k 0))))) (.mul 391555 (.v 19))) (.mul 17865810 (.v 22))) (.mul 0 (.v 23))) (.mul 5000000000 (.mul 2 (.k 0)))) (.mul (-4189957) (.add (.k 524288) (.v 5)))) (.mul 20 (.v 5))) (.mul 347967 (.k (-64)))) (.mul 0 (.v 20))) (.mul 310904 (.v 21)))
private def zqmScoreCaseG64x60R56 : FQ.R := .eq (.v 18) (.add (.v 3) (.mul 2 (.v 16)))
private def zqmScoreCaseG64x60R57 : FQ.R := .le (.add (.add (.add (.add (.add (.add (.k 108) (.mul 2 (.v 11))) (.mul 8 (.v 10))) (.mul 14 (.v 15))) (.mul 4 (.v 6))) (.mul 7 (.v 7))) (.mul 7 (.v 9))) (.add (.mul 39 (.v 13)) (.mul 14 (.v 18)))
private def zqmScoreCaseG64x60R58 : FQ.R := .lt (.add (.k 4380000) (.mul 8 (.v 2))) (.add (.add (.add (.add (.mul 4 (.sub (.v 11) (.v 12))) (.mul 6 (.sub (.v 3) (.mul 2 (.v 4))))) (.mul 8 (.v 6))) (.mul 8 (.add (.v 0) (.v 1)))) (.mul 12 (.add (.add (.v 13) (.v 0)) (.v 1))))
private def zqmScoreCaseG64x60R59 : FQ.R := .lt (.k 145000) (.add (.add (.add (.mul 2 (.v 6)) (.mul 3 (.sub (.v 3) (.mul 2 (.v 4))))) (.mul 2 (.v 0))) (.mul 2 (.v 1)))
private def zqmScoreCaseG64x60R60 : FQ.R := .le (.add (.mul 4 (.v 2)) (.v 2)) (.add (.add (.sub (.add (.add (.mul 2 (.v 10)) (.mul 4 (.sub (.add (.v 7) (.v 3)) (.v 4)))) (.v 6)) (.mul 5 (.add (.k 524288) (.v 5)))) (.mul 4 (.v 5))) (.mul 10 (.add (.v 0) (.v 1))))
private def zqmScoreCaseG64x60R61 : FQ.R := .le (.mul 4 (.v 19)) (.add (.mul 21 (.add (.mul 8 (.v 5)) (.sub (.sub (.v 3) (.mul 2 (.v 4))) (.mul 4 (.v 5))))) (.mul 12 (.k 0)))
private def zqmScoreCaseG64x60R62 : FQ.R := .le (.add (.mul 1000 (.v 13)) (.mul 1275 (.add (.mul 2 (.v 0)) (.v 1)))) (.add (.k 315140000) (.mul 1200 (.v 2)))
private def zqmScoreCaseG64x60R63 : FQ.R := .le (.add (.mul 2 (.v 20)) (.k 128)) (.sub (.v 3) (.mul 2 (.v 4)))
private def zqmScoreCaseG64x60R64 : FQ.R := .le (.k 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 394091392 (.sub (.add (.v 0) (.v 1)) (.v 1))) (.mul 394091392 (.v 1))) (.mul (-1108566400) (.v 2))) (.mul 235663364 (.sub (.sub (.v 8) (.mul 2 (.k 0))) (.k 0)))) (.mul 318619836 (.sub (.sub (.sub (.sub (.add (.v 7) (.v 3)) (.v 4)) (.k 0)) (.k 0)) (.k 0)))) (.mul (-554283200) (.sub (.v 3) (.mul 2 (.v 4))))) (.mul (-158428028) (.sub (.add (.sub (.add (.k 524288) (.v 5)) (.v 6)) (.k 0)) (.k 0)))) (.mul 0 (.sub (.sub (.v 11) (.v 12)) (.mul 0 (.k 0))))) (.mul 16848554 (.v 20))) (.mul 559966848 (.v 21))) (.mul 0 (.v 22))) (.mul 0 (.mul 2 (.k 0)))) (.mul (-158492760) (.add (.k 524288) (.v 5)))) (.mul 0 (.v 5))) (.mul 14818353 (.k (-64)))) (.mul 0 (.v 23))) (.mul 11024372 (.v 19)))
private def zqmScoreCaseG64x60R65 : FQ.R := .le (.mul 3 (.v 21)) (.add (.k 4550) (.sub (.v 3) (.mul 2 (.v 4))))
private def zqmScoreCaseG64x60R66 : FQ.R := .lt (.add (.k 4194303) (.mul 8 (.v 2))) (.add (.add (.add (.add (.mul 4 (.sub (.v 11) (.v 12))) (.mul 6 (.sub (.v 3) (.mul 2 (.v 4))))) (.mul 8 (.v 6))) (.mul 8 (.add (.v 0) (.v 1)))) (.mul 12 (.add (.add (.v 13) (.v 0)) (.v 1))))
private def zqmScoreCaseG64x60R67 : FQ.R := .le (.mul 4 (.v 22)) (.add (.mul 21 (.add (.mul 8 (.v 5)) (.sub (.sub (.v 3) (.mul 2 (.v 4))) (.mul 4 (.v 5))))) (.mul 12 (.sub (.sub (.add (.mul 8 (.v 5)) (.mul 2 (.v 10))) (.mul 4 (.sub (.add (.v 7) (.v 3)) (.v 4)))) (.mul 4 (.v 6)))))
private def zqmScoreCaseG64x60R68 : FQ.R := .le (.k 0) (.sub (.sub (.add (.mul 8 (.v 5)) (.mul 2 (.v 10))) (.mul 4 (.sub (.add (.v 7) (.v 3)) (.v 4)))) (.mul 4 (.v 6)))
private def zqmScoreCaseG64x60R69 : FQ.R := .le (.mul 4 (.v 21)) (.add (.mul 21 (.add (.mul 8 (.v 5)) (.sub (.sub (.v 3) (.mul 2 (.v 4))) (.mul 4 (.v 5))))) (.mul 12 (.sub (.sub (.add (.mul 8 (.v 5)) (.mul 2 (.v 10))) (.mul 4 (.sub (.add (.v 7) (.v 3)) (.v 4)))) (.mul 4 (.v 6)))))
private def zqmScoreCaseG64x60R70 : FQ.R := .le (.mul 4 (.v 20)) (.add (.mul 21 (.add (.mul 8 (.v 5)) (.sub (.sub (.v 3) (.mul 2 (.v 4))) (.mul 4 (.v 5))))) (.mul 12 (.sub (.sub (.add (.mul 8 (.v 5)) (.mul 2 (.v 10))) (.mul 4 (.sub (.add (.v 7) (.v 3)) (.v 4)))) (.mul 4 (.v 6)))))
private def zqmScoreCaseG64x60R71 : FQ.R := .le (.mul 4 (.v 19)) (.add (.mul 21 (.add (.mul 8 (.v 5)) (.sub (.sub (.v 3) (.mul 2 (.v 4))) (.mul 4 (.v 5))))) (.mul 12 (.sub (.sub (.add (.mul 8 (.v 5)) (.mul 2 (.v 10))) (.mul 4 (.sub (.add (.v 7) (.v 3)) (.v 4)))) (.mul 4 (.v 6)))))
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
theorem siteG64x0x60:Rules53 .g 64 ⟨246214661,109817879,-415363707,89907591,117774312,-74978513,-58835977,0,4202724,0,0,5000000000,-58425858,20,5303352,39673,4121495⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.q.he.1
  have D:=h.q.hv.2
  have F:=h.oddLimit
  have I:=h.q.hr
  have J:=h.q.hc
  have K:=h.q.hL
  have M:=h.q.hX
  have N:=h.bi
  have Q:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩
  ·linarith only[N,I,B,h.so,A,un,J,Q,ezr,erz,kz,l,x,y]
  ·linarith only[lev,N,D,I,B,A,un,J,Q,K,M,ezr,erz,t,y]
  ·linarith only[lev,N,D,I,B,A,yn,J,Q,K,M,ezr,erz,t,y,F]
  ·linarith only[lev,N,D,I,B,A,yn,J,Q,K,M,ezr,erz,t,y,F]
  ·linarith only[lev,N,D,I,A,J,Q,K,M,ez,ezr,kz,kwz,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hL
  have F:=h.q.hv.2
  have I:=h.q.hX
  have J:=h.bi
  have K:=h.so
  have M:=h.cz
  have N:=h.q.hi
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change Far45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩|⟨t,j,y⟩|⟨t,j,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·linarith only[lev,J,F,h.q.hK,B,K,A,un,uv,h.q.hc,M,D,I,hg,y,s0]
   ·linarith only[lev,J,F,h.q.ha,B,K,A,un,uv,ue,h.q.hc,M,D,I,hg,y,s0]
  ·rcases h.far1 hg fx t with x|x
   ·rcases hf with s0|s0
    ·linarith only[lev,J,F,K,A,un,uv,yn,cm,M,D,her,t,y,x,h.oddLimit,s0]
    ·linarith only[lev,N,J,F,h.q.ha,B,K,A,uv,h.q.hc,M,D,hg,t,y,x,s0]
   ·linarith only[lev,N,J,B,K,A,un,uv,cm,M,D,I,gr,t,y,x]
  ·rcases (show (4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·have y2: -9*H≤yT:=by linarith only[z2,y]
    linarith only[lev,N,J,B,K,A,un,uv,cm,M,I,ef,gr,her,y2,l]
   ·linarith only[lev,N,J,B,K,A,un,uv,cm,M,D,I,gr,her,z3,y]
  ·linarith only[lev,J,B,K,A,un,uv,ue,cm,M,D,I,ef,gr,her,y]
  ·linarith only[lev,N,J,F,K,A,uv,cm,M,D,I,ef,gr,her,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hv.2
  have F:=h.bi
  have I:=h.so
  have J:=h.cz
  have K:=h.q.hc
  have N:=h.q.hi
  have Q:=h.q.ha
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=N;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0
    ·linarith only[lev,F,D,Q,B,I,A,uv,K,J,hg,hs,rv,lmu,xmu,t,y,s0]
    ·linarith only[lev,F,D,B,I,A,un,uv,K,J,hg,hs,lmu,xmu,t,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,F,D,Q,B,re,I,A,uv,K,J,hs,rv,xmu,t,l,y,s0]
    ·linarith only[lev,F,D,B,I,A,uv,K,J,hg,hs,rv,xmu,t,l,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,F,D,Q,B,re,I,A,uv,cm,J,hs,rv,lmu,x,y,g,s0]
    ·linarith only[lev,F,D,B,I,A,uv,cm,J,hs,rv,lmu,xmu,t,y,g,s0]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[lev,F,re,I,A,ut,ue,cm,J,hs,rv,l,x,y,g,s0]
    ·have s06:1≤e:=by have:=N;omega
     have s07:=hv s0
     rcases splitGap53 h.q.hp (by decide) (0) with s1|s1
     ·exfalso;linarith only[B,s07,s1]
     ·linarith only[lev,N,F,I,A,un,uv,cm,J,hs,rv,l,x,y,g,s1]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[lev,F,D,Q,B,I,A,uv,K,J,h.q.hL,h.q.hX,hg,hs,rv,y,h.limit,s0]
   ·linarith only[lev,F,D,B,re,I,A,uv,K,J,hs,rv,hX,lmu,g,y,s0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.hv.2
  have D:=h.q.he.2
  have F:=h.q.hX
  have I:=h.cz
  have J:=h.bi
  have K:=h.q.hL
  have M:=h.q.hi
  have N:=h.vCases
  have Q:=h.q.hc
  have R:=h.so
  have S:=h.q.hp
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
   ·linarith only[lev,B,D,R,A,uv,Q,I,hg,high.eq,hw,high.w2,la,y,t,l,x]
   ·linarith only[lev,h.b0,B,D,R,A,uv,Q,I,K,hg,high.eq,hw,la,y,t,x]
   ·linarith only[lev,B,D,R,A,uv,Q,I,F,hg,high.eq,hw,high.w2,la,y,t,l]
   ·linarith only[lev,M,B,D,R,A,uv,Q,I,K,F,hg,high.eq,high.w2,la,y,t]
   ·linarith only[lev,B,D,R,A,un,uv,Q,I,hg,high.eq,high.w2,la,y,t,l,x]
   ·rcases splitGap53 S (by decide) (22) with s0|s0
    ·rcases N with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[lev,B,D,R,A,ut,Q,I,K,hg,high.eq,lm,la,y,t,x,s1]
     ·have s16:1≤e:=by have:=M;omega
      exfalso;linarith only[lev,D,hg,high.eq,t,s0,s11,s13]
    ·rcases N with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[lev,J,R,A,uv,Q,I,K,ie,high.eq,high.w2,la,y,t,x,s0,s1]
     ·have s16:1≤e:=by have:=M;omega
      linarith only[lev,M,J,A,un,uv,cm,I,K,ie,high.eq,g,y,t,x,s0,s11]
   ·rcases N with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases splitGap53 S (by decide) (20) with s1|s1
     ·linarith only[lev,J,B,h.q.ha,D,A,ut,cm,I,F,high.w5,lm,g,y,t,l,s1]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
      ·rcases step53 e 0 with s3|s3
       ·linarith only[lev,J,A,ut,cm,I,F,ie,high.eq,high.w2,lm,g,y,t,l,s0,s3]
       ·rcases step53 i 0 with s4|s4
        ·rcases step53 a (0) with s5|s5
         ·linarith only[lev,J,A,ut,cm,I,F,high.eq,lm,g,y,t,l,s0,s1,s3,s5]
         ·linarith only[lev,J,D,A,ut,cm,I,F,high.eq,lm,g,y,t,l,s0,s4,s5]
        ·linarith only[lev,J,A,ut,ay,cm,I,F,ie,high.eq,g,y,t,l,s0,s1,s2,s4]
      ·rcases splitGap53 S (by decide) (21) with s3|s3
       ·linarith only[lev,J,B,D,A,ut,ya,cm,I,F,high.w5,lm,g,y,t,l,s2,s3]
       ·linarith only[lev,J,A,ut,cm,I,F,ie,high.w2,high.w5,g,y,t,l,s0,s3]
    ·have s06:1≤e:=by have:=M;omega
     rcases splitGap53 S (by decide) (21) with s1|s1
     ·exfalso;linarith only[lev,B,D,high.eq,high.w2,g,s0,s01,s1]
     ·linarith only[lev,M,J,A,ut,uv,cm,I,F,high.eq,high.w2,g,y,t,l,s01,s1]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases N with s0|⟨s0,s01,s02,s03,s04,s05⟩
     ·rcases splitGap53 S (by decide) (20) with s1|s1
      ·linarith only[lev,J,B,h.q.ha,D,A,ut,cm,I,K,F,high.w5,lm,g,y7,eq7,s1]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
       ·linarith only[lev,J,A,ut,ay,cm,I,K,F,ie,high.eq,lm,g,y7,eq7,s0,s1,s2]
       ·linarith only[lev,J,B,D,A,ut,ya,cm,I,K,F,high.eq,lm,g,y7,eq7,s0,s2]
     ·have s06:1≤e:=by have:=M;omega
      rcases splitGap53 S (by decide) (21) with s1|s1
      ·exfalso;linarith only[lev,B,D,high.eq,high.w2,g,s0,s01,s1]
      ·linarith only[lev,J,D,A,ut,cm,I,K,F,high.eq,high.w2,high.w5,g,y7,eq7,s01,s1]
    ·linarith only[lev,J,B,D,A,un,uv,cm,I,K,F,high.w2,high.w5,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·linarith only[lev,J,B,D,R,A,uv,I,K,F,high.eq,high.w2,la,g,cg,y,s0]
   ·linarith only[lev,J,B,D,R,A,uv,I,F,high.eq,high.w2,la,g,cg,y,s0,s02]
   ·rcases N with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·linarith only[lev,J,B,D,A,ut,I,K,F,high.eq,high.w2,lm,g,cg,y,s0,s1]
    ·have s16:1≤e:=by have:=M;omega
     linarith only[lev,J,B,D,A,ut,I,K,F,high.eq,high.w2,g,cg,y,s0,s1,s11]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·linarith only[lev,M,B,D,R,A,uv,I,K,F,high.eq,high.w2,la,g,cg,y,s0]
   ·rcases N with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·linarith only[lev,J,B,D,A,ut,I,high.eq,lm,la,g,cg,y,s0,s02,s03,s1]
    ·have s16:1≤e:=by have:=M;omega
     linarith only[lev,J,B,D,A,ut,cm,I,high.eq,high.w2,g,y,s0,s02,s03,s1,s11]
   ·linarith only[lev,J,B,D,R,A,ut,cm,I,K,F,high.w2,lm,la,g,y,s0]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[lev,J,B,D,R,A,uv,I,K,F,high.eq,high.w2,lm,la,g,cg,y]
theorem siteG64x1x60:Rules53 .g 64 ⟨1032020498,780518103,-943063343,240108907,545087536,-271794316,-264720081,-137844468,17637834,0,0,5000000000,-171887762,20,21392695,407122,9455071⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.hc
  have F:=h.q.he.1
  have I:=h.q.hL
  have J:=h.q.hX
  have K:=h.bi
  have M:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩
  ·linarith only[K,re,h.so,A,D,M,ezr,erz,kz,kwz,t,l,x,y,B]
  ·linarith only[lev,K,h.q.hv.1,h.q.hr,F,A,ut,D,M,I,J,erz,az,ar,t,y,B]
  ·linarith only[lev,K,h.q.hr,F,h.so,A,ur,D,M,I,J,erz,az,ar,t,y,B]
  ·linarith only[lev,K,h.q.hr,F,h.so,A,ur,D,M,I,J,erz,az,ar,t,y,B]
  ·linarith only[lev,K,h.q.he.2,h.so,A,ue,D,M,I,J,ez,kz,kwz,t,y,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.he.2
  have F:=h.q.hv.2
  have I:=h.q.hL
  have J:=h.q.hX
  have K:=h.q.hc
  have M:=h.q.hi
  have N:=h.bi
  have Q:=h.cz
  have R:=h.so
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change Far45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩|⟨t,j,y⟩|⟨t,j,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (-9) with s1|s1
    ·linarith only[lev,N,F,h.q.hK,D,R,A,un,uv,K,Q,I,J,y,B,s0,s1]
    ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·linarith only[lev,N,F,h.q.hK,D,R,A,uk,K,Q,I,J,hg,y,B,s0,s2]
     ·have s26:1≤e:=by have:=M;omega
      linarith only[lev,M,N,F,R,A,uv,ya,cm,Q,I,J,her,y,B,s0,s1,s21]
   ·linarith only[lev,M,N,D,R,A,un,uv,ya,cm,Q,I,J,ef,her,y,B,s0]
  ·rcases h.far1 hg fx t with x|x
   ·rcases hf with s0|s0
    ·linarith only[lev,N,D,R,A,un,uv,K,Q,I,hg,her,t,y,x,B,s0]
    ·linarith only[lev,M,N,F,R,A,uv,ya,K,Q,I,ef,her,t,y,x,B,s0]
   ·rcases hf with s0|s0
    ·linarith only[lev,N,D,A,un,uv,K,Q,I,J,ef,her,t,y,x,B,s0]
    ·linarith only[lev,M,N,F,R,A,uv,ya,K,Q,I,J,ef,her,t,y,B,s0]
  ·rcases (show (4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·have y2: -9*H≤yT:=by linarith only[z2,y]
    rcases hf with s0|s0
    ·linarith only[lev,N,F,D,R,A,un,uv,K,Q,J,hg,z2,y2,l,B,s0]
    ·linarith only[lev,M,N,F,R,A,uv,ya,cm,Q,J,ef,her,z2,y2,l,B,s0]
   ·rcases hf with s0|s0
    ·linarith only[lev,N,D,R,A,un,uv,K,Q,I,J,hg,her,z3,y,B,s0]
    ·linarith only[lev,M,N,F,D,R,A,uv,ya,K,Q,I,J,ef,her,y,B,s0]
  ·rcases hf with s0|s0
   ·linarith only[lev,N,F,D,A,un,uv,K,Q,I,J,hg,ef,j,y,B,s0]
   ·linarith only[lev,M,N,F,A,uv,ya,K,Q,I,J,ie,ef,her,j,y,B,s0]
  ·rcases hf with s0|s0
   ·linarith only[lev,M,N,D,A,un,uv,cm,Q,I,J,hw,ef,t,y,B,s0]
   ·linarith only[lev,M,N,D,A,un,uv,ya,K,Q,I,J,hg,hw,ef,her,y,s0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.he.2
  have F:=h.q.hi
  have I:=h.bi
  have J:=h.so
  have K:=h.cz
  have N:=h.q.hc
  have Q:=h.q.hv.2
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
    ·linarith only[lev,F,I,D,J,A,un,ue,ya,N,K,hg,hs,rv,lmu,xmu,t,y,s0]
    ·linarith only[lev,I,Q,D,J,A,un,uv,N,K,hg,hs,lmu,xmu,t,y,B,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,F,I,D,re,J,A,ue,ya,N,K,hg,hs,rv,lmu,xmu,t,y,s0]
    ·linarith only[lev,F,I,Q,D,J,A,uv,N,K,hg,hs,xmu,t,l,y,B,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,F,I,D,re,J,A,ue,ya,cm,K,hs,rv,hX,lmu,y,g,B,s0]
    ·linarith only[lev,F,I,Q,D,J,A,uv,N,K,hg,hs,lmu,xmu,t,y,B,s0]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases step53 w (0) with s1|s1
     ·linarith only[lev,I,re,J,A,un,ue,cm,K,hk,l,x,y,g,B,s0,s1]
     ·rcases step53 i 0 with s2|s2
      ·rcases splitGap53 h.q.hp (by decide) (0) with s3|s3
       ·exfalso;linarith only[h.q.hv.1,D,hs,s1,s2,s3]
       ·linarith only[lev,I,D,J,A,ue,cm,K,hs,l,x,y,g,B,s0,s1,s3]
      ·linarith only[lev,I,D,re,J,A,ue,cm,K,hs,l,x,y,g,B,s0,s2]
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     linarith only[lev,F,I,D,J,A,ue,ya,cm,K,hs,rv,l,x,y,g,s01,s07]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[lev,F,I,h.q.ha,D,J,A,uv,ya,N,K,h.q.hL,h.q.hX,hg,hs,rv,y,B,s0]
   ·linarith only[lev,F,I,D,J,A,un,uv,cm,K,hs,rv,hX,lmu,g,y,B,s0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.q.hX
  have I:=h.cz
  have J:=h.q.hL
  have K:=h.bi
  have M:=h.q.hc
  have N:=h.so
  have Q:=h.vCases
  have R:=h.q.hp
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
   ·linarith only[lev,D,B,N,A,uv,ya,M,I,hg,high.eq,high.w2,lm,la,y,t,l,x]
   ·linarith only[lev,D,h.b0,B,N,A,uv,ya,M,I,J,hg,high.eq,lm,la,y,t,x]
   ·linarith only[lev,D,B,N,A,uv,ya,M,I,F,hg,high.eq,high.w2,lm,la,y,t,l]
   ·linarith only[lev,D,h.b0,B,N,A,uv,ya,M,I,J,F,hg,high.eq,lm,la,y,t]
   ·linarith only[lev,D,B,N,A,uv,ya,M,I,hg,high.eq,high.w2,lm,la,y,t,l,x]
   ·rcases splitGap53 R (by decide) (22) with s0|s0
    ·rcases Q with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
      ·linarith only[lev,D,h.b0,h.q.hv.1,B,A,ut,ya,M,I,J,hg,high.eq,la,y,t,x,s2]
      ·linarith only[lev,D,h.b0,h.q.hv.1,B,N,A,ut,ya,M,I,J,hg,high.eq,y,t,x,s2]
     ·have s16:1≤e:=by have:=D;omega
      exfalso;linarith only[lev,B,hg,high.eq,t,s0,s11,s13]
    ·linarith only[lev,D,K,h.q.hv.2,B,N,A,uv,ya,M,I,J,hg,high.eq,y,t,x,s0]
   ·rcases Q with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases splitGap53 R (by decide) (20) with s1|s1
     ·linarith only[lev,D,K,B,A,ut,ya,cm,I,F,high.w2,high.w5,lm,g,y,t,l,s1]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
      ·rcases step53 e 0 with s3|s3
       ·linarith only[lev,D,K,A,ut,ya,cm,I,F,high.eq,high.w2,lm,g,y,t,l,s2,s3]
       ·rcases step53 i 0 with s4|s4
        ·rcases step53 a (0) with s5|s5
         ·linarith only[lev,D,K,A,ut,cm,I,F,high.eq,g,y,t,l,s0,s1,s2,s3,s5]
         ·linarith only[lev,D,K,B,A,ut,cm,I,F,high.eq,lm,g,y,t,l,s0,s2,s5]
        ·linarith only[lev,K,B,A,ut,cm,I,F,high.w2,high.w5,g,y,t,l,s1,s2,s4]
      ·rcases splitGap53 R (by decide) (21) with s3|s3
       ·linarith only[lev,K,B,A,ut,ya,cm,I,F,high.w5,lm,g,y,t,l,s0,s2,s3]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with s4|s4
        ·rcases step53 a (4) with s5|s5
         ·rcases step53 e 0 with s6|s6
          ·linarith only[lev,D,K,A,ut,ya,cm,I,F,high.eq,lm,g,y,t,l,s0,s3,s6]
          ·linarith only[lev,D,K,A,ut,ya,cm,I,F,high.w5,lm,g,y,t,l,s0,s3,s6]
         ·linarith only[lev,D,K,B,A,uv,ya,cm,I,F,high.w5,lm,g,y,t,l,s0,s5]
        ·linarith only[lev,D,K,B,A,ut,ya,cm,I,F,high.w5,lm,g,y,t,l,s0,s4]
    ·have s06:1≤e:=by have:=D;omega
     linarith only[lev,D,K,B,A,ut,ya,cm,I,F,high.eq,high.w2,g,y,t,l,s0,s01]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases Q with s0|⟨s0,s01,s02,s03,s04,s05⟩
     ·rcases splitGap53 R (by decide) (20) with s1|s1
      ·linarith only[lev,D,K,B,A,ut,ya,cm,I,J,F,high.w2,high.w5,lm,g,y7,eq7,s1]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
       ·linarith only[lev,D,K,A,ut,ya,cm,I,J,F,high.eq,lm,g,y7,eq7,s0,s1,s2]
       ·linarith only[lev,D,K,B,A,ut,ya,cm,I,J,F,high.eq,lm,g,y7,eq7,s0,s2]
     ·have s06:1≤e:=by have:=D;omega
      linarith only[lev,D,K,B,A,ut,ya,cm,I,J,F,high.eq,high.w2,g,y7,eq7,s0,s01]
    ·linarith only[lev,D,K,B,A,un,uv,ya,cm,I,J,F,high.w2,high.w5,lm,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·linarith only[lev,D,B,N,A,uv,ya,I,J,F,high.eq,high.w2,lm,la,g,cg,y,s0]
   ·linarith only[lev,D,K,B,N,A,uv,ya,I,F,high.w2,lm,la,g,cg,y,s0,s02]
   ·rcases Q with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·linarith only[lev,D,K,h.q.ha,B,A,av,ya,I,J,F,high.eq,lm,g,cg,y,s0,s1]
    ·have s16:1≤e:=by have:=D;omega
     linarith only[lev,D,K,B,A,ut,ya,I,J,F,high.w2,high.w5,g,cg,y,s0,s1,s11]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·linarith only[lev,D,B,N,A,uv,ya,I,J,F,high.eq,high.w2,lm,la,g,cg,y,s0]
   ·linarith only[lev,D,h.b0,B,N,A,ut,ya,I,high.eq,lm,la,g,cg,y,s0,s02,s03]
   ·linarith only[lev,D,K,h.q.hv.2,B,A,uv,ya,cm,I,J,F,high.eq,high.w2,high.w5,g,y,s0]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[lev,D,K,B,N,A,uv,ya,cm,I,J,F,high.w2,high.w5,lm,la,cg,y]
theorem siteG64x2x60:Rules53 .g 64 ⟨313270656,195836407,-445689955,94608616,128457651,-223066227,-62026632,0,3773191,0,0,5000000000,-62549610,20,5932836,234907,4312376⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.q.hi
  have D:=h.q.hc
  have F:=h.q.hL
  have I:=h.q.hX
  have J:=h.bi
  have K:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩
  ·linarith only[B,J,A,un,ue,D,K,ezr,erz,kwz,t,l,x,y]
  ·linarith only[B,J,A,un,ue,yn,D,K,F,I,ezr,erz,t,y,h.oddLimit]
  ·linarith only[lev,B,J,A,un,D,K,F,I,ez,ezr,erz,kwz,t,y]
  ·linarith only[lev,B,J,A,un,D,K,F,I,ez,ezr,erz,kwz,t,y]
  ·linarith only[lev,B,J,h.q.he.2,A,D,K,F,I,ez,ezr,kz,kwz,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hL
  have F:=h.q.hi
  have I:=h.q.hX
  have J:=h.bi
  have K:=h.so
  have M:=h.cz
  have N:=h.q.hv.2
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change Far45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩|⟨t,j,y⟩|⟨t,j,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·linarith only[lev,J,N,h.q.hK,B,K,A,un,uv,h.q.hc,M,D,I,hg,y,s0]
   ·linarith only[lev,F,J,h.q.ha,B,K,A,un,uv,h.q.hc,M,D,I,hg,her,y,s0]
  ·rcases h.far1 hg fx t with x|x
   ·rcases hf with s0|s0
    ·linarith only[lev,F,J,B,K,A,un,uv,cm,M,D,ef,her,y,x,s0]
    ·linarith only[lev,F,J,N,h.q.ha,B,K,A,uv,h.q.hc,M,D,hg,t,y,x,s0]
   ·linarith only[lev,F,J,B,K,A,un,uv,cm,M,D,I,gr,t,y,x]
  ·rcases (show (4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·have y2: -9*H≤yT:=by linarith only[z2,y]
    linarith only[lev,F,J,B,K,A,un,uv,cm,M,I,ef,gr,her,y2,l]
   ·linarith only[lev,F,J,B,K,A,un,uv,cm,M,D,I,gr,her,z3,y]
  ·linarith only[lev,F,J,B,K,A,un,uv,cm,M,D,I,ef,gr,her,y]
  ·linarith only[lev,F,J,N,B,A,uv,cm,M,D,I,ef,gr,her,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.bi
  have I:=h.so
  have J:=h.cz
  have K:=h.q.hc
  have N:=h.q.hv.2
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
    ·linarith only[lev,D,F,Q,B,I,A,un,uv,K,J,hg,hs,lmu,xmu,t,y,s0]
    ·linarith only[lev,F,B,I,A,un,uv,K,J,hg,hs,rv,lmu,xmu,t,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,D,F,Q,B,I,A,uv,ue,K,J,hs,rv,xmu,t,l,y,s0]
    ·linarith only[lev,D,F,N,B,I,A,uv,K,J,hg,hs,xmu,t,l,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,D,F,Q,B,I,A,uv,ue,cm,J,hs,rv,lmu,x,y,g,s0]
    ·linarith only[lev,D,F,B,I,A,uv,K,J,hg,hs,rv,lmu,xmu,t,y,s0]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases step53 w (0) with s1|s1
     ·linarith only[lev,F,re,I,A,un,ue,cm,J,hk,l,x,y,g,s0,s1]
     ·rcases step53 i 0 with s2|s2
      ·rcases splitGap53 h.q.hp (by decide) (0) with s3|s3
       ·exfalso;linarith only[h.q.hv.1,B,hs,s1,s2,s3]
       ·linarith only[lev,D,F,B,I,A,ue,cm,J,hs,l,x,y,g,s0,s3]
      ·linarith only[lev,F,B,re,I,A,ut,cm,J,hs,l,x,y,g,s0,s2]
    ·have s06:1≤e:=by have:=D;omega
     have s07:=hv s0
     rcases splitGap53 h.q.hp (by decide) (0) with s1|s1
     ·exfalso;linarith only[B,s07,s1]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
      ·rcases step53 w (0) with s3|s3
       ·linarith only[lev,D,F,N,I,A,uv,cm,J,hk,l,x,y,g,s1,s3]
       ·linarith only[lev,F,N,B,I,A,ut,cm,J,hs,l,x,y,g,s03,s3]
      ·exfalso;linarith only[ya,s01,s2]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[lev,D,F,Q,B,I,A,un,uv,K,J,h.q.hL,h.q.hX,hg,hs,rv,y,s0]
   ·linarith only[lev,D,F,B,I,A,un,uv,cm,J,hs,rv,hX,lmu,g,y,s0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.q.hX
  have I:=h.cz
  have J:=h.q.hL
  have K:=h.bi
  have M:=h.q.hv.2
  have N:=h.so
  have Q:=h.q.hc
  have R:=h.vCases
  have S:=h.q.hp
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
   ·linarith only[lev,U,B,N,A,uv,Q,I,hg,high.eq,hw,high.w2,la,y,t,l,x]
   ·linarith only[lev,U,M,B,N,A,uv,Q,I,J,hg,high.eq,hw,la,y,t,x]
   ·linarith only[lev,U,M,B,N,A,uv,Q,I,F,hg,high.eq,hw,la,y,t,l]
   ·linarith only[lev,D,U,M,B,N,A,uv,Q,I,J,F,hg,high.eq,la,y,t]
   ·linarith only[lev,D,U,B,N,A,un,uv,Q,I,hg,high.eq,la,y,t,l,x]
   ·rcases splitGap53 S (by decide) (22) with s0|s0
    ·rcases R with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[lev,D,U,B,A,ut,Q,I,J,hg,high.eq,la,y,t,x,s0,s1]
     ·have s16:1≤e:=by have:=D;omega
      exfalso;linarith only[lev,B,hg,high.eq,t,s0,s11,s13]
    ·rcases R with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[lev,D,K,B,N,A,uv,Q,I,J,high.eq,la,y,t,x,s0,s1]
     ·have s16:1≤e:=by have:=D;omega
      linarith only[lev,D,K,A,un,uv,cm,I,J,high.eq,la,g,y,t,x,s0,s11]
   ·rcases R with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases splitGap53 S (by decide) (20) with s1|s1
     ·linarith only[lev,D,K,B,A,av,cm,I,F,high.w2,high.w5,lm,g,y,t,l,s1]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
      ·rcases step53 e 0 with s3|s3
       ·linarith only[lev,D,K,A,uv,cm,I,F,high.w2,high.w5,g,y,t,l,s0,s3]
       ·rcases step53 i 0 with s4|s4
        ·rcases step53 a (0) with s5|s5
         ·linarith only[lev,D,K,A,ut,cm,I,F,high.eq,g,y,t,l,s0,s1,s3,s5]
         ·rcases splitGap53 S (by decide) (21) with s6|s6
          ·linarith only[lev,K,B,A,ut,cm,I,F,high.eq,lm,y,t,l,s0,s4,s5,s6]
          ·linarith only[lev,D,K,B,A,ut,cm,I,F,high.w5,g,y,t,l,s0,s6]
        ·linarith only[lev,K,A,ut,ay,cm,I,F,high.eq,lm,g,y,t,l,s0,s1,s2,s4]
      ·linarith only[lev,D,K,B,A,ut,ya,cm,I,F,high.eq,lm,g,y,t,l,s0,s2]
    ·have s06:1≤e:=by have:=D;omega
     rcases splitGap53 S (by decide) (21) with s1|s1
     ·linarith only[lev,D,K,B,A,ut,cm,I,F,high.w2,g,y,t,l,s0,s1]
     ·linarith only[lev,D,K,A,un,uv,cm,I,F,high.eq,high.w2,g,y,t,l,s01,s1]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases R with s0|⟨s0,s01,s02,s03,s04,s05⟩
     ·rcases splitGap53 S (by decide) (20) with s1|s1
      ·linarith only[lev,D,K,B,A,av,cm,I,J,F,high.w2,high.w5,lm,g,y7,eq7,s1]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
       ·rcases step53 a (0) with s3|s3
        ·rcases step53 e 0 with s4|s4
         ·linarith only[lev,D,K,A,uv,cm,I,J,F,high.w2,high.w5,g,y7,eq7,s0,s4]
         ·linarith only[lev,D,K,A,ut,cm,I,J,F,high.eq,g,y7,eq7,s0,s1,s3,s4]
        ·linarith only[lev,D,K,B,A,ut,cm,I,J,F,high.eq,lm,g,y7,eq7,s0,s3]
       ·linarith only[lev,K,M,B,A,ut,ya,cm,I,J,F,high.w5,lm,g,y7,eq7,s0,s2]
     ·have s06:1≤e:=by have:=D;omega
      rcases splitGap53 S (by decide) (21) with s1|s1
      ·linarith only[lev,D,K,B,A,ut,cm,I,J,F,high.w2,g,y7,eq7,s0,s1]
      ·linarith only[lev,D,K,M,A,uv,cm,I,J,F,high.eq,high.w2,g,y7,eq7,s01,s1]
    ·linarith only[lev,D,K,B,A,un,uv,cm,I,J,F,high.w2,high.w5,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·linarith only[lev,D,M,B,N,A,uv,I,J,F,high.eq,high.w2,la,g,cg,y,s0]
   ·linarith only[lev,D,M,B,N,A,uv,I,F,high.eq,high.w2,la,g,cg,y,s0,s02]
   ·rcases R with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·linarith only[lev,K,h.q.ha,B,A,av,I,J,F,high.eq,high.w5,lm,g,cg,y,s0,s1]
    ·have s16:1≤e:=by have:=D;omega
     linarith only[lev,D,K,B,A,ut,I,J,F,high.eq,high.w2,g,cg,y,s0,s1,s11]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·linarith only[lev,D,M,B,N,A,uv,I,J,F,high.eq,high.w2,la,g,cg,y,s0]
   ·linarith only[lev,D,K,B,N,A,uv,I,high.eq,high.w2,lm,la,g,cg,y,s02,s03]
   ·linarith only[lev,D,K,B,N,A,uv,cm,I,J,F,high.eq,high.w2,lm,g,y,s0]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[lev,D,K,B,N,A,uv,I,J,F,high.eq,high.w2,lm,la,g,cg,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 36000000
set_option maxRecDepth 6600
variable {x:ℕ→ℚ} {z back:ℚ}
theorem caseG64x60 (gate:StableGuard63 x z) (b:Plain53 x z) (ri:wall1RowI x) (le:lossE x)
  (w:Witness53 .g 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have sharedQuote7 := prices ⟨10000450,350,-9408920,3667621,4108979,-2694100,-2220490,0,128771,50,0,5000000000,-2114282,20,167500,14751,156964⟩
  have sharedQuote8 := prices ⟨394091392,394091392,-1108566400,235663364,318619836,-554283200,-158428028,0,16848554,559966848,0,0,-158492760,0,14818353,0,11024372⟩
  have prG64new8792:=prices ⟨11400971,2506679,-30632811,6922424,8394582,-15316406,-4478297,0,391555,17865810,0,5000000000,-4189957,20,347967,0,310904⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact certG64new8792⟩
  have prG64new8732:=prices ⟨8757433,15626886,-24569925,5229199,7056364,-12284962,-3527985,0,412951,14078670,0,5000000000,-3516629,20,328781,0,244617⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact certG64new8732⟩
  have mark0:=prices ⟨31351801,15676026,-24569925,5207325,7078238,-4487915,-3465380,0,266636,50,0,5000000000,-3502015,20,327461,0,243580⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stG64high0x64⟩
  have mark1:=prices ⟨35266273,2633261,-30632811,6883357,8433648,-5457365,-4396366,0,270375,50,0,5000000000,-4176762,20,348011,0,309419⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stG64range0x64⟩
  have mn:=band.mn
  norm_num at mn
  have p0:=prices ⟨246214661,109817879,-415363707,89907591,117774312,-74978513,-58835977,0,4202724,0,0,5000000000,-58425858,20,5303352,39673,4121495⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG64x0x60⟩
  have p1:=prices ⟨1032020498,780518103,-943063343,240108907,545087536,-271794316,-264720081,-137844468,17637834,0,0,5000000000,-171887762,20,21392695,407122,9455071⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG64x1x60⟩
  have p2:=prices ⟨313270656,195836407,-445689955,94608616,128457651,-223066227,-62026632,0,3773191,0,0,5000000000,-62549610,20,5932836,234907,4312376⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG64x2x60⟩
  simp only[Fee53] at fee
  rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  · rw[max_eq_left cut] at fee
    have G64lowi0b068:=sharedQuote7 ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact priceG64lowi0b0x68⟩
    constructor
    · apply le_of_not_gt; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,joint,cr,xr,sr,back] 24 937742096110084063077599374784175 [zqmScoreCaseG64x60R0,zqmScoreCaseG64x60R1,zqmScoreCaseG64x60R2,zqmScoreCaseG64x60R3,zqmScoreCaseG64x60R4,zqmScoreCaseG64x60R5,zqmScoreCaseG64x60R6,zqmScoreCaseG64x60R7,zqmScoreCaseG64x60R8,zqmScoreCaseG64x60R9,zqmScoreCaseG64x60R10,zqmScoreCaseG64x60R11,zqmScoreCaseG64x60R12,zqmScoreCaseG64x60R13,zqmScoreCaseG64x60R14,zqmScoreCaseG64x60R15,zqmScoreCaseG64x60R16,zqmScoreCaseG64x60R17,zqmScoreCaseG64x60R18,zqmScoreCaseG64x60R19] [765756789751164796102641255756,4587242264453740549298796,102300126832133743606859857,116191829552199951745873644,9012129900028557440161928,116191829552199951745873644,-18024259800057114880323856,29662930045116183659297161,2253032475007139360040482,541784138665557832287420,3748089779246353552710360,2250285963905064356641635,254834408967484724107548,2733384730784141936767872,23329624065708004651080726,11969806040129112,68912334393767899608,209598342450001716,689506490326705079936818212,-18024259800057114880323856,127663850080493292077350572] rfl (by decide +kernel) ⟨b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,gate.short41b,band.cap,band.cc,band.xx,fee,mn,p2,G64lowi0b068,prG64new8792,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · rcases band.layer64 rfl with next69|next69|next69
      · apply le_of_not_gt; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,joint,cr,sr,back,xr] 24 2121250298237774975836349 [zqmScoreCaseG64x60R20,zqmScoreCaseG64x60R21,zqmScoreCaseG64x60R1,zqmScoreCaseG64x60R2,zqmScoreCaseG64x60R3,zqmScoreCaseG64x60R4,zqmScoreCaseG64x60R5,zqmScoreCaseG64x60R7,zqmScoreCaseG64x60R22,zqmScoreCaseG64x60R9,zqmScoreCaseG64x60R10,zqmScoreCaseG64x60R23,zqmScoreCaseG64x60R24,zqmScoreCaseG64x60R25,zqmScoreCaseG64x60R13,zqmScoreCaseG64x60R26,zqmScoreCaseG64x60R27,zqmScoreCaseG64x60R18,zqmScoreCaseG64x60R19] [998125042279235329584,3034993661646773584,235409525077388980,329297036427071317,119656358958863548,355204197916364848,119656358958863548,-239589345677951736,29948668209743967,1668489150784312,1912192940391546720,14002518184980212,8306163000465000,586905936,135077204768,69063737975055776,860526706957478160,1357987236141474464,-239589345677951736,355204197916364848] rfl (by decide +kernel) ⟨b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,gate.short63,band.cap,band.cc,fee,prG64new8792,prG64new8732,mn,next69,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      · apply le_of_not_gt; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,cr,xr,sr,joint,back] 24 1189274411708597387 [zqmScoreCaseG64x60R20,zqmScoreCaseG64x60R28,zqmScoreCaseG64x60R1,zqmScoreCaseG64x60R2,zqmScoreCaseG64x60R3,zqmScoreCaseG64x60R4,zqmScoreCaseG64x60R5,zqmScoreCaseG64x60R6,zqmScoreCaseG64x60R7,zqmScoreCaseG64x60R8,zqmScoreCaseG64x60R29,zqmScoreCaseG64x60R30,zqmScoreCaseG64x60R23,zqmScoreCaseG64x60R13,zqmScoreCaseG64x60R31,zqmScoreCaseG64x60R32,zqmScoreCaseG64x60R27,zqmScoreCaseG64x60R18,zqmScoreCaseG64x60R19] [9895793243875500,770660167356,267726846678,142485921500,148519504500,14722324000,148519504500,-29444648000,31797650000,3680581000,669198801,2829893250,176180250,3234282000,24189983250,3000,427916199750,527339315790,-29444648000,141912924000] rfl (by decide +kernel) ⟨b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,gate.short41b,band.cc,band.xx,fee,mn,p2,next69,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      · apply le_of_not_gt; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,cr,xr,sr,joint,back] 24 17876391058372462660753049 [zqmScoreCaseG64x60R20,zqmScoreCaseG64x60R21,zqmScoreCaseG64x60R1,zqmScoreCaseG64x60R2,zqmScoreCaseG64x60R3,zqmScoreCaseG64x60R4,zqmScoreCaseG64x60R5,zqmScoreCaseG64x60R7,zqmScoreCaseG64x60R8,zqmScoreCaseG64x60R22,zqmScoreCaseG64x60R29,zqmScoreCaseG64x60R30,zqmScoreCaseG64x60R23,zqmScoreCaseG64x60R33,zqmScoreCaseG64x60R13,zqmScoreCaseG64x60R31,zqmScoreCaseG64x60R34,zqmScoreCaseG64x60R27,zqmScoreCaseG64x60R18,zqmScoreCaseG64x60R19] [24610593896034652098800,25670978783656190000,1977165450511464500,2768080487554164875,1006721072512332500,2983656544821083000,1006721072512332500,-2012982188619237000,251622773577404625,6959326435205819,7060375365318723,117807833704949500,138125316000,69786253699918500,1141109866000,580073352303851500,2352000,803265461857911000,11243641917287163532,-2012982188619237000,2983656544821083000] rfl (by decide +kernel) ⟨b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,gate.short41b,gate.short63,band.cc,band.xx,fee,prG64new8732,mn,p2,next69,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · apply le_of_not_gt; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,joint,cr,xr,sr,back] 24 79142200567805602458675205797972417309 [zqmScoreCaseG64x60R20,zqmScoreCaseG64x60R0,zqmScoreCaseG64x60R21,zqmScoreCaseG64x60R1,zqmScoreCaseG64x60R2,zqmScoreCaseG64x60R3,zqmScoreCaseG64x60R4,zqmScoreCaseG64x60R5,zqmScoreCaseG64x60R7,zqmScoreCaseG64x60R13,zqmScoreCaseG64x60R9,zqmScoreCaseG64x60R10,zqmScoreCaseG64x60R11,zqmScoreCaseG64x60R12,zqmScoreCaseG64x60R35,zqmScoreCaseG64x60R36,zqmScoreCaseG64x60R14,zqmScoreCaseG64x60R15,zqmScoreCaseG64x60R37,zqmScoreCaseG64x60R18,zqmScoreCaseG64x60R19] [426500898395372206393528499359741760,37228418594364601205422768051552,18722160299484262102356044313088,4922634812048957582880774956220,4811635838909797743895017927749,6087802779470142326798721363636,10468948361293514868706844523608,6087802779470142326798721363636,-11092627098489114571652139134776,1386578387311139321456517391847,1063894349653645389169638805496,24648932657441362473409600,367177646641316696526701678860,9927008334288843114328788764,207670071652681443086887456660,55409167925256338272868224,79671065593566800468912,1113878994320134800,492978653148827249468192,17058994507269107707823056173120,-11092627098489114571652139134776,10468948361293514868706844523608] rfl (by decide +kernel) ⟨b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,mn,band.cap,band.cc,band.xx,fee,gate.cross3,p1,p2,G64lowi0b068,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · rcases band.price64 rfl with step710|step710|⟨step710,_,step711,step712⟩
      ·apply le_of_not_gt; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,joint,cr,sr,back,xr] 24 55519832405051157136679 [zqmScoreCaseG64x60R22,zqmScoreCaseG64x60R20,zqmScoreCaseG64x60R1,zqmScoreCaseG64x60R2,zqmScoreCaseG64x60R3,zqmScoreCaseG64x60R4,zqmScoreCaseG64x60R5,zqmScoreCaseG64x60R6,zqmScoreCaseG64x60R7,zqmScoreCaseG64x60R9,zqmScoreCaseG64x60R10,zqmScoreCaseG64x60R23,zqmScoreCaseG64x60R24,zqmScoreCaseG64x60R25,zqmScoreCaseG64x60R13,zqmScoreCaseG64x60R26,zqmScoreCaseG64x60R38,zqmScoreCaseG64x60R18,zqmScoreCaseG64x60R19] [2060440781250918972,32930132066052,32335735107307968,6552788836002881,6881786397141324,751571762848264,6881786397141324,-1503143525696528,1644248146122905,187892940712066,38234560548182760,227696823913971,166274448002250,1590412188,697548744,1440276966250908,17206220931165780,26802379660686996,-1503143525696528,7328564347339884] rfl (by decide +kernel) ⟨gate.short63,b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,band.cap,band.cc,fee,prG64new8792,prG64new8732,mn,step710,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      ·apply le_of_not_gt; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,joint,cr,xr,sr,back] 24 15045989908256542741473641 [zqmScoreCaseG64x60R8,zqmScoreCaseG64x60R20,zqmScoreCaseG64x60R1,zqmScoreCaseG64x60R2,zqmScoreCaseG64x60R3,zqmScoreCaseG64x60R4,zqmScoreCaseG64x60R5,zqmScoreCaseG64x60R6,zqmScoreCaseG64x60R7,zqmScoreCaseG64x60R9,zqmScoreCaseG64x60R10,zqmScoreCaseG64x60R11,zqmScoreCaseG64x60R12,zqmScoreCaseG64x60R13,zqmScoreCaseG64x60R14,zqmScoreCaseG64x60R15,zqmScoreCaseG64x60R32,zqmScoreCaseG64x60R38,zqmScoreCaseG64x60R18,zqmScoreCaseG64x60R19] [67521940587345778975728,8670009517902330,4982615934484298940,1797043664706854837,1909106379395383320,179786138254697068,1909106379395383320,-359572276509394136,426688456634248352,44946534563674267,12980623455600,36483695900277438,2708425672439478,42332693200469592,327408813222669990,29816732400,259612469112,4252937279072060958,5240979557818501740,-359572276509394136,1886539964791690476] rfl (by decide +kernel) ⟨gate.short41b,b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,band.cap,band.cc,band.xx,fee,mn,p2,G64lowi0b068,step710,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      ·apply le_of_not_gt; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,cr,sr,joint,back,xr] 24 1782339772894554756290187 [zqmScoreCaseG64x60R22,zqmScoreCaseG64x60R20,zqmScoreCaseG64x60R1,zqmScoreCaseG64x60R2,zqmScoreCaseG64x60R3,zqmScoreCaseG64x60R4,zqmScoreCaseG64x60R5,zqmScoreCaseG64x60R6,zqmScoreCaseG64x60R7,zqmScoreCaseG64x60R29,zqmScoreCaseG64x60R39,zqmScoreCaseG64x60R40,zqmScoreCaseG64x60R41,zqmScoreCaseG64x60R13,zqmScoreCaseG64x60R42,zqmScoreCaseG64x60R43,zqmScoreCaseG64x60R38,zqmScoreCaseG64x60R18,zqmScoreCaseG64x60R19] [1392500473295887194174,1053764226113664,1034743523433854976,209689242752092192,220217164708522368,24050296411144448,220217164708522368,-48100592822288896,52615940675932960,6012574102786112,7286298365247072,5320782336072000,50893190016,22321559808,46088862920029056,42036618699527820,4779320068522845,857676149141983872,-48100592822288896,234514059114876288] rfl (by decide +kernel) ⟨gate.short63,b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,band.cc,fee,prG64new8792,prG64new8732,mn,step711,step712,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · apply le_of_not_gt; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,joint,cr,xr,sr,back] 24 6400441388232808256167147567739030487376482713 [zqmScoreCaseG64x60R20,zqmScoreCaseG64x60R1,zqmScoreCaseG64x60R2,zqmScoreCaseG64x60R3,zqmScoreCaseG64x60R4,zqmScoreCaseG64x60R5,zqmScoreCaseG64x60R6,zqmScoreCaseG64x60R7,zqmScoreCaseG64x60R13,zqmScoreCaseG64x60R9,zqmScoreCaseG64x60R10,zqmScoreCaseG64x60R11,zqmScoreCaseG64x60R12,zqmScoreCaseG64x60R35,zqmScoreCaseG64x60R44,zqmScoreCaseG64x60R45,zqmScoreCaseG64x60R36,zqmScoreCaseG64x60R14,zqmScoreCaseG64x60R46,zqmScoreCaseG64x60R18,zqmScoreCaseG64x60R19] [1751412910611600424922514869222554072809576,2570907569309270231027903473928274813912,546496991934288180855292022022400873187,570395442701247298523319808201245769944,62662517896124341976583436947896782588,570395442701247298523319808201245769944,-125325035792248683953166873895793565176,124217888613431159035470555741983878862,15665629474031085494145859236974195647,100237983679120568839213888491428053872,6854732341751221289701542974642400,13982121913478206214560983566620504050,49813348497482210648196687355822854,12965505009692824520338293035273003094,4745729754530737189778674210620360,137094646835024425794030859492848,4325259738487507975686507994608,67757296373660472842321427768,305986499663865482358267048,529808896380886035431795224448625888984,-125325035792248683953166873895793565176,559534072349848978118465659915832298036] rfl (by decide +kernel) ⟨b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,mn,band.cap,band.cc,band.xx,fee,gate.cross3,mark0,p0,p1,p2,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · apply le_of_not_gt; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,joint,cr,xr,sr,back] 24 3813425872423025078131618265206641856023576741 [zqmScoreCaseG64x60R20,zqmScoreCaseG64x60R21,zqmScoreCaseG64x60R1,zqmScoreCaseG64x60R2,zqmScoreCaseG64x60R3,zqmScoreCaseG64x60R4,zqmScoreCaseG64x60R5,zqmScoreCaseG64x60R7,zqmScoreCaseG64x60R13,zqmScoreCaseG64x60R9,zqmScoreCaseG64x60R10,zqmScoreCaseG64x60R11,zqmScoreCaseG64x60R12,zqmScoreCaseG64x60R35,zqmScoreCaseG64x60R47,zqmScoreCaseG64x60R45,zqmScoreCaseG64x60R36,zqmScoreCaseG64x60R14,zqmScoreCaseG64x60R48,zqmScoreCaseG64x60R18,zqmScoreCaseG64x60R19] [19033419131847349611283942871854872955268768,2642145069581233421770008890178598989376,208957869620180759954784406574691945748,208401993557225382489879842076681809043,269468791973207732323483273434843459452,451159204990980774542453434615929520088,269468791973207732323483273434843459452,-484402670741600029175338056082475148680,60550333842700003646917257010309393585,44920320834908037677835817202813517504,78516052175641908281553756460800,16165400453420160271539581870565220620,363217774179355608324026178718573268,8973672586479537924027540371081548380,3251004972491266825249865593897280,1570321043512838165631075129216,520942636553437735501346410720,3517871571856495360858618065328,3530844452458683979169328,841460101652972099354002239978636000384,-484402670741600029175338056082475148680,451159204990980774542453434615929520088] rfl (by decide +kernel) ⟨b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,mn,band.cap,band.cc,band.xx,fee,gate.cross3,mark1,p0,p1,p2,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · apply lt_of_not_ge; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,joint,cr,xr,sr,back] 24 15975057511342465452277959412181289669 [zqmScoreCaseG64x60R20,zqmScoreCaseG64x60R0,zqmScoreCaseG64x60R21,zqmScoreCaseG64x60R1,zqmScoreCaseG64x60R2,zqmScoreCaseG64x60R3,zqmScoreCaseG64x60R4,zqmScoreCaseG64x60R5,zqmScoreCaseG64x60R7,zqmScoreCaseG64x60R13,zqmScoreCaseG64x60R9,zqmScoreCaseG64x60R10,zqmScoreCaseG64x60R11,zqmScoreCaseG64x60R12,zqmScoreCaseG64x60R35,zqmScoreCaseG64x60R36,zqmScoreCaseG64x60R14,zqmScoreCaseG64x60R15,zqmScoreCaseG64x60R49,zqmScoreCaseG64x60R18,zqmScoreCaseG64x60R19] [69534211707539350629948651989386624,8737966300499446732767686647712,942728784145318357280803442304,1148759402418436762713220122852,1148193204071896824352940035395,1147933573451956493483189342060,2240477723783807607602147518120,1147933573451956493483189342060,-2183436642730741689777854790536,272929580341342711222231848817,261703763234812247516105798152,15724922114804163995537600,71231477301320270538334981204,2570306636997655527745358788,45099072206303587552085993932,13691417691863508984861440,13857991252644673761488,710540434694487152,314498442296083279910752,1137266300484607180521537078208,-2183436642730741689777854790536,2240477723783807607602147518120] rfl (by decide +kernel) ⟨b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,mn,band.cap,band.cc,band.xx,fee,gate.cross3,p1,p2,G64lowi0b068,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · rcases band.layer64 rfl with next69|next69|next69
      · rcases band.low6471 rfl with ff72|step710|⟨step710,step711⟩
        ·exact False.elim ((not_lt.mpr next69) ff72)
        ·apply le_of_not_gt; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,cr,sr,joint,back,xr] 24 132168438439605863 [zqmScoreCaseG64x60R8,zqmScoreCaseG64x60R20,zqmScoreCaseG64x60R0,zqmScoreCaseG64x60R1,zqmScoreCaseG64x60R2,zqmScoreCaseG64x60R3,zqmScoreCaseG64x60R50,zqmScoreCaseG64x60R4,zqmScoreCaseG64x60R5,zqmScoreCaseG64x60R6,zqmScoreCaseG64x60R7,zqmScoreCaseG64x60R29,zqmScoreCaseG64x60R39,zqmScoreCaseG64x60R40,zqmScoreCaseG64x60R13,zqmScoreCaseG64x60R51,zqmScoreCaseG64x60R52,zqmScoreCaseG64x60R18,zqmScoreCaseG64x60R19] [14449381424504,86888678,80411788836,364100704,10307753092,10952629464,1167613580,6150977112,10952629464,-2335227160,2688200137,291903395,337128855,267688344,3444,5426536878,30764924820,34136909336,-8486204272,11920414128] rfl (by decide +kernel) ⟨gate.short41b,b.n0,b.n3,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.r0,band.cc,fee,prG64new8792,mn,step710,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
        ·apply le_of_not_gt; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,cr,sr,joint,back,xr] 24 4229602514029532865 [zqmScoreCaseG64x60R8,zqmScoreCaseG64x60R20,zqmScoreCaseG64x60R0,zqmScoreCaseG64x60R1,zqmScoreCaseG64x60R2,zqmScoreCaseG64x60R3,zqmScoreCaseG64x60R4,zqmScoreCaseG64x60R5,zqmScoreCaseG64x60R6,zqmScoreCaseG64x60R7,zqmScoreCaseG64x60R29,zqmScoreCaseG64x60R39,zqmScoreCaseG64x60R40,zqmScoreCaseG64x60R13,zqmScoreCaseG64x60R53,zqmScoreCaseG64x60R54,zqmScoreCaseG64x60R52,zqmScoreCaseG64x60R18,zqmScoreCaseG64x60R19] [459898451194048,2780437696,2573177242752,11651222528,329848098944,350484142848,37363634560,350484142848,-74727269120,86022404384,9340908640,10788123360,8566027008,110208,75233546304,90724402587,7691231205,1092381098752,-74727269120,381453252096] rfl (by decide +kernel) ⟨gate.short41b,b.n0,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,band.cc,fee,prG64new8792,mn,step710,step711,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      · apply le_of_not_gt; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,cr,xr,sr,joint,back] 24 1532468406728903953 [zqmScoreCaseG64x60R20,zqmScoreCaseG64x60R0,zqmScoreCaseG64x60R1,zqmScoreCaseG64x60R2,zqmScoreCaseG64x60R3,zqmScoreCaseG64x60R4,zqmScoreCaseG64x60R5,zqmScoreCaseG64x60R6,zqmScoreCaseG64x60R7,zqmScoreCaseG64x60R8,zqmScoreCaseG64x60R29,zqmScoreCaseG64x60R30,zqmScoreCaseG64x60R23,zqmScoreCaseG64x60R13,zqmScoreCaseG64x60R31,zqmScoreCaseG64x60R32,zqmScoreCaseG64x60R52,zqmScoreCaseG64x60R18,zqmScoreCaseG64x60R19] [4141936967614906,805470725508,389419211540,163573837882,170500391166,16901227952,170500391166,-33802455904,36503702200,4225306988,946724788,3248717451,202254927,3712955736,27770100771,3444,491247797313,178484564452,-33802455904,162916036752] rfl (by decide +kernel) ⟨b.n0,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,gate.short41b,band.cc,band.xx,fee,mn,p2,next69,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      · apply le_of_not_gt; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,cr,xr,sr,joint,back] 24 83390924128303820011093741 [zqmScoreCaseG64x60R20,zqmScoreCaseG64x60R0,zqmScoreCaseG64x60R21,zqmScoreCaseG64x60R1,zqmScoreCaseG64x60R2,zqmScoreCaseG64x60R3,zqmScoreCaseG64x60R4,zqmScoreCaseG64x60R5,zqmScoreCaseG64x60R7,zqmScoreCaseG64x60R8,zqmScoreCaseG64x60R29,zqmScoreCaseG64x60R30,zqmScoreCaseG64x60R23,zqmScoreCaseG64x60R55,zqmScoreCaseG64x60R13,zqmScoreCaseG64x60R31,zqmScoreCaseG64x60R34,zqmScoreCaseG64x60R52,zqmScoreCaseG64x60R18,zqmScoreCaseG64x60R19] [10861392720414284122160,61173709294133427088,277591354102171296,6135233649493564084,7330503998384300657,2197133781789696540,9068588058976195008,2197133781789696540,-5866708818965261848,733338602370657731,66101156981135176,256472425708586108,314438993176,203646979309585504,2619988252336,1788579463701295216,5354272,2340410615923351608,25969586842707607360,-5866708818965261848,9068588058976195008] rfl (by decide +kernel) ⟨b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,gate.short41b,band.cc,band.xx,fee,prG64new8792,mn,p2,next69,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · apply le_of_not_gt; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,0,x 13,joint,cr,xr,sr,back] 24 103083273910511559560209917582386400375910127667 [zqmScoreCaseG64x60R20,zqmScoreCaseG64x60R0,zqmScoreCaseG64x60R1,zqmScoreCaseG64x60R3,zqmScoreCaseG64x60R56,zqmScoreCaseG64x60R5,zqmScoreCaseG64x60R7,zqmScoreCaseG64x60R57,zqmScoreCaseG64x60R13,zqmScoreCaseG64x60R9,zqmScoreCaseG64x60R10,zqmScoreCaseG64x60R11,zqmScoreCaseG64x60R12,zqmScoreCaseG64x60R35,zqmScoreCaseG64x60R44,zqmScoreCaseG64x60R45,zqmScoreCaseG64x60R36,zqmScoreCaseG64x60R14,zqmScoreCaseG64x60R58,zqmScoreCaseG64x60R18,zqmScoreCaseG64x60R19] [630695769374152025545340629527459834513445200,71094715334372078288441509074583886204724,6973275334008983416658277525286764107544,9332463081108677996799108053784456156542,991191756314940575705897477053916657656,13646731184600186971450587464933249867360,-15629114697230068122862382419041083182672,247797939078735143926474369263479164414,974766513185727640817899104638089276240,2607054659885851349857594042593583113894,27958571233267065508790961716876400,208487625850915585814462030050468145220,8177285977880525049114484800943074030,196846808759585035857809279989039579806,87055014852868919504240735273830644,559171424665341310175819234337528,8071179046015606682068503731304,11775294647688299213025475138944,117471827223851853202990451394480,2792642440045707076448475242297810579979,-8805749104929974637137088686574458248992,8789323861800761702249090314158630867576] rfl (by decide +kernel) ⟨b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.r0,b.r3,mn,band.cap,band.cc,band.xx,fee,gate.cross3,mark0,p0,p1,p2,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · apply le_of_not_gt; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,0,x 13,joint,cr,xr,sr,back] 24 1049970069738459293235581535 [zqmScoreCaseG64x60R20,zqmScoreCaseG64x60R0,zqmScoreCaseG64x60R1,zqmScoreCaseG64x60R3,zqmScoreCaseG64x60R56,zqmScoreCaseG64x60R5,zqmScoreCaseG64x60R6,zqmScoreCaseG64x60R7,zqmScoreCaseG64x60R57,zqmScoreCaseG64x60R13,zqmScoreCaseG64x60R9,zqmScoreCaseG64x60R10,zqmScoreCaseG64x60R11,zqmScoreCaseG64x60R12,zqmScoreCaseG64x60R8,zqmScoreCaseG64x60R14,zqmScoreCaseG64x60R15,zqmScoreCaseG64x60R59,zqmScoreCaseG64x60R18,zqmScoreCaseG64x60R19] [5891995604193035163757416,539703108328348680156,566014427136954535500,27052960980268275359,33001124004387542248,148945993209915516944,-214948241218690601440,9421006997421992583,8250281001096885562,10638999514993965496,55273779520924197177,94773347038800,3098465952341453874,196091818168228794,3545873446757583816,733020030069253002,3220028521200,1895466940776,153100059492872368278,-140475244613732842968,155797148114027236548] rfl (by decide +kernel) ⟨b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,band.xx,fee,gate.short41b,p2,G64lowi0b068,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · rcases band.layer64 rfl with next69|next69|next69
      · apply lt_of_not_ge; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,joint,cr,sr,back,xr] 24 451142891015056315 [zqmScoreCaseG64x60R20,zqmScoreCaseG64x60R28,zqmScoreCaseG64x60R21,zqmScoreCaseG64x60R1,zqmScoreCaseG64x60R2,zqmScoreCaseG64x60R3,zqmScoreCaseG64x60R4,zqmScoreCaseG64x60R6,zqmScoreCaseG64x60R22,zqmScoreCaseG64x60R9,zqmScoreCaseG64x60R10,zqmScoreCaseG64x60R23,zqmScoreCaseG64x60R13,zqmScoreCaseG64x60R25,zqmScoreCaseG64x60R26,zqmScoreCaseG64x60R60,zqmScoreCaseG64x60R19] [116104386100668,405714682192,1901298844,11799946316,58749528779,71665950760,11799946316,71665950760,12916421981,270263170,126370141920,926662044,548920548,4562722956,8976,91866568295,19998494564,23468645112] rfl (by decide +kernel) ⟨b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,gate.short63,band.cap,band.cc,fee,mn,prG64new8732,next69,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      · apply lt_of_not_ge; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,cr,xr,sr,joint,back] 24 593356068832269375 [zqmScoreCaseG64x60R20,zqmScoreCaseG64x60R28,zqmScoreCaseG64x60R0,zqmScoreCaseG64x60R1,zqmScoreCaseG64x60R2,zqmScoreCaseG64x60R4,zqmScoreCaseG64x60R6,zqmScoreCaseG64x60R8,zqmScoreCaseG64x60R29,zqmScoreCaseG64x60R30,zqmScoreCaseG64x60R23,zqmScoreCaseG64x60R13,zqmScoreCaseG64x60R31,zqmScoreCaseG64x60R32,zqmScoreCaseG64x60R60,zqmScoreCaseG64x60R19] [356247349598500,410705563604,92540082802,106879295610,74486234500,93673473500,93673473500,19187239000,340844859,943297750,58726750,1078094000,8063327750,1000,116874666250,14722324000,47304308000] rfl (by decide +kernel) ⟨b.n0,b.n1,b.n3,b.p9,b.p10,b.p15,b.p17,gate.short41b,band.cc,band.xx,fee,mn,p2,next69,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      · have paySB73G64x902n0tr:=sharedQuote8 ⟨by decide,by decide,by decide,SB73G64x902n0tr⟩
        have triple73:=band.triple64x73 rfl
        have cc73:=band.cutAll73 (by decide)
        norm_num at cc73
        apply lt_of_not_ge; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,x 9,0,sr,cr,joint,back,xr] 24 164362025151166277 [zqmScoreCaseG64x60R61,zqmScoreCaseG64x60R13,zqmScoreCaseG64x60R62,zqmScoreCaseG64x60R20,zqmScoreCaseG64x60R28,zqmScoreCaseG64x60R21,zqmScoreCaseG64x60R1,zqmScoreCaseG64x60R2,zqmScoreCaseG64x60R3,zqmScoreCaseG64x60R4,zqmScoreCaseG64x60R5,zqmScoreCaseG64x60R7,zqmScoreCaseG64x60R63,zqmScoreCaseG64x60R64,zqmScoreCaseG64x60R65,zqmScoreCaseG64x60R0,zqmScoreCaseG64x60R60,zqmScoreCaseG64x60R18,zqmScoreCaseG64x60R19] [402015356800,275609300,1825476300,130110688,199020155200,33129028000,24159235500,26733427925,15718009700,30453760200,15718009700,-12589049400,1573631175,842427700,100,18665561600,1400294400,9335296000,-12589049400,11783168200] rfl (by decide +kernel) ⟨fee,mn,gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,cc73,paySB73G64x902n0tr,triple73,b.n3,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · left
      apply le_of_not_gt; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,x 11,x 16,0,x 13,joint,cr,xr,sr,back] 24 98934591324998218224407897525834588125747244763 [zqmScoreCaseG64x60R20,zqmScoreCaseG64x60R0,zqmScoreCaseG64x60R1,zqmScoreCaseG64x60R3,zqmScoreCaseG64x60R56,zqmScoreCaseG64x60R5,zqmScoreCaseG64x60R7,zqmScoreCaseG64x60R57,zqmScoreCaseG64x60R13,zqmScoreCaseG64x60R9,zqmScoreCaseG64x60R10,zqmScoreCaseG64x60R11,zqmScoreCaseG64x60R12,zqmScoreCaseG64x60R35,zqmScoreCaseG64x60R44,zqmScoreCaseG64x60R45,zqmScoreCaseG64x60R36,zqmScoreCaseG64x60R14,zqmScoreCaseG64x60R66,zqmScoreCaseG64x60R18,zqmScoreCaseG64x60R19] [112110446184984358570088122458483303243084837,71094715334372078288441509074583886204724,6973275334008983416658277525286764107544,9332463081108677996799108053784456156542,991191756314940575705897477053916657656,13646731184600186971450587464933249867360,-15629114697230068122862382419041083182672,247797939078735143926474369263479164414,974766513185727640817899104638089276240,2607054659885851349857594042593583113894,27958571233267065508790961716876400,208487625850915585814462030050468145220,8177285977880525049114484800943074030,196846808759585035857809279989039579806,87055014852868919504240735273830644,559171424665341310175819234337528,8071179046015606682068503731304,11775294647688299213025475138944,117471827223851853202990451394480,2792642440045707076448475242297810579979,-8805749104929974637137088686574458248992,8789323861800761702249090314158630867576] rfl (by decide +kernel) ⟨b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.r0,b.r3,mn,band.cap,band.cc,band.xx,fee,gate.cross3,mark0,p0,p1,p2,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
  rw[max_eq_right cut] at fee
  have G64lowi0b068:=sharedQuote7 ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact priceG64lowi0b0x68⟩
  constructor
  · apply le_of_not_gt; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,joint,cr,xr,sr,back] 24 229650970173620993623318366850215 [zqmScoreCaseG64x60R0,zqmScoreCaseG64x60R21,zqmScoreCaseG64x60R1,zqmScoreCaseG64x60R2,zqmScoreCaseG64x60R3,zqmScoreCaseG64x60R4,zqmScoreCaseG64x60R8,zqmScoreCaseG64x60R9,zqmScoreCaseG64x60R10,zqmScoreCaseG64x60R11,zqmScoreCaseG64x60R67,zqmScoreCaseG64x60R13,zqmScoreCaseG64x60R14,zqmScoreCaseG64x60R68,zqmScoreCaseG64x60R15,zqmScoreCaseG64x60R16,zqmScoreCaseG64x60R17,zqmScoreCaseG64x60R19] [256902399141381107654457339716,1529080754817913516432932,68337989990260924758756250,21959366453998713955813750,21959366453998713955813750,68337989990260924758756250,21959366453998713955813750,180594712888519277429140,1249363259748784517570120,750095321301688118880545,84944802989161574702516,911128243594713978922624,20668228003617581916846605,3989935346709704,1958147725245012619414875,22970778131255966536,69866114150000572,229835496775568359978939404,42554616693497764025783524] rfl (by decide +kernel) ⟨b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,band.cap,band.cc,band.xx,fee,mn,p2,cut,G64lowi0b068,prG64new8792,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
  · rcases band.layer64 rfl with next69|next69|next69
    · apply le_of_not_gt; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,joint,cr,sr,back,xr] 24 530343821080744923614603 [zqmScoreCaseG64x60R20,zqmScoreCaseG64x60R21,zqmScoreCaseG64x60R1,zqmScoreCaseG64x60R2,zqmScoreCaseG64x60R3,zqmScoreCaseG64x60R4,zqmScoreCaseG64x60R22,zqmScoreCaseG64x60R9,zqmScoreCaseG64x60R10,zqmScoreCaseG64x60R69,zqmScoreCaseG64x60R24,zqmScoreCaseG64x60R25,zqmScoreCaseG64x60R13,zqmScoreCaseG64x60R68,zqmScoreCaseG64x60R26,zqmScoreCaseG64x60R27,zqmScoreCaseG64x60R19] [253364690100656060172,758748415411693396,148698385898579146,59862757949459854,59862757949459854,148698385898579146,59862757949459854,417122287696078,478048235097886680,3500629546245053,2076540750116250,146726484,33769301192,47214602703507911,5030179208348967,215131676739369540,339496809035368616,88801049479091212] rfl (by decide +kernel) ⟨b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short63,band.cap,band.cc,fee,prG64new8792,prG64new8732,mn,cut,next69,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · apply le_of_not_gt; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,cr,xr,sr,joint,back] 24 307528722131936463 [zqmScoreCaseG64x60R20,zqmScoreCaseG64x60R28,zqmScoreCaseG64x60R21,zqmScoreCaseG64x60R1,zqmScoreCaseG64x60R2,zqmScoreCaseG64x60R3,zqmScoreCaseG64x60R4,zqmScoreCaseG64x60R8,zqmScoreCaseG64x60R29,zqmScoreCaseG64x60R30,zqmScoreCaseG64x60R69,zqmScoreCaseG64x60R13,zqmScoreCaseG64x60R31,zqmScoreCaseG64x60R68,zqmScoreCaseG64x60R32,zqmScoreCaseG64x60R27,zqmScoreCaseG64x60R19] [3300582600182500,256886722452,89242282226,78317624000,33215509500,33215509500,78317624000,33215509500,223066267,943297750,58726750,1078094000,23569985750,1000,2569530000,142638733250,175779771930,47304308000] rfl (by decide +kernel) ⟨b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,band.cc,band.xx,fee,mn,p2,cut,next69,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · apply le_of_not_gt; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,cr,xr,sr,joint,back] 24 17877441166695927414041549 [zqmScoreCaseG64x60R20,zqmScoreCaseG64x60R21,zqmScoreCaseG64x60R1,zqmScoreCaseG64x60R2,zqmScoreCaseG64x60R3,zqmScoreCaseG64x60R4,zqmScoreCaseG64x60R8,zqmScoreCaseG64x60R22,zqmScoreCaseG64x60R29,zqmScoreCaseG64x60R30,zqmScoreCaseG64x60R69,zqmScoreCaseG64x60R33,zqmScoreCaseG64x60R13,zqmScoreCaseG64x60R31,zqmScoreCaseG64x60R68,zqmScoreCaseG64x60R34,zqmScoreCaseG64x60R27,zqmScoreCaseG64x60R19] [24739424756106283266800,25670978783656190000,4996638733440320000,2013212166821951000,2013212166821951000,4996638733440320000,2013212166821951000,6959326435205819,7060375365318723,117807833704949500,138125316000,69786253699918500,1141109866000,1586564446613470000,2352000,169056049910596500,803265461857911000,11243641917287163532,2983656544821083000] rfl (by decide +kernel) ⟨b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,gate.short63,band.cc,band.xx,fee,prG64new8732,mn,p2,cut,next69,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
  · apply le_of_not_gt; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,joint,cr,xr,sr,back] 24 19786997870345710839171064988842844483 [zqmScoreCaseG64x60R20,zqmScoreCaseG64x60R0,zqmScoreCaseG64x60R21,zqmScoreCaseG64x60R1,zqmScoreCaseG64x60R2,zqmScoreCaseG64x60R3,zqmScoreCaseG64x60R4,zqmScoreCaseG64x60R13,zqmScoreCaseG64x60R9,zqmScoreCaseG64x60R10,zqmScoreCaseG64x60R11,zqmScoreCaseG64x60R67,zqmScoreCaseG64x60R68,zqmScoreCaseG64x60R35,zqmScoreCaseG64x60R36,zqmScoreCaseG64x60R14,zqmScoreCaseG64x60R15,zqmScoreCaseG64x60R37,zqmScoreCaseG64x60R19] [106802706632418877431528559066091856,9307104648591150301355692012888,4680540074871065525589011078272,5390393864945657360089745914596,162975169244094944881366438052,2908529082178674903156197732756,5390393864945657360089745914596,2908529082178674903156197732756,1652551974724550668748927093221,6162233164360340618352400,91794411660329174131675419715,2481752083572210778582197191,51917517913170360771721864165,763568172353094992195855021867,13852291981314084568217056,19917766398391700117228,278469748580033700,123244663287206812367048,4264748626817276926955764043280,2617237090323378717176711130902] rfl (by decide +kernel) ⟨b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,p1,p2,G64lowi0b068,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
  · rcases band.price64 rfl with step710|step710|⟨step710,_,step711,step712⟩
    ·apply le_of_not_gt; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,joint,cr,sr,back,xr] 24 15029622975700405676299 [zqmScoreCaseG64x60R22,zqmScoreCaseG64x60R20,zqmScoreCaseG64x60R21,zqmScoreCaseG64x60R1,zqmScoreCaseG64x60R2,zqmScoreCaseG64x60R3,zqmScoreCaseG64x60R4,zqmScoreCaseG64x60R6,zqmScoreCaseG64x60R9,zqmScoreCaseG64x60R10,zqmScoreCaseG64x60R69,zqmScoreCaseG64x60R24,zqmScoreCaseG64x60R25,zqmScoreCaseG64x60R13,zqmScoreCaseG64x60R26,zqmScoreCaseG64x60R38,zqmScoreCaseG64x60R19] [771946111127458324,10976710688684,10778578369102656,3239014989205736,1581796133562649,1715304977877372,3239014989205736,1715304977877372,133508844314723,12744853516060920,75898941304657,55424816000750,530137396,232516248,1145190114092636,5735406977055260,8934126553562332,2442854782446628] rfl (by decide +kernel) ⟨gate.short63,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,band.cap,band.cc,fee,prG64new8792,prG64new8732,mn,step710,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    ·apply le_of_not_gt; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,joint,cr,xr,sr,back] 24 2048889925970344281529439 [zqmScoreCaseG64x60R8,zqmScoreCaseG64x60R20,zqmScoreCaseG64x60R21,zqmScoreCaseG64x60R1,zqmScoreCaseG64x60R2,zqmScoreCaseG64x60R3,zqmScoreCaseG64x60R4,zqmScoreCaseG64x60R6,zqmScoreCaseG64x60R9,zqmScoreCaseG64x60R10,zqmScoreCaseG64x60R11,zqmScoreCaseG64x60R67,zqmScoreCaseG64x60R13,zqmScoreCaseG64x60R14,zqmScoreCaseG64x60R15,zqmScoreCaseG64x60R32,zqmScoreCaseG64x60R38,zqmScoreCaseG64x60R19] [11264493934016950044840,1445001586317055,830435989080716490,418099249278286570,222332980144149000,238746692891367386,418099249278286570,238746692891367386,16413712747218386,2163437242600,6080615983379573,451404278739913,7055448866744932,139233521938050849,4969455400,43268744852,708822879845343493,873496592969750290,314423327465281746] rfl (by decide +kernel) ⟨gate.short41b,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,band.cap,band.cc,band.xx,fee,mn,p2,G64lowi0b068,step710,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    ·apply le_of_not_gt; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,cr,sr,joint,back,xr] 24 482849647200052224280367 [zqmScoreCaseG64x60R22,zqmScoreCaseG64x60R20,zqmScoreCaseG64x60R21,zqmScoreCaseG64x60R1,zqmScoreCaseG64x60R2,zqmScoreCaseG64x60R3,zqmScoreCaseG64x60R4,zqmScoreCaseG64x60R6,zqmScoreCaseG64x60R29,zqmScoreCaseG64x60R70,zqmScoreCaseG64x60R40,zqmScoreCaseG64x60R41,zqmScoreCaseG64x60R13,zqmScoreCaseG64x60R42,zqmScoreCaseG64x60R43,zqmScoreCaseG64x60R38,zqmScoreCaseG64x60R19] [466891064988031262058,351254742037888,344914507811284992,103648479654583552,50617476274004768,54889759292075904,103648479654583552,54889759292075904,4272283018071136,2428766121749024,1773594112024000,16964396672,7440519936,36646083650964352,14012206233175940,1593106689507615,285892049713994624,78171353038292096] rfl (by decide +kernel) ⟨gate.short63,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,band.cc,fee,prG64new8792,prG64new8732,mn,step711,step712,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
  · apply le_of_not_gt; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,joint,cr,xr,sr,back] 24 893104339569568150786483078622063433565682539 [zqmScoreCaseG64x60R20,zqmScoreCaseG64x60R21,zqmScoreCaseG64x60R1,zqmScoreCaseG64x60R2,zqmScoreCaseG64x60R3,zqmScoreCaseG64x60R4,zqmScoreCaseG64x60R13,zqmScoreCaseG64x60R9,zqmScoreCaseG64x60R10,zqmScoreCaseG64x60R11,zqmScoreCaseG64x60R67,zqmScoreCaseG64x60R68,zqmScoreCaseG64x60R35,zqmScoreCaseG64x60R44,zqmScoreCaseG64x60R45,zqmScoreCaseG64x60R36,zqmScoreCaseG64x60R14,zqmScoreCaseG64x60R46,zqmScoreCaseG64x60R19] [295888933774137254842009630047809799579196,428484594884878371837983912321379135652,155549147561493330023762274215932270156,62547035816460627556230648094915734564,64103697228418220404827022277529132468,155549147561493330023762274215932270156,64103697228418220404827022277529132468,47853065031446011641877980196884785887,1142455390291870214950257162440400,2330353652246367702426830594436750675,8302224749580368441366114559303809,2160917501615470753389715505878833849,5215724398873601127999079377767437387,790954959088456198296445701770060,22849107805837404299005143248808,720876623081251329281084665768,11292882728943412140386904628,50997749943977580393044508,88301482730147672571965870741437648164,93255678724974829686410943319305383006] rfl (by decide +kernel) ⟨b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,mark0,p0,p1,p2,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
  · apply le_of_not_gt; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,joint,cr,xr,sr,back] 24 953419689362586372159488050669994010832900231 [zqmScoreCaseG64x60R20,zqmScoreCaseG64x60R21,zqmScoreCaseG64x60R1,zqmScoreCaseG64x60R2,zqmScoreCaseG64x60R3,zqmScoreCaseG64x60R4,zqmScoreCaseG64x60R13,zqmScoreCaseG64x60R9,zqmScoreCaseG64x60R10,zqmScoreCaseG64x60R11,zqmScoreCaseG64x60R67,zqmScoreCaseG64x60R68,zqmScoreCaseG64x60R35,zqmScoreCaseG64x60R47,zqmScoreCaseG64x60R45,zqmScoreCaseG64x60R36,zqmScoreCaseG64x60R14,zqmScoreCaseG64x60R48,zqmScoreCaseG64x60R19] [4766105225693703003287791126861037841196072,660536267395308355442502222544649747344,233890468933145200929447872674601167192,6687748007281342887282017761438407072,127917531836001936727788075369020258448,233890468933145200929447872674601167192,127917531836001936727788075369020258448,71780414051427013066376211311012772961,19629013043910477070388439115200,4041350113355040067884895467641305155,90804443544838902081006544679643317,2243418146619884481006885092770387095,33629316083261389874834635897064748445,812751243122816706312466398474320,392580260878209541407768782304,130235659138359433875336602680,879467892964123840214654516332,882711113114670994792332,210365025413243024838500559994659000096,112789801247745193635613358653982380022] rfl (by decide +kernel) ⟨b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,mark1,p0,p1,p2,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
  · apply lt_of_not_ge; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,joint,cr,xr,sr,back] 24 3994049318652639828381191772811372591 [zqmScoreCaseG64x60R20,zqmScoreCaseG64x60R0,zqmScoreCaseG64x60R21,zqmScoreCaseG64x60R1,zqmScoreCaseG64x60R2,zqmScoreCaseG64x60R3,zqmScoreCaseG64x60R4,zqmScoreCaseG64x60R13,zqmScoreCaseG64x60R9,zqmScoreCaseG64x60R10,zqmScoreCaseG64x60R11,zqmScoreCaseG64x60R67,zqmScoreCaseG64x60R68,zqmScoreCaseG64x60R35,zqmScoreCaseG64x60R36,zqmScoreCaseG64x60R14,zqmScoreCaseG64x60R15,zqmScoreCaseG64x60R49,zqmScoreCaseG64x60R19] [17418487913168529524523608673995232,2184491575124861683191921661928,235682196036329589320200860576,1105978591628637324345000577164,82351115761967172671561122236,559912973704331834593029184332,1105978591628637324345000577164,559912973704331834593029184332,338355521150045773101258298355,3931230528701040998884400,17807869325330067634583745301,642576659249413881936339697,11274768051575896888021498483,137632363722431948565973867021,3422854422965877246215360,3464497813161168440372,177635108673621788,78624610574020819977688,284316575121151795130384269552,560119430945951901900536879530] rfl (by decide +kernel) ⟨b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,p1,p2,G64lowi0b068,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
  · rcases band.layer64 rfl with next69|next69|next69
    · rcases band.low6471 rfl with ff72|step710|⟨step710,step711⟩
      ·exact False.elim ((not_lt.mpr next69) ff72)
      ·apply le_of_not_gt; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,cr,sr,joint,back,xr] 24 109622309005385919 [zqmScoreCaseG64x60R8,zqmScoreCaseG64x60R20,zqmScoreCaseG64x60R0,zqmScoreCaseG64x60R21,zqmScoreCaseG64x60R1,zqmScoreCaseG64x60R2,zqmScoreCaseG64x60R3,zqmScoreCaseG64x60R50,zqmScoreCaseG64x60R4,zqmScoreCaseG64x60R29,zqmScoreCaseG64x60R70,zqmScoreCaseG64x60R40,zqmScoreCaseG64x60R13,zqmScoreCaseG64x60R68,zqmScoreCaseG64x60R51,zqmScoreCaseG64x60R52,zqmScoreCaseG64x60R18,zqmScoreCaseG64x60R19] [14942925580280,86888678,80411788836,364100704,19632041562,6743842770,6743842770,19632041562,6150977112,6743842770,337128855,267688344,3444,9282350595,643553589,30764924820,34136909336,-6150977112,11920414128] rfl (by decide +kernel) ⟨gate.short41b,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,band.cc,fee,prG64new8792,mn,cut,step710,qNeg,(div_mul_cancel₀ (x 18 - x 19) (by decide : (2:ℚ) ≠ 0)),(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
      ·apply le_of_not_gt; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,cr,sr,joint,back,xr] 24 3508126372134494657 [zqmScoreCaseG64x60R8,zqmScoreCaseG64x60R20,zqmScoreCaseG64x60R0,zqmScoreCaseG64x60R21,zqmScoreCaseG64x60R1,zqmScoreCaseG64x60R2,zqmScoreCaseG64x60R3,zqmScoreCaseG64x60R4,zqmScoreCaseG64x60R29,zqmScoreCaseG64x60R70,zqmScoreCaseG64x60R40,zqmScoreCaseG64x60R13,zqmScoreCaseG64x60R68,zqmScoreCaseG64x60R53,zqmScoreCaseG64x60R54,zqmScoreCaseG64x60R52,zqmScoreCaseG64x60R19] [475691864178880,2780437696,2573177242752,11651222528,628225329984,215802968640,215802968640,628225329984,215802968640,10788123360,8566027008,110208,198619585248,20593714848,90724402587,7691231205,1092381098752,381453252096] rfl (by decide +kernel) ⟨gate.short41b,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,band.cc,fee,prG64new8792,mn,cut,step710,step711,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · apply le_of_not_gt; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,cr,xr,sr,joint,back] 24 1226310301109823329 [zqmScoreCaseG64x60R20,zqmScoreCaseG64x60R0,zqmScoreCaseG64x60R21,zqmScoreCaseG64x60R1,zqmScoreCaseG64x60R2,zqmScoreCaseG64x60R3,zqmScoreCaseG64x60R4,zqmScoreCaseG64x60R8,zqmScoreCaseG64x60R29,zqmScoreCaseG64x60R30,zqmScoreCaseG64x60R69,zqmScoreCaseG64x60R13,zqmScoreCaseG64x60R31,zqmScoreCaseG64x60R68,zqmScoreCaseG64x60R32,zqmScoreCaseG64x60R52,zqmScoreCaseG64x60R19] [4148772798674362,805470725508,389419211540,269725897056,114394214718,114394214718,269725897056,114394214718,946724788,3248717451,202254927,3712955736,81175030923,3444,8849461320,491247797313,178484564452,162916036752] rfl (by decide +kernel) ⟨b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,band.cc,band.xx,fee,mn,p2,cut,next69,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · apply le_of_not_gt; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,cr,xr,sr,joint,back] 24 20848496149033556482589307 [zqmScoreCaseG64x60R20,zqmScoreCaseG64x60R0,zqmScoreCaseG64x60R21,zqmScoreCaseG64x60R1,zqmScoreCaseG64x60R2,zqmScoreCaseG64x60R3,zqmScoreCaseG64x60R4,zqmScoreCaseG64x60R8,zqmScoreCaseG64x60R29,zqmScoreCaseG64x60R30,zqmScoreCaseG64x60R69,zqmScoreCaseG64x60R55,zqmScoreCaseG64x60R13,zqmScoreCaseG64x60R31,zqmScoreCaseG64x60R68,zqmScoreCaseG64x60R34,zqmScoreCaseG64x60R52,zqmScoreCaseG64x60R19] [2809215521207015220108,15293427323533356772,69397838525542824,3733824219485364214,1282622047818081866,1282622047818081866,3733824219485364214,1282622047818081866,16525289245283794,64118106427146527,78609748294,50911744827396376,654997063084,1180483468295981535,1338568,122397664441901219,585102653980837902,6492396710676901840,2267147014744048752] rfl (by decide +kernel) ⟨b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,band.cc,band.xx,fee,prG64new8792,mn,p2,cut,next69,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
  · apply le_of_not_gt; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,0,0,joint,cr,xr,sr,back] 24 22591341190405779209948828994474548731 [zqmScoreCaseG64x60R20,zqmScoreCaseG64x60R0,zqmScoreCaseG64x60R21,zqmScoreCaseG64x60R1,zqmScoreCaseG64x60R3,zqmScoreCaseG64x60R6,zqmScoreCaseG64x60R13,zqmScoreCaseG64x60R9,zqmScoreCaseG64x60R10,zqmScoreCaseG64x60R11,zqmScoreCaseG64x60R67,zqmScoreCaseG64x60R68,zqmScoreCaseG64x60R35,zqmScoreCaseG64x60R36,zqmScoreCaseG64x60R14,zqmScoreCaseG64x60R15,zqmScoreCaseG64x60R58,zqmScoreCaseG64x60R19] [134829916217107194576862093736433280,14018251631370518279138887668608,62478531675597790108781521712,1826934046664358903859633845264,1231162804306119237705233082254,1826934046664358903859633845264,475448595471594991726389906922,2428164801763546471886648963269,193642126019125782232400,34896977270413460163029170865,1645555222866490054106889661,31628409992748612225529686275,765483822930554202436945902735,15561191197105107361395656,3088719625882441898548,22424222692041046957020,3872842520382515644648,533093578352159615869470505410,1438678942863663772478589196882] rfl (by decide +kernel) ⟨b.n0,b.n3,b.p8,b.p9,b.p11,b.p17,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,p1,p2,G64lowi0b068,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
  · apply le_of_not_gt; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,joint,cr,xr,sr,back] 24 49746480980780728259685127 [zqmScoreCaseG64x60R20,zqmScoreCaseG64x60R0,zqmScoreCaseG64x60R21,zqmScoreCaseG64x60R2,zqmScoreCaseG64x60R3,zqmScoreCaseG64x60R4,zqmScoreCaseG64x60R6,zqmScoreCaseG64x60R13,zqmScoreCaseG64x60R9,zqmScoreCaseG64x60R10,zqmScoreCaseG64x60R11,zqmScoreCaseG64x60R67,zqmScoreCaseG64x60R68,zqmScoreCaseG64x60R8,zqmScoreCaseG64x60R14,zqmScoreCaseG64x60R15,zqmScoreCaseG64x60R59,zqmScoreCaseG64x60R19] [218841580411485388139332,19989004012161062228,20963497301368686500,5360484385926305010,1642792123071231598,5360484385926305010,1642792123071231598,1642792123071231598,6901037671749446206,3510123964400,114757998234868662,7262659932156622,131328646176206808,1504750312509148143,27148890002564926,119260315600,70202479288,5670372573810087714,5770264744963971724] rfl (by decide +kernel) ⟨b.n0,b.n3,b.p8,b.p10,b.p11,b.p15,b.p17,mn,band.cap,band.cc,band.xx,fee,cut,gate.short41b,p2,G64lowi0b068,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
  · rcases band.layer64 rfl with next69|next69|next69
    · apply lt_of_not_ge; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,joint,cr,sr,back,xr] 24 342806078481198119 [zqmScoreCaseG64x60R20,zqmScoreCaseG64x60R28,zqmScoreCaseG64x60R21,zqmScoreCaseG64x60R1,zqmScoreCaseG64x60R2,zqmScoreCaseG64x60R3,zqmScoreCaseG64x60R4,zqmScoreCaseG64x60R22,zqmScoreCaseG64x60R9,zqmScoreCaseG64x60R10,zqmScoreCaseG64x60R69,zqmScoreCaseG64x60R13,zqmScoreCaseG64x60R68,zqmScoreCaseG64x60R25,zqmScoreCaseG64x60R26,zqmScoreCaseG64x60R60,zqmScoreCaseG64x60R19] [117757688114236,405714682192,1901298844,89298478202,45833106798,45833106798,89298478202,45833106798,270263170,126370141920,926662044,548920548,17479144937,6329375405,8976,91866568295,19998494564,23468645112] rfl (by decide +kernel) ⟨b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short63,band.cap,band.cc,fee,mn,cut,prG64new8732,next69,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · apply lt_of_not_ge; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,cr,xr,sr,joint,back] 24 139497207744234767 [zqmScoreCaseG64x60R20,zqmScoreCaseG64x60R28,zqmScoreCaseG64x60R21,zqmScoreCaseG64x60R1,zqmScoreCaseG64x60R2,zqmScoreCaseG64x60R3,zqmScoreCaseG64x60R4,zqmScoreCaseG64x60R8,zqmScoreCaseG64x60R29,zqmScoreCaseG64x60R30,zqmScoreCaseG64x60R69,zqmScoreCaseG64x60R13,zqmScoreCaseG64x60R31,zqmScoreCaseG64x60R68,zqmScoreCaseG64x60R32,zqmScoreCaseG64x60R60,zqmScoreCaseG64x60R19] [282407391388044,135056751920,20312379988,35821151562,18627477438,18627477438,35821151562,18627477438,108897258,196205932,12215164,224243552,6855665613,208,2487570817,15997096477,7812434308,9839296064] rfl (by decide +kernel) ⟨b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,band.cc,band.xx,fee,mn,p2,cut,next69,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
    · have paySB73G64x902n0tr:=sharedQuote8 ⟨by decide,by decide,by decide,SB73G64x902n0tr⟩
      have triple73:=band.triple64x73 rfl
      have cc73:=band.cutAll73 (by decide)
      norm_num at cc73
      apply lt_of_not_ge; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,x 9,0,sr,cr,joint,back,xr] 24 41092149078713645 [zqmScoreCaseG64x60R71,zqmScoreCaseG64x60R13,zqmScoreCaseG64x60R68,zqmScoreCaseG64x60R62,zqmScoreCaseG64x60R20,zqmScoreCaseG64x60R28,zqmScoreCaseG64x60R21,zqmScoreCaseG64x60R1,zqmScoreCaseG64x60R2,zqmScoreCaseG64x60R3,zqmScoreCaseG64x60R4,zqmScoreCaseG64x60R63,zqmScoreCaseG64x60R64,zqmScoreCaseG64x60R65,zqmScoreCaseG64x60R0,zqmScoreCaseG64x60R60,zqmScoreCaseG64x60R19] [301928629600,68902325,2030000250,746803275,32527672,49755038800,8282257000,10760702400,5503133600,5503133600,10760702400,5503133600,210606925,25,4666390400,350073600,2333824000,2945792050] rfl (by decide +kernel) ⟨fee,mn,cut,gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,cc73,paySB73G64x902n0tr,triple73,b.n3,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
  · left
    apply le_of_not_gt; intro qNeg; exact RationalRows.reject [x 4,x 5,x 6,x 15,x 19,((x 18 - x 19) / 2),x 14,x 17,(x 10 / 2),x 18,x 10,x 8,z,x 1,x 12,0,0,0,0,joint,cr,xr,sr,back] 24 21799390164651691336443924478929582571 [zqmScoreCaseG64x60R20,zqmScoreCaseG64x60R0,zqmScoreCaseG64x60R21,zqmScoreCaseG64x60R1,zqmScoreCaseG64x60R3,zqmScoreCaseG64x60R6,zqmScoreCaseG64x60R13,zqmScoreCaseG64x60R9,zqmScoreCaseG64x60R10,zqmScoreCaseG64x60R11,zqmScoreCaseG64x60R67,zqmScoreCaseG64x60R68,zqmScoreCaseG64x60R35,zqmScoreCaseG64x60R36,zqmScoreCaseG64x60R14,zqmScoreCaseG64x60R15,zqmScoreCaseG64x60R66,zqmScoreCaseG64x60R19] [35836037997846210388749029293312510,14018251631370518279138887668608,62478531675597790108781521712,1826934046664358903859633845264,1231162804306119237705233082254,1826934046664358903859633845264,475448595471594991726389906922,2428164801763546471886648963269,193642126019125782232400,34896977270413460163029170865,1645555222866490054106889661,31628409992748612225529686275,765483822930554202436945902735,15561191197105107361395656,3088719625882441898548,22424222692041046957020,3872842520382515644648,533093578352159615869470505410,1438678942863663772478589196882] rfl (by decide +kernel) ⟨b.n0,b.n3,b.p8,b.p9,b.p11,b.p17,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,p1,p2,G64lowi0b068,qNeg,(div_mul_cancel₀ (x 10) (by decide : (2:ℚ) ≠ 0)),trivial⟩
