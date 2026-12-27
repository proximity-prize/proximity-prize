import ProximityPrize.SubmissionBinaryLower.SB73G64x902n0tr
import ProximityPrize.SubmissionBinaryLower.BranchA32Cert0x66
import ProximityPrize.SubmissionBinaryLower.ScoreBands69
import ProximityPrize.SubmissionBinaryLower.StationaryG64Bound64
import ProximityPrize.SubmissionBinaryLower.Strong53
import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.RationalRows
set_option linter.all false
set_option Elab.async false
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
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 246214661 (.sub (.v 0) (.v 1))) (.mul 109817879 (.v 1))) (.mul (-415363707) (.v 2))) (.mul 89907591 (.v 3))) (.mul 117774312 (.sub (.v 4) (.v 5)))) (.mul (-74978513) (.v 6))) (.mul (-58835977) (.sub (.v 7) (.v 5)))) (.mul 4202724 (.v 8))) (.mul 5000000000 (.v 9))) (.mul 20 (.v 10))) (.mul 5303352 (.v 11))) (.mul 39673 (.v 12))) (.mul 4121495 (.v 13))) (.k 0)
private noncomputable def fr1:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fr2:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr3:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr4:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr5:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fr6:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr7:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr8:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr9:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def fr10:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fr11:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fr12:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr13:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fr14:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fr15:FQ.R:=.eq (.v 14) (.k 64)
private noncomputable def fr16:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr17:FQ.R:=.le (.neg (.v 14)) (.v 11)
private noncomputable def fr18:FQ.R:=.le (.mul (-2) (.v 14)) (.v 12)
private noncomputable def fr19:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.v 14)
private noncomputable def fr20:FQ.R:=.le (.mul (-4) (.v 14)) (.v 13)
private noncomputable def fr21:FQ.R:=.le (.k 0) (.sub (.v 15) (.v 16))
private noncomputable def fr22:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.v 14))
private noncomputable def fr23:FQ.R:=.le (.mul (-8) (.v 14)) (.v 13)
private noncomputable def fr24:FQ.R:=.le (.sub (.v 15) (.v 16)) (.add (.mul 2 (.v 4)) (.mul 2 (.v 0)))
private noncomputable def fr25:FQ.R:=.le (.mul 3 (.v 14)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr26:FQ.R:=.le (.mul (-12) (.v 14)) (.v 13)
private noncomputable def fr27:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr28:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fr29:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.v 14))
private noncomputable def fr30:FQ.R:=.le (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def fr31:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 246214661 (.sub (.v 0) (.v 1))) (.mul 109817879 (.v 1))) (.mul (-415363707) (.v 2))) (.mul 89907591 (.v 3))) (.mul 117774312 (.sub (.v 4) (.v 5)))) (.mul (-74978513) (.v 6))) (.mul (-58835977) (.sub (.v 7) (.v 5)))) (.mul 4202724 (.v 8))) (.mul 5000000000 (.v 9))) (.mul (-58425858) (.v 15))) (.mul 20 (.v 10))) (.mul 5303352 (.v 11))) (.mul 39673 (.v 12))) (.mul 4121495 (.v 13))) (.k 0)
private noncomputable def fr32:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fr33:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr34:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fr35:FQ.R:=.le (.v 14) (.v 15)
private noncomputable def fr36:FQ.R:=.le (.add (.mul (-12) (.v 14)) (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 13)
private noncomputable def fr37:FQ.R:=.le (.sub (.mul 2 (.v 15)) (.v 0)) (.v 4)
private noncomputable def fr38:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 246214661 (.sub (.v 0) (.v 1))) (.mul 109817879 (.v 1))) (.mul (-415363707) (.v 2))) (.mul 89907591 (.v 3))) (.mul 117774312 (.sub (.v 4) (.v 5)))) (.mul (-74978513) (.v 6))) (.mul (-58835977) (.sub (.v 7) (.v 5)))) (.mul 4202724 (.v 8))) (.mul 5000000000 (.v 9))) (.mul (-58425858) (.v 16))) (.mul 20 (.v 10))) (.mul 5303352 (.v 11))) (.mul 39673 (.v 12))) (.mul 4121495 (.v 13))) (.k 0)
private noncomputable def fr39:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fr40:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr41:FQ.R:=.le (.v 14) (.v 16)
private noncomputable def fr42:FQ.R:=.le (.add (.mul 2 (.v 16)) (.v 15)) (.add (.v 7) (.v 4))
private noncomputable def fr43:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 246214661 (.sub (.v 0) (.v 1))) (.mul 109817879 (.v 1))) (.mul (-415363707) (.v 2))) (.mul 89907591 (.v 3))) (.mul 117774312 (.sub (.v 4) (.v 5)))) (.mul (-74978513) (.v 6))) (.mul (-58835977) (.sub (.v 7) (.v 5)))) (.mul 4202724 (.v 8))) (.mul 5000000000 (.v 9))) (.mul (-58425858) (.v 17))) (.mul 20 (.v 10))) (.mul 5303352 (.v 11))) (.mul 39673 (.v 12))) (.mul 4121495 (.v 13))) (.k 0)
private noncomputable def fr44:FQ.R:=.le (.sub (.v 17) (.v 14)) (.v 8)
private noncomputable def fr45:FQ.R:=.le (.add (.v 14) (.v 6)) (.v 4)
private noncomputable def fr46:FQ.R:=.le (.sub (.mul 2 (.v 17)) (.v 0)) (.v 4)
private noncomputable def fr47:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr48:FQ.R:=.le (.sub (.v 15) (.v 14)) (.v 8)
private noncomputable def fr49:FQ.R:=.le (.v 15) (.v 4)
private noncomputable def fr50:FQ.R:=.le (.mul 2 (.v 14)) (.v 15)
private noncomputable def fr51:FQ.R:=.lt (.v 3) (.mul (-9) (.v 4))
private noncomputable def fr52:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 2 (.v 4))
private noncomputable def fr53:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))) (.mul 15 (.v 4))) (.v 3)
private noncomputable def fr54:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def fr55:FQ.R:=.le (.mul (-9) (.v 14)) (.v 13)
private noncomputable def fr56:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.v 14))) (.v 13)
private noncomputable def fr57:FQ.R:=.le (.mul 7 (.v 14)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr58:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def fr59:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def fr60:FQ.R:=.le (.sub (.v 17) (.v 14)) (.v 11)
private noncomputable def fr61:FQ.R:=.le (.sub (.v 17) (.mul 2 (.v 14))) (.v 12)
private noncomputable def fr62:FQ.R:=.le (.v 17) (.v 14)
private noncomputable def fr63:FQ.R:=.le (.mul (-5) (.v 14)) (.v 13)
private noncomputable def fr64:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 15) (.mul 2 (.v 16))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def fr65:FQ.R:=.le (.sub (.v 16) (.v 14)) (.v 11)
private noncomputable def fr66:FQ.R:=.le (.sub (.v 16) (.mul 2 (.v 14))) (.v 12)
private noncomputable def fr67:FQ.R:=.le (.v 16) (.v 14)
private noncomputable def fr68:FQ.R:=.le (.sub (.mul 4 (.v 15)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def fr69:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fr70:FQ.R:=.le (.v 17) (.mul 2 (.v 14))
private noncomputable def fr71:FQ.R:=.le (.mul 2 (.v 14)) (.v 11)
private noncomputable def fr72:FQ.R:=.le (.mul 2 (.v 14)) (.v 13)
private noncomputable def fr73:FQ.R:=.le (.v 16) (.mul 2 (.v 14))
private noncomputable def fr74:FQ.R:=.le (.sub (.v 16) (.v 14)) (.v 8)
private noncomputable def fr75:FQ.R:=.le (.v 14) (.v 12)
private noncomputable def fr76:FQ.R:=.le (.mul 9 (.v 14)) (.v 13)
private noncomputable def fr77:FQ.R:=.eq (.v 16) (.v 14)
private noncomputable def fr78:FQ.R:=.le (.v 16) (.mul 3 (.v 14))
private noncomputable def fr79:FQ.R:=.eq (.v 15) (.v 14)
private noncomputable def fr80:FQ.R:=.le (.mul 2 (.v 5)) (.v 9)
private noncomputable def fr81:FQ.R:=.le (.mul 4 (.v 14)) (.v 11)
private noncomputable def fr82:FQ.R:=.le (.mul 3 (.v 14)) (.v 12)
private noncomputable def fr83:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr84:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def fr85:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fr86:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def fr87:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr88:FQ.R:=.le (.add (.mul (-3) (.v 14)) (.mul 3 (.v 17))) (.v 13)
private noncomputable def fr89:FQ.R:=.le (.v 15) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def fr90:FQ.R:=.le (.neg (.v 14)) (.v 12)
private noncomputable def fr91:FQ.R:=.le (.add (.mul (-3) (.v 14)) (.mul 3 (.v 16))) (.v 13)
private noncomputable def fr92:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 16)) (.v 15)) (.v 4))
private noncomputable def fr93:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fr94:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr95:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 15)) (.v 0))
private noncomputable def fr96:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 0 (.v 14))
private noncomputable def fr97:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr98:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 1 (.v 14))
private noncomputable def fr99:FQ.R:=.le (.mul (-6) (.v 14)) (.v 13)
private noncomputable def fr100:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.v 14))
private noncomputable def fr101:FQ.R:=.le (.mul (-3) (.v 14)) (.v 13)
private noncomputable def fr102:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.v 14))
private noncomputable def fr103:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 16)))) (.add (.mul 3 (.sub (.v 15) (.v 0))) (.v 6))
private noncomputable def fr104:FQ.R:=.le (.mul 0 (.v 14)) (.v 13)
private noncomputable def fr105:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.v 14))
private noncomputable def fr106:FQ.R:=.eq (.v 4) (.k 64)
private noncomputable def fr107:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def fr108:FQ.R:=.le (.v 4) (.v 6)
private noncomputable def fr109:FQ.R:=.eq (.v 3) (.sub (.add (.mul 2 (.v 6)) (.v 5)) (.v 1))
private noncomputable def fr110:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 5 (.v 4))
private noncomputable def fr111:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 22))
private noncomputable def fr112:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fr113:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 3))
private noncomputable def fr114:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr115:FQ.R:=.le (.mul 2 (.add (.k 22) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr116:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def fr117:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 16)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr118:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.v 14))
private noncomputable def fr119:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 20))
private noncomputable def fr120:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def fr121:FQ.R:=.le (.mul 2 (.add (.k 20) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr122:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def fr123:FQ.R:=.le (.v 15) (.k 0)
private noncomputable def fr124:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fr125:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 15)
private noncomputable def fr126:FQ.R:=.le (.v 15) (.add (.k 1) (.sub (.v 15) (.v 16)))
private noncomputable def fr127:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 17)) (.v 15)) (.v 4))
private noncomputable def fr128:FQ.R:=.eq (.v 17) (.v 14)
private noncomputable def fr129:FQ.R:=.le (.sub (.v 15) (.v 16)) (.mul 2 (.k 0))
private noncomputable def fr130:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fr131:FQ.R:=.le (.sub (.v 15) (.v 16)) (.v 15)
private noncomputable def fr132:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 17)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr133:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 17)))) (.add (.mul 3 (.sub (.v 15) (.v 0))) (.v 6))
private noncomputable def fr134:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 15) (.v 16))
private noncomputable def fr135:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 21))
private noncomputable def fr136:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 15)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr137:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr138:FQ.R:=.eq (.v 5) (.k 64)
private noncomputable def fr139:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fr140:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fr141:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 2))
private noncomputable def fr142:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def fr143:FQ.R:=.eq (.v 7) (.v 5)
private noncomputable def fr144:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def fr145:FQ.R:=.eq (.v 6) (.k 1)
private noncomputable def fr146:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 21))
private noncomputable def fr147:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 7 (.v 14))
private noncomputable def fr148:FQ.R:=.le (.mul 8 (.v 14)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr149:FQ.R:=.eq (.v 16) (.mul 2 (.v 14))
private noncomputable def fr150:FQ.R:=.eq (.v 8) (.v 16)
private noncomputable def fr151:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 9 (.v 14))
private noncomputable def fr152:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 10 (.v 14))
private noncomputable def fr153:FQ.R:=.le (.mul 11 (.v 14)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr154:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr155:FQ.R:=.eq (.v 16) (.mul 3 (.v 14))
private noncomputable def fr156:FQ.R:=.le (.mul 2 (.v 16)) (.mul 3 (.v 8))
private noncomputable def fr157:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 15 (.v 14))
private noncomputable def fr158:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 16 (.v 14))
private noncomputable def fr159:FQ.R:=.le (.mul 17 (.v 14)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr160:FQ.R:=.le (.mul 4 (.v 14)) (.v 16)
private noncomputable def fr161:FQ.R:=.le (.mul 4 (.v 14)) (.v 8)
private noncomputable def fr162:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1032020498 (.sub (.v 0) (.v 1))) (.mul 780518103 (.v 1))) (.mul (-943063343) (.v 2))) (.mul 240108907 (.v 3))) (.mul 545087536 (.sub (.v 4) (.v 5)))) (.mul (-271794316) (.v 6))) (.mul (-264720081) (.sub (.v 7) (.v 5)))) (.mul (-137844468) (.sub (.add (.sub (.v 14) (.v 15)) (.mul 2 (.v 9))) (.mul 2 (.v 5))))) (.mul 17637834 (.v 8))) (.mul 5000000000 (.v 9))) (.mul 20 (.v 10))) (.mul 21392695 (.v 11))) (.mul 407122 (.v 12))) (.mul 9455071 (.v 13))) (.k 0)
private noncomputable def fr163:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fr164:FQ.R:=.le (.sub (.v 14) (.v 15)) (.add (.mul 2 (.v 4)) (.mul 2 (.v 0)))
private noncomputable def fr165:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1032020498 (.sub (.v 0) (.v 1))) (.mul 780518103 (.v 1))) (.mul (-943063343) (.v 2))) (.mul 240108907 (.v 3))) (.mul 545087536 (.sub (.v 4) (.v 5)))) (.mul (-271794316) (.v 6))) (.mul (-264720081) (.sub (.v 7) (.v 5)))) (.mul (-137844468) (.sub (.add (.sub (.v 15) (.v 16)) (.mul 2 (.v 9))) (.mul 2 (.v 5))))) (.mul 17637834 (.v 8))) (.mul 5000000000 (.v 9))) (.mul 20 (.v 10))) (.mul 21392695 (.v 11))) (.mul 407122 (.v 12))) (.mul 9455071 (.v 13))) (.k 0)
private noncomputable def fr166:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr167:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 15)
private noncomputable def fr168:FQ.R:=.le (.v 15) (.add (.add (.mul 2 (.v 4)) (.k 1)) (.v 0))
private noncomputable def fr169:FQ.R:=.le (.mul 2 (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr170:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1032020498 (.sub (.v 0) (.v 1))) (.mul 780518103 (.v 1))) (.mul (-943063343) (.v 2))) (.mul 240108907 (.v 3))) (.mul 545087536 (.sub (.v 4) (.v 5)))) (.mul (-271794316) (.v 6))) (.mul (-264720081) (.sub (.v 7) (.v 5)))) (.mul (-137844468) (.sub (.add (.sub (.v 15) (.v 16)) (.mul 2 (.v 9))) (.mul 2 (.v 5))))) (.mul 17637834 (.v 8))) (.mul 5000000000 (.v 9))) (.mul (-171887762) (.v 17))) (.mul 20 (.v 10))) (.mul 21392695 (.v 11))) (.mul 407122 (.v 12))) (.mul 9455071 (.v 13))) (.k 0)
private noncomputable def fr171:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mulr (.v 14) (-9))
private noncomputable def fr172:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fr173:FQ.R:=.le (.v 14) (.v 17)
private noncomputable def fr174:FQ.R:=.le (.mulr (.v 14) (-8)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr175:FQ.R:=.le (.add (.mul 2 (.v 17)) (.v 15)) (.add (.v 7) (.v 4))
private noncomputable def fr176:FQ.R:=.le (.mul 2 (.v 14)) (.v 17)
private noncomputable def fr177:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.v 14))
private noncomputable def fr178:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def fr179:FQ.R:=.le (.sub (.v 18) (.v 14)) (.v 11)
private noncomputable def fr180:FQ.R:=.le (.sub (.v 18) (.mul 2 (.v 14))) (.v 12)
private noncomputable def fr181:FQ.R:=.le (.v 18) (.v 14)
private noncomputable def fr182:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 15) (.mul 2 (.v 17))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def fr183:FQ.R:=.le (.sub (.mul 4 (.v 17)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 18)
private noncomputable def fr184:FQ.R:=.le (.v 18) (.mul 2 (.v 14))
private noncomputable def fr185:FQ.R:=.le (.v 18) (.mul 3 (.v 14))
private noncomputable def fr186:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fr187:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def fr188:FQ.R:=.le (.mul 3 (.v 4)) (.sub (.add (.mul 2 (.v 2)) (.mul 3 (.v 0))) (.mul 4 (.v 1)))
private noncomputable def fr189:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 4)
private noncomputable def fr190:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 0))
private noncomputable def fr191:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def fr192:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def fr193:FQ.R:=.le (.add (.mul (-3) (.v 14)) (.mul 3 (.v 18))) (.v 13)
private noncomputable def fr194:FQ.R:=.le (.add (.k 4) (.k 1)) (.v 15)
private noncomputable def fr195:FQ.R:=.le (.mul 2 (.add (.k 2) (.k 1))) (.sub (.v 15) (.v 16))
private noncomputable def fr196:FQ.R:=.eq (.v 17) (.mul 2 (.v 14))
private noncomputable def fr197:FQ.R:=.eq (.v 8) (.v 17)
private noncomputable def fr198:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 15)
private noncomputable def fr199:FQ.R:=.eq (.v 17) (.mul 3 (.v 14))
private noncomputable def fr200:FQ.R:=.le (.mul 2 (.v 17)) (.mul 3 (.v 8))
private noncomputable def fr201:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 313270656 (.sub (.v 0) (.v 1))) (.mul 195836407 (.v 1))) (.mul (-445689955) (.v 2))) (.mul 94608616 (.v 3))) (.mul 128457651 (.sub (.v 4) (.v 5)))) (.mul (-223066227) (.v 6))) (.mul (-62026632) (.sub (.v 7) (.v 5)))) (.mul 3773191 (.v 8))) (.mul 5000000000 (.v 9))) (.mul 20 (.v 10))) (.mul 5932836 (.v 11))) (.mul 234907 (.v 12))) (.mul 4312376 (.v 13))) (.k 0)
private noncomputable def fr202:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 313270656 (.sub (.v 0) (.v 1))) (.mul 195836407 (.v 1))) (.mul (-445689955) (.v 2))) (.mul 94608616 (.v 3))) (.mul 128457651 (.sub (.v 4) (.v 5)))) (.mul (-223066227) (.v 6))) (.mul (-62026632) (.sub (.v 7) (.v 5)))) (.mul 3773191 (.v 8))) (.mul 5000000000 (.v 9))) (.mul (-62549610) (.v 15))) (.mul 20 (.v 10))) (.mul 5932836 (.v 11))) (.mul 234907 (.v 12))) (.mul 4312376 (.v 13))) (.k 0)
private noncomputable def fr203:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 313270656 (.sub (.v 0) (.v 1))) (.mul 195836407 (.v 1))) (.mul (-445689955) (.v 2))) (.mul 94608616 (.v 3))) (.mul 128457651 (.sub (.v 4) (.v 5)))) (.mul (-223066227) (.v 6))) (.mul (-62026632) (.sub (.v 7) (.v 5)))) (.mul 3773191 (.v 8))) (.mul 5000000000 (.v 9))) (.mul (-62549610) (.v 16))) (.mul 20 (.v 10))) (.mul 5932836 (.v 11))) (.mul 234907 (.v 12))) (.mul 4312376 (.v 13))) (.k 0)
private noncomputable def fr204:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr205:FQ.R:=.le (.sub (.v 0) (.v 1)) (.v 0)
private noncomputable def fr206:FQ.R:=.eq (.v 0) (.k 1)
private noncomputable def fr207:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def fr208:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 22))
private noncomputable def fr209:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 313270656 (.sub (.v 0) (.v 1))) (.mul 195836407 (.v 1))) (.mul (-445689955) (.v 2))) (.mul 94608616 (.v 3))) (.mul 128457651 (.sub (.v 4) (.v 5)))) (.mul (-223066227) (.v 6))) (.mul (-62026632) (.sub (.v 7) (.v 5)))) (.mul 3773191 (.v 8))) (.mul 5000000000 (.v 9))) (.mul (-62549610) (.v 17))) (.mul 20 (.v 10))) (.mul 5932836 (.v 11))) (.mul 234907 (.v 12))) (.mul 4312376 (.v 13))) (.k 0)
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr84,fr85,fr86],[1,1,1]⟩,⟨[fr205,fr206,fr207],[1,1,1]⟩]
private theorem frk0:FQ.allOk 2 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr51,fr52,fr53],[1,(-3),1]⟩,⟨[fr97,fr140,fr188,fr189,fr124,fr190],[4,2,1,3,3,2]⟩]
private theorem frk1:FQ.allOk 5 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr106,fr107,fr108,fr109,fr110,fr111,fr112,fr113],[(-7),10,12,(-6),1,10,(-6),2]⟩]
private theorem frk2:FQ.allOk 7 frc2=true:=by decide +kernel
@[reducible] private noncomputable def frc3:List FQ.C:=[⟨[fr138,fr139,fr140,fr141,fr142,fr143,fr144,fr145,fr146],[(-2),1,3,(-1),1,(-2),(-5),(-1),3]⟩]
private theorem frk3:FQ.allOk 8 frc3=true:=by decide +kernel
@[reducible] private noncomputable def frc4:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14],[2,194942186,99,85591499,77851378,10000000000,273579228,8405448,40,195727949,39820576,24112426,10606704,79346,8242990]⟩,⟨[fr201,fr47,fr1,fr5,fr6,fr40,fr7,fr8,fr9,fr10,fr28,fr163,fr12,fr13,fr14],[2,77959739,234868498,10000000000,132419379,442499,7546382,40,132419459,313270496,80,(-189217152),11865672,469814,8624752]⟩]
private theorem frk4:FQ.allOk 14 frc4=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr0,fr15,fr1,fr16,fr2,fr3,fr5,fr6,fr7,fr8,fr17,fr18,fr9,fr10,fr19,fr20],[4,(-2432879),545587128,155702756,77851576,452961984,20000000000,80050188,16810896,80,21213408,158692,157901764,594974272,(-89907591),16485980]⟩,⟨[fr0,fr15,fr1,fr16,fr2,fr5,fr7,fr8,fr17,fr18,fr27,fr9,fr11,fr28,fr29,fr30],[2,(-3929896),272793564,26857781,18913241,10000000000,8405448,40,10606704,79346,91018691,58938335,297487136,40025094,14695292,8242990]⟩,⟨[fr201,fr15,fr47,fr1,fr5,fr6,fr7,fr8,fr17,fr18,fr27,fr9,fr10,fr28,fr22,fr23],[4,(-24725522),156804476,469736996,20000000000,262183764,15092764,80,23731344,939628,1769996,263953920,626540992,1770156,(-94166077),17249504]⟩,⟨[fr201,fr15,fr47,fr1,fr5,fr6,fr7,fr8,fr17,fr18,fr27,fr9,fr10,fr28,fr25,fr26],[4,(-49893583),156804476,469736996,20000000000,262183764,15092764,80,23731344,939628,1769996,263953920,626540992,1770156,94166077,17249504]⟩,⟨[fr201,fr15,fr47,fr1,fr33,fr5,fr7,fr8,fr17,fr18,fr27,fr9,fr11,fr28,fr29,fr30],[8,(-35766059),575792716,939473992,990898220,40000000000,30185528,160,47462688,1879256,527907520,265724076,1253081984,265724076,86987259,34499008]⟩]
private theorem frk5:FQ.allOk 15 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr31,fr15,fr1,fr16,fr32,fr33,fr4,fr5,fr6,fr34,fr7,fr8,fr17,fr18,fr35,fr36,fr37],[1,(-23366248),127018745,97864024,120609457,74978513,9378037,5000000000,221049200,279987535,4202724,20,5303352,39673,78206886,4121495,68316372]⟩,⟨[fr31,fr15,fr47,fr1,fr33,fr4,fr5,fr6,fr34,fr48,fr8,fr17,fr18,fr49,fr19,fr26,fr50],[12,(-566828661),127866004,1041787112,899742156,594974272,60000000000,1897207376,2604467396,50432688,240,63640224,476076,1302234292,27764363,49457940,651556684]⟩,⟨[fr31,fr15,fr47,fr1,fr33,fr4,fr5,fr6,fr34,fr48,fr8,fr18,fr54,fr49,fr45,fr55,fr12],[2,(-16586943),12056213,182885973,22854670,62143228,10000000000,353220380,471097050,8405448,40,79346,27764363,108446268,99337993,8242990,10606704]⟩,⟨[fr31,fr15,fr47,fr1,fr33,fr4,fr5,fr6,fr34,fr48,fr8,fr17,fr18,fr49,fr45,fr25,fr56],[12,(-156490891),127866004,1041787112,248185472,594974272,60000000000,1897207376,2604467396,50432688,240,63640224,476076,650677608,651556684,120609457,49457940]⟩,⟨[fr31,fr15,fr1,fr33,fr4,fr5,fr6,fr34,fr40,fr48,fr8,fr17,fr18,fr54,fr49,fr45,fr20],[2,(-35138976),182885973,22854670,62143228,10000000000,365276593,471097050,12056213,8405448,40,10606704,79346,27764363,108446268,87281780,8242990]⟩,⟨[fr31,fr15,fr47,fr1,fr16,fr4,fr5,fr34,fr48,fr8,fr17,fr18,fr54,fr49,fr45,fr57,fr26],[4,(-19639213),799117196,388626616,797859440,32867776,20000000000,235753340,16810896,80,21213408,158692,124092736,216892536,175821316,11427335,16485980]⟩,⟨[fr31,fr15,fr1,fr69,fr4,fr5,fr80,fr40,fr48,fr8,fr58,fr59,fr81,fr82,fr76,fr79,fr83],[12,(-288),1097315838,827404878,539445546,59682538629,317461371,72337278,50432688,240,55528726,402492136,63640224,476076,49457940,650677608,1799483124]⟩,⟨[fr31,fr15,fr47,fr1,fr4,fr5,fr6,fr34,fr48,fr8,fr58,fr59,fr81,fr82,fr76,fr79,fr87],[6,(-144),36168639,548657919,269722773,30000000000,546111552,899741562,25216344,120,27764363,201246068,31820112,238038,24728970,325338804,449871078]⟩,⟨[fr31,fr15,fr1,fr5,fr80,fr48,fr8,fr18,fr114,fr94,fr136,fr79,fr20,fr118,fr12,fr83,fr137],[8,335876120,1091174256,39764246660,235753340,33621792,160,317384,311405512,171401369,203709435,1248622812,32971960,(-179815182),42426816,2325898668,503814746]⟩,⟨[fr31,fr15,fr1,fr16,fr33,fr5,fr6,fr34,fr48,fr8,fr17,fr18,fr94,fr136,fr79,fr26,fr148],[12,(-80142368),1636761384,467108268,540521224,60000000000,262514252,969774272,50432688,240,63640224,476076,886870486,179610466,1369119472,49457940,269722773]⟩,⟨[fr162,fr1,fr69,fr4,fr5,fr7,fr8,fr9,fr10,fr11,fr28,fr163,fr12,fr13,fr14,fr164],[2,431731638,4678161,71273152,9448622128,35275668,40,4678519,534231952,261606568,71273510,(-4791432),42785390,814244,18910142,275688936]⟩,⟨[fr202,fr15,fr1,fr16,fr32,fr33,fr4,fr5,fr6,fr34,fr7,fr8,fr17,fr18,fr35,fr36,fr37],[1,(-32717506),107156129,27229860,125800888,223066227,10278120,5000000000,310916596,377347615,3773191,20,5932836,234907,90868668,4312376,76709139]⟩,⟨[fr202,fr15,fr47,fr1,fr33,fr4,fr5,fr6,fr34,fr48,fr8,fr17,fr54,fr45,fr26,fr13,fr37],[2,(-45785157),114234515,140259882,247993571,65163968,10000000000,380083408,512945446,7546382,40,11865672,29444648,168694235,8624752,469814,58776419]⟩,⟨[fr202,fr15,fr47,fr1,fr33,fr4,fr5,fr6,fr34,fr48,fr8,fr17,fr18,fr49,fr19,fr26,fr50],[3,(-166063875),274238725,195667499,669198681,156635248,15000000000,511235816,710528873,11319573,60,17798508,704721,355928305,7361162,12937128,179599048]⟩,⟨[fr202,fr15,fr47,fr1,fr33,fr4,fr5,fr6,fr34,fr48,fr8,fr18,fr54,fr49,fr45,fr55,fr12],[1,(-11904519),86505467,70129941,153384995,32581984,5000000000,190041704,256472723,3773191,20,234907,14722324,58776419,54958908,4312376,5932836]⟩,⟨[fr202,fr15,fr47,fr1,fr33,fr4,fr5,fr6,fr34,fr48,fr8,fr17,fr18,fr49,fr45,fr25,fr56],[3,(-49365271),274238725,195667499,489599633,156635248,15000000000,511235816,710528873,11319573,60,17798508,704721,176329257,179599048,31450222,12937128]⟩,⟨[fr202,fr15,fr47,fr1,fr33,fr4,fr5,fr6,fr34,fr48,fr8,fr17,fr18,fr54,fr49,fr45,fr20],[1,(-27533563),86505467,70129941,153384995,32581984,5000000000,190041704,256472723,3773191,20,5932836,234907,14722324,58776419,54958908,4312376]⟩,⟨[fr202,fr15,fr47,fr1,fr16,fr33,fr5,fr34,fr48,fr8,fr17,fr18,fr54,fr49,fr45,fr57,fr26],[1,(-13398295),300983659,78275437,222623688,137094003,5000000000,66431019,3773191,20,5932836,234907,39158812,58776419,46813412,4072748,4312376]⟩,⟨[fr202,fr15,fr1,fr69,fr4,fr5,fr6,fr40,fr48,fr8,fr186,fr81,fr82,fr76,fr79,fr83,fr187],[1,(-697839),117434229,27229860,20,5000000000,129405348,195836367,3773191,20,(-94608576),5932836,234907,4312376,58776419,445689875,156635188]⟩,⟨[fr202,fr15,fr47,fr1,fr33,fr4,fr5,fr40,fr48,fr8,fr58,fr81,fr82,fr76,fr79,fr83,fr87],[3,(-2093517),60223344,210389823,313270376,141912924,15000000000,199293057,11319573,60,14722324,17798508,704721,12937128,176329257,710528873,156635248]⟩,⟨[fr202,fr15,fr1,fr33,fr69,fr4,fr5,fr80,fr48,fr8,fr58,fr81,fr82,fr76,fr79,fr83,fr130],[6,(-4187034),420779646,626540752,711856610,283825848,29800706943,199293057,22639146,120,29444648,35597016,1409442,25874256,352658514,1421057746,519032802]⟩,⟨[fr202,fr15,fr47,fr1,fr16,fr4,fr5,fr34,fr48,fr8,fr186,fr81,fr82,fr76,fr79,fr87,fr187],[1,(-697839),575095223,117434229,379258856,20,5000000000,66431019,3773191,20,(-94608576),5932836,234907,4312376,58776419,223066227,156635188]⟩,⟨[fr202,fr15,fr1,fr16,fr33,fr4,fr5,fr80,fr48,fr8,fr58,fr81,fr82,fr76,fr79,fr204,fr191],[12,(-8374068),1025361821,729899168,2676794724,383849167,59601413886,398586114,45278292,240,770745906,71194032,2818884,51748512,705317028,183802529,2135569830]⟩,⟨[fr202,fr15,fr47,fr1,fr5,fr34,fr48,fr8,fr18,fr94,fr136,fr79,fr20,fr118,fr12,fr83,fr120],[6,(-9047060),235206954,704605494,30000000000,398586114,22639146,120,1409442,488790343,90204229,713475430,25874256,(-141912924),35597016,320392244,1157988904]⟩,⟨[fr202,fr15,fr47,fr1,fr33,fr5,fr80,fr48,fr8,fr18,fr136,fr79,fr20,fr118,fr12,fr83,fr137],[10,636642024,392011590,1174342490,626540592,49667844905,332155095,37731910,200,2349070,313270496,1840846174,43123760,(-236521540),59328360,4456899550,977580686]⟩,⟨[fr202,fr15,fr47,fr1,fr33,fr5,fr80,fr48,fr8,fr18,fr94,fr79,fr20,fr118,fr12,fr154,fr135],[2,(-123287992),78402318,234868498,626540912,9933568981,66431019,7546382,40,469814,313270496,117552838,8624752,(-47304308),11865672,(-361702074),180408458]⟩,⟨[fr202,fr15,fr47,fr1,fr5,fr34,fr48,fr8,fr17,fr18,fr94,fr136,fr79,fr23,fr147,fr83,fr120],[6,(-11865944),235206954,704605494,30000000000,398586114,22639146,120,35597016,1409442,488790343,90204229,713475430,25874256,(-141912924),320392244,1157988904]⟩,⟨[fr202,fr15,fr47,fr1,fr33,fr5,fr80,fr48,fr8,fr17,fr18,fr94,fr79,fr23,fr147,fr154,fr135],[2,(-124227620),78402318,234868498,626540912,9933568981,66431019,7546382,40,11865672,469814,313270496,117552838,8624752,(-47304308),(-361702074),180408458]⟩,⟨[fr202,fr15,fr47,fr1,fr33,fr5,fr6,fr34,fr48,fr8,fr17,fr18,fr94,fr136,fr79,fr26,fr148],[6,(-50281844),235206954,704605494,1157988904,30000000000,320392244,718978358,22639146,120,35597016,1409442,488790343,90204229,713475430,25874256,141912924]⟩]
private theorem frk6:FQ.allOk 16 frc6=true:=by decide +kernel
@[reducible] private noncomputable def frc7:List FQ.C:=[⟨[fr0,fr15,fr1,fr16,fr2,fr3,fr5,fr21,fr7,fr8,fr17,fr18,fr9,fr10,fr22,fr23,fr24],[4,(-26396550),545587128,235752944,37826482,412936890,20000000000,40025094,16810896,80,21213408,158692,117876670,594974272,(-89907591),16485980,40025094]⟩,⟨[fr0,fr15,fr1,fr16,fr2,fr3,fr5,fr21,fr7,fr8,fr17,fr18,fr9,fr10,fr25,fr26,fr24],[4,(-50360221),545587128,235752944,37826482,412936890,20000000000,40025094,16810896,80,21213408,158692,117876670,594974272,89907591,16485980,40025094]⟩,⟨[fr38,fr15,fr1,fr16,fr39,fr33,fr4,fr5,fr6,fr34,fr40,fr7,fr8,fr17,fr18,fr41,fr36,fr42],[2,(-14685922),133428033,75118591,120609457,133933739,139365531,10000000000,96293316,198146699,16023287,8405448,40,10606704,79346,124367198,8242990,120609457]⟩,⟨[fr38,fr15,fr47,fr1,fr16,fr39,fr33,fr4,fr5,fr34,fr7,fr8,fr17,fr41,fr19,fr26,fr13,fr42],[20,(-77412597),770653716,1302233756,1425699904,1302234292,1499570260,1425701884,100000000000,1178766700,84054480,400,106067040,1435951424,263312987,82429900,793460,1302234292]⟩,⟨[fr31,fr15,fr1,fr16,fr33,fr4,fr5,fr6,fr34,fr7,fr8,fr35,fr58,fr65,fr66,fr67,fr63,fr68],[6,(-502237683),548657919,614948507,449871078,269722773,30000000000,333655181,687285191,25216344,120,951679144,27764363,31820112,238038,293500423,24728970,325558573]⟩,⟨[fr31,fr15,fr1,fr16,fr33,fr4,fr5,fr34,fr7,fr8,fr35,fr58,fr59,fr66,fr73,fr71,fr72,fr68],[12,(-160009962),1097315838,562586652,899742156,539445546,60000000000,707260020,50432688,240,568737564,55528726,667310362,476076,316985889,63640224,49457940,317461965]⟩,⟨[fr31,fr15,fr1,fr16,fr33,fr4,fr5,fr34,fr48,fr8,fr58,fr59,fr65,fr66,fr78,fr76,fr79,fr68],[12,(-189229653),1097315838,562586652,899742156,539445546,60000000000,707260020,50432688,240,55528726,667310362,63640224,476076,253345665,49457940,(-619170252),317461965]⟩,⟨[fr31,fr15,fr1,fr16,fr33,fr69,fr4,fr5,fr34,fr7,fr8,fr58,fr59,fr90,fr65,fr50,fr91,fr68],[12,(-81401640),1097315838,351690810,794294235,105447921,539445546,60000000000,707260020,50432688,240,55528726,772758283,476076,63640224,146945880,49457940,212014044]⟩,⟨[fr38,fr15,fr16,fr33,fr4,fr5,fr34,fr7,fr8,fr41,fr92,fr93,fr94,fr95,fr26,fr96,fr12,fr90],[84,(-1564932644),3521846848,982942988,826825480,420000000000,4950820140,353028816,1680,5722732136,(-5315252104),1078914452,462393516,5315252104,346205580,1182979381,445481568,3332532]⟩,⟨[fr38,fr15,fr97,fr16,fr33,fr4,fr5,fr34,fr7,fr8,fr17,fr41,fr92,fr93,fr95,fr26,fr98,fr13],[60,(-386368427),462393516,3044054624,437877268,524533412,300000000000,3536300100,252163440,1200,318201120,4616115544,(-4060833512),770653180,4060833512,247289700,944069597,2380380]⟩,⟨[fr38,fr15,fr16,fr33,fr4,fr5,fr34,fr7,fr8,fr18,fr41,fr92,fr93,fr94,fr95,fr55,fr22,fr12],[84,(-234258090),3521846848,982942988,826825480,420000000000,4950820140,353028816,1680,3332532,5722732136,(-5315252104),1078914452,462393516,5315252104,346205580,1182979381,445481568]⟩,⟨[fr38,fr15,fr47,fr16,fr33,fr4,fr5,fr34,fr7,fr8,fr17,fr18,fr41,fr92,fr94,fr95,fr99,fr100],[28,(-61290369),1078914452,1995979008,276270784,172854736,140000000000,1650273380,117676272,560,148493856,1110844,2010331136,(-1823127580),536,1823127580,115401860,368638021]⟩,⟨[fr38,fr15,fr16,fr33,fr4,fr5,fr6,fr34,fr7,fr8,fr41,fr92,fr94,fr95,fr101,fr102,fr12,fr90],[28,(-188462628),917064556,276270784,172854736,140000000000,1078914452,2729187832,117676272,560,2010331136,(-1823127580),536,1823127580,115401860,368638021,148493856,1110844]⟩,⟨[fr38,fr15,fr16,fr33,fr4,fr5,fr80,fr7,fr8,fr17,fr41,fr92,fr103,fr95,fr104,fr105,fr13,fr83],[36,(-23974901),1179083460,355204528,222241344,178939109970,1060890030,151298064,720,190920672,2584710848,(-2344019796),536,2344021404,148373820,473963055,1428228,3508959000]⟩,⟨[fr38,fr15,fr1,fr4,fr5,fr34,fr7,fr8,fr17,fr114,fr92,fr94,fr95,fr104,fr105,fr13,fr115,fr83],[20,771859485,978284172,581134308,100000000000,1178766700,84054480,400,106067040,197379472,(-584258580),62951276,584258580,82429900,133158489,793460,1112691152,2017751312]⟩,⟨[fr38,fr15,fr47,fr1,fr5,fr6,fr34,fr74,fr8,fr17,fr114,fr92,fr77,fr104,fr105,fr13,fr115,fr116],[4,995327429,1565059348,545587128,20000000000,299913656,535666996,16810896,80,21213408,1125787832,594974272,1406841080,16485980,(-89907591),158692,1425701884,594974272]⟩,⟨[fr38,fr15,fr1,fr16,fr39,fr33,fr5,fr80,fr74,fr8,fr18,fr117,fr103,fr77,fr20,fr118,fr12,fr119],[60,(-26567562326),8183806920,24921822420,22586281080,33251444032,298231849950,1768150050,252163440,1200,2380380,1784922816,7528760360,(-19721962136),247289700,(-1348613865),318201120,39851339244]⟩,⟨[fr38,fr15,fr1,fr5,fr80,fr74,fr8,fr18,fr114,fr92,fr94,fr103,fr77,fr20,fr118,fr12,fr83,fr120],[12,(-566),1636761384,59646369990,353630010,50432688,240,476076,467108268,1077662796,707260020,359220932,1369119472,49457940,(-269722773),63640224,1688216136,1007629492]⟩,⟨[fr38,fr15,fr1,fr5,fr80,fr74,fr8,fr18,fr92,fr103,fr77,fr20,fr118,fr12,fr83,fr121,fr122,fr123],[12,1094317138,1636761384,59646369990,353630010,50432688,240,476076,1784922816,439271516,2463437176,49457940,(-269722773),63640224,4984364484,1641476556,1181005916,467108268]⟩,⟨[fr38,fr15,fr1,fr33,fr5,fr80,fr74,fr8,fr18,fr92,fr103,fr77,fr20,fr118,fr12,fr83,fr124,fr125],[12,(-566),1636761384,186891214,59646369990,353630010,50432688,240,476076,1784922816,712850942,1369119472,49457940,(-269722773),63640224,4984364484,820738278,353630010]⟩,⟨[fr38,fr15,fr47,fr1,fr5,fr80,fr34,fr74,fr8,fr18,fr92,fr94,fr77,fr20,fr118,fr12,fr116,fr137],[12,599827538,192026716,1636761384,59886976568,113023432,481213156,50432688,240,476076,659134984,1125787832,1968947576,49457940,(-269722773),63640224,659134984,899742156]⟩,⟨[fr38,fr15,fr1,fr16,fr39,fr33,fr5,fr80,fr74,fr8,fr17,fr18,fr117,fr103,fr77,fr23,fr147,fr119],[60,(-26608816271),8183806920,24921822420,22586281080,33251444032,298231849950,1768150050,252163440,1200,318201120,2380380,1784922816,7528760360,(-19721962136),247289700,(-1348613865),39851339244]⟩,⟨[fr38,fr15,fr1,fr33,fr5,fr80,fr74,fr8,fr17,fr18,fr92,fr94,fr117,fr77,fr23,fr147,fr116,fr137],[20,441503431,2727935640,768871108,99410616650,589383350,84054480,400,106067040,793460,778513780,2076818535,23907809,2737121476,82429900,(-449537955),778513780,682883534]⟩,⟨[fr38,fr15,fr1,fr16,fr33,fr4,fr5,fr34,fr8,fr17,fr18,fr92,fr94,fr95,fr149,fr150,fr101,fr151],[4,(-8003559),154130636,108990560,127541904,46712196,20000000000,235753340,80,21213408,158692,(-172372148),110093388,172372148,(-127851760),(-16810896),16485980,19634581]⟩,⟨[fr38,fr15,fr1,fr16,fr33,fr4,fr5,fr34,fr8,fr18,fr92,fr94,fr95,fr149,fr150,fr101,fr152,fr12],[4,(-9582386),154130636,108990560,127541904,46712196,20000000000,235753340,80,158692,(-172372148),110093388,172372148,(-127851760),(-16810896),16485980,19634581,21213408]⟩,⟨[fr38,fr15,fr1,fr16,fr33,fr5,fr80,fr8,fr17,fr18,fr92,fr94,fr103,fr149,fr150,fr101,fr153,fr83],[12,(-15745363),1636761384,467108268,540521224,59646369990,353630010,240,63640224,476076,1077662796,707260020,359220932,1369119472,(-50432688),49457940,269722773,1688216136]⟩,⟨[fr38,fr15,fr1,fr16,fr33,fr5,fr80,fr8,fr17,fr18,fr92,fr94,fr149,fr150,fr101,fr153,fr154,fr116],[12,(-15745363),1636761384,107887336,899742156,59646369990,353630010,240,63640224,476076,359220932,1425701884,1369119472,(-50432688),49457940,269722773,(-826330388),359220932]⟩,⟨[fr38,fr15,fr47,fr16,fr33,fr4,fr5,fr34,fr8,fr17,fr18,fr92,fr94,fr95,fr155,fr156,fr101,fr157],[28,(-239854513),1078914452,1995979008,276270784,172854736,140000000000,1650273380,560,148493856,1110844,(-1823127580),536,1823127580,(-2088781984),39225424,115401860,368638021]⟩,⟨[fr38,fr15,fr1,fr16,fr33,fr5,fr80,fr8,fr92,fr103,fr95,fr155,fr156,fr101,fr158,fr12,fr90,fr83],[4,(-2974456),74080448,155702756,23004848,19882123330,117876670,80,(-112285748),41155864,235753340,(-166698784),5603632,16485980,27969079,21213408,158692,562738712]⟩,⟨[fr38,fr15,fr1,fr16,fr33,fr5,fr80,fr74,fr8,fr92,fr94,fr155,fr101,fr158,fr12,fr90,fr154,fr116],[12,(-8923368),1636761384,107887336,899742156,59646369990,353630010,50432688,240,359220932,1425701884,1369119472,49457940,(-269722773),63640224,476076,(-826330388),359220932]⟩,⟨[fr38,fr15,fr1,fr16,fr33,fr4,fr5,fr80,fr74,fr8,fr17,fr18,fr94,fr103,fr95,fr155,fr101,fr159],[14,(-76651177),1496389754,263590290,961835290,281369356,69587431655,412568345,58838136,280,74246928,555422,1040608127,21965973,65897919,671259984,57700930,141042931]⟩,⟨[fr38,fr15,fr1,fr16,fr33,fr4,fr5,fr34,fr8,fr17,fr18,fr92,fr94,fr103,fr95,fr160,fr161,fr101],[6,(-32320870),349003440,163485840,230582018,70068294,30000000000,353630010,120,31820112,238038,(-140750736),224043825,19634581,199654479,9484648,25216344,24728970]⟩]
private theorem frk7:FQ.allOk 17 frc7=true:=by decide +kernel
@[reducible] private noncomputable def frc8:List FQ.C:=[⟨[fr165,fr15,fr1,fr166,fr2,fr3,fr5,fr80,fr7,fr8,fr17,fr18,fr10,fr167,fr168,fr19,fr20,fr24],[4,(-15),1006009580,266375668,18714076,932137256,18887887218,9357038,70551336,80,85570780,1628488,2019314520,716,716,(-240108907),37820284,551377872]⟩,⟨[fr165,fr15,fr1,fr2,fr3,fr4,fr5,fr169,fr7,fr8,fr17,fr18,fr10,fr167,fr168,fr22,fr23,fr24],[2,(-19096908),477687805,29995504,348840741,25316985,9448622128,4678519,35275668,40,42785390,814244,892429373,20638824,20638824,(-107395961),18910142,275688936]⟩,⟨[fr165,fr15,fr1,fr2,fr3,fr4,fr5,fr169,fr7,fr8,fr17,fr18,fr10,fr167,fr168,fr25,fr26,fr24],[2,(-50852301),477687805,29995504,348840741,25316985,9448622128,4678519,35275668,40,42785390,814244,892429373,20638824,20638824,107395961,18910142,275688936]⟩,⟨[fr165,fr15,fr1,fr33,fr4,fr5,fr40,fr7,fr8,fr17,fr18,fr27,fr11,fr28,fr29,fr30,fr24],[4,(-62431473),863463634,1049749828,142545946,18897244256,18714076,70551336,80,85570780,1628488,18713360,1591678114,142545946,151259229,37820284,551377872]⟩,⟨[fr201,fr47,fr1,fr5,fr6,fr40,fr21,fr7,fr8,fr17,fr18,fr9,fr10,fr19,fr20,fr24],[2,77959739,234868498,10000000000,132419379,442499,40,7546382,40,11865672,469814,132419459,313270496,(-47304308),8624752,40]⟩,⟨[fr203,fr15,fr47,fr1,fr39,fr33,fr4,fr5,fr6,fr34,fr7,fr8,fr17,fr18,fr41,fr45,fr36,fr42],[1,(-18908811),49479279,44255685,62900444,209257532,73178564,5000000000,86544680,152975699,3773191,20,5932836,234907,63251278,13808695,4312376,62900444]⟩,⟨[fr203,fr15,fr47,fr1,fr16,fr39,fr33,fr4,fr5,fr34,fr7,fr8,fr17,fr41,fr19,fr26,fr13,fr42],[2,(-15644733),238907050,82987892,150995448,142371322,446132454,151880606,10000000000,132862038,7546382,40,11865672,159643424,28635995,8624752,469814,142371322]⟩,⟨[fr202,fr15,fr1,fr33,fr4,fr5,fr6,fr34,fr7,fr8,fr35,fr58,fr59,fr65,fr66,fr67,fr63,fr68],[6,(-272470821),420779646,1338397362,283825848,30000000000,636824016,1035410130,22639146,120,662767944,29444648,192823808,35597016,1409442,222509943,25874256,259516401]⟩,⟨[fr202,fr15,fr47,fr1,fr16,fr33,fr4,fr5,fr34,fr7,fr8,fr35,fr58,fr66,fr73,fr71,fr72,fr68],[6,(-459501494),829647824,420779646,1022471632,1338397362,283825848,30000000000,398586114,22639146,120,1048415560,29444648,1409442,354518863,35597016,25874256,355928305]⟩,⟨[fr202,fr15,fr47,fr1,fr33,fr4,fr5,fr34,fr7,fr8,fr35,fr58,fr59,fr65,fr66,fr78,fr76,fr68],[6,(-30484515),318412008,420779646,1338397362,283825848,30000000000,398586114,22639146,120,25943928,29444648,511235816,35597016,1409442,63303939,25874256,100310397]⟩,⟨[fr202,fr15,fr47,fr1,fr33,fr4,fr5,fr6,fr34,fr48,fr8,fr58,fr59,fr90,fr65,fr50,fr91,fr68],[3,(-31586436),146296617,210389823,669198681,141912924,15000000000,25818774,225111831,11319573,60,14722324,242708521,704721,17798508,50110311,12937128,56609892]⟩,⟨[fr203,fr15,fr97,fr33,fr4,fr5,fr34,fr7,fr8,fr41,fr92,fr93,fr94,fr95,fr26,fr96,fr12,fr90],[12,(-146181308),281668958,1916505896,170302290,60000000000,797172228,45278292,240,769982336,(-760288828),359047240,207185690,760288828,51748512,181469711,71194032,2818884]⟩,⟨[fr203,fr15,fr97,fr16,fr33,fr4,fr5,fr34,fr7,fr8,fr17,fr41,fr92,fr93,fr95,fr26,fr98,fr13],[6,(-82838923),285864462,165748552,875378672,64432576,30000000000,398586114,22639146,120,35597016,550739720,(-463018690),179523620,463018690,25874256,121812709,1409442]⟩,⟨[fr203,fr15,fr97,fr16,fr33,fr4,fr5,fr34,fr7,fr8,fr18,fr41,fr92,fr93,fr95,fr55,fr22,fr12],[6,(-71427114),285864462,165748552,875378672,64432576,30000000000,398586114,22639146,120,1409442,550739720,(-463018690),179523620,463018690,25874256,121812709,35597016]⟩,⟨[fr203,fr15,fr47,fr97,fr16,fr33,fr4,fr5,fr34,fr7,fr8,fr17,fr18,fr41,fr92,fr95,fr99,fr100],[2,(-9181627),179523620,59383430,150995448,303761132,9509284,10000000000,132862038,7546382,40,11865672,469814,159643424,(-142371322),142371322,8624752,28635995]⟩,⟨[fr203,fr15,fr47,fr97,fr33,fr4,fr5,fr6,fr34,fr7,fr8,fr41,fr92,fr95,fr101,fr102,fr12,fr90],[2,(-18755374),28528172,59383430,303761132,9509284,10000000000,150995448,283857486,7546382,40,159643424,(-142371322),142371322,8624752,28635995,11865672,469814]⟩,⟨[fr203,fr15,fr47,fr97,fr33,fr5,fr80,fr7,fr8,fr17,fr41,fr92,fr95,fr104,fr105,fr13,fr208,fr83],[2,(-21239024),320,78401998,313270416,9933568981,66431019,7546382,40,11865672,188171276,(-156635248),156635248,8624752,31013316,469814,23773210,264838918]⟩,⟨[fr203,fr15,fr47,fr1,fr33,fr4,fr5,fr34,fr7,fr8,fr17,fr92,fr95,fr104,fr105,fr13,fr115,fr83],[6,265582661,423378230,141136558,751639972,188171276,30000000000,398586114,22639146,120,35597016,(-187648830),187648830,25874256,45997129,1409442,399108560,772273192]⟩,⟨[fr203,fr15,fr47,fr1,fr5,fr6,fr34,fr74,fr8,fr17,fr92,fr95,fr77,fr104,fr105,fr13,fr115,fr116],[1,126436295,117518763,39116605,5000000000,222623648,289054667,3773191,20,5932836,39158782,39158822,137093983,4312376,(-4072743),234907,183907405,78317604]⟩,⟨[fr203,fr15,fr47,fr1,fr33,fr5,fr198,fr74,fr8,fr18,fr94,fr117,fr103,fr77,fr20,fr118,fr12,fr119],[6,(-303419708),102344916,704605494,1613872162,30000000000,132862038,22639146,120,1409442,635319423,60898413,44287346,419102782,25874256,(-141912924),35597016,441558972]⟩,⟨[fr203,fr15,fr47,fr1,fr5,fr80,fr74,fr8,fr18,fr92,fr77,fr20,fr118,fr12,fr83,fr121,fr122,fr123],[2,503253000,391672814,234868498,9933568981,66431019,7546382,40,469814,313270496,744093830,8624752,(-47304308),11865672,891379910,759403030,313270576,313270496]⟩,⟨[fr203,fr15,fr1,fr33,fr5,fr80,fr74,fr8,fr18,fr92,fr103,fr20,fr118,fr12,fr83,fr124,fr125,fr135],[4,(-481681660),469736996,1233693423,19867137962,132862038,15092764,80,939628,626540992,372046915,17249504,(-94608616),23731344,1782759820,332795117,489599753,713475430]⟩,⟨[fr203,fr15,fr47,fr1,fr5,fr6,fr34,fr74,fr8,fr18,fr92,fr94,fr77,fr20,fr118,fr12,fr116,fr137],[3,441608924,430873933,352302747,15000000000,511235656,710528713,11319573,60,704721,313270456,156635288,802870169,12937128,(-70956462),17798508,313270456,669198681]⟩,⟨[fr203,fr15,fr47,fr1,fr33,fr5,fr198,fr74,fr8,fr17,fr18,fr94,fr117,fr103,fr77,fr23,fr147,fr119],[6,(-306238592),102344916,704605494,1613872162,30000000000,132862038,22639146,120,35597016,1409442,635319423,60898413,44287346,419102782,25874256,(-141912924),441558972]⟩,⟨[fr203,fr15,fr47,fr1,fr5,fr80,fr74,fr8,fr17,fr18,fr92,fr77,fr23,fr147,fr83,fr121,fr123,fr122],[2,502313372,391672814,234868498,9933568981,66431019,7546382,40,11865672,469814,313270496,744093830,8624752,(-47304308),891379910,759403030,313270496,313270576]⟩,⟨[fr203,fr15,fr47,fr1,fr33,fr5,fr80,fr74,fr8,fr17,fr18,fr92,fr103,fr77,fr23,fr147,fr83,fr125],[6,(-11865944),35913897,704605494,958695847,29800706943,199293057,22639146,120,35597016,1409442,939811488,379701515,713475430,25874256,(-141912924),2674139730,199293057]⟩,⟨[fr203,fr15,fr47,fr1,fr16,fr5,fr34,fr74,fr8,fr17,fr18,fr92,fr94,fr77,fr23,fr147,fr116,fr137],[3,440199482,942109589,352302747,511235656,15000000000,199293057,11319573,60,17798508,704721,313270456,156635288,802870169,12937128,(-70956462),313270456,669198681]⟩,⟨[fr203,fr15,fr47,fr16,fr33,fr4,fr5,fr34,fr8,fr17,fr18,fr92,fr94,fr95,fr149,fr150,fr101,fr151],[7,(-58687066),628332670,290950348,1181930822,62974209,35000000000,465017133,140,41529852,1644349,(-379532767),148458575,379532767,(-347630601),(-26412337),30186632,55688410]⟩,⟨[fr203,fr15,fr47,fr16,fr33,fr4,fr5,fr34,fr8,fr18,fr92,fr94,fr95,fr149,fr150,fr101,fr152,fr12],[7,(-44528508),628332670,290950348,1181930822,62974209,35000000000,465017133,140,1644349,(-379532767),148458575,379532767,(-347630601),(-26412337),30186632,55688410,41529852]⟩,⟨[fr203,fr15,fr1,fr39,fr33,fr5,fr198,fr8,fr17,fr18,fr92,fr117,fr103,fr149,fr150,fr101,fr153,fr83],[3,(-9026318),352302747,51172458,461390975,15000000000,66431019,60,17798508,704721,290336259,35913897,135979912,356737715,(-11319573),12937128,70956462,1270638846]⟩,⟨[fr203,fr15,fr47,fr1,fr33,fr5,fr80,fr8,fr17,fr18,fr92,fr94,fr149,fr150,fr101,fr153,fr154,fr116],[6,(-18052636),415615412,704605494,1338397362,29800706943,199293057,120,35597016,1409442,180408458,759403030,713475430,(-22639146),25874256,141912924,(-363472390),180408458]⟩,⟨[fr203,fr15,fr47,fr16,fr33,fr4,fr5,fr34,fr8,fr17,fr18,fr92,fr94,fr95,fr155,fr156,fr101,fr157],[21,(-137324610),1884998010,872851044,3545792466,188922627,105000000000,1395051399,420,124589556,4933047,(-1138598301),445375725,1138598301,(-1016479466),26412337,90559896,167065230]⟩]
private theorem frk8:FQ.allOk 17 frc8=true:=by decide +kernel
@[reducible] private noncomputable def frc9:List FQ.C:=[⟨[fr203,fr15,fr47,fr1,fr33,fr4,fr5,fr34,fr8,fr92,fr94,fr103,fr95,fr155,fr156,fr101,fr12,fr90],[6,(-28509138),320358099,222104943,1139073962,85151145,30000000000,398586114,120,(-196728612),285062556,648697,198674703,(-35847116),7546382,25874256,35597016,1409442]⟩,⟨[fr203,fr15,fr47,fr1,fr33,fr4,fr5,fr34,fr74,fr8,fr17,fr18,fr92,fr94,fr103,fr155,fr101,fr159],[12,(-181680063),640716198,1238908698,2543047528,170302290,60000000000,797172228,45278292,240,71194032,2818884,401241588,967474518,133747196,972811420,51748512,198674703]⟩,⟨[fr203,fr15,fr47,fr1,fr33,fr4,fr5,fr34,fr8,fr17,fr18,fr92,fr94,fr103,fr95,fr160,fr161,fr101],[6,(-57535324),320358099,222104943,1139073962,85151145,30000000000,398586114,120,35597016,1409442,(-196728612),285062556,648697,198674703,20754352,22639146,25874256]⟩]
private theorem frk9:FQ.allOk 17 frc9=true:=by decide +kernel
@[reducible] private noncomputable def frc10:List FQ.C:=[⟨[fr43,fr15,fr1,fr16,fr4,fr5,fr6,fr34,fr21,fr44,fr8,fr17,fr45,fr19,fr26,fr13,fr24,fr46],[12,(-164409601),1041787112,274626132,594974272,60000000000,1622581244,2329841264,38576666,50432688,240,63640224,899742156,27764363,49457940,476076,38576666,325338804]⟩,⟨[fr38,fr15,fr1,fr16,fr39,fr33,fr4,fr5,fr34,fr7,fr8,fr41,fr58,fr59,fr60,fr61,fr62,fr63,fr64],[24,(-324481611),2194631676,1125173304,1269847860,1799484312,1078891092,120000000000,1414520040,100865376,480,1137475128,534340072,488055484,127280448,952152,189229365,98915880,317461965]⟩,⟨[fr38,fr15,fr1,fr16,fr39,fr33,fr69,fr4,fr5,fr34,fr7,fr8,fr58,fr59,fr61,fr70,fr71,fr72,fr64],[12,(-50918754),1097315838,278217870,350555148,757557765,142184391,539445546,60000000000,707260020,50432688,240,172380442,575791321,476076,87162711,63640224,49457940,87638787]⟩,⟨[fr38,fr15,fr1,fr16,fr39,fr33,fr69,fr4,fr5,fr34,fr74,fr8,fr58,fr59,fr60,fr75,fr76,fr77,fr64],[12,(-189968808),1097315838,182223618,254560896,709560639,190181517,539445546,60000000000,707260020,50432688,240,140382358,687784615,63640224,476076,49457940,141555816,63640224]⟩,⟨[fr38,fr15,fr1,fr16,fr39,fr33,fr4,fr5,fr34,fr7,fr8,fr17,fr18,fr41,fr58,fr59,fr88,fr89,fr64],[6,(-136457034),548657919,267483776,303652415,449871078,269722773,30000000000,353630010,25216344,120,31820112,238038,242940132,126680243,142728196,24728970,6904775,74186910]⟩,⟨[fr43,fr15,fr1,fr5,fr80,fr126,fr44,fr8,fr18,fr114,fr127,fr128,fr20,fr118,fr12,fr83,fr121,fr129,fr130],[4,950467734,545587128,19882123330,117876670,594974272,16810896,80,158692,1125787832,594974272,1406841080,16485980,(-89907591),21213408,535666996,1425701884,594974272,1565059348]⟩,⟨[fr43,fr15,fr1,fr16,fr33,fr5,fr80,fr131,fr44,fr8,fr18,fr132,fr133,fr128,fr20,fr118,fr12,fr134,fr135],[60,(-26567562326),8183806920,24921822420,33251444032,298231849950,1768150050,22586281080,252163440,1200,2380380,1784922816,7528760360,(-19721962136),247289700,(-1348613865),318201120,22586281080,39851339244]⟩,⟨[fr43,fr15,fr1,fr5,fr80,fr126,fr44,fr8,fr17,fr18,fr114,fr127,fr133,fr128,fr23,fr147,fr83,fr121,fr129],[8,330375594,1091174256,39764246660,235753340,16154033,33621792,160,42426816,317384,295251479,1189948544,391264837,1248622812,32971960,(-179815182),3027658177,503814746,16154033]⟩,⟨[fr43,fr15,fr1,fr16,fr33,fr5,fr80,fr131,fr44,fr8,fr17,fr18,fr127,fr133,fr128,fr23,fr147,fr83,fr134],[12,(-8251355),1636761384,820738278,186891214,59646369990,353630010,353630010,50432688,240,63640224,476076,1784922816,712850942,1369119472,49457940,(-269722773),4163626206,353630010]⟩,⟨[fr170,fr15,fr1,fr16,fr32,fr33,fr4,fr5,fr6,fr34,fr7,fr8,fr17,fr18,fr36,fr24,fr46,fr171],[4,(-87273639),680948132,18713360,1044131608,1087177264,325061448,18897244256,2434580144,2453294220,70551336,80,85570780,1628488,37820284,551377872,343775524,69993867]⟩,⟨[fr170,fr15,fr1,fr16,fr32,fr33,fr4,fr5,fr172,fr7,fr8,fr17,fr18,fr173,fr36,fr24,fr46,fr83],[1,(-4319943),100243166,4678340,46372782,271794316,151259229,4724311064,4678519,17637834,20,21392695,407122,139987734,9455071,137844468,155937748,333348087]⟩,⟨[fr170,fr15,fr47,fr1,fr16,fr4,fr5,fr34,fr131,fr44,fr8,fr17,fr18,fr45,fr36,fr24,fr46,fr174,fr116],[12,(-1013453884),6388745792,998712788,3183354080,2019315952,56691732768,56142228,1055786590,211654008,240,256712340,4885464,3261531792,113460852,598347026,925499568,51051301,1055786590]⟩,⟨[fr170,fr15,fr47,fr1,fr33,fr4,fr5,fr6,fr34,fr131,fr44,fr8,fr17,fr18,fr54,fr45,fr36,fr24,fr175],[2,(-56315547),507820045,149435031,77463208,250371132,9448622128,462490612,471847650,154249928,35275668,40,42785390,814244,103198627,362926797,18910142,121439008,154249928]⟩,⟨[fr170,fr15,fr1,fr33,fr4,fr5,fr6,fr34,fr7,fr8,fr17,fr173,fr45,fr19,fr26,fr13,fr24,fr46],[12,(-124549317),998712788,3205391712,2019315952,56691732768,3183354080,3239496308,211654008,240,256712340,1975983056,56140080,289331255,113460852,4885464,1654133616,2019318100]⟩,⟨[fr170,fr15,fr47,fr1,fr16,fr4,fr5,fr34,fr131,fr7,fr8,fr17,fr54,fr45,fr19,fr26,fr13,fr24,fr175],[4,(-43065867),2155373104,358695436,1164282720,226165100,18897244256,18714076,343775524,70551336,80,85570780,421149044,666028220,83548165,37820284,1628488,207602348,343775524]⟩,⟨[fr170,fr15,fr1,fr33,fr5,fr6,fr34,fr7,fr8,fr17,fr18,fr54,fr45,fr19,fr26,fr176,fr24,fr46],[4,(-107953329),501180592,563634916,18897244256,1734223344,1752937420,70551336,80,85570780,1628488,504828988,18713360,12305587,37820284,322108360,551377872,504829704]⟩,⟨[fr170,fr15,fr47,fr1,fr16,fr4,fr5,fr34,fr131,fr7,fr8,fr17,fr18,fr54,fr45,fr19,fr26,fr24,fr175],[4,(-39808891),2155373104,358695436,1164282720,226165100,18897244256,18714076,343775524,70551336,80,85570780,1628488,421149044,666028220,83548165,37820284,207602348,343775524]⟩,⟨[fr170,fr15,fr1,fr16,fr33,fr4,fr5,fr6,fr34,fr7,fr8,fr18,fr173,fr22,fr55,fr12,fr24,fr46],[12,(-478682110),998712788,56140080,3261531792,2019315952,56691732768,3127214000,3183356228,211654008,240,4885464,2088263216,289331255,113460852,256712340,1654133616,2075458180]⟩,⟨[fr170,fr15,fr47,fr1,fr16,fr4,fr5,fr34,fr131,fr44,fr8,fr18,fr54,fr45,fr22,fr55,fr12,fr24,fr175],[2,(-42370511),1086505469,188166635,617417028,95444716,9448622128,9357038,154249928,35275668,40,814244,219393439,324195193,37364624,18910142,42785390,121439008,154249928]⟩,⟨[fr170,fr15,fr1,fr33,fr4,fr5,fr6,fr34,fr7,fr8,fr17,fr18,fr173,fr45,fr25,fr56,fr24,fr46],[12,(-216880991),998712788,3205391712,2019315952,56691732768,3183354080,3239496308,211654008,240,256712340,4885464,1975983056,56140080,51051301,113460852,1654133616,2019318100]⟩,⟨[fr170,fr15,fr47,fr1,fr16,fr33,fr4,fr5,fr34,fr131,fr7,fr8,fr17,fr18,fr54,fr45,fr56,fr24,fr175],[2,(-34860789),987948491,149435031,462490612,59825374,232733298,9448622128,9357038,171887762,35275668,40,42785390,814244,120836461,362926797,18910142,103801174,171887762]⟩,⟨[fr170,fr15,fr1,fr16,fr33,fr5,fr6,fr34,fr7,fr8,fr17,fr18,fr173,fr54,fr177,fr20,fr24,fr46],[4,(-45592666),501180592,18713360,582348276,18897244256,1715509984,1734224060,70551336,80,85570780,1628488,359535080,504828988,12305587,37820284,551377872,523543064]⟩,⟨[fr170,fr15,fr47,fr1,fr16,fr5,fr34,fr131,fr7,fr8,fr17,fr18,fr114,fr54,fr45,fr177,fr20,fr24,fr175],[8,(-75425776),4649993858,830473422,2554730540,37794488512,37428152,687551048,141102672,160,171141560,3256976,226165100,1181545738,1218973890,110555055,75640568,415204696,687551048]⟩,⟨[fr170,fr15,fr47,fr1,fr33,fr5,fr6,fr34,fr44,fr8,fr17,fr18,fr178,fr54,fr57,fr26,fr24,fr46],[4,(-53289619),841459472,716223800,797391484,18897244256,2594396176,2613110252,70551336,80,85570780,1628488,860172832,289785780,95216017,37820284,551377872,308499856]⟩,⟨[fr170,fr15,fr47,fr1,fr33,fr5,fr6,fr34,fr131,fr7,fr8,fr17,fr18,fr173,fr178,fr54,fr45,fr26,fr175],[2,(-185732711),840709485,262895883,54013780,9448622128,916334020,925691058,275688936,35275668,40,42785390,814244,207602348,324911284,240108907,249465945,18910142,275688936]⟩,⟨[fr170,fr15,fr1,fr69,fr4,fr5,fr6,fr40,fr44,fr8,fr186,fr81,fr82,fr76,fr128,fr24,fr83,fr187],[2,(-46),265291599,9356680,237713191,9448622128,524874914,534231952,35275668,40,(-4791432),42785390,814244,18910142,308499856,275688936,935273922,296518403]⟩,⟨[fr170,fr15,fr1,fr33,fr4,fr5,fr40,fr44,fr8,fr58,fr81,fr82,fr76,fr128,fr24,fr83,fr191,fr87],[6,(-138),788687649,1054541260,720326721,28345866384,28071114,105827004,120,520083482,128356170,2442732,56730426,925499568,827066808,696739246,692256681,548153522]⟩,⟨[fr170,fr15,fr1,fr33,fr69,fr4,fr5,fr40,fr44,fr8,fr58,fr81,fr82,fr76,fr128,fr24,fr83,fr130],[6,(-138),788687649,593036806,1009657976,720326721,28345866384,28071114,105827004,120,289331255,128356170,2442732,56730426,925499568,827066808,1619748154,692256681]⟩,⟨[fr170,fr15,fr47,fr1,fr33,fr4,fr5,fr40,fr131,fr44,fr8,fr58,fr59,fr81,fr82,fr76,fr128,fr116,fr192],[6,(-138),2346390297,788687649,1602694782,720326721,28345866384,28071114,827066808,105827004,120,289331255,809874077,128356170,2442732,56730426,925499568,827066808,1853917515]⟩,⟨[fr170,fr15,fr47,fr33,fr4,fr5,fr34,fr131,fr7,fr8,fr173,fr127,fr94,fr133,fr95,fr26,fr96,fr12,fr90],[24,(-1277237440),6067283772,4005438668,2759012244,113383465536,112284456,3308267232,423308016,480,4010068816,(-2309482956),1232774082,879102298,1638522618,226921704,758113989,513424680,9770928]⟩,⟨[fr170,fr15,fr47,fr97,fr33,fr4,fr5,fr34,fr131,fr7,fr8,fr17,fr173,fr127,fr133,fr95,fr26,fr98,fr13],[12,(-1343240105),1800867804,1232774082,1591794640,1379506122,56691732768,56142228,1654133616,211654008,240,256712340,3648733184,(-2387515560),234088802,1435648350,113460852,687250515,4885464]⟩,⟨[fr170,fr15,fr47,fr33,fr4,fr5,fr34,fr131,fr7,fr8,fr18,fr173,fr127,fr94,fr133,fr95,fr55,fr22,fr12],[24,(-432003646),6067283772,4005438668,2759012244,113383465536,112284456,3308267232,423308016,480,9770928,4010068816,(-2309482956),1232774082,879102298,1638522618,226921704,758113989,513424680]⟩]
private theorem frk10:FQ.allOk 18 frc10=true:=by decide +kernel
@[reducible] private noncomputable def frc11:List FQ.C:=[⟨[fr170,fr15,fr47,fr97,fr33,fr4,fr5,fr34,fr131,fr7,fr8,fr17,fr18,fr173,fr127,fr133,fr95,fr99,fr100],[12,(-639733259),1800867804,1232774082,1591794640,1379506122,56691732768,56142228,1654133616,211654008,240,256712340,4885464,3648733184,(-2387515560),234088802,1435648350,113460852,687250515]⟩,⟨[fr170,fr15,fr47,fr33,fr4,fr5,fr34,fr131,fr7,fr8,fr173,fr127,fr94,fr133,fr95,fr101,fr102,fr12,fr90],[24,(-287076820),6067283772,4005438668,2759012244,113383465536,112284456,3308267232,423308016,480,4010068816,(-2309482956),1232774082,879102298,1638522618,226921704,758113989,513424680,9770928]⟩,⟨[fr170,fr15,fr47,fr97,fr166,fr33,fr5,fr80,fr131,fr7,fr8,fr17,fr173,fr127,fr95,fr104,fr105,fr13,fr129],[20,(-4310049),3064,5290155548,1779140036,275784596,94439436090,46785190,223623688,352756680,400,427853900,7329695584,(-5383725412),5160101724,189101420,1379506327,8142440,2533265672]⟩,⟨[fr170,fr15,fr47,fr97,fr166,fr33,fr4,fr5,fr80,fr131,fr7,fr8,fr17,fr173,fr127,fr104,fr105,fr13,fr134],[20,(-4310049),5160104788,130053824,1779140036,5435886320,5160101724,94439436090,46785190,5383725412,352756680,400,427853900,7329695584,(-5383725412),189101420,1379506327,8142440,2626836052]⟩,⟨[fr170,fr15,fr47,fr1,fr16,fr33,fr4,fr5,fr34,fr131,fr7,fr8,fr17,fr173,fr127,fr104,fr105,fr13,fr115],[12,1836199207,5202672180,447334916,977842592,634695740,2570693824,56691732768,56142228,1654133616,211654008,240,256712340,1245614088,(-1654133616),113460852,565020191,4885464,2626836052]⟩,⟨[fr170,fr15,fr47,fr1,fr33,fr5,fr80,fr131,fr44,fr8,fr18,fr94,fr132,fr133,fr128,fr20,fr118,fr12,fr119],[20,(-2363663454),2756892940,5030047900,5909911708,94439436090,46785190,2756889360,352756680,400,8142440,4715316715,1076252609,918963120,3714156516,189101420,(-1200544535),427853900,3545493726]⟩,⟨[fr170,fr15,fr47,fr1,fr5,fr80,fr131,fr44,fr8,fr18,fr127,fr94,fr133,fr128,fr20,fr118,fr12,fr129,fr120],[8,(-388),2027106443,2012019160,37775774436,18714076,178406477,141102672,160,3256976,2152505218,1886126686,776970565,2431127600,75640568,(-480217814),171141560,924349267,1397383963]⟩,⟨[fr170,fr15,fr47,fr1,fr5,fr80,fr44,fr8,fr18,fr127,fr128,fr20,fr118,fr12,fr83,fr121,fr129,fr122,fr123],[4,3440067622,3122072412,1006009580,18887887218,9357038,70551336,80,1628488,2019315952,4655631616,37820284,(-240108907),85570780,3772253372,5160101724,551377872,4072924460,2019315952]⟩,⟨[fr170,fr15,fr47,fr1,fr33,fr5,fr80,fr44,fr8,fr18,fr127,fr133,fr128,fr20,fr118,fr12,fr83,fr129,fr125],[4,(-194),542021550,1006009580,227160310,18887887218,9357038,70551336,80,1628488,2019315952,860016954,1215563800,37820284,(-240108907),85570780,3772253372,551377872,560734910]⟩,⟨[fr170,fr15,fr1,fr33,fr5,fr80,fr44,fr8,fr18,fr94,fr132,fr128,fr20,fr118,fr12,fr121,fr129,fr130],[20,1312189026,5030047900,1315096108,94439436090,46785190,352756680,400,8142440,4715316715,1076252609,7390008996,189101420,(-1200544535),427853900,1968284994,2756889360,5513782300]⟩,⟨[fr170,fr15,fr1,fr33,fr5,fr80,fr131,fr44,fr8,fr18,fr132,fr133,fr128,fr20,fr118,fr12,fr83,fr134,fr135],[60,(-6801802006),15090143700,8880679592,283318308270,140355570,16541346900,1058270040,1200,24427320,6057947856,5513782300,11431657904,567304260,(-3601633605),1283561700,56583800580,8270678820,10202698644]⟩,⟨[fr170,fr15,fr47,fr1,fr5,fr80,fr131,fr44,fr8,fr18,fr127,fr133,fr128,fr20,fr118,fr12,fr83,fr137,fr120],[12,37427570,1654135764,3018028740,56663661654,28071114,1654133616,211654008,240,4885464,6057947856,2570693824,3684119552,113460852,(-720326721),256712340,11316760116,56142228,634695740]⟩,⟨[fr170,fr15,fr47,fr1,fr5,fr80,fr131,fr44,fr8,fr18,fr132,fr133,fr128,fr20,fr118,fr12,fr83,fr137,fr122],[20,1408589918,2756892940,5030047900,94439436090,46785190,2756889360,352756680,400,8142440,2019315952,918963120,7486409888,189101420,(-1200544535),427853900,18861266860,2112886332,1634595036]⟩,⟨[fr170,fr15,fr47,fr1,fr33,fr5,fr34,fr131,fr44,fr8,fr18,fr132,fr133,fr128,fr20,fr118,fr12,fr83,fr194],[20,(-970),1700449774,5030047900,126143574,94486221280,93570380,2756889360,352756680,400,8142440,2019315952,1271110842,6077819000,189101420,(-1200544535),427853900,18767696480,1056443166]⟩,⟨[fr170,fr15,fr47,fr1,fr33,fr5,fr80,fr131,fr44,fr8,fr18,fr132,fr133,fr128,fr20,fr118,fr12,fr83,fr195],[20,(-970),1700449774,5030047900,126143574,94439436090,46785190,3813332526,352756680,400,8142440,2019315952,1271110842,6077819000,189101420,(-1200544535),427853900,18861266860,1056443166]⟩,⟨[fr170,fr15,fr47,fr1,fr33,fr5,fr80,fr131,fr44,fr8,fr18,fr127,fr94,fr128,fr20,fr118,fr12,fr154,fr116],[4,(-194),1402038504,1006009580,1087177264,18887887218,9357038,551377872,70551336,80,1628488,299282044,1720033908,1215563800,37820284,(-240108907),85570780,(-3107882260),850659916]⟩,⟨[fr170,fr15,fr47,fr1,fr33,fr5,fr80,fr131,fr44,fr8,fr17,fr18,fr94,fr132,fr133,fr128,fr23,fr147,fr119],[20,(-2379948409),2756892940,5030047900,5909911708,94439436090,46785190,2756889360,352756680,400,427853900,8142440,4715316715,1076252609,918963120,3714156516,189101420,(-1200544535),3545493726]⟩,⟨[fr170,fr15,fr47,fr1,fr5,fr80,fr131,fr44,fr8,fr17,fr18,fr127,fr133,fr128,fr23,fr147,fr83,fr121,fr129],[4,178471063,678317736,1006009580,18887887218,9357038,424438724,70551336,80,85570780,1628488,2019315952,814584892,1397292048,37820284,(-240108907),3772253372,272592372,126939148]⟩,⟨[fr170,fr15,fr47,fr1,fr33,fr5,fr80,fr131,fr44,fr8,fr17,fr18,fr127,fr133,fr128,fr23,fr147,fr83,fr134],[4,(-3257185),542021550,1006009580,227160310,18887887218,9357038,560734910,70551336,80,85570780,1628488,2019315952,860016954,1215563800,37820284,(-240108907),3772253372,9357038]⟩,⟨[fr170,fr15,fr47,fr1,fr33,fr5,fr80,fr131,fr44,fr8,fr17,fr18,fr127,fr94,fr128,fr23,fr147,fr154,fr116],[4,(-3257185),1402038504,1006009580,1087177264,18887887218,9357038,551377872,70551336,80,85570780,1628488,299282044,1720033908,1215563800,37820284,(-240108907),(-3107882260),850659916]⟩,⟨[fr170,fr15,fr47,fr1,fr33,fr5,fr6,fr34,fr131,fr44,fr8,fr17,fr18,fr94,fr132,fr133,fr128,fr26,fr148],[4,(-92084956),551378588,1006009580,236517348,18897244256,2344948408,2363662484,551377872,70551336,80,85570780,1628488,352147722,333433646,183792624,1215563800,37820284,240108907]⟩,⟨[fr170,fr15,fr47,fr33,fr4,fr5,fr34,fr131,fr8,fr17,fr18,fr127,fr94,fr133,fr95,fr196,fr197,fr101,fr151],[24,(-829996115),6067283772,4005438668,2759012244,113383465536,112284456,3308267232,480,513424680,9770928,(-2309482956),1232774082,879102298,1638522618,(-4433376832),(-423308016),226921704,758113989]⟩,⟨[fr170,fr15,fr47,fr1,fr33,fr4,fr5,fr34,fr131,fr8,fr18,fr94,fr133,fr95,fr196,fr197,fr101,fr152,fr12],[4,(-33398830),1011213962,384913826,795877720,459835374,18897244256,18714076,551377872,80,1628488,397919260,210669354,80630190,(-225677704),(-70551336),37820284,30123875,85570780]⟩,⟨[fr170,fr15,fr47,fr1,fr39,fr33,fr5,fr198,fr131,fr8,fr17,fr18,fr127,fr133,fr196,fr197,fr101,fr153,fr83],[12,(-23345307),1626064650,3018028740,9357038,681480930,56691732768,18714076,1654133616,240,256712340,4885464,6057947856,2580050862,3646691400,(-211654008),113460852,720326721,11298046040]⟩,⟨[fr170,fr15,fr47,fr1,fr33,fr5,fr80,fr131,fr8,fr17,fr18,fr94,fr132,fr196,fr197,fr101,fr153,fr154,fr116],[4,(-7781769),1102756460,1006009580,787895220,18887887218,9357038,551377872,80,85570780,1628488,1271110842,149641022,1215563800,(-70551336),37820284,240108907,(-1312189996),551377872]⟩,⟨[fr170,fr15,fr47,fr33,fr4,fr5,fr34,fr131,fr8,fr17,fr18,fr127,fr94,fr133,fr95,fr199,fr200,fr101,fr157],[24,(-291380997),6067283772,4005438668,2759012244,113383465536,112284456,3308267232,480,513424680,9770928,(-2309482956),1232774082,879102298,1638522618,(-4292274160),141102672,226921704,758113989]⟩,⟨[fr170,fr15,fr47,fr97,fr33,fr4,fr5,fr80,fr131,fr8,fr127,fr133,fr95,fr199,fr200,fr101,fr158,fr12,fr90],[24,(-56462616),3573664494,2507654835,3192946318,2773047801,113327323308,56142228,3308267232,480,(-4859244462),444785009,2885332257,(-7654528016),141102672,226921704,1388536587,513424680,9770928]⟩,⟨[fr170,fr15,fr47,fr1,fr16,fr33,fr5,fr34,fr131,fr44,fr8,fr17,fr18,fr127,fr94,fr132,fr199,fr101,fr159],[4,(-162320075),2528741748,1006009580,1977363160,236517348,18897244256,18714076,551377872,70551336,80,85570780,1628488,(-551377872),444044034,425329958,1215563800,37820284,240108907]⟩,⟨[fr170,fr15,fr47,fr1,fr33,fr4,fr5,fr34,fr131,fr44,fr8,fr17,fr18,fr94,fr132,fr133,fr95,fr161,fr101],[6,(-78367864),1498746618,740039664,1217915680,671678736,28345866384,28071114,827066808,8301448,120,128356170,2442732,687250515,36148650,291904931,48647985,97525556,56730426]⟩,⟨[fr203,fr15,fr47,fr1,fr39,fr33,fr4,fr5,fr6,fr34,fr7,fr8,fr41,fr58,fr60,fr61,fr62,fr63,fr64],[4,(-160914039),61279224,280519764,284742644,892264908,189217232,20000000000,301990896,567714972,15092764,80,319286848,114543980,23731344,939628,46514689,17249504,71185661]⟩,⟨[fr203,fr15,fr47,fr1,fr39,fr33,fr4,fr5,fr34,fr40,fr7,fr8,fr58,fr59,fr61,fr70,fr71,fr72,fr64],[12,(-58236258),645471992,841559292,375297660,2659498772,567651696,60000000000,779876276,17295952,45278292,240,183988516,780921168,2818884,91005531,71194032,51748512,93824415]⟩,⟨[fr203,fr15,fr47,fr1,fr39,fr33,fr4,fr5,fr34,fr40,fr74,fr8,fr58,fr59,fr60,fr75,fr76,fr77,fr64],[3,(-54079599),168911459,210389823,71194032,649787771,141912924,15000000000,179882147,19410910,11319573,60,38453668,217860675,17798508,704721,12937128,33941193,17798508]⟩]
private theorem frk11:FQ.allOk 18 frc11=true:=by decide +kernel
@[reducible] private noncomputable def frc12:List FQ.C:=[⟨[fr203,fr15,fr47,fr1,fr39,fr33,fr4,fr5,fr6,fr34,fr7,fr8,fr17,fr18,fr41,fr58,fr59,fr88,fr64],[3,(-64822908),104270865,210389823,155245536,669198681,141912924,15000000000,109870278,309163335,11319573,60,17798508,704721,122842242,66470836,97185745,12937128,38811384]⟩,⟨[fr209,fr15,fr1,fr5,fr80,fr126,fr44,fr8,fr18,fr127,fr133,fr128,fr20,fr118,fr12,fr83,fr121,fr129,fr130],[10,1263182696,1174342490,49667844905,332155095,626540752,37731910,200,2349070,1566352480,313270576,2467386846,43123760,(-236521540),59328360,4456899550,1917391694,626540752,1018552342]⟩,⟨[fr209,fr15,fr47,fr1,fr33,fr5,fr80,fr131,fr44,fr8,fr18,fr127,fr133,fr128,fr20,fr118,fr12,fr83,fr134],[6,(-9047060),35913897,704605494,958695847,29800706943,199293057,199293057,22639146,120,1409442,939811488,379701515,713475430,25874256,(-141912924),35597016,2674139730,199293057]⟩,⟨[fr209,fr15,fr1,fr16,fr33,fr5,fr80,fr131,fr44,fr8,fr17,fr18,fr132,fr133,fr128,fr23,fr147,fr83,fr134],[30,(-59329720),3523027470,290336259,4323573491,149003534715,996465285,1466371029,113195730,600,177985080,7047210,939811488,488790343,3567377150,129371280,(-709564620),13080362391,1466371029]⟩]
private theorem frk12:FQ.allOk 18 frc12=true:=by decide +kernel
@[reducible] private noncomputable def frc13:List FQ.C:=[⟨[fr170,fr15,fr47,fr1,fr33,fr4,fr5,fr6,fr40,fr131,fr7,fr8,fr173,fr58,fr59,fr179,fr180,fr181,fr63,fr182],[6,(-129945480),492472782,788687649,575844075,720326721,28345866384,1026850707,1054921821,827066808,105827004,120,622807044,565020191,258496205,128356170,2442732,75967800,56730426,206766702]⟩,⟨[fr170,fr15,fr1,fr16,fr33,fr4,fr5,fr6,fr34,fr7,fr8,fr173,fr58,fr179,fr180,fr181,fr63,fr24,fr183],[6,(-239172201),788687649,317401295,1630765896,720326721,28345866384,1274275745,1302346859,105827004,120,1044131608,289331255,128356170,2442732,388065643,56730426,827066808,518864545]⟩,⟨[fr170,fr15,fr47,fr1,fr33,fr69,fr4,fr5,fr40,fr131,fr7,fr8,fr173,fr58,fr59,fr179,fr180,fr184,fr72,fr182],[6,(-451090662),1519323489,788687649,575844075,1026850707,720326721,28345866384,28071114,827066808,105827004,120,622807044,565020191,258496205,128356170,2442732,75967800,56730426,206766702]⟩,⟨[fr170,fr15,fr47,fr1,fr16,fr33,fr4,fr5,fr34,fr7,fr8,fr173,fr58,fr180,fr184,fr71,fr72,fr24,fr183],[6,(-376575710),1274275745,788687649,1591677040,1630765896,720326721,28345866384,28071114,105827004,120,1044131608,289331255,2442732,516421813,128356170,56730426,827066808,518864545]⟩,⟨[fr170,fr15,fr47,fr1,fr33,fr69,fr4,fr5,fr40,fr131,fr44,fr8,fr58,fr59,fr90,fr179,fr76,fr128,fr24,fr182],[6,(-375297720),1205681361,788687649,889486203,713208579,720326721,28345866384,28071114,513424680,105827004,120,460472815,467590957,2442732,128356170,56730426,(-101349792),313642128,128356170]⟩,⟨[fr170,fr15,fr47,fr1,fr16,fr33,fr4,fr5,fr34,fr7,fr8,fr173,fr58,fr179,fr180,fr185,fr76,fr24,fr183],[6,(-257266879),1274275745,788687649,1591677040,1630765896,720326721,28345866384,28071114,105827004,120,1044131608,289331255,128356170,2442732,388065643,56730426,827066808,518864545]⟩,⟨[fr170,fr15,fr47,fr1,fr39,fr33,fr4,fr5,fr34,fr131,fr7,fr8,fr17,fr18,fr173,fr58,fr59,fr193,fr24,fr182],[6,(-26770740),478437225,788687649,461327841,1630765896,720326721,28345866384,28071114,219437271,105827004,120,128356170,2442732,330203652,516252959,341995112,56730426,607629537,170191278]⟩,⟨[fr170,fr15,fr47,fr1,fr33,fr4,fr5,fr6,fr34,fr44,fr8,fr58,fr59,fr90,fr179,fr176,fr193,fr24,fr183],[6,(-130563264),123232899,788687649,1630765896,720326721,28345866384,710408652,738479766,105827004,120,289331255,440634194,2442732,128356170,268690224,56730426,827066808,298547448]⟩]
private theorem frk13:FQ.allOk 19 frc13=true:=by decide +kernel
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
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk4 0 ζ N I B h.so A un J Q ezr erz kz l x y
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 0 ζ lev N D I B A un J Q K M ezr erz t y
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 0 ζ lev N D I B A yn J Q K M ezr erz t y F
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 1 ζ lev N D I B A yn J Q K M ezr erz t y F
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 1 ζ lev N D I A J Q K M ez ezr kz kwz t y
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 0 ζ lev J F h.q.hK B K A un uv h.q.hc M D I hg y s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 2 ζ lev J F h.q.ha B K A un uv ue h.q.hc M D I hg y s0
  ·rcases h.far1 hg fx t with x|x
   ·rcases hf with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 0 ζ lev J F K A un uv yn cm M D her t y x h.oddLimit s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 3 ζ lev N J F h.q.ha B K A uv h.q.hc M D hg t y x s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 1 ζ lev N J B K A un uv cm M D I gr t y x
  ·rcases (show (4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·have y2: -9*H≤yT:=by exact Int.not_lt.mp fun ζ=>FQ.f5 frk1 0 ζ z2 y
    exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 2 ζ lev N J B K A un uv cm M I ef gr her y2 l
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 3 ζ lev N J B K A un uv cm M D I gr her z3 y
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 4 ζ lev J B K A un uv ue cm M D I ef gr her y
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 5 ζ lev N J F K A uv cm M D I ef gr her t y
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 1 ζ lev F D Q B I A uv K J hg hs rv lmu xmu t y s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 4 ζ lev F D B I A un uv K J hg hs lmu xmu t y s0
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 2 ζ lev F D Q B re I A uv K J hs rv xmu t l y s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 5 ζ lev F D B I A uv K J hg hs rv xmu t l y s0
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 3 ζ lev F D Q B re I A uv cm J hs rv lmu x y g s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 6 ζ lev F D B I A uv cm J hs rv lmu xmu t y g s0
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 6 ζ lev F re I A ut ue cm J hs rv l x y g s0
    ·have s06:1≤e:=by have:=N;omega
     have s07:=hv s0
     rcases splitGap53 h.q.hp (by decide) (0) with s1|s1
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk0 0 B s07 s1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 7 ζ lev N F I A un uv cm J hs rv l x y g s1
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 4 ζ lev F D Q B I A uv K J h.q.hL h.q.hX hg hs rv y h.limit s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 7 ζ lev F D B re I A uv K J hs rv hX lmu g y s0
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 8 ζ lev B D R A uv Q I hg high.eq hw high.w2 la y t l x
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 9 ζ lev h.b0 B D R A uv Q I K hg high.eq hw la y t x
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 10 ζ lev B D R A uv Q I F hg high.eq hw high.w2 la y t l
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 11 ζ lev M B D R A uv Q I K F hg high.eq high.w2 la y t
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 12 ζ lev B D R A un uv Q I hg high.eq high.w2 la y t l x
   ·rcases splitGap53 S (by decide) (22) with s0|s0
    ·rcases N with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 13 ζ lev B D R A ut Q I K hg high.eq lm la y t x s1
     ·have s16:1≤e:=by have:=M;omega
      exact Int.not_lt.mp fun ζ=>FQ.f7 frk2 0 lev D hg high.eq t s0 s11 s13
    ·rcases N with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 14 ζ lev J R A uv Q I K ie high.eq high.w2 la y t x s0 s1
     ·have s16:1≤e:=by have:=M;omega
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 15 ζ lev M J A un uv cm I K ie high.eq g y t x s0 s11
   ·rcases N with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases splitGap53 S (by decide) (20) with s1|s1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 16 ζ lev J B h.q.ha D A ut cm I F high.w5 lm g y t l s1
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
      ·rcases step53 e 0 with s3|s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 17 ζ lev J A ut cm I F ie high.eq high.w2 lm g y t l s0 s3
       ·rcases step53 i 0 with s4|s4
        ·rcases step53 a (0) with s5|s5
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 18 ζ lev J A ut cm I F high.eq lm g y t l s0 s1 s3 s5
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 19 ζ lev J D A ut cm I F high.eq lm g y t l s0 s4 s5
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 5 ζ lev J A ut ay cm I F ie high.eq g y t l s0 s1 s2 s4
      ·rcases splitGap53 S (by decide) (21) with s3|s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 6 ζ lev J B D A ut ya cm I F high.w5 lm g y t l s2 s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 8 ζ lev J A ut cm I F ie high.w2 high.w5 g y t l s0 s3
    ·have s06:1≤e:=by have:=M;omega
     rcases splitGap53 S (by decide) (21) with s1|s1
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk3 0 lev B D high.eq high.w2 g s0 s01 s1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 20 ζ lev M J A ut uv cm I F high.eq high.w2 g y t l s01 s1
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases N with s0|⟨s0,s01,s02,s03,s04,s05⟩
     ·rcases splitGap53 S (by decide) (20) with s1|s1
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 21 ζ lev J B h.q.ha D A ut cm I K F high.w5 lm g y7 eq7 s1
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 7 ζ lev J A ut ay cm I K F ie high.eq lm g y7 eq7 s0 s1 s2
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 8 ζ lev J B D A ut ya cm I K F high.eq lm g y7 eq7 s0 s2
     ·have s06:1≤e:=by have:=M;omega
      rcases splitGap53 S (by decide) (21) with s1|s1
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk3 0 lev B D high.eq high.w2 g s0 s01 s1
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 22 ζ lev J D A ut cm I K F high.eq high.w2 high.w5 g y7 eq7 s01 s1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 9 ζ lev J B D A un uv cm I K F high.w2 high.w5 g y ge8
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 23 ζ lev J B D R A uv I K F high.eq high.w2 la g cg y s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 24 ζ lev J B D R A uv I F high.eq high.w2 la g cg y s0 s02
   ·rcases N with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 25 ζ lev J B D A ut I K F high.eq high.w2 lm g cg y s0 s1
    ·have s16:1≤e:=by have:=M;omega
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 26 ζ lev J B D A ut I K F high.eq high.w2 g cg y s0 s1 s11
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 27 ζ lev M B D R A uv I K F high.eq high.w2 la g cg y s0
   ·rcases N with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 28 ζ lev J B D A ut I high.eq lm la g cg y s0 s02 s03 s1
    ·have s16:1≤e:=by have:=M;omega
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 29 ζ lev J B D A ut cm I high.eq high.w2 g y s0 s02 s03 s1 s11
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 30 ζ lev J B D R A ut cm I K F high.w2 lm la g y s0
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 31 ζ lev J B D R A uv I K F high.eq high.w2 lm la g cg y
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
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 10 ζ K re h.so A D M ezr erz kz kwz t l x y B
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 0 ζ lev K h.q.hv.1 h.q.hr F A ut D M I J erz az ar t y B
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 1 ζ lev K h.q.hr F h.so A ur D M I J erz az ar t y B
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 2 ζ lev K h.q.hr F h.so A ur D M I J erz az ar t y B
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 3 ζ lev K h.q.he.2 h.so A ue D M I J ez kz kwz t y B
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 9 ζ lev N F h.q.hK D R A un uv K Q I J y B s0 s1
    ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 10 ζ lev N F h.q.hK D R A uk K Q I J hg y B s0 s2
     ·have s26:1≤e:=by have:=M;omega
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 11 ζ lev M N F R A uv ya cm Q I J her y B s0 s1 s21
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 12 ζ lev M N D R A un uv ya cm Q I J ef her y B s0
  ·rcases h.far1 hg fx t with x|x
   ·rcases hf with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 13 ζ lev N D R A un uv K Q I hg her t y x B s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 14 ζ lev M N F R A uv ya K Q I ef her t y x B s0
   ·rcases hf with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 15 ζ lev N D A un uv K Q I J ef her t y x B s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 16 ζ lev M N F R A uv ya K Q I J ef her t y B s0
  ·rcases (show (4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·have y2: -9*H≤yT:=by exact Int.not_lt.mp fun ζ=>FQ.f5 frk1 0 ζ z2 y
    rcases hf with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 17 ζ lev N F D R A un uv K Q J hg z2 y2 l B s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 18 ζ lev M N F R A uv ya cm Q J ef her z2 y2 l B s0
   ·rcases hf with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 19 ζ lev N D R A un uv K Q I J hg her z3 y B s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 20 ζ lev M N F D R A uv ya K Q I J ef her y B s0
  ·rcases hf with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 21 ζ lev N F D A un uv K Q I J hg ef j y B s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 22 ζ lev M N F A uv ya K Q I J ie ef her j y B s0
  ·rcases hf with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 23 ζ lev M N D A un uv cm Q I J hw ef t y B s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 24 ζ lev M N D A un uv ya K Q I J hg hw ef her y s0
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk13 0 ζ lev F I D J A un ue ya N K hg hs rv lmu xmu t y s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk13 1 ζ lev I Q D J A un uv N K hg hs lmu xmu t y B s0
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk13 2 ζ lev F I D re J A ue ya N K hg hs rv lmu xmu t y s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk13 3 ζ lev F I Q D J A uv N K hg hs xmu t l y B s0
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk13 4 ζ lev F I D re J A ue ya cm K hs rv hX lmu y g B s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk13 5 ζ lev F I Q D J A uv N K hg hs lmu xmu t y B s0
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases step53 w (0) with s1|s1
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 25 ζ lev I re J A un ue cm K hk l x y g B s0 s1
     ·rcases step53 i 0 with s2|s2
      ·rcases splitGap53 h.q.hp (by decide) (0) with s3|s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk1 1 h.q.hv.1 D hs s1 s2 s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 26 ζ lev I D J A ue cm K hs l x y g B s0 s1 s3
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 27 ζ lev I D re J A ue cm K hs l x y g B s0 s2
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 28 ζ lev F I D J A ue ya cm K hs rv l x y g s01 s07
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk13 6 ζ lev F I h.q.ha D J A uv ya N K h.q.hL h.q.hX hg hs rv y B s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk13 7 ζ lev F I D J A un uv cm K hs rv hX lmu g y B s0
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 29 ζ lev D B N A uv ya M I hg high.eq high.w2 lm la y t l x
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 30 ζ lev D h.b0 B N A uv ya M I J hg high.eq lm la y t x
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 31 ζ lev D B N A uv ya M I F hg high.eq high.w2 lm la y t l
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 0 ζ lev D h.b0 B N A uv ya M I J F hg high.eq lm la y t
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 1 ζ lev D B N A uv ya M I hg high.eq high.w2 lm la y t l x
   ·rcases splitGap53 R (by decide) (22) with s0|s0
    ·rcases Q with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 2 ζ lev D h.b0 h.q.hv.1 B A ut ya M I J hg high.eq la y t x s2
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 3 ζ lev D h.b0 h.q.hv.1 B N A ut ya M I J hg high.eq y t x s2
     ·have s16:1≤e:=by have:=D;omega
      exact Int.not_lt.mp fun ζ=>FQ.f7 frk2 0 lev B hg high.eq t s0 s11 s13
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 4 ζ lev D K h.q.hv.2 B N A uv ya M I J hg high.eq y t x s0
   ·rcases Q with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases splitGap53 R (by decide) (20) with s1|s1
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 5 ζ lev D K B A ut ya cm I F high.w2 high.w5 lm g y t l s1
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
      ·rcases step53 e 0 with s3|s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 6 ζ lev D K A ut ya cm I F high.eq high.w2 lm g y t l s2 s3
       ·rcases step53 i 0 with s4|s4
        ·rcases step53 a (0) with s5|s5
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 7 ζ lev D K A ut cm I F high.eq g y t l s0 s1 s2 s3 s5
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 8 ζ lev D K B A ut cm I F high.eq lm g y t l s0 s2 s5
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 9 ζ lev K B A ut cm I F high.w2 high.w5 g y t l s1 s2 s4
      ·rcases splitGap53 R (by decide) (21) with s3|s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 10 ζ lev K B A ut ya cm I F high.w5 lm g y t l s0 s2 s3
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with s4|s4
        ·rcases step53 a (4) with s5|s5
         ·rcases step53 e 0 with s6|s6
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 11 ζ lev D K A ut ya cm I F high.eq lm g y t l s0 s3 s6
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 12 ζ lev D K A ut ya cm I F high.w5 lm g y t l s0 s3 s6
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 13 ζ lev D K B A uv ya cm I F high.w5 lm g y t l s0 s5
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 14 ζ lev D K B A ut ya cm I F high.w5 lm g y t l s0 s4
    ·have s06:1≤e:=by have:=D;omega
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 15 ζ lev D K B A ut ya cm I F high.eq high.w2 g y t l s0 s01
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases Q with s0|⟨s0,s01,s02,s03,s04,s05⟩
     ·rcases splitGap53 R (by decide) (20) with s1|s1
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 16 ζ lev D K B A ut ya cm I J F high.w2 high.w5 lm g y7 eq7 s1
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 17 ζ lev D K A ut ya cm I J F high.eq lm g y7 eq7 s0 s1 s2
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 18 ζ lev D K B A ut ya cm I J F high.eq lm g y7 eq7 s0 s2
     ·have s06:1≤e:=by have:=D;omega
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 19 ζ lev D K B A ut ya cm I J F high.eq high.w2 g y7 eq7 s0 s01
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 20 ζ lev D K B A un uv ya cm I J F high.w2 high.w5 lm g y ge8
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 21 ζ lev D B N A uv ya I J F high.eq high.w2 lm la g cg y s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 22 ζ lev D K B N A uv ya I F high.w2 lm la g cg y s0 s02
   ·rcases Q with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 23 ζ lev D K h.q.ha B A av ya I J F high.eq lm g cg y s0 s1
    ·have s16:1≤e:=by have:=D;omega
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 24 ζ lev D K B A ut ya I J F high.w2 high.w5 g cg y s0 s1 s11
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 25 ζ lev D B N A uv ya I J F high.eq high.w2 lm la g cg y s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 26 ζ lev D h.b0 B N A ut ya I high.eq lm la g cg y s0 s02 s03
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 27 ζ lev D K h.q.hv.2 B A uv ya cm I J F high.eq high.w2 high.w5 g y s0
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 28 ζ lev D K B N A uv ya cm I J F high.w2 high.w5 lm la cg y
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
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk4 1 ζ B J A un ue D K ezr erz kwz t l x y
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 4 ζ B J A un ue yn D K F I ezr erz t y h.oddLimit
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 2 ζ lev B J A un D K F I ez ezr erz kwz t y
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 3 ζ lev B J A un D K F I ez ezr erz kwz t y
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 4 ζ lev B J h.q.he.2 A D K F I ez ezr kz kwz t y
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 11 ζ lev J N h.q.hK B K A un uv h.q.hc M D I hg y s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 5 ζ lev F J h.q.ha B K A un uv h.q.hc M D I hg her y s0
  ·rcases h.far1 hg fx t with x|x
   ·rcases hf with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 12 ζ lev F J B K A un uv cm M D ef her y x s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 6 ζ lev F J N h.q.ha B K A uv h.q.hc M D hg t y x s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 13 ζ lev F J B K A un uv cm M D I gr t y x
  ·rcases (show (4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·have y2: -9*H≤yT:=by exact Int.not_lt.mp fun ζ=>FQ.f5 frk1 0 ζ z2 y
    exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 14 ζ lev F J B K A un uv cm M I ef gr her y2 l
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 15 ζ lev F J B K A un uv cm M D I gr her z3 y
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 16 ζ lev F J B K A un uv cm M D I ef gr her y
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 17 ζ lev F J N B A uv cm M D I ef gr her t y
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 29 ζ lev D F Q B I A un uv K J hg hs lmu xmu t y s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 7 ζ lev F B I A un uv K J hg hs rv lmu xmu t y s0
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 30 ζ lev D F Q B I A uv ue K J hs rv xmu t l y s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 8 ζ lev D F N B I A uv K J hg hs xmu t l y s0
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 31 ζ lev D F Q B I A uv ue cm J hs rv lmu x y g s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 9 ζ lev D F B I A uv K J hg hs rv lmu xmu t y s0
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases step53 w (0) with s1|s1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 18 ζ lev F re I A un ue cm J hk l x y g s0 s1
     ·rcases step53 i 0 with s2|s2
      ·rcases splitGap53 h.q.hp (by decide) (0) with s3|s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk1 1 h.q.hv.1 B hs s1 s2 s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 19 ζ lev D F B I A ue cm J hs l x y g s0 s3
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 20 ζ lev F B re I A ut cm J hs l x y g s0 s2
    ·have s06:1≤e:=by have:=D;omega
     have s07:=hv s0
     rcases splitGap53 h.q.hp (by decide) (0) with s1|s1
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk0 0 B s07 s1
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
      ·rcases step53 w (0) with s3|s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 21 ζ lev D F N I A uv cm J hk l x y g s1 s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 22 ζ lev F N B I A ut cm J hs l x y g s03 s3
      ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk0 1 ya s01 s2
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 0 ζ lev D F Q B I A un uv K J h.q.hL h.q.hX hg hs rv y s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 10 ζ lev D F B I A un uv cm J hs rv hX lmu g y s0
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 11 ζ lev U B N A uv Q I hg high.eq hw high.w2 la y t l x
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 12 ζ lev U M B N A uv Q I J hg high.eq hw la y t x
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 13 ζ lev U M B N A uv Q I F hg high.eq hw la y t l
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 14 ζ lev D U M B N A uv Q I J F hg high.eq la y t
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 15 ζ lev D U B N A un uv Q I hg high.eq la y t l x
   ·rcases splitGap53 S (by decide) (22) with s0|s0
    ·rcases R with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 16 ζ lev D U B A ut Q I J hg high.eq la y t x s0 s1
     ·have s16:1≤e:=by have:=D;omega
      exact Int.not_lt.mp fun ζ=>FQ.f7 frk2 0 lev B hg high.eq t s0 s11 s13
    ·rcases R with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 17 ζ lev D K B N A uv Q I J high.eq la y t x s0 s1
     ·have s16:1≤e:=by have:=D;omega
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 18 ζ lev D K A un uv cm I J high.eq la g y t x s0 s11
   ·rcases R with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases splitGap53 S (by decide) (20) with s1|s1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 19 ζ lev D K B A av cm I F high.w2 high.w5 lm g y t l s1
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
      ·rcases step53 e 0 with s3|s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 23 ζ lev D K A uv cm I F high.w2 high.w5 g y t l s0 s3
       ·rcases step53 i 0 with s4|s4
        ·rcases step53 a (0) with s5|s5
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 20 ζ lev D K A ut cm I F high.eq g y t l s0 s1 s3 s5
         ·rcases splitGap53 S (by decide) (21) with s6|s6
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 21 ζ lev K B A ut cm I F high.eq lm y t l s0 s4 s5 s6
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 24 ζ lev D K B A ut cm I F high.w5 g y t l s0 s6
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 1 ζ lev K A ut ay cm I F high.eq lm g y t l s0 s1 s2 s4
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 2 ζ lev D K B A ut ya cm I F high.eq lm g y t l s0 s2
    ·have s06:1≤e:=by have:=D;omega
     rcases splitGap53 S (by decide) (21) with s1|s1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 25 ζ lev D K B A ut cm I F high.w2 g y t l s0 s1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 22 ζ lev D K A un uv cm I F high.eq high.w2 g y t l s01 s1
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases R with s0|⟨s0,s01,s02,s03,s04,s05⟩
     ·rcases splitGap53 S (by decide) (20) with s1|s1
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 23 ζ lev D K B A av cm I J F high.w2 high.w5 lm g y7 eq7 s1
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
       ·rcases step53 a (0) with s3|s3
        ·rcases step53 e 0 with s4|s4
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 26 ζ lev D K A uv cm I J F high.w2 high.w5 g y7 eq7 s0 s4
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 24 ζ lev D K A ut cm I J F high.eq g y7 eq7 s0 s1 s3 s4
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 25 ζ lev D K B A ut cm I J F high.eq lm g y7 eq7 s0 s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 3 ζ lev K M B A ut ya cm I J F high.w5 lm g y7 eq7 s0 s2
     ·have s06:1≤e:=by have:=D;omega
      rcases splitGap53 S (by decide) (21) with s1|s1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 27 ζ lev D K B A ut cm I J F high.w2 g y7 eq7 s0 s1
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 26 ζ lev D K M A uv cm I J F high.eq high.w2 g y7 eq7 s01 s1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 28 ζ lev D K B A un uv cm I J F high.w2 high.w5 g y ge8
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 27 ζ lev D M B N A uv I J F high.eq high.w2 la g cg y s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 28 ζ lev D M B N A uv I F high.eq high.w2 la g cg y s0 s02
   ·rcases R with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 29 ζ lev K h.q.ha B A av I J F high.eq high.w5 lm g cg y s0 s1
    ·have s16:1≤e:=by have:=D;omega
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 30 ζ lev D K B A ut I J F high.eq high.w2 g cg y s0 s1 s11
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 31 ζ lev D M B N A uv I J F high.eq high.w2 la g cg y s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 0 ζ lev D K B N A uv I high.eq high.w2 lm la g cg y s02 s03
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 1 ζ lev D K B N A uv cm I J F high.eq high.w2 lm g y s0
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 2 ζ lev D K B N A uv I J F high.eq high.w2 lm la g cg y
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
