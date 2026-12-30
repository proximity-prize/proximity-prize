import ProximityPrize.SubmissionBinaryLower.AuxCaps70
import ProximityPrize.SubmissionBinaryLower.Price72
import ProximityPrize.SubmissionBinaryLower.Bare69
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 4800000
set_option maxRecDepth 9500
namespace ProximityPrize.SubmissionBinaryLower.QCert
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
@[reducible] private def _qv0:QE:=.v 0
@[reducible] private def _qv1:QE:=.v 1
@[reducible] private def _qv2:QE:=.v 2
@[reducible] private def _qv3:QE:=.v 3
@[reducible] private def _qv4:QE:=.v 4
@[reducible] private def _qv5:QE:=.v 5
@[reducible] private def _qv6:QE:=.v 6
@[reducible] private def _qv7:QE:=.v 7
@[reducible] private def _qv8:QE:=.v 8
@[reducible] private def _qv9:QE:=.v 9
@[reducible] private def _qv10:QE:=.v 10
@[reducible] private def _qv11:QE:=.v 11
@[reducible] private def _qv12:QE:=.v 12
@[reducible] private def _qv13:QE:=.v 13
@[reducible] private def _qv14:QE:=.v 14
@[reducible] private def _qv15:QE:=.v 15
@[reducible] private def _qv16:QE:=.v 16
@[reducible] private def _qv17:QE:=.v 17
@[reducible] private def _qv18:QE:=.v 18
@[reducible] private def _qv19:QE:=.v 19
@[reducible] private def _qv20:QE:=.v 20
@[reducible] private def _qv21:QE:=.v 21
@[reducible] private def _qRa:QR×Nat:=((.le _qv3 _qv10),1)
@[reducible] private def _qRb:QR×Nat:=((.le (.a (.a (.m 2 _qv4) _qv0) (.k 1)) (.a _qv1 _qv5)),1)
@[reducible] private def _qRc:QR×Nat:=((.le (.a (.a (.a _qv1 (.s _qv0 (.m 2 _qv3))) (.m 4 (.s (.a _qv8 _qv11) (.a (.k 524288) (.d (.s _qv10 _qv3) 2))))) (.k 2097176)) (.m 9 _qv6)),2)
@[reducible] private def _qRd:QR×Nat:=((.le (.a _qv5 (.k 2)) _qv6),1)
@[reducible] private def _qRe:QR×Nat:=((.le (.k 0) _qv7),1)
@[reducible] private def _qRf:QR×Nat:=((.le _qv1 _qv6),1)
@[reducible] private def _qRg:QR×Nat:=((.le (.k 0) _qv12),1)
@[reducible] private def _qRh:QR×Nat:=((.le (.a (.a _qv8 _qv12) (.k 5)) (.m 2 _qv6)),1)
@[reducible] private def _qRi:QR×Nat:=((.le (.k 0) _qv9),1)
@[reducible] private def _qRj:QR×Nat:=((.le (.k 0) _qv2),1)
@[reducible] private def _qRk:QR×Nat:=((.le _qv13 _qv1),1)
@[reducible] private def _qRl:QR×Nat:=((.le (.k 0) _qv14),1)
@[reducible] private def _qRm:QR×Nat:=((.le (.k 0) _qv15),1)
@[reducible] private def _qRn:QR×Nat:=((.le (.a (.m 1000 _qv6) (.m 1278 (.a (.m 2 _qv7) _qv2))) (.a (.k 317877000) (.m 1210 _qv9))),1)
@[reducible] private def _qRo:QR×Nat:=((.le (.k 2048) (.s _qv0 (.m 2 _qv3))),1)
@[reducible] private def _qRp:QR×Nat:=((.le (.k 0) _qv16),1)
@[reducible] private def _qRq:QR×Nat:=((.lt (.s (.s (.a (.a (.m 1000000 _qv6) (.m 2308008 _qv7)) (.m 1153875 _qv2)) (.m 1087569 _qv9)) (.m 89769 _qv13)) (.k 289807175297)),1)
@[reducible] private def _qRr:QR×Nat:=((.le (.k 256) (.s _qv0 (.m 2 _qv3))),1)
@[reducible] private def _qRs:QR×Nat:=((.lt (.s (.s (.a (.a (.m 1000000 _qv6) (.m 2294668 _qv7)) (.m 1147192 _qv2)) (.m 1103801 _qv9)) (.m 96674 _qv13)) (.k 287576000000)),1)
@[reducible] private def _qRt:QR×Nat:=((.le (.k 4096) (.s _qv0 (.m 2 _qv3))),1)
@[reducible] private def _qRu:QR×Nat:=((.le (.k 0) _qv18),1)
@[reducible] private def _qRv:QR×Nat:=((.le (.a (.a _qv1 (.m 4 _qv17)) _qv18) _qv6),1)
@[reducible] private def _qRw:QR×Nat:=((.le (.a (.m 1000 _qv6) (.m 1275 (.a (.m 2 _qv7) _qv2))) (.a (.k 317987000) (.m 1200 _qv9))),1)
@[reducible] private def _qRx:QR×Nat:=((.le (.a (.m 2 _qv10) (.k 1)) _qv0),1)
@[reducible] private def _qRy:QR×Nat:=((.le (.k 512) (.s _qv0 (.m 2 _qv3))),1)
@[reducible] private def _qRz:QR×Nat:=((.le (.a (.m 51 (.k 0)) (.m 32 (.k 0))) (.a (.a (.s (.a (.s (.s (.s (.a (.m 16 (.d _qv8 2)) (.m 16 (.s (.a _qv4 _qv0) _qv3))) (.m 32 (.s _qv0 (.m 2 _qv3)))) (.m 3 (.s (.a (.k 524288) (.d (.s _qv10 _qv3) 2)) _qv11))) (.m 16 (.a (.k 524288) (.d (.s _qv10 _qv3) 2)))) (.m 32 (.a _qv7 _qv2))) (.m 45 _qv9)) (.m 16 (.k (-64)))) (.m 38 (.d (.s _qv0 (.m 2 _qv3)) 4)))),4)
@[reducible] private def _qRA:QR×Nat:=((.le (.a (.m 64 (.k 0)) (.m 40 (.k 0))) (.s (.a (.a (.a (.a (.a (.a (.m 20 (.d _qv8 2)) (.m 20 (.s (.a _qv4 _qv0) _qv3))) (.m (-9) (.s _qv0 (.m 2 _qv3)))) (.m (-4) (.s (.a (.k 524288) (.d (.s _qv10 _qv3) 2)) _qv11))) (.m (-20) (.a (.k 524288) (.d (.s _qv10 _qv3) 2)))) (.m 41 (.a _qv7 _qv2))) (.m (-63) _qv9)) (.k 40))),2)
@[reducible] private def _qRB:QR×Nat:=((.lt (.s (.s (.a (.a (.m 1000000 _qv6) (.m 2277384 _qv7)) (.m 1138549 _qv2)) (.m 1095446 _qv9)) (.m 99008 _qv13)) (.k 286831199304)),1)
@[reducible] private def _qRC:QR×Nat:=((.lt (.s (.s (.a (.a (.m 1000000 _qv6) (.m 2143824 _qv7)) (.m 1071734 _qv2)) (.m 1075335 _qv9)) (.m 123822 _qv13)) (.k 280349131667)),1)
@[reducible] private def _qRD:QR×Nat:=((.lt (.d (.s (.s (.a (.a (.m 1000000 _qv6) (.m 2436490 _qv7)) (.m 1218181 _qv2)) (.m 1087331 _qv9)) (.m 67688 _qv13)) 1000000) (.k 299369)),1000000)
@[reducible] private def _qRE:QR×Nat:=((.le (.a (.m 67 (.k 0)) (.m 42 (.k 0))) (.a (.a (.s (.a (.s (.s (.s (.a (.m 21 (.d _qv8 2)) (.m 21 (.s (.a _qv4 _qv0) _qv3))) (.m 42 (.s _qv0 (.m 2 _qv3)))) (.m 4 (.s (.a (.k 524288) (.d (.s _qv10 _qv3) 2)) _qv11))) (.m 21 (.a (.k 524288) (.d (.s _qv10 _qv3) 2)))) (.m 28 (.a _qv7 _qv2))) (.m 58 _qv9)) (.m 21 (.k (-32)))) (.m 48 (.d (.s _qv0 (.m 2 _qv3)) 3)))),6)
@[reducible] private def _qRF:QR×Nat:=((.le (.a (.m 22322 (.k 0)) (.m 14000 (.k 0))) (.a (.a (.s (.a (.s (.s (.s (.a (.m 7000 (.d _qv8 2)) (.m 7000 (.s (.a _qv4 _qv0) _qv3))) (.m 14000 (.s _qv0 (.m 2 _qv3)))) (.m 1322 (.s (.a (.k 524288) (.d (.s _qv10 _qv3) 2)) _qv11))) (.m 7000 (.a (.k 524288) (.d (.s _qv10 _qv3) 2)))) (.m 12008 (.a _qv7 _qv2))) (.m 17061 _qv9)) (.m 7000 (.k (-128)))) (.m 19678 (.k 1)))),2)
@[reducible] private def _qRG:QR×Nat:=((.le (.a (.m 83 (.k 0)) (.m 52 (.k 0))) (.a (.a (.s (.a (.s (.s (.s (.a (.m 26 (.d _qv8 2)) (.m 26 (.s (.a _qv4 _qv0) _qv3))) (.m 52 (.s _qv0 (.m 2 _qv3)))) (.m 5 (.s (.a (.k 524288) (.d (.s _qv10 _qv3) 2)) _qv11))) (.m 26 (.a (.k 524288) (.d (.s _qv10 _qv3) 2)))) (.m 47 (.a _qv7 _qv2))) (.m 79 _qv9)) (.m 26 (.k (-16)))) (.m 57 (.d (.a (.s _qv0 (.m 2 _qv3)) (.k 44)) 2)))),2)
@[reducible] private def _qRH:QR×Nat:=((.le (.a (.m 45 (.k 0)) (.m 28 (.k 0))) (.s (.s (.a (.s (.s (.s (.a (.m 14 (.d _qv8 2)) (.m 14 (.s (.a _qv4 _qv0) _qv3))) (.m 15 (.s _qv0 (.m 2 _qv3)))) (.m 3 (.s (.a (.k 524288) (.d (.s _qv10 _qv3) 2)) _qv11))) (.m 13 (.a (.k 524288) (.d (.s _qv10 _qv3) 2)))) (.m 17 (.a _qv7 _qv2))) (.m 56 _qv9)) (.m 56 (.k 1)))),2)
@[reducible] private def _qRI:QR×Nat:=((.le (.a (.m 76 (.k 0)) (.m 47 (.k 0))) (.a (.a (.s (.a (.s (.s (.s (.a (.m 24 (.d _qv8 2)) (.m 23 (.s (.a _qv4 _qv0) _qv3))) (.m 14 (.s _qv0 (.m 2 _qv3)))) (.m 5 (.s (.a (.k 524288) (.d (.s _qv10 _qv3) 2)) _qv11))) (.m 23 (.a (.k 524288) (.d (.s _qv10 _qv3) 2)))) (.m 50 (.a _qv7 _qv2))) (.m 64 _qv9)) (.m 23 (.k (-4)))) (.m 2 (.s _qv0 (.m 2 _qv3))))),2)
@[reducible] private def _qRJ:QR×Nat:=((.lt (.s (.s (.a (.a (.m 1000000 _qv6) (.m 2244772 _qv7)) (.m 1122289 _qv2)) (.m 1101832 _qv9)) (.m 109671 _qv13)) (.k 283831000000)),1)
@[reducible] private def _qRK:QR×Nat:=((.le (.a (.m 22 (.k 0)) (.m 14 (.k 0))) (.s (.s (.a (.s (.s (.s (.a (.m 7 (.d _qv8 2)) (.m 7 (.s (.a _qv4 _qv0) _qv3))) (.m 7 (.s _qv0 (.m 2 _qv3)))) (.s (.a (.k 524288) (.d (.s _qv10 _qv3) 2)) _qv11)) (.m 7 (.a (.k 524288) (.d (.s _qv10 _qv3) 2)))) (.m 8 (.a _qv7 _qv2))) (.m 28 _qv9)) (.m 112 (.k 1)))),2)
@[reducible] private def _qRL:QR×Nat:=((.le (.k 0) _qv19),1)
@[reducible] private def _qRM:QR×Nat:=((.le (.a (.a _qv8 (.m 5 _qv17)) (.k 5)) (.m 2 _qv6)),1)
@[reducible] private def _qRN:QR×Nat:=((.le (.a (.m 1000 _qv6) (.m 1266 (.a (.m 2 _qv7) _qv2))) (.a (.k 318269000) (.m 1186 _qv9))),1)
@[reducible] private def _qRO:QR×Nat:=((.le (.k 64) (.s _qv0 (.m 2 _qv3))),1)
@[reducible] private def _qRP:QR×Nat:=((.le (.a (.m 51 (.k 0)) (.m 32 (.k 0))) (.a (.a (.s (.a (.s (.s (.s (.a (.m 16 (.d _qv8 2)) (.m 16 (.s (.a _qv4 _qv0) _qv3))) (.m 32 (.s _qv0 (.m 2 _qv3)))) (.m 3 (.s (.a (.k 524288) (.d (.s _qv10 _qv3) 2)) _qv11))) (.m 16 (.a (.k 524288) (.d (.s _qv10 _qv3) 2)))) (.m 40 (.a _qv7 _qv2))) (.m 64 _qv9)) (.m 16 (.k (-128)))) (.m 15 (.k 1)))),2)
@[reducible] private def _qRQ:QR×Nat:=((.le (.a (.a (.a _qv5 (.m 2 _qv17)) _qv18) (.k 2)) _qv6),1)
@[reducible] private def _qRR:QR×Nat:=((.le (.k 0) _qv17),1)
@[reducible] private def _qRS:QR×Nat:=((.lt (.a (.k 4194303) (.m 8 _qv9)) (.a (.a (.a (.a (.m 4 (.s _qv1 _qv13)) (.m 6 (.s _qv0 (.m 2 _qv3)))) (.m 8 _qv11)) (.m 8 (.a _qv7 _qv2))) (.m 12 (.a (.a _qv6 _qv7) _qv2)))),1)
@[reducible] private def _qRT:QR×Nat:=((.le (.a (.m 182 (.k 0)) (.m 114 (.k 0))) (.a (.a (.s (.a (.s (.s (.s (.a (.m 57 (.d _qv8 2)) (.m 57 (.s (.a _qv4 _qv0) _qv3))) (.m 114 (.s _qv0 (.m 2 _qv3)))) (.m 11 (.s (.a (.k 524288) (.d (.s _qv10 _qv3) 2)) _qv11))) (.m 57 (.a (.k 524288) (.d (.s _qv10 _qv3) 2)))) (.m 129 (.a _qv7 _qv2))) (.m 138 _qv9)) (.m 57 (.k (-16)))) (.m 99 (.d (.a (.s _qv0 (.m 2 _qv3)) (.k 44)) 2)))),2)
@[reducible] private def _qRU:QR×Nat:=((.lt (.a (.k 3145727) (.m 6 _qv9)) (.a (.a (.a (.a (.m 8 (.a (.a _qv6 _qv7) _qv2)) (.m 6 (.s _qv1 _qv13))) (.m 6 (.a _qv7 _qv2))) (.m 6 _qv11)) (.m 8 (.s _qv0 (.m 2 _qv3))))),1)
@[reducible] private def _qRV:QR×Nat:=((.le (.a (.m 1000 _qv6) (.m 1300 (.a (.m 2 _qv7) _qv2))) (.a (.k 318958000) (.m 1197 _qv9))),1)
@[reducible] private def _qRW:QR×Nat:=((.le (.a (.m 35 (.k 0)) (.m 22 (.k 0))) (.a (.s (.a (.s (.s (.s (.a (.m 11 (.d _qv8 2)) (.m 11 (.s (.a _qv4 _qv0) _qv3))) (.m 19 (.s _qv0 (.m 2 _qv3)))) (.m 2 (.s (.a (.k 524288) (.d (.s _qv10 _qv3) 2)) _qv11))) (.m 11 (.a (.k 524288) (.d (.s _qv10 _qv3) 2)))) (.m 25 (.a _qv7 _qv2))) (.m 30 _qv9)) (.m 11 (.k (-16))))),2)
@[reducible] private def _qRX:QR×Nat:=((.le (.k 0) _qv21),1)
@[reducible] private def _qRY:QR×Nat:=((.le _qv21 _qv7),1)
@[reducible] private def _qRZ:QR×Nat:=((.le (.a _qv6 (.m 3 (.a _qv7 _qv2))) (.k 348480)),1)
@[reducible] private def _qR0:QR×Nat:=((.le (.a _qv15 (.m 9 _qv14)) _qv20),1)
@[reducible] private def _qR1:QR×Nat:=((.le (.a (.m 64 _qv16) (.m 40 (.a (.m 2 _qv14) _qv15))) (.s (.a (.a (.a (.a (.a (.a (.m 20 (.d _qv8 2)) (.m 20 (.s (.a _qv4 _qv0) _qv3))) (.m (-9) (.s _qv0 (.m 2 _qv3)))) (.m (-4) (.s (.a (.k 524288) (.d (.s _qv10 _qv3) 2)) _qv11))) (.m (-20) (.a (.k 524288) (.d (.s _qv10 _qv3) 2)))) (.m 41 (.a _qv7 _qv2))) (.m (-63) _qv9)) (.k 40))),2)
@[reducible] private def _qR2:QR×Nat:=((.le (.a (.m 96 (.k 0)) (.m 60 (.k 0))) (.a (.s (.a (.s (.s (.s (.a (.m 30 (.d _qv8 2)) (.m 30 (.s (.a _qv4 _qv0) _qv3))) (.m 13 (.s _qv0 (.m 2 _qv3)))) (.m 6 (.s (.a (.k 524288) (.d (.s _qv10 _qv3) 2)) _qv11))) (.m 30 (.a (.k 524288) (.d (.s _qv10 _qv3) 2)))) (.m 62 (.a _qv7 _qv2))) (.m 73 _qv9)) (.m 30 (.k (-4))))),2)
@[reducible] private def _qR3:QR×Nat:=((.le (.a (.m 99 (.k 0)) (.m 62 (.k 0))) (.a (.s (.a (.s (.s (.s (.a (.m 31 (.d _qv8 2)) (.m 31 (.s (.a _qv4 _qv0) _qv3))) (.m 14 (.s _qv0 (.m 2 _qv3)))) (.m 6 (.s (.a (.k 524288) (.d (.s _qv10 _qv3) 2)) _qv11))) (.m 31 (.a (.k 524288) (.d (.s _qv10 _qv3) 2)))) (.m 63 (.a _qv7 _qv2))) (.m 75 _qv9)) (.m 31 (.k (-4))))),2)
@[reducible] private def _qR4:QR×Nat:=((.le (.a (.m 1470 (.k 0)) (.m 922 (.k 0))) (.a (.a (.s (.a (.s (.s (.s (.a (.m 461 (.d _qv8 2)) (.m 461 (.s (.a _qv4 _qv0) _qv3))) (.m 922 (.s _qv0 (.m 2 _qv3)))) (.m 87 (.s (.a (.k 524288) (.d (.s _qv10 _qv3) 2)) _qv11))) (.m 461 (.a (.k 524288) (.d (.s _qv10 _qv3) 2)))) (.m 1185 (.a _qv7 _qv2))) (.m 1207 _qv9)) (.m 461 (.k (-64)))) (.m 659 (.d (.s _qv0 (.m 2 _qv3)) 4)))),4)
@[reducible] private def _qR5:QR×Nat:=((.le (.s (.s (.m 4 _qv9) (.m 2 _qv2)) (.m 3 _qv7)) (.s (.a _qv8 _qv11) (.a (.k 524288) (.d (.s _qv10 _qv3) 2)))),2)
@[reducible] private def _qR6:QR×Nat:=((.le (.a (.m 35 (.k 0)) (.m 22 (.k 0))) (.a (.s (.a (.s (.s (.s (.a (.m 11 (.d _qv8 2)) (.m 11 (.s (.a _qv4 _qv0) _qv3))) (.m 22 (.s _qv0 (.m 2 _qv3)))) (.m 2 (.s (.a (.k 524288) (.d (.s _qv10 _qv3) 2)) _qv11))) (.m 11 (.a (.k 524288) (.d (.s _qv10 _qv3) 2)))) (.m 23 (.a _qv7 _qv2))) (.m 28 _qv9)) (.m 11 (.k (-16))))),2)
@[reducible] private def _qR7:QR×Nat:=((.le (.k 0) (.s (.s (.s (.a (.s (.s (.s (.a (.m 7 (.d _qv8 2)) (.m 8 (.s (.a _qv4 _qv0) _qv3))) (.m 4 (.s _qv0 (.m 2 _qv3)))) (.m 2 (.s (.a (.k 524288) (.d (.s _qv10 _qv3) 2)) _qv11))) (.m 7 (.a (.k 524288) (.d (.s _qv10 _qv3) 2)))) (.m 20 (.a _qv7 _qv2))) (.m 1 _qv2)) (.m 19 _qv9)) (.k 14))),2)
@[reducible] private def _qR8:QR×Nat:=((.le (.a (.m 96 _qv16) (.m 60 (.a (.m 2 _qv14) _qv15))) (.a (.s (.a (.s (.s (.s (.a (.m 30 (.d _qv8 2)) (.m 30 (.s (.a _qv4 _qv0) _qv3))) (.m 13 (.s _qv0 (.m 2 _qv3)))) (.m 6 (.s (.a (.k 524288) (.d (.s _qv10 _qv3) 2)) _qv11))) (.m 30 (.a (.k 524288) (.d (.s _qv10 _qv3) 2)))) (.m 62 (.a _qv7 _qv2))) (.m 73 _qv9)) (.m 30 (.k (-4))))),2)
@[reducible] private def _qR9:QR×Nat:=((.le (.a (.m 99 _qv16) (.m 62 (.a (.m 2 _qv14) _qv15))) (.a (.s (.a (.s (.s (.s (.a (.m 31 (.d _qv8 2)) (.m 31 (.s (.a _qv4 _qv0) _qv3))) (.m 14 (.s _qv0 (.m 2 _qv3)))) (.m 6 (.s (.a (.k 524288) (.d (.s _qv10 _qv3) 2)) _qv11))) (.m 31 (.a (.k 524288) (.d (.s _qv10 _qv3) 2)))) (.m 63 (.a _qv7 _qv2))) (.m 75 _qv9)) (.m 31 (.k (-4))))),2)
@[reducible] private def _qRba:QR×Nat:=((.le (.k 0) _qv20),1)
@[reducible] private def _qRbb:QR×Nat:=((.le (.a (.m 83 _qv16) (.m 52 (.a (.m 2 _qv14) _qv15))) (.a (.a (.s (.a (.s (.s (.s (.a (.m 26 (.d _qv8 2)) (.m 26 (.s (.a _qv4 _qv0) _qv3))) (.m 52 (.s _qv0 (.m 2 _qv3)))) (.m 5 (.s (.a (.k 524288) (.d (.s _qv10 _qv3) 2)) _qv11))) (.m 26 (.a (.k 524288) (.d (.s _qv10 _qv3) 2)))) (.m 47 (.a _qv7 _qv2))) (.m 79 _qv9)) (.m 26 (.k (-16)))) (.m 57 (.d (.a (.s _qv0 (.m 2 _qv3)) (.k 44)) 2)))),2)
@[reducible] private def _qRbc:QR×Nat:=((.le (.a (.m 51 _qv16) (.m 32 (.a (.m 2 _qv14) _qv15))) (.a (.a (.s (.a (.s (.s (.s (.a (.m 16 (.d _qv8 2)) (.m 16 (.s (.a _qv4 _qv0) _qv3))) (.m 32 (.s _qv0 (.m 2 _qv3)))) (.m 3 (.s (.a (.k 524288) (.d (.s _qv10 _qv3) 2)) _qv11))) (.m 16 (.a (.k 524288) (.d (.s _qv10 _qv3) 2)))) (.m 32 (.a _qv7 _qv2))) (.m 45 _qv9)) (.m 16 (.k (-64)))) (.m 38 (.d (.s _qv0 (.m 2 _qv3)) 4)))),4)
@[reducible] private def _qRbd:QR×Nat:=((.le (.a (.m 51 _qv16) (.m 32 (.a (.m 2 _qv14) _qv15))) (.a (.a (.s (.a (.s (.s (.s (.a (.m 16 (.d _qv8 2)) (.m 16 (.s (.a _qv4 _qv0) _qv3))) (.m 32 (.s _qv0 (.m 2 _qv3)))) (.m 3 (.s (.a (.k 524288) (.d (.s _qv10 _qv3) 2)) _qv11))) (.m 16 (.a (.k 524288) (.d (.s _qv10 _qv3) 2)))) (.m 40 (.a _qv7 _qv2))) (.m 64 _qv9)) (.m 16 (.k (-128)))) (.m 15 (.k 1)))),2)
@[reducible] private def _qRbe:QR×Nat:=((.le (.a (.m 41 (.k 0)) (.m 26 (.k 0))) (.s (.s (.a (.s (.s (.a (.a (.m 13 (.d _qv8 2)) (.m 13 (.s (.a _qv4 _qv0) _qv3))) (.m 15 (.s _qv0 (.m 2 _qv3)))) (.m 2 (.s (.a (.k 524288) (.d (.s _qv10 _qv3) 2)) _qv11))) (.m 13 (.a (.k 524288) (.d (.s _qv10 _qv3) 2)))) (.m 28 (.a _qv7 _qv2))) (.m 50 _qv9)) (.m 52 (.k 1)))),2)
@[reducible] private def _qRbf:QR×Nat:=((.le (.a (.m 10881 (.k 0)) (.m 6802 (.k 0))) (.a (.a (.a (.a (.a (.a (.a (.m 3399 (.d _qv8 2)) (.m 3403 (.s (.a _qv4 _qv0) _qv3))) (.m (-2230) (.s _qv0 (.m 2 _qv3)))) (.m (-680) (.s (.a (.k 524288) (.d (.s _qv10 _qv3) 2)) _qv11))) (.m (-3397) (.a (.k 524288) (.d (.s _qv10 _qv3) 2)))) (.m 8746 (.a _qv7 _qv2))) (.m (-9999) _qv9)) (.m 3398 (.k (-4))))),2)
@[reducible] private def _qRbg:QR×Nat:=((.le (.a (.m 8007 (.k 0)) (.m 5006 (.k 0))) (.a (.a (.a (.a (.a (.a (.a (.m 2501 (.d _qv8 2)) (.m 2505 (.s (.a _qv4 _qv0) _qv3))) (.m 1 (.s _qv0 (.m 2 _qv3)))) (.m (-500) (.s (.a (.k 524288) (.d (.s _qv10 _qv3) 2)) _qv11))) (.m (-2499) (.a (.k 524288) (.d (.s _qv10 _qv3) 2)))) (.m 3002 (.a _qv7 _qv2))) (.m (-9999) _qv9)) (.m 2500 (.k (-8))))),2)
@[reducible] private def _qRbh:QR×Nat:=((.le (.a (.m 7976 (.k 0)) (.m 5006 (.k 0))) (.a (.a (.a (.a (.a (.a (.a (.m 2501 (.d _qv8 2)) (.m 2505 (.s (.a _qv4 _qv0) _qv3))) (.m (-2654) (.s _qv0 (.m 2 _qv3)))) (.m (-469) (.s (.a (.k 524288) (.d (.s _qv10 _qv3) 2)) _qv11))) (.m (-2499) (.a (.k 524288) (.d (.s _qv10 _qv3) 2)))) (.m 6551 (.a _qv7 _qv2))) (.m (-9999) _qv9)) (.m 2500 (.k (-8))))),2)
@[reducible] private def _qRbi:QR×Nat:=((.le (.a (.m 7988 (.k 0)) (.m 5005 (.k 0))) (.a (.a (.a (.a (.a (.a (.a (.a (.m 2501 (.d _qv8 2)) (.m 2504 (.s (.a _qv4 _qv0) _qv3))) (.m (-4999) (.s _qv0 (.m 2 _qv3)))) (.m (-482) (.s (.a (.k 524288) (.d (.s _qv10 _qv3) 2)) _qv11))) (.m (-2499) (.a (.k 524288) (.d (.s _qv10 _qv3) 2)))) (.m 6551 (.a _qv7 _qv2))) (.m (-9999) _qv9)) (.m 2500 (.k (-32)))) (.m 7019 (.d (.s _qv0 (.m 2 _qv3)) 3)))),6)
@[reducible] private def _qRbj:QR×Nat:=((.le (.a (.m 265 (.k 0)) (.m 166 (.k 0))) (.a (.a (.s (.a (.s (.s (.s (.a (.m 83 (.d _qv8 2)) (.m 83 (.s (.a _qv4 _qv0) _qv3))) (.m 166 (.s _qv0 (.m 2 _qv3)))) (.m 16 (.s (.a (.k 524288) (.d (.s _qv10 _qv3) 2)) _qv11))) (.m 83 (.a (.k 524288) (.d (.s _qv10 _qv3) 2)))) (.m 99 (.a _qv7 _qv2))) (.m 202 _qv9)) (.m 83 (.k (-32)))) (.m 233 (.d (.s _qv0 (.m 2 _qv3)) 3)))),6)
@[reducible] private def _qRbk:QR×Nat:=((.lt (.s (.s (.a (.a (.m 1000000 _qv6) (.m 2350477 _qv7)) (.m 1175133 _qv2)) (.m 1103560 _qv9)) (.m 85519 _qv13)) (.k 291205000000)),1)
@[reducible] private def _qRbl:QR×Nat:=((.le (.a (.m 484 (.k 0)) (.m 304 (.k 0))) (.a (.s (.a (.s (.s (.s (.a (.m 152 (.d _qv8 2)) (.m 152 (.s (.a _qv4 _qv0) _qv3))) (.m 304 (.s _qv0 (.m 2 _qv3)))) (.m 28 (.s (.a (.k 524288) (.d (.s _qv10 _qv3) 2)) _qv11))) (.m 152 (.a (.k 524288) (.d (.s _qv10 _qv3) 2)))) (.m 390 (.a _qv7 _qv2))) (.m 368 _qv9)) (.m 152 (.k (-16))))),2)
@[reducible] private def _qRbm:QR×Nat:=((.le (.a (.a (.a (.m 2 _qv11) (.m 3 (.s _qv0 (.m 2 _qv3)))) (.m 2 _qv7)) (.m 2 _qv2)) (.k 174500)),1)
@[reducible] private def _qRbn:QR×Nat:=((.le (.k 195350) _qv13),1)
@[reducible] private def _qRbo:QR×Nat:=((.le (.a (.m 265 _qv16) (.m 166 (.a (.m 2 _qv14) _qv15))) (.a (.a (.s (.a (.s (.s (.s (.a (.m 83 (.d _qv8 2)) (.m 83 (.s (.a _qv4 _qv0) _qv3))) (.m 166 (.s _qv0 (.m 2 _qv3)))) (.m 16 (.s (.a (.k 524288) (.d (.s _qv10 _qv3) 2)) _qv11))) (.m 83 (.a (.k 524288) (.d (.s _qv10 _qv3) 2)))) (.m 99 (.a _qv7 _qv2))) (.m 202 _qv9)) (.m 83 (.k (-32)))) (.m 233 (.d (.s _qv0 (.m 2 _qv3)) 3)))),6)
@[reducible] private def _qRbp:QR×Nat:=((.le (.a (.m 22322 _qv16) (.m 14000 (.a (.m 2 _qv14) _qv15))) (.a (.a (.s (.a (.s (.s (.s (.a (.m 7000 (.d _qv8 2)) (.m 7000 (.s (.a _qv4 _qv0) _qv3))) (.m 14000 (.s _qv0 (.m 2 _qv3)))) (.m 1322 (.s (.a (.k 524288) (.d (.s _qv10 _qv3) 2)) _qv11))) (.m 7000 (.a (.k 524288) (.d (.s _qv10 _qv3) 2)))) (.m 12008 (.a _qv7 _qv2))) (.m 17061 _qv9)) (.m 7000 (.k (-128)))) (.m 19678 (.k 1)))),2)
@[reducible] private def _qRbq:QR×Nat:=((.le (.a _qv13 (.m 4 _qv14)) _qv1),1)
@[reducible] private def _qL0:List QItem:=[⟨[_qRe,_qRj,_qRi,_qRg,_qRf,_qRd,_qRh,_qRa,_qRb,_qRc,_qRC,_qRO,_qRI],(.le (.k 195350) _qv13 1 5819634 (.b 0 50759728 1 371498 2 13459255 3 7000000 (.b 4 10250000 5 11500000 6 7000000 7 11500000 (.b 8 11500000 9 625000 10 47 11 1750000 (.a 12 500000 .z)))))⟩,⟨[_qRe,_qRj,_qRi,_qRg,_qRf,_qRd,_qRh,_qRa,_qRb,_qRc,_qRC,_qRO,_qRI],(.le (.k 195350) _qv13 1 5819634 (.b 0 50759728 1 371498 2 13459255 3 7000000 (.b 4 10250000 5 11500000 6 7000000 7 11500000 (.b 8 11500000 9 625000 10 47 11 1750000 (.a 12 500000 .z)))))⟩,⟨[_qRH,_qRI,_qRe,_qRj,_qRg,_qRf,_qRd,_qRh,_qRa,_qRb,_qRc,_qRx,_qRq],(.le (.a (.m 4 _qv6) (.m 5 (.a _qv7 _qv2))) (.a (.k 1048577) _qv13) 1 603247680 (.b 0 40386428 1 21759248 2 8944512008 3 1188738248 (.b 4 627720896 5 950894934 6 1065872696 7 627720896 (.b 8 2591325984 9 1065872696 10 57488881 11 782919858 (.a 12 6720 .z)))))⟩,⟨[_qRbf,_qR2,_qRe,_qRi,_qRg,_qRf,_qRd,_qRh,_qRa,_qRb,_qRc,_qRJ,_qRC],(.lt (.a (.m 2 _qv6) (.m 4 (.a _qv7 _qv2))) (.a (.m 3 _qv13) (.k 32500)) 1 98703530304228 (.b 0 13784761826 1 19257312270922 2 3024372129113176 3 117760707258731 (.b 4 374738750239810 5 562170156787932 6 624628912621538 7 374738750239810 (.b 8 624546204050582 9 624628912621538 10 31229377916803 11 2663436942 (.a 12 32375491 .z)))))⟩,⟨[_qRe,_qRj,_qRi,_qRg,_qRf,_qRd,_qRh,_qRa,_qRb,_qRc,_qRC,_qRO,_qRI],(.le (.k 195350) _qv13 1 5819634 (.b 0 50759728 1 371498 2 13459255 3 7000000 (.b 4 10250000 5 11500000 6 7000000 7 11500000 (.b 8 11500000 9 625000 10 47 11 1750000 (.a 12 500000 .z)))))⟩,⟨[_qRe,_qRj,_qRi,_qRg,_qRf,_qRd,_qRh,_qRa,_qRb,_qRc,_qRC,_qRO,_qRI],(.le (.k 195350) _qv13 1 5819634 (.b 0 50759728 1 371498 2 13459255 3 7000000 (.b 4 10250000 5 11500000 6 7000000 7 11500000 (.b 8 11500000 9 625000 10 47 11 1750000 (.a 12 500000 .z)))))⟩,⟨[_qRe,_qRj,_qRi,_qRg,_qRf,_qRd,_qRh,_qRa,_qRb,_qRc,_qRC,_qRO,_qRI],(.le (.k 195350) _qv13 1 5819634 (.b 0 50759728 1 371498 2 13459255 3 7000000 (.b 4 10250000 5 11500000 6 7000000 7 11500000 (.b 8 11500000 9 625000 10 47 11 1750000 (.a 12 500000 .z)))))⟩,⟨[_qRH,_qRI,_qRe,_qRj,_qRg,_qRf,_qRd,_qRh,_qRa,_qRb,_qRc,_qRx,_qRq],(.le (.a (.m 4 _qv6) (.m 5 (.a _qv7 _qv2))) (.a (.k 1048577) _qv13) 1 603247680 (.b 0 40386428 1 21759248 2 8944512008 3 1188738248 (.b 4 627720896 5 950894934 6 1065872696 7 627720896 (.b 8 2591325984 9 1065872696 10 57488881 11 782919858 (.a 12 6720 .z)))))⟩,⟨[_qRbg,_qRbh,_qR3,_qRe,_qRj,_qRg,_qRf,_qRd,_qRh,_qRa,_qRb,_qRc,_qRC],(.le (.a _qv6 (.a _qv7 _qv2)) (.a (.k 108829) _qv13) 1 53426787386184 (.b 0 484693875 1 360149490 2 2980606555189 3 488406411803850 (.b 4 25820405368370 5 57921963707836 6 85367687650462 7 94515135840184 (.b 8 57921963707836 9 94510066779994 10 94515135840184 11 4573724094861 (.a 12 431480572 .z)))))⟩,⟨[_qRe,_qRj,_qRi,_qRg,_qRf,_qRd,_qRh,_qRa,_qRb,_qRc,_qRB,_qR3],(.lt (.a (.m 2 _qv6) (.m 4 (.a _qv7 _qv2))) (.a (.m 3 _qv13) (.k 32500)) 1 3069248 (.b 0 111257224 1 5345569 2 3197922 3 13309424 (.b 4 19613888 5 21715376 6 13309424 7 21715376 (.b 8 21715376 9 1050744 10 93 11 700496 .z))))⟩,⟨[_qRbg,_qRbh,_qR3,_qRe,_qRg,_qRf,_qRd,_qRh,_qRa,_qRb,_qRc,_qRn],(.le (.a _qv6 (.m 3 (.a _qv7 _qv2))) (.k 348480) 1 1356149025272 (.b 0 119556000 1 88835520 2 47751487762 3 11966871740868 (.b 4 1225581741238 5 1808341485496 6 2002316878222 7 1225581741238 (.b 8 2001066529102 9 2002316878222 10 96987696363 11 9363749406 .z))))⟩,⟨[_qRe,_qRi,_qRg,_qRf,_qRd,_qRh,_qRa,_qRb,_qRc,_qRn,_qRr,_qRG],(.le (.a _qv7 _qv2) (.k 20272) 1 19456 (.b 0 66456 1 16080 2 8000 3 11750 (.b 4 13000 5 8000 6 13000 7 13000 (.b 8 625 9 52 10 11750 11 500 .z))))⟩,⟨[_qRe,_qRj,_qRg,_qRf,_qRd,_qRh,_qRa,_qRb,_qRc,_qRn,_qRr,_qRG],(.le _qv9 (.k 22500) 1 16080 (.b 0 85912 1 19456 2 8000 3 11750 (.b 4 13000 5 8000 6 13000 7 13000 (.b 8 625 9 52 10 11750 11 500 .z))))⟩,⟨[_qRe,_qRj,_qRi,_qRg,_qRf,_qRd,_qRh,_qRa,_qRb,_qRc,_qRJ,_qRr,_qRG],(.le (.k 195350) _qv13 1 1425723 (.b 0 17432036 1 2839757 2 5426184 3 2000000 (.b 4 2937500 5 3250000 6 2000000 7 3250000 (.b 8 3250000 9 156250 10 13 11 2937500 (.a 12 125000 .z)))))⟩,⟨[_qRk,_qRe,_qRj,_qRg,_qRf,_qRd,_qRh,_qRa,_qRb,_qRc,_qRq,_qRr,_qRG],(.le (.a (.a _qv7 _qv2) _qv9) (.k 24100) 1 122837288 (.b 0 37343904 1 495047184 2 14927856 3 58254784 (.b 4 122905618 5 94664024 6 58254784 7 94664024 (.b 8 94664024 9 4551155 10 416 11 85561714 (.a 12 3640924 .z)))))⟩,⟨[_qRk,_qRe,_qRj,_qRg,_qRf,_qRd,_qRh,_qRa,_qRb,_qRc,_qRB,_qRr,_qRG],(.le (.a (.m 4 _qv6) (.m 5 (.a _qv7 _qv2))) (.a (.k 1048577) _qv13) 1 18953568 (.b 0 12332960 1 418941656 2 59069796 3 35054272 (.b 4 63818922 5 56963192 6 35054272 7 56963192 (.b 8 56963192 9 2738615 10 316 11 51485962 (.a 12 2190892 .z)))))⟩,⟨[_qRe,_qRj,_qRi,_qRg,_qRf,_qRd,_qRh,_qRa,_qRb,_qRc,_qRC,_qRO,_qRI],(.le (.k 195350) _qv13 1 5819634 (.b 0 50759728 1 371498 2 13459255 3 7000000 (.b 4 10250000 5 11500000 6 7000000 7 11500000 (.b 8 11500000 9 625000 10 47 11 1750000 (.a 12 500000 .z)))))⟩,⟨[_qRk,_qRe,_qRi,_qRg,_qRf,_qRd,_qRh,_qRa,_qRb,_qRc,_qRB,_qRr,_qRT],(.lt (.a (.m 2 _qv6) (.m 4 (.a _qv7 _qv2))) (.a (.m 3 _qv13) (.k 32500)) 1 2782896 (.b 0 3532272 1 136660200 2 2796192 3 17024420 (.b 4 28582490 5 27725484 6 17024420 7 27725484 (.b 8 27725484 9 1337633 10 120 11 37696930 (.a 12 486412 .z)))))⟩,⟨[_qRe,_qRi,_qRg,_qRf,_qRd,_qRh,_qRa,_qRb,_qRc,_qRw,_qRr,_qRG],(.le (.a _qv6 (.m 3 (.a _qv7 _qv2))) (.k 348480) 1 154400 (.b 0 1111800 1 43800 2 110400 3 162150 (.b 4 179400 5 110400 6 179400 7 179400 (.b 8 8625 9 872 10 162150 11 6900 .z))))⟩,⟨[_qRe,_qRj,_qRi,_qRf,_qRd,_qRa,_qRb,_qRc,_qRn,_qRs,_qRr,_qRG],(.le (.a (.a (.a (.a (.m 4 (.s _qv1 _qv13)) (.m 6 (.s _qv0 (.m 2 _qv3)))) (.m 8 _qv11)) (.m 8 (.a _qv7 _qv2))) (.m 12 (.a (.a _qv6 _qv7) _qv2))) (.a (.k 4380000) (.m 8 _qv9)) 1 48337000 (.b 0 4640114296 1 700483648 2 440548640 3 664633750 (.b 4 628381000 5 435033000 6 628381000 7 78547625 (.b 8 1286916 9 2000 10 374611750 11 24168500 .z))))⟩,⟨[_qRe,_qRi,_qRg,_qRf,_qRd,_qRh,_qRa,_qRb,_qRc,_qRn,_qRr,_qRT],(.le (.a (.a (.a (.m 2 _qv11) (.m 3 (.s _qv0 (.m 2 _qv3)))) (.m 2 _qv7)) (.m 2 _qv2)) (.k 174500) 1 16692 (.b 0 291384 1 120 2 1616 3 43154 (.b 4 57000 5 1616 6 40308 7 57000 (.b 8 6923 9 228 10 35770 11 1000 .z))))⟩,⟨[_qRr,_qRG,_qRT,_qRe,_qRj,_qRf,_qRd,_qRa,_qRb,_qRc,_qRU,_qRJ,_qRC],(.fls (.b 0 52905151250686 1 1599403658068 2 1087380935392 3 670139930772936 (.b 4 45303300499400 5 141322697588142 6 103565208427112 7 71740812793208 (.b 8 103565208427112 9 12945651053389 10 10608131877968 11 426478352 (.a 12 136296328 .z)))))⟩,⟨[_qRe,_qRi,_qRg,_qRf,_qRd,_qRh,_qRa,_qRb,_qRc,_qRn,_qRy,_qRE],(.le (.a _qv7 _qv2) (.k 20272) 1 38514 (.b 0 80514 1 10770 2 9750 3 14250 (.b 4 15750 5 9750 6 15750 7 15750 (.b 8 750 9 63 10 24750 11 250 .z))))⟩,⟨[_qRbi,_qRy,_qRE,_qRe,_qRg,_qRf,_qRd,_qRh,_qRa,_qRb,_qRc,_qRN],(.le _qv9 (.k 22500) 1 312099948 (.b 0 12586 1 126002027 2 107335 3 512737596 (.b 4 62220111 5 91564449 6 101308137 7 62220111 (.b 8 101119347 9 101308137 10 4871844 11 405006 .z))))⟩,⟨[_qRe,_qRj,_qRi,_qRg,_qRf,_qRd,_qRh,_qRa,_qRb,_qRc,_qRC,_qRO,_qRI],(.le (.k 195350) _qv13 1 5819634 (.b 0 50759728 1 371498 2 13459255 3 7000000 (.b 4 10250000 5 11500000 6 7000000 7 11500000 (.b 8 11500000 9 625000 10 47 11 1750000 (.a 12 500000 .z)))))⟩,⟨[_qRbi,_qRy,_qRE,_qRe,_qRg,_qRf,_qRd,_qRh,_qRa,_qRb,_qRc,_qRN],(.le (.a (.a _qv7 _qv2) _qv9) (.k 24100) 1 156049974 (.b 0 4246 1 144797147 2 1069435 3 502608330 (.b 4 61286271 5 89783889 6 99270357 7 61286271 (.b 8 99206667 9 99270357 10 4743234 11 397005 .z))))⟩,⟨[_qRe,_qRj,_qRi,_qRg,_qRf,_qRd,_qRh,_qRa,_qRb,_qRc,_qRq,_qRy,_qRE],(.le (.a _qv6 (.a _qv7 _qv2)) (.a (.k 108829) _qv13) 1 3231684 (.b 0 58011060 1 16462272 2 6099000 3 5071287 (.b 4 7411881 5 8192079 6 5071287 7 8192079 (.b 8 8192079 9 390099 10 36 11 12873267 (.a 12 130033 .z)))))⟩]
private theorem _qH0:checkChunk 73 22 _qL0=true:=by decide +kernel
@[reducible] private def _qL1:List QItem:=[⟨[_qRe,_qRj,_qRi,_qRg,_qRf,_qRd,_qRh,_qRa,_qRb,_qRc,_qRB,_qRy,_qRbj],(.lt (.a (.m 2 _qv6) (.m 4 (.a _qv7 _qv2))) (.a (.m 3 _qv13) (.k 32500)) 1 24652992 (.b 0 1186499256 1 335789511 2 30702990 3 107175888 (.b 4 157611600 5 174423504 6 107175888 7 174423504 (.b 8 174423504 9 8405952 10 747 11 213651280 (.a 12 700496 .z)))))⟩,⟨[_qRk,_qRe,_qRj,_qRi,_qRf,_qRd,_qRa,_qRb,_qRc,_qRD,_qRy,_qRE],(.le (.a (.a (.a (.a (.m 4 (.s _qv1 _qv13)) (.m 6 (.s _qv0 (.m 2 _qv3)))) (.m 8 _qv11)) (.m 8 (.a _qv7 _qv2))) (.m 12 (.a (.a _qv6 _qv7) _qv2))) (.a (.k 4380000) (.m 8 _qv9)) 1 9090042 (.b 0 5674080 1 1018002618 2 261432729 3 46376937 (.b 4 130137732 5 117471312 6 81111144 7 117471312 (.b 8 14683914 9 621 10 148237608 11 1864624 .z))))⟩,⟨[_qRe,_qRj,_qRi,_qRf,_qRd,_qRa,_qRb,_qRc,_qRn,_qRy,_qRbj],(.le (.a (.a (.a (.m 2 _qv11) (.m 3 (.s _qv0 (.m 2 _qv3)))) (.m 2 _qv7)) (.m 2 _qv2)) (.k 174500) 1 76500 (.b 0 1798776 1 525888 2 6840 3 186750 (.b 4 249000 5 172500 6 249000 7 31125 (.a 8 996 (.a 9 113750 (.a 10 1000 .z))))))⟩,⟨[_qRe,_qRj,_qRi,_qRf,_qRd,_qRa,_qRb,_qRc,_qRw,_qRq,_qRy,_qRE,_qRS],(.fls (.b 0 3132540000 1 771646650 2 92298900 3 399472050 (.b 4 377029800 5 260330100 6 377029800 7 47128725 (.b 8 674918 9 1300 10 475775700 11 5984600 (.a 12 29174925 .z)))))⟩,⟨[_qRk,_qRe,_qRj,_qRi,_qRf,_qRd,_qRa,_qRb,_qRc,_qRD,_qRy,_qRE],(.le (.a (.a (.a (.a (.m 4 (.s _qv1 _qv13)) (.m 6 (.s _qv0 (.m 2 _qv3)))) (.m 8 _qv11)) (.m 8 (.a _qv7 _qv2))) (.m 12 (.a (.a _qv6 _qv7) _qv2))) (.a (.k 4380000) (.m 8 _qv9)) 1 9090042 (.b 0 5674080 1 1018002618 2 261432729 3 46376937 (.b 4 130137732 5 117471312 6 81111144 7 117471312 (.b 8 14683914 9 621 10 148237608 11 1864624 .z))))⟩,⟨[((.le (.a (.m 7978 (.k 0)) (.m 5005 (.k 0))) (.a (.a (.a (.a (.a (.a (.a (.a (.m 2501 (.d _qv8 2)) (.m 2504 (.s (.a _qv4 _qv0) _qv3))) (.m (-4999) (.s _qv0 (.m 2 _qv3)))) (.m (-472) (.s (.a (.k 524288) (.d (.s _qv10 _qv3) 2)) _qv11))) (.m (-2499) (.a (.k 524288) (.d (.s _qv10 _qv3) 2)))) (.m 6551 (.a _qv7 _qv2))) (.m (-9999) _qv9)) (.m 2500 (.k (-64)))) (.m 7029 (.d (.s _qv0 (.m 2 _qv3)) 4)))),4),_qRo,_qRz,_qRe,_qRg,_qRf,_qRd,_qRh,_qRa,_qRb,_qRc,_qRV],(.le _qv9 (.k 22500) 1 77549832 (.b 0 4800 1 41826050 2 22250 3 128627200 (.b 4 15392200 5 22418050 6 24750400 7 15392200 (.b 8 24702400 9 24750400 10 1166175 11 98944 .z))))⟩,⟨[_qRk,_qRe,_qRj,_qRi,_qRf,_qRd,_qRa,_qRb,_qRc,_qRD,_qRy,_qRE],(.le (.a (.a (.a (.a (.m 4 (.s _qv1 _qv13)) (.m 6 (.s _qv0 (.m 2 _qv3)))) (.m 8 _qv11)) (.m 8 (.a _qv7 _qv2))) (.m 12 (.a (.a _qv6 _qv7) _qv2))) (.a (.k 4380000) (.m 8 _qv9)) 1 9090042 (.b 0 5674080 1 1018002618 2 261432729 3 46376937 (.b 4 130137732 5 117471312 6 81111144 7 117471312 (.b 8 14683914 9 621 10 148237608 11 1864624 .z))))⟩,⟨[_qRk,_qRe,_qRj,_qRi,_qRf,_qRd,_qRa,_qRb,_qRc,_qRD,_qRy,_qRE],(.le (.a (.a (.a (.a (.m 4 (.s _qv1 _qv13)) (.m 6 (.s _qv0 (.m 2 _qv3)))) (.m 8 _qv11)) (.m 8 (.a _qv7 _qv2))) (.m 12 (.a (.a _qv6 _qv7) _qv2))) (.a (.k 4380000) (.m 8 _qv9)) 1 9090042 (.b 0 5674080 1 1018002618 2 261432729 3 46376937 (.b 4 130137732 5 117471312 6 81111144 7 117471312 (.b 8 14683914 9 621 10 148237608 11 1864624 .z))))⟩,⟨[_qRe,_qRi,_qRg,_qRf,_qRd,_qRh,_qRa,_qRb,_qRc,_qRB,_qRo,_qRz,_qR4],(.lt (.a (.m 2 _qv6) (.m 4 (.a _qv7 _qv2))) (.a (.m 3 _qv13) (.k 32500)) 1 3333005312 (.b 0 115013224320 1 19519718344 2 14722766408 3 21366814610 (.b 4 23581497344 5 14722766408 6 23581497344 7 23581497344 (.b 8 1107341367 9 100992 10 47991663858 11 536266010 (.a 12 6964192 .z)))))⟩,⟨[_qRk,_qRe,_qRj,_qRi,_qRf,_qRd,_qRa,_qRb,_qRc,_qRs,_qRo,_qRz],(.le (.a (.a (.a (.a (.m 4 (.s _qv1 _qv13)) (.m 6 (.s _qv0 (.m 2 _qv3)))) (.m 8 _qv11)) (.m 8 (.a _qv7 _qv2))) (.m 12 (.a (.a _qv6 _qv7) _qv2))) (.a (.k 4380000) (.m 8 _qv9)) 1 2258315 (.b 0 6241232 1 201765516 2 20464308 3 6264642 (.b 4 36954316 5 28906432 6 19873172 7 28906432 (.b 8 3613304 9 158 10 46069626 11 903326 .z))))⟩,⟨[_qRe,_qRi,_qRf,_qRd,_qRa,_qRb,_qRc,_qRV,_qRo,_qRz,_qR4],(.le (.a (.a (.a (.m 2 _qv11) (.m 3 (.s _qv0 (.m 2 _qv3)))) (.m 2 _qv7)) (.m 2 _qv2)) (.k 174500) 1 1309600 (.b 0 21834800 1 2690588 2 3149250 3 4199000 (.b 4 2889400 5 4199000 6 524875 7 16796 (.a 8 5734150 (.a 9 64950 (.a 10 2300 .z))))))⟩,⟨[_qRo,_qRz,_qR4,_qRe,_qRi,_qRf,_qRd,_qRa,_qRb,_qRc,_qRU,_qRJ,_qRC],(.fls (.b 0 174126044521330 1 1832982179866 2 64896901588 3 714850728513008 (.b 4 10573300852844 5 162778244873718 6 118490373019848 7 81535140465432 (.b 8 118490373019848 9 14811296627481 10 12318410851472 11 433217336 (.a 12 213201908 .z)))))⟩,⟨[_qRe,_qRi,_qRg,_qRf,_qRd,_qRh,_qRa,_qRb,_qRc,_qRn,_qRo,_qRF],(.le (.a _qv7 _qv2) (.k 20272) 1 23536 (.b 0 71568 1 484 2 8712 3 12678 (.b 4 14000 5 8712 6 14000 7 14000 (.b 8 661 9 56 10 43322 11 2 .z))))⟩,⟨[_qRe,_qRj,_qRg,_qRf,_qRd,_qRh,_qRa,_qRb,_qRc,_qRw,_qRo,_qRP],(.le _qv9 (.k 22500) 1 25600 (.b 0 41600 1 800 2 5000 3 7250 (.b 4 8000 5 5000 6 8000 7 8000 (.b 8 375 9 32 10 24750 11 500 .z))))⟩,⟨[_qRF,_qRe,_qRj,_qRi,_qRg,_qRf,_qRd,_qRh,_qRa,_qRb,_qRc,_qRx,_qRJ],(.le (.k 195350) _qv13 1 767697 (.b 0 250 1 9709404 2 1852023 3 817676 (.b 4 1089000 5 1584750 6 1750000 7 1089000 (.b 8 12580500 9 1750000 10 82625 11 5415250 (.a 12 7 .z)))))⟩,⟨[_qRk,_qRe,_qRj,_qRi,_qRf,_qRd,_qRa,_qRb,_qRc,_qRD,_qRy,_qRE],(.le (.a (.a (.a (.a (.m 4 (.s _qv1 _qv13)) (.m 6 (.s _qv0 (.m 2 _qv3)))) (.m 8 _qv11)) (.m 8 (.a _qv7 _qv2))) (.m 12 (.a (.a _qv6 _qv7) _qv2))) (.a (.k 4380000) (.m 8 _qv9)) 1 9090042 (.b 0 5674080 1 1018002618 2 261432729 3 46376937 (.b 4 130137732 5 117471312 6 81111144 7 117471312 (.b 8 14683914 9 621 10 148237608 11 1864624 .z))))⟩,⟨[_qRk,_qRe,_qRj,_qRi,_qRf,_qRd,_qRa,_qRb,_qRc,_qRD,_qRy,_qRE],(.le (.a (.a (.a (.a (.m 4 (.s _qv1 _qv13)) (.m 6 (.s _qv0 (.m 2 _qv3)))) (.m 8 _qv11)) (.m 8 (.a _qv7 _qv2))) (.m 12 (.a (.a _qv6 _qv7) _qv2))) (.a (.k 4380000) (.m 8 _qv9)) 1 9090042 (.b 0 5674080 1 1018002618 2 261432729 3 46376937 (.b 4 130137732 5 117471312 6 81111144 7 117471312 (.b 8 14683914 9 621 10 148237608 11 1864624 .z))))⟩,⟨[_qRe,_qRj,_qRi,_qRg,_qRf,_qRd,_qRh,_qRa,_qRb,_qRc,_qRB,_qRo,_qRF],(.le (.a _qv6 (.a _qv7 _qv2)) (.a (.k 108829) _qv13) 1 86632000 (.b 0 1229884504 1 233403879 2 2223782 3 122647536 (.b 4 178480884 5 197092000 6 122647536 7 197092000 (.b 8 197092000 9 9305558 10 875 11 609887116 (.a 12 28156 .z)))))⟩,⟨[_qRe,_qRj,_qRi,_qRg,_qRf,_qRd,_qRh,_qRa,_qRb,_qRc,_qRD,_qRo,_qRF],(.lt (.a (.m 2 _qv6) (.m 4 (.a _qv7 _qv2))) (.a (.m 3 _qv13) (.k 32500)) 1 33844000 (.b 0 2290844536 1 463381036 2 114480288 3 222826824 (.b 4 324265206 5 358078000 6 222826824 7 358078000 (.b 8 358078000 9 16906397 10 1500 11 1108046794 (.a 12 51154 .z)))))⟩,⟨[_qRe,_qRg,_qRf,_qRd,_qRh,_qRa,_qRb,_qRc,_qRn,_qRo,_qRP,_qRF],(.le (.a _qv6 (.m 3 (.a _qv7 _qv2))) (.k 348480) 1 594556416 (.b 0 4928336064 1 508032536 2 738582806 3 815432896 (.b 4 508032536 5 815432896 6 815432896 7 38425045 (.b 8 3856288 9 2523148778 10 13822556 11 84896 .z))))⟩,⟨[_qRo,_qRP,_qRF,_qRe,_qRj,_qRf,_qRd,_qRa,_qRb,_qRc,_qRn,_qRB],(.le (.a (.a (.a (.a (.m 4 (.s _qv1 _qv13)) (.m 6 (.s _qv0 (.m 2 _qv3)))) (.m 8 _qv11)) (.m 8 (.a _qv7 _qv2))) (.m 12 (.a (.a _qv6 _qv7) _qv2))) (.a (.k 4380000) (.m 8 _qv9)) 1 168483274960 (.b 0 6023771016510 1 21184838510 2 260793805 3 15796108358264 (.b 4 2233242498427 5 2297318638210 6 2164514051160 7 1490580951320 (.b 8 2164514051160 9 270564256395 10 4546933604 11 6806855 .z))))⟩,⟨[_qRF,_qRe,_qRj,_qRf,_qRd,_qRa,_qRb,_qRc,_qRx,_qRk,_qRC,_qRq],(.le (.a (.a (.a (.m 2 _qv11) (.m 3 (.s _qv0 (.m 2 _qv3)))) (.m 2 _qv7)) (.m 2 _qv2)) (.k 174500) 1 18802834520778 (.b 0 8633073701 1 352241523089308 2 53606829783924 3 76732395302250 (.b 4 60431515907000 5 321616527657054 6 60431515907000 7 7553939488375 (.b 8 139993923135416 9 31408758372000 10 202323394 11 70811428 .z))))⟩,⟨[_qRF,_qRe,_qRj,_qRg,_qRf,_qRd,_qRh,_qRa,_qRb,_qRc,_qRx,_qR5,_qRU,_qRq],(.fls (.b 0 4666224 1 243668515640 2 45522054416 3 4614342288 (.b 4 40399362786 5 32663568000 6 4614342288 7 194843035396 (.b 8 32663568000 9 3987967335 10 85017666062 11 1927256484 (.a 12 2618621576 (.a 13 175024 .z))))))⟩,⟨[_qRk,_qRe,_qRj,_qRi,_qRf,_qRd,_qRa,_qRb,_qRc,_qRD,_qRy,_qRE],(.le (.a (.a (.a (.a (.m 4 (.s _qv1 _qv13)) (.m 6 (.s _qv0 (.m 2 _qv3)))) (.m 8 _qv11)) (.m 8 (.a _qv7 _qv2))) (.m 12 (.a (.a _qv6 _qv7) _qv2))) (.a (.k 4380000) (.m 8 _qv9)) 1 9090042 (.b 0 5674080 1 1018002618 2 261432729 3 46376937 (.b 4 130137732 5 117471312 6 81111144 7 117471312 (.b 8 14683914 9 621 10 148237608 11 1864624 .z))))⟩,⟨[_qRe,_qRj,_qRg,_qRf,_qRd,_qRh,_qRa,_qRb,_qRc,_qRw,_qRK,_qRt],(.le _qv9 (.k 22500) 1 11200 (.b 0 27700 1 9850 2 2500 3 3250 (.b 4 3500 5 2500 6 3500 7 3500 (.b 8 125 9 14 10 500 11 3750 .z))))⟩,⟨[_qRe,_qRi,_qRg,_qRf,_qRd,_qRh,_qRa,_qRb,_qRc,_qRC,_qRK,_qRt,_qRW],(.le (.k 195350) _qv13 1 43090056 (.b 0 373087320 1 125663692 2 56139192 3 79284798 (.b 4 87000000 5 56139192 6 87000000 7 87000000 (.b 8 3857601 9 348 10 1421852 11 206783618 (.a 12 7004276 .z)))))⟩,⟨[_qRk,_qRe,_qRj,_qRi,_qRf,_qRd,_qRa,_qRb,_qRc,_qRD,_qRy,_qRE],(.le (.a (.a (.a (.a (.m 4 (.s _qv1 _qv13)) (.m 6 (.s _qv0 (.m 2 _qv3)))) (.m 8 _qv11)) (.m 8 (.a _qv7 _qv2))) (.m 12 (.a (.a _qv6 _qv7) _qv2))) (.a (.k 4380000) (.m 8 _qv9)) 1 9090042 (.b 0 5674080 1 1018002618 2 261432729 3 46376937 (.b 4 130137732 5 117471312 6 81111144 7 117471312 (.b 8 14683914 9 621 10 148237608 11 1864624 .z))))⟩]
private theorem _qH1:checkChunk 71 22 _qL1=true:=by decide +kernel
@[reducible] private def _qL2:List QItem:=[⟨[_qRe,_qRj,_qRi,_qRg,_qRf,_qRd,_qRh,_qRa,_qRb,_qRc,_qRq,_qRt,_qRW],(.le (.a _qv6 (.a _qv7 _qv2)) (.a (.k 108829) _qv13) 1 7899672 (.b 0 104181932 1 2618228 2 13521648 3 12743234 (.b 4 18204620 5 20025082 6 12743234 7 20025082 (.b 8 20025082 9 910231 10 88 11 50972936 (.a 12 1820462 .z)))))⟩,⟨[_qRe,_qRi,_qRg,_qRf,_qRd,_qRh,_qRa,_qRb,_qRc,_qRC,_qRK,_qRt,_qRW],(.lt (.a (.m 2 _qv6) (.m 4 (.a _qv7 _qv2))) (.a (.m 3 _qv13) (.k 32500)) 1 3590838 (.b 0 93271830 1 28609291 2 13106133 3 18242469 (.b 4 19954581 5 13106133 6 19954581 7 19954581 (.b 8 856056 9 87 10 747566 11 43079957 (.a 12 1338329 .z)))))⟩,⟨[((.le (.a (.m 7948 (.k 0)) (.m 5006 (.k 0))) (.a (.a (.a (.a (.a (.a (.a (.m 2501 (.d _qv8 2)) (.m 2505 (.s (.a _qv4 _qv0) _qv3))) (.m (-4999) (.s _qv0 (.m 2 _qv3)))) (.m (-441) (.s (.a (.k 524288) (.d (.s _qv10 _qv3) 2)) _qv11))) (.m (-2499) (.a (.k 524288) (.d (.s _qv10 _qv3) 2)))) (.m 2943 (.a _qv7 _qv2))) (.m (-9999) _qv9)) (.m 2500 (.k (-16))))),2),_qRt,_qRe,_qRi,_qRg,_qRf,_qRd,_qRh,_qRa,_qRb,_qRc,_qRn],(.le (.a _qv6 (.m 3 (.a _qv7 _qv2))) (.k 348480) 1 658032 (.b 0 164 1 1265014 2 2939400 3 496672 (.b 4 265516 5 374658 6 410820 7 265516 (.b 8 409836 9 410820 10 18081 11 2300 .z))))⟩,⟨[_qRe,_qRj,_qRi,_qRf,_qRd,_qRa,_qRb,_qRc,_qRn,_qRs,_qRt,_qRW],(.le (.a (.a (.a (.a (.m 4 (.s _qv1 _qv13)) (.m 6 (.s _qv0 (.m 2 _qv3)))) (.m 8 _qv11)) (.m 8 (.a _qv7 _qv2))) (.m 12 (.a (.a _qv6 _qv7) _qv2))) (.a (.k 4380000) (.m 8 _qv9)) 1 42294875 (.b 0 3445785076 1 91270288 2 32136590 3 567959750 (.b 4 531707000 5 362527500 6 531707000 7 66463375 (.b 8 1053546 9 1750 10 1184256500 11 48337000 .z))))⟩,⟨[_qRk,_qRe,_qRi,_qRf,_qRd,_qRa,_qRb,_qRc,((.lt (.s (.s (.a (.a (.m 1000000 _qv6) (.m 2409906 _qv7)) (.m 1204858 _qv2)) (.m 1123419 _qv9)) (.m 78860 _qv13)) (.k 294240000000)),1),_qRK,_qRt,_qRbl],(.le (.a (.a (.a (.m 2 _qv11) (.m 3 (.s _qv0 (.m 2 _qv3)))) (.m 2 _qv7)) (.m 2 _qv2)) (.k 174500) 1 62623748 (.b 0 66242400 1 1012240320 2 110400360 3 211321950 (.b 4 193439400 5 130815652 6 193439400 7 24179925 (.b 8 840 9 5311784 10 366441830 11 1028006 .z))))⟩,⟨[_qRk,_qRe,_qRj,_qRf,_qRd,_qRa,_qRb,_qRc,_qRbk,_qRK,_qRt,_qRbl,_qRS],(.fls (.b 0 427331936 1 19490967604 2 290548020 3 3652633810 (.b 4 3007460568 5 2037754120 6 3007460568 7 375932571 (.b 8 16336 9 69028928 10 7353282182 11 16606961 (.a 12 242426612 .z)))))⟩,⟨[_qRe,_qRi,_qRg,_qRf,_qRd,_qRh,_qRa,_qRb,_qRc,_qRn,_qRA],(.le (.a _qv7 _qv2) (.k 20272) 1 506 (.b 0 2556 1 730 2 300 3 450 (.b 4 500 5 300 6 500 7 500 (.a 8 25 (.a 9 2 (.a 10 25 .z))))))⟩,⟨[_qRe,_qRj,_qRg,_qRf,_qRd,_qRh,_qRa,_qRb,_qRc,_qRn,_qRA],(.le _qv9 (.k 22500) 1 730 (.b 0 3062 1 506 2 300 3 450 (.b 4 500 5 300 6 500 7 500 (.a 8 25 (.a 9 2 (.a 10 25 .z))))))⟩,⟨[_qRe,_qRj,_qRi,_qRg,_qRf,_qRd,_qRh,_qRa,_qRb,_qRc,_qRD,_qRA],(.le (.k 195350) _qv13 1 67688 (.b 0 1411490 1 193181 2 487669 3 150000 (.b 4 225000 5 250000 6 150000 7 250000 (.b 8 250000 9 12500 10 1 11 12500 .z))))⟩,⟨[_qRk,_qRe,_qRi,_qRg,_qRf,_qRd,_qRh,_qRa,_qRb,_qRc,_qRq,_qRA],(.le (.a (.a _qv7 _qv2) _qv9) (.k 24100) 1 17671058 (.b 0 7181520 1 92330640 2 10012528 3 10922772 (.b 4 23565678 5 18204620 6 10922772 7 18204620 (.b 8 18204620 9 910231 10 80 11 910231 .z))))⟩,⟨[_qRk,_qRe,_qRj,_qRg,_qRf,_qRd,_qRh,_qRa,_qRb,_qRc,_qRs,_qRA],(.le (.a (.m 4 _qv6) (.m 5 (.a _qv7 _qv2))) (.a (.k 1048577) _qv13) 1 25514996 (.b 0 11027776 1 468274478 2 34528550 3 39736836 (.b 4 70633030 5 66228060 6 39736836 7 66228060 (.b 8 66228060 9 3311403 10 378 11 3311403 .z))))⟩,⟨[_qRA,_qRe,_qRj,_qRi,_qRg,_qRf,_qRd,_qRh,_qRa,_qRb,_qRc,_qRJ],(.le (.a _qv6 (.a _qv7 _qv2)) (.a (.k 108829) _qv13) 1 8773680 (.b 0 890329 1 97801102 2 8002462 3 24034894 (.b 4 10683948 5 16025922 6 17806580 7 10683948 (.b 8 17806580 9 17806580 10 890329 11 80 .z))))⟩,⟨[_qRe,_qRi,_qRg,_qRf,_qRd,_qRh,_qRa,_qRb,_qRc,_qRs,((.le (.k 32) (.s _qv0 (.m 2 _qv3))),1),_qR7,_qRA],(.lt (.a (.m 2 _qv6) (.m 4 (.a _qv7 _qv2))) (.a (.m 3 _qv13) (.k 32500)) 1 14017730 (.b 0 492029592 1 127874301 2 55702830 3 92457330 (.b 4 103521752 5 55702830 6 99960518 7 103521752 (.b 8 5532211 9 435 10 3561234 11 3561234 (.a 12 3751594 .z)))))⟩,⟨[_qRk,_qRe,_qRi,_qRg,_qRf,_qRd,_qRh,_qRa,_qRb,_qRc,_qRs,_qRA],(.le (.a _qv6 (.m 3 (.a _qv7 _qv2))) (.k 348480) 1 8851314 (.b 0 7637246 1 90650604 2 11255239 3 9376716 (.b 4 21702320 5 15627860 6 9376716 7 15627860 (.b 8 15627860 9 781393 10 79 11 781393 .z))))⟩,⟨[_qRe,_qRi,_qRg,_qRf,_qRd,_qRh,_qRa,_qRb,_qRc,_qRn,_qRs,_qR7,_qRA],(.le (.a (.a (.a (.a (.m 4 (.s _qv1 _qv13)) (.m 6 (.s _qv0 (.m 2 _qv3)))) (.m 8 _qv11)) (.m 8 (.a _qv7 _qv2))) (.m 12 (.a (.a _qv6 _qv7) _qv2))) (.a (.k 4380000) (.m 8 _qv9)) 1 61146305 (.b 0 10921603898 1 307812754 2 375252248 3 2030389692 (.b 4 2174460140 5 375252248 6 1685289700 7 2174460140 (.b 8 194327834 9 6657011 10 2530 11 244585220 (.a 12 10888919 .z)))))⟩,⟨[_qRA,((.le (.k 0) (.a (.s (.s (.a (.s (.s (.s (.a (.m 39 (.d _qv8 2)) (.m 39 (.s (.a _qv4 _qv0) _qv3))) (.m 77 (.s _qv0 (.m 2 _qv3)))) (.m 7 (.s (.a (.k 524288) (.d (.s _qv10 _qv3) 2)) _qv11))) (.m 36 (.a (.k 524288) (.d (.s _qv10 _qv3) 2)))) (.m 100 (.a _qv7 _qv2))) (.m 100 _qv9)) (.k 78)) (.m 65 _qv2))),2),_qRe,_qRi,_qRf,_qRd,_qRa,_qRb,_qRc,_qRS,_qRU,((.lt (.s (.s (.a (.a (.m 1000000 _qv6) (.m 2355321 _qv7)) (.m 1177491 _qv2)) (.m 1093916 _qv9)) (.m 82106 _qv13)) (.k 291991000000)),1),_qRq],(.fls (.b 0 16060380105086 1 1475894695616 2 2553417361336748 3 352267890193592 (.b 4 450385920410014 5 378767495230744 6 259528846818180 7 378767495230744 (.b 8 47345936903843 9 15827907416119 10 17166444887080 11 1827470852 (.a 12 181175876 .z)))))⟩,⟨[_qRe,_qRi,_qRg,_qRf,_qRd,_qRh,_qRa,_qRb,_qRc,_qRC,_qRK,_qRt,_qRW],(.lt (.a (.m 2 _qv6) (.m 4 (.a _qv7 _qv2))) (.a (.m 3 _qv13) (.k 32500)) 1 3590838 (.b 0 93271830 1 28609291 2 13106133 3 18242469 (.b 4 19954581 5 13106133 6 19954581 7 19954581 (.b 8 856056 9 87 10 747566 11 43079957 (.a 12 1338329 .z)))))⟩,⟨[_qRj,_qRi,_qRg,_qRf,_qRd,_qRh,_qRa,_qRb,_qRc,_qR5,_qRV,_qRp,_qRl,_qRm,_qR8],(.le _qv7 (.k 15000) 1 24600 (.b 0 4300 1 1098 2 2250 3 3250 (.b 4 3750 5 2250 6 3750 7 3750 (.b 8 250 9 250 10 16 11 24000 (.a 12 30000 (.a 13 15000 (.a 14 125 .z)))))))⟩,⟨[_qR8,_qRi,_qRa,_qRb,_qRc,_qRL,_qRX,_qRY,_qRZ,_qRbm,_qRp,_qRl,_qRm,_qRu,_qRv,_qRQ,_qR0,_qRR,_qRM],(.le (.s (.a (.s (.s (.s (.a (.a (.a (.s (.a (.k (-1693973929350144)) (.m 3601720800 _qv6)) (.m 80038240 _qv20)) (.m 8753350682 _qv7)) (.m 34526071400 _qv2)) (.m 12915231162 _qv9)) (.m 7225152160 _qv16)) (.m 6883288640 _qv14)) (.m 3521682560 _qv15)) (.m 8003824000 _qv17)) (.m 10525441118 _qv19)) (.k 0) 1 148 (.b 0 14825568125 1 253078734274 2 450697271000 3 444767043750 (.b 4 20755795375 5 1557765285464 6 3814362666264 7 3814362666264 (.b 8 2312122853400 9 5930227250 10 3915831599680 11 4683474004400 (.b 12 2312122853400 13 848022496750 14 403255453000 15 444767043750 (.a 16 11845659520 (.a 17 2711593351250 (.a 18 278720680750 .z))))))))⟩,⟨[_qRk,_qRe,_qRj,_qRg,_qRd,_qRh,_qRa,_qRb,_qRc,_qRq,_qRbn,_qRp,_qRl,_qRm,_qRu,_qRv,_qR9],(.le (.a (.a (.a (.m 150 _qv16) (.m 230 _qv14)) (.m 90 _qv7)) (.m 183 _qv17)) (.k 1640000) 1 121582336 (.b 0 1847256168 1 14576025492 2 4397801832 3 2520984942 (.b 4 4113185958 5 2520984942 6 4113185958 7 4113185958 (.b 8 199025127 9 18300 10 204483468 11 8033966364 (.b 12 4941550384 13 16452743832 14 5562391872 15 5562391872 (.a 16 132683418 .z))))))⟩,⟨[_qRk,_qRj,_qRi,_qRg,_qRf,_qRd,_qRh,_qRa,_qRb,_qRc,_qRq,_qRp,_qRl,_qRm,_qR9],(.le _qv7 (.k 15000) 1 343007772 (.b 0 22262712 1 56782788 2 3352188 3 34588778 (.b 4 73235648 5 56434322 6 34588778 7 56434322 (.b 8 56434322 9 2730693 10 248 11 360451476 (.a 12 451474576 (.a 13 225737288 (.a 14 1820462 .z)))))))⟩,⟨[_qR9,_qRi,_qRa,_qRb,_qRc,_qRL,_qRX,_qRY,_qRZ,_qRp,_qRl,_qRm,_qRu,_qRv,_qRQ,_qRba,_qRR,_qRM],(.le (.s (.a (.s (.s (.s (.a (.a (.a (.s (.a (.k (-1693973929350144)) (.m 3601720800 _qv6)) (.m 80038240 _qv20)) (.m 8753350682 _qv7)) (.m 34526071400 _qv2)) (.m 12915231162 _qv9)) (.m 7225152160 _qv16)) (.m 6883288640 _qv14)) (.m 3521682560 _qv15)) (.m 8003824000 _qv17)) (.m 10525441118 _qv19)) (.k 0) 1 123 (.b 0 11860454500 1 190494742074 2 367674089500 3 367674089500 (.b 4 17790681750 5 1294629257514 6 3170044648314 7 3170044648314 (.b 8 1913708016400 9 3237063706680 10 3788037218720 11 1903863312880 (.b 12 699766815500 13 332092726000 14 367674089500 15 9844703520 (.a 16 2205991908500 (.a 17 225348635500 .z)))))))⟩,⟨[_qRk,_qRe,_qRj,_qRi,_qRg,_qRd,_qRh,_qRa,_qRb,_qRc,_qRs,_qRp,_qRl,_qRm,_qRu,_qRv,_qRr,_qRbb],(.le (.a (.a (.a (.m 150 _qv16) (.m 230 _qv14)) (.m 90 _qv7)) (.m 183 _qv17)) (.k 1640000) 1 83419352 (.b 0 1226599712 1 11247663336 2 4196229528 3 3407484888 (.b 4 1763292352 5 2865350072 6 1763292352 7 2865350072 (.b 8 2865350072 9 137757215 10 12688 11 5781255352 (.b 12 3736349616 13 11461400288 14 3816435354 15 3816435354 (.a 16 2589835642 (.a 17 110205772 .z)))))))⟩,⟨[_qRk,_qRj,_qRi,_qRg,_qRf,_qRd,_qRh,_qRa,_qRb,_qRc,_qRs,_qRp,_qRl,_qRm,_qRr,_qRbb],(.le _qv7 (.k 15000) 1 307465656 (.b 0 20108192 1 68790648 2 55860408 3 28906432 (.b 4 62564514 5 46972952 6 28906432 7 46972952 (.b 8 46972952 9 2258315 10 208 11 299904232 (.b 12 375783616 13 187891808 14 42456322 15 1806652 .z)))))⟩,⟨[_qRe,_qRi,_qRg,_qRf,_qRd,_qRh,_qRa,_qRb,_qRc,_qRC,_qRK,_qRt,_qRW],(.lt (.a (.m 2 _qv6) (.m 4 (.a _qv7 _qv2))) (.a (.m 3 _qv13) (.k 32500)) 1 3590838 (.b 0 93271830 1 28609291 2 13106133 3 18242469 (.b 4 19954581 5 13106133 6 19954581 7 19954581 (.b 8 856056 9 87 10 747566 11 43079957 (.a 12 1338329 .z)))))⟩,⟨[_qRk,_qRe,_qRj,_qRg,_qRd,_qRh,_qRa,_qRb,_qRc,_qRB,_qRbn,_qRp,_qRl,_qRm,_qRu,_qRv,_qRy,_qRbo],(.le (.a (.a (.a (.m 150 _qv16) (.m 230 _qv14)) (.m 90 _qv7)) (.m 183 _qv17)) (.k 1640000) 1 2425156 (.b 0 36520212 1 418761522 2 220211952 3 50612859 (.b 4 82369947 5 50612859 6 82369947 7 82369947 (.b 8 3969636 9 366 10 283284 11 162203370 (.b 12 101173696 13 329479788 14 110950887 15 110950887 (.a 16 100894915 (.a 17 330803 .z)))))))⟩,⟨[_qRk,_qRj,_qRi,_qRg,_qRf,_qRd,_qRh,_qRa,_qRb,_qRc,_qRB,_qRp,_qRl,_qRm,_qRy,_qRbo],(.le _qv7 (.k 15000) 1 433271304 (.b 0 24652992 1 149701389 2 234522 3 34462944 (.b 4 75333792 5 56086752 6 34462944 7 56086752 (.b 8 56086752 9 2702976 10 249 11 358144320 (.b 12 448694016 13 224347008 14 68700640 15 225248 .z)))))⟩,⟨[_qRe,_qRi,_qRg,_qRf,_qRd,_qRh,_qRa,_qRb,_qRc,_qRC,_qRK,_qRt,_qRW],(.lt (.a (.m 2 _qv6) (.m 4 (.a _qv7 _qv2))) (.a (.m 3 _qv13) (.k 32500)) 1 3590838 (.b 0 93271830 1 28609291 2 13106133 3 18242469 (.b 4 19954581 5 13106133 6 19954581 7 19954581 (.b 8 856056 9 87 10 747566 11 43079957 (.a 12 1338329 .z)))))⟩,⟨[_qRk,_qRe,_qRj,_qRi,_qRg,_qRd,_qRh,_qRa,_qRb,_qRc,_qRs,_qRp,_qRl,_qRm,_qRu,_qRv,_qRo,_qRbc],(.le (.a (.a (.a (.m 150 _qv16) (.m 230 _qv14)) (.m 90 _qv7)) (.m 183 _qv17)) (.k 1640000) 1 154282904 (.b 0 2264491776 1 18705333648 2 5712317184 3 3900123816 (.b 4 3306173160 5 5289877056 6 3306173160 7 5289877056 (.b 8 5289877056 9 247962987 10 23424 11 10580530632 (.b 12 6833948528 13 21159508224 14 7058442858 15 7058442858 (.a 16 10083828138 (.a 17 165308658 .z)))))))⟩,⟨[_qRk,_qRj,_qRi,_qRg,_qRf,_qRd,_qRh,_qRa,_qRb,_qRc,_qRs,_qRp,_qRl,_qRm,_qRo,_qRbc],(.le _qv7 (.k 15000) 1 178091776 (.b 0 12374272 1 31214848 2 21312152 3 18066520 (.b 4 38570726 5 28906432 6 18066520 7 28906432 (.b 8 28906432 9 1354989 10 128 11 184278504 (.b 12 231251456 13 115625728 14 55102886 15 903326 .z)))))⟩,⟨[_qRe,_qRi,_qRg,_qRf,_qRd,_qRh,_qRa,_qRb,_qRc,_qRC,_qRK,_qRt,_qRW],(.lt (.a (.m 2 _qv6) (.m 4 (.a _qv7 _qv2))) (.a (.m 3 _qv13) (.k 32500)) 1 3590838 (.b 0 93271830 1 28609291 2 13106133 3 18242469 (.b 4 19954581 5 13106133 6 19954581 7 19954581 (.b 8 856056 9 87 10 747566 11 43079957 (.a 12 1338329 .z)))))⟩]
private theorem _qH2:checkChunk 73 22 _qL2=true:=by decide +kernel
@[reducible] private def _qL3:List QItem:=[⟨[_qRk,_qRe,_qRj,_qRi,_qRg,_qRd,_qRh,_qRa,_qRb,_qRc,_qRq,_qRp,_qRl,_qRm,_qRu,_qRv,_qRo,_qRbd],(.le (.a (.a (.a (.m 150 _qv16) (.m 230 _qv14)) (.m 90 _qv7)) (.m 183 _qv17)) (.k 1640000) 1 303097048 (.b 0 4205498112 1 27543697104 2 753608640 3 34334571264 (.b 4 6662890920 5 10660625472 6 6662890920 7 10660625472 (.b 8 10660625472 9 499716819 10 46848 11 22496930184 (.b 12 15572682736 13 42642501888 14 13866689946 15 13866689946 (.a 16 32981310054 (.a 17 666289092 .z)))))))⟩,⟨[_qRk,_qRj,_qRi,_qRg,_qRf,_qRd,_qRh,_qRa,_qRb,_qRc,_qRq,_qRp,_qRl,_qRm,_qRo,_qRbd],(.le _qv7 (.k 15000) 1 299576128 (.b 0 22980864 1 4118080 2 187620608 3 36409240 (.b 4 75774262 5 58254784 6 36409240 7 58254784 (.b 8 58254784 9 2730693 10 256 11 371374248 (.b 12 466038272 13 233019136 14 180225738 15 3640924 .z)))))⟩,⟨[_qRk,_qRj,_qRi,_qRg,_qRf,_qRd,_qRh,_qRa,_qRb,_qRc,_qRq,_qRp,_qRl,_qRm,_qRo,_qRbd],(.le _qv7 (.k 15000) 1 299576128 (.b 0 22980864 1 4118080 2 187620608 3 36409240 (.b 4 75774262 5 58254784 6 36409240 7 58254784 (.b 8 58254784 9 2730693 10 256 11 371374248 (.b 12 466038272 13 233019136 14 180225738 15 3640924 .z)))))⟩,⟨[_qRbp,_qRa,_qRb,_qRc,_qRx,_qRL,_qRX,_qRY,_qRs,_qRZ,_qRp,_qRl,_qRm,_qRu,_qRbq,_qRv,_qRQ,_qR0,_qRR,_qRM],(.le (.s (.a (.s (.s (.s (.a (.a (.a (.s (.a (.k (-1693973929350144)) (.m 3601720800 _qv6)) (.m 80038240 _qv20)) (.m 8753350682 _qv7)) (.m 34526071400 _qv2)) (.m 12915231162 _qv9)) (.m 7225152160 _qv16)) (.m 6883288640 _qv14)) (.m 3521682560 _qv15)) (.m 8003824000 _qv17)) (.m 10525441118 _qv19)) (.k 0) 1 6442507646 (.b 0 2999710314185834 1 150951422430459538548 2 20997972199300838000 3 991404258838418137 (.b 4 64976725115579350274 5 67810234880237788228 6 185948299627811750724 7 185948299627811750724 (.b 8 17348815438296 9 91524366535346416304 10 180467165300825788456 11 223678957580510402816 (.b 12 107196002589960588800 13 41690315264606667230 14 1677179383681827504 15 20692343065305829230 (.b 16 20997972199300838000 17 515646973172383040 18 138534309985554153440 19 13066738128593492904 .z))))))⟩,⟨[((.le (.a (.m 484 _qv16) (.m 304 (.a (.m 2 _qv14) _qv15))) (.a (.s (.a (.s (.s (.s (.a (.m 152 (.d _qv8 2)) (.m 152 (.s (.a _qv4 _qv0) _qv3))) (.m 304 (.s _qv0 (.m 2 _qv3)))) (.m 28 (.s (.a (.k 524288) (.d (.s _qv10 _qv3) 2)) _qv11))) (.m 152 (.a (.k 524288) (.d (.s _qv10 _qv3) 2)))) (.m 390 (.a _qv7 _qv2))) (.m 368 _qv9)) (.m 152 (.k (-16))))),2),_qRe,_qRa,_qRb,_qRc,_qRx,_qRB,((.le (.a (.a (.a (.a (.m 4 (.s _qv1 _qv13)) (.m 6 (.s _qv0 (.m 2 _qv3)))) (.m 8 _qv11)) (.m 8 (.a _qv7 _qv2))) (.m 12 (.a (.a _qv6 _qv7) _qv2))) (.a (.k 4380000) (.m 8 _qv9))),1),_qRbm,_qRl,_qRm,_qRu,_qRbq,_qRv,_qRQ,_qRR,_qRM],(.le (.a (.a (.a (.m 150 _qv16) (.m 230 _qv14)) (.m 90 _qv7)) (.m 183 _qv17)) (.k 1640000) 1 718427336 (.b 0 111326550 1 20070863760 2 125337632400 3 16921635600 (.b 4 595045125 5 53839516950 6 74400 7 54394800 (.b 8 519383700 9 469895120 10 67686542400 11 40019376150 (.b 12 7583774400 13 23097740550 14 16921635600 15 55568403912 (.a 16 12161274600 .z))))))⟩,⟨[_qRk,_qRj,_qRi,_qRg,_qRf,_qRd,_qRh,_qRa,_qRb,_qRc,_qRJ,_qRp,_qRl,_qRm,((.le (.a (.m 22 _qv16) (.m 14 (.a (.m 2 _qv14) _qv15))) (.s (.s (.a (.s (.s (.s (.a (.m 7 (.d _qv8 2)) (.m 7 (.s (.a _qv4 _qv0) _qv3))) (.m 7 (.s _qv0 (.m 2 _qv3)))) (.s (.a (.k 524288) (.d (.s _qv10 _qv3) 2)) _qv11)) (.m 7 (.a (.k 524288) (.d (.s _qv10 _qv3) 2)))) (.m 8 (.a _qv7 _qv2))) (.m 28 _qv9)) (.m 112 (.k 1)))),2),_qRt],(.le _qv7 (.k 15000) 1 194433408 (.b 0 12283152 1 68715312 2 76028512 3 17806580 (.b 4 35431706 5 24929212 6 17806580 7 24929212 (.b 8 24929212 9 890329 10 112 11 156697904 (.b 12 199433696 13 99716848 14 3561316 15 26709870 .z)))))⟩,⟨[_qRt,((.le (.a (.m 35 _qv16) (.m 22 (.a (.m 2 _qv14) _qv15))) (.a (.s (.a (.s (.s (.s (.a (.m 11 (.d _qv8 2)) (.m 11 (.s (.a _qv4 _qv0) _qv3))) (.m 22 (.s _qv0 (.m 2 _qv3)))) (.m 2 (.s (.a (.k 524288) (.d (.s _qv10 _qv3) 2)) _qv11))) (.m 11 (.a (.k 524288) (.d (.s _qv10 _qv3) 2)))) (.m 23 (.a _qv7 _qv2))) (.m 28 _qv9)) (.m 11 (.k (-16))))),2),_qRi,_qRa,_qRb,_qRc,_qRL,_qRX,_qRY,_qRZ,_qRp,_qRl,_qRm,_qRu,_qRv,_qRQ,_qR0,_qRR,_qRM],(.le (.s (.a (.s (.s (.s (.a (.a (.a (.s (.a (.k (-1693973929350144)) (.m 3601720800 _qv6)) (.m 80038240 _qv20)) (.m 8753350682 _qv7)) (.m 34526071400 _qv2)) (.m 12915231162 _qv9)) (.m 7225152160 _qv16)) (.m 6883288640 _qv14)) (.m 3521682560 _qv15)) (.m 8003824000 _qv17)) (.m 10525441118 _qv19)) (.k 0) 1 43 (.b 0 403255453000 1 11860454500 2 108830512034 3 130464999500 (.b 4 130464999500 5 5930227250 6 452593968074 7 1108226990874 (.b 8 1108226990874 9 676733992400 10 1140913357880 11 1370676206400 (.b 12 676733992400 13 249069544500 14 118604545000 15 130464999500 (.a 16 3441644320 (.a 17 806299654500 (.a 18 83023181500 .z))))))))⟩,⟨[_qRk,_qRe,_qRj,_qRi,_qRg,_qRd,_qRh,_qRa,_qRb,_qRc,_qRs,_qRp,_qRl,_qRm,_qRu,_qRv,_qR1],(.le (.a (.a (.a (.m 150 _qv16) (.m 230 _qv14)) (.m 90 _qv7)) (.m 183 _qv17)) (.k 1640000) 1 47987576 (.b 0 707653680 1 5700432942 2 1619790462 3 2334622134 (.b 4 991851948 5 1653086580 6 991851948 7 1653086580 (.b 8 1653086580 9 82654329 10 7320 11 3381617712 (.b 12 2187550160 13 6612346320 14 2195431602 15 2195431602 (.a 16 82654329 .z))))))⟩,⟨[_qRk,_qRj,_qRi,_qRg,_qRf,_qRd,_qRh,_qRa,_qRb,_qRc,_qRs,_qRp,_qRl,_qRm,_qR1],(.le _qv7 (.k 15000) 1 54750354 (.b 0 3866960 1 8851314 2 12757498 3 5419956 (.b 4 11996894 5 9033260 6 5419956 7 9033260 (.b 8 9033260 9 451663 10 40 11 57812864 (.a 12 72266080 (.a 13 36133040 (.a 14 451663 .z)))))))⟩,⟨[_qRe,_qRi,_qRg,_qRf,_qRd,_qRh,_qRa,_qRb,_qRc,_qRn,_qRp,_qRl,_qRm,_qR1],(.le (.a (.a _qv7 _qv2) _qv9) (.k 16500) 1 506 (.b 0 2556 1 224 2 300 3 450 (.b 4 500 5 300 6 500 7 500 (.b 8 25 9 2 10 3200 11 4000 (.a 12 2000 (.a 13 25 .z))))))⟩,⟨[_qRe,_qRi,_qRg,_qRf,_qRd,_qRh,_qRa,_qRb,_qRc,_qRn,_qRp,_qRl,_qRm,_qRu,((.le (.a (.a (.a _qv8 (.m 4 _qv17)) _qv18) (.k 5)) (.m 2 _qv6)),1),_qR0,_qR1,_qRL],(.le (.s (.a (.s (.s (.s (.a (.a (.a (.s (.a (.k (-1693973929350144)) (.m 3601720800 _qv6)) (.m 80038240 _qv20)) (.m 8753350682 _qv7)) (.m 34526071400 _qv2)) (.m 12915231162 _qv9)) (.m 7225152160 _qv16)) (.m 6883288640 _qv14)) (.m 3521682560 _qv15)) (.m 8003824000 _qv17)) (.m 10525441118 _qv19)) (.k 0) 1 253 (.b 0 45926743428894 1 6551773086934 2 3982218964640 3 6732691248960 (.b 4 7480768054400 5 3982218964640 6 7480768054400 7 7480768054400 (.b 8 374038402720 9 30834307580 10 49704879044640 11 61769863533600 (.b 12 30834307580000 13 506241868000 14 506241868000 15 20249674720 (.a 16 374038402720 (.a 17 2662936602854 .z)))))))⟩]
private theorem _qH3:checkChunk 89 22 _qL3=true:=by decide +kernel
private theorem _qc {sh:Nat} {cs:List QItem} (h:checkChunk sh 22 cs=true) (e:List ℚ) (i:Nat) (hi:i<cs.length) (he:e.length=22) (hb:AllQR e (getItem cs i).base):goalProp e (getItem cs i).goal:=proveChunk e sh 22 cs h i hi he hb
end ProximityPrize.SubmissionBinaryLower.QCert
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl ube BetaKernel.Table
theorem uCdq {x:ℕ->ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ}
 (addL372:12149*0+12146*0<=(2135)*(x 10/2)+(10011)*uDegree x+(-9997)*yDegree x+(2132)*(qDegree x-x 14)+(-9997)*qDegree x+(10005)*(x 4+x 5)+(2)*x 6+(9999)*(-64)+(10000)*1+(1136)*cash)
 (r0:14*0+13*0<=3*(x 10/2)+10*uDegree x+2*(qDegree x-x 14)-10*qDegree x+14*(x 4+x 5)-640*(1)+cash)
 (r1:yDegree x=1024)
 (r2:169*0+106*0<=53*(x 10/2)+53*uDegree x-106*yDegree x-10*(qDegree x-x 14)-53*qDegree x+ 63*(x 4+x 5)-212*x 6-3392+142*1)
 (r3:166*0+104*0<=52*(x 10/2)+52*uDegree x-104*yDegree x-10*(qDegree x-x 14)-52*qDegree x+ 92*(x 4+x 5)-208*x 6-3328+320*1+cash)
 (r4:46*0+33*0<=13*(x 10/2)+20*uDegree x-33*yDegree x-20*qDegree x+50*(x 4+x 5)-36*x 6+20*(-64)+2*cash) : FitsBare69 x z := by
 simp only[qDegree,uDegree,yDegree] at addL372 r0 r1 r2 r3 r4
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11;unfold terminalSmall.uhX at p12;unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14;unfold terminalSmall.uhi at p15;unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[directObjective,leadingObjective,uhL] at op1 op2 op3
 unfold sRow qDegree at s
 have mx0:=le_max_left (0:ℚ) (max (x 6) (x 23))
 have mx1:=(le_max_left (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 have mx2:=(le_max_right (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
 .linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.short41b,r1,r2]
 .linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.short41b,r1,r2]
 .linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,op3,r1,r2,addL372,r0,r3,r4,p12,p13,p16,odd,s,op1,op2,base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.shortK9,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73]
 .linarith only[base.hz,n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossFour73,r1,r2]
 .linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossFour68,r1,r2]
 .linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossFour73,r1,r2]
 .linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossFour73,r1,r2]
 .linarith only[base.hz,n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossFour73,r1,r2]
 .linarith only[n0,n1,n3,p9,p10,p14,p15,p17,gate.short41b,gate.crossFour68,r1,r2]
 .linarith only[n0,n1,n3,p9,p10,p14,p15,p17,gate.short41b,r1,r2]
 .linarith only[r2,n0,n1,p8,p9,p10,p11,p14,p15,p17,odd,mx1,gate.short63,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 .by_contra! hd; obtain ⟨d0,d1⟩:=hd; linarith only[base.hz,n0,n1,n3,p9,p10,p14,p15,p17,gate.crossPlus73,r1,r2,d0]
theorem uCdr {x:ℕ->ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ}
 (newL9x196:192*0+120*0<=(60)*(x 10/2)+(60)*uDegree x+(-29)*yDegree x+(-12)*(qDegree x-x 14)+(-58)*qDegree x+(72)*(x 4+x 5)+(-240)*x 6+(60)*(-4))
 (addL83:10881*0+6802*0<=(3399)*(x 10/2)+(3403)*uDegree x+(-2230)*yDegree x+(-680)*(qDegree x-x 14)+(-3397)*qDegree x+(8746)*(x 4+x 5)+(-9999)*x 6+(3398)*(-4))
 (r5:41*0+26*0<=13*(x 10/2)+13*uDegree x+15*yDegree x-2*(qDegree x-x 14)-13*qDegree x+28*(x 4+x 5)-50*x 6-52*(1))
 (r6:45*0+28*0<=14*(x 10/2)+14*uDegree x-15*yDegree x-3*(qDegree x-x 14)-13*qDegree x+17*(x 4+x 5)-56*x 6-56*(1))
 (r7:64<=yDegree x)
 (r8:76*0+47*0<=24*(x 10/2)+23*uDegree x-14*yDegree x-5*(qDegree x-x 14)-23*qDegree x+50*(x 4+x 5)-64*x 6+23*(-4)+2*((yDegree x)))
 (r9:99*0+62*0<=31*(x 10/2)+31*uDegree x-14*yDegree x-6*(qDegree x-x 14)-31*qDegree x+63*(x 4+x 5)-75*x 6+31*(-4))
 (r10:76*0+47*0<=24*(x 10/2)+23*uDegree x-14*yDegree x-5*(qDegree x-x 14)-23*qDegree x+50*(x 4+x 5)-64*x 6+23*(-4)+qDegree x/16)
 (r11:16*0+10*0<=5*(x 10/2)+5*uDegree x-6*yDegree x-(qDegree x-x 14)-5*qDegree x+14*(x 4+x 5)-2*x 6-20*(1)+cash)
 (r12:96*0+60*0<=30*(x 10/2)+30*uDegree x-13*yDegree x-6*(qDegree x-x 14)-30*qDegree x+62*(x 4+x 5)-73*x 6+30*(-4)) : FitsBare69 x z := by
 simp only[qDegree,uDegree,yDegree] at addL83 r5 r6 r7 r8 r9 r10 r11 r12 newL9x196
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11;unfold terminalSmall.uhX at p12;unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14;unfold terminalSmall.uhi at p15;unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[directObjective,leadingObjective,uhL] at op1 op2 op3
 unfold sRow qDegree at s
 have mx0:=le_max_left (0:ℚ) (max (x 6) (x 23))
 have mx1:=(le_max_left (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 have mx2:=(le_max_right (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
 .linarith only[r10,r12,n0,p8,p9,p10,p11,p14,p15,p17,base.hz,gate.cross3,gate.crossFour68]
 .linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.wr72,r5,r6,n3,p12,p13,p16,odd,s,op1,op2,op3,base.hz,base.short39,base.tight42,gate.short41b,gate.highPeak72,gate.short63,gate.shortK9,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,newL9x196,addL83,r7,r8,r9,r10,r11,r12]
 .exact QCert._qc QCert._qH0 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,x 12,z,0,0,0,0,0,0,0,0] 1 (by decide) rfl ⟨n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossEven73,r7,r8,trivial⟩
 .linarith only[addL83,r7,r12,n0,p8,p9,p10,p11,p14,p15,p17,gate.short41b,newL9x196,r5,r6,r8,r9,r10,r11,n1,n3,p12,p13,p16,odd,s,op1,op2,op3,base.hz,base.short39,base.tight42,gate.wr72,gate.highPeak72,gate.short63,gate.shortK9,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73]
 .exact QCert._qc QCert._qH0 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,x 12,z,0,0,0,0,0,0,0,0] 2 (by decide) rfl ⟨r6,r8,n0,n1,p8,p9,p10,p11,p14,p15,p17,odd,gate.crossPlus73,trivial⟩
 .linarith only[addL83,r12,n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossEven73x77]
 .exact QCert._qc QCert._qH0 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,x 12,z,0,0,0,0,0,0,0,0] 3 (by decide) rfl ⟨addL83,r12,n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.cross3,gate.crossEven73,trivial⟩
 .linarith only[r7,r12,n0,p8,p9,p10,p11,p14,p15,p17,gate.short41b,newL9x196]
 .linarith only[r10,r12,n0,n1,p9,p10,p14,p15,p17,base.hz,gate.short41b,gate.cross3]
 .linarith only[addL83,r6,n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.short41b]
 .linarith only[addL83,n0,n3,p8,p9,p10,p11,p14,p15,p17,mx0,base.hz,gate.short41b,gate.crossPlus73,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 .by_contra! hd; obtain ⟨d0,d1⟩:=hd; linarith only[n0,n1,n3,p9,p10,p14,p15,p17,gate.short41b,gate.crossPlus73,r6,r12,d0,p8,p11,p12,p13,p16,odd,s,op1,op2,op3,base.hz,base.short39,base.tight42,gate.wr72,gate.highPeak72,gate.short63,gate.shortK9,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,newL9x196,addL83,r5,r7,r8,r9,r10,r11,d1]
theorem uCds {x:ℕ->ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ}
 (addL118:8007*0+5006*0<=(2501)*(x 10/2)+(2505)*uDegree x+(1)*yDegree x+(-500)*(qDegree x-x 14)+(-2499)*qDegree x+(3002)*(x 4+x 5)+(-9999)*x 6+(2500)*(-8))
 (addL121:7976*0+5006*0<=(2501)*(x 10/2)+(2505)*uDegree x+(-2654)*yDegree x+(-469)*(qDegree x-x 14)+(-2499)*qDegree x+(6551)*(x 4+x 5)+(-9999)*x 6+(2500)*(-8))
 (addL449:196044*0+196041*0<=(35516)*(x 10/2)+(160525)*uDegree x+(2700)*yDegree x+(35513)*(qDegree x-x 14)+(-160510)*qDegree x+(1000005)*(x 4+x 5)+(-176028)*x 6+(160513)*(-8)+(33334)*cash)
 (r5:41*0+26*0<=13*(x 10/2)+13*uDegree x+15*yDegree x-2*(qDegree x-x 14)-13*qDegree x+28*(x 4+x 5)-50*x 6-52*(1))
 (r6:45*0+28*0<=14*(x 10/2)+14*uDegree x-15*yDegree x-3*(qDegree x-x 14)-13*qDegree x+17*(x 4+x 5)-56*x 6-56*(1))
 (r7:64<=yDegree x)
 (r8:76*0+47*0<=24*(x 10/2)+23*uDegree x-14*yDegree x-5*(qDegree x-x 14)-23*qDegree x+50*(x 4+x 5)-64*x 6+23*(-4)+2*((yDegree x)))
 (r9:99*0+62*0<=31*(x 10/2)+31*uDegree x-14*yDegree x-6*(qDegree x-x 14)-31*qDegree x+63*(x 4+x 5)-75*x 6+31*(-4))
 (r10:76*0+47*0<=24*(x 10/2)+23*uDegree x-14*yDegree x-5*(qDegree x-x 14)-23*qDegree x+50*(x 4+x 5)-64*x 6+23*(-4)+qDegree x/16)
 (r13:441*0+285*0<=135*(x 10/2)+150*uDegree x-75*yDegree x-21*(qDegree x-x 14)-150*qDegree x+276*(x 4+x 5)-350*x 6+150*(-4)+4*cash) : FitsBare69 x z := by
 simp only[qDegree,uDegree,yDegree] at addL118 addL121 addL449 r5 r6 r7 r8 r9 r10 r13
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11;unfold terminalSmall.uhX at p12;unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14;unfold terminalSmall.uhi at p15;unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[directObjective,leadingObjective,uhL] at op1 op2 op3
 unfold sRow qDegree at s
 have mx0:=le_max_left (0:ℚ) (max (x 6) (x 23))
 have mx1:=(le_max_left (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 have mx2:=(le_max_right (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
 .linarith only[r9,r10,n0,p8,p9,p10,p11,p14,p15,p17,odd,gate.short41b]
 .linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.wr72,r5,r6,n3,p12,p13,p16,odd,s,op1,op2,op3,base.hz,base.short39,base.tight42,gate.short41b,gate.highPeak72,gate.short63,gate.shortK9,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,addL118,addL121,addL449,r7,r8,r9,r10,r13]
 .exact QCert._qc QCert._qH0 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,x 12,z,0,0,0,0,0,0,0,0] 6 (by decide) rfl ⟨n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossEven73,r7,r8,trivial⟩
 .linarith only[addL118,r6,n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.short41b]
 .exact QCert._qc QCert._qH0 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,x 12,z,0,0,0,0,0,0,0,0] 7 (by decide) rfl ⟨r6,r8,n0,n1,p8,p9,p10,p11,p14,p15,p17,odd,gate.crossPlus73,trivial⟩
 .exact QCert._qc QCert._qH0 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,x 12,z,0,0,0,0,0,0,0,0] 8 (by decide) rfl ⟨addL118,addL121,r9,n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.crossEven73,trivial⟩
 .exact QCert._qc QCert._qH0 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,x 12,z,0,0,0,0,0,0,0,0] 9 (by decide) rfl ⟨n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossFour73,r9,trivial⟩
 .exact QCert._qc QCert._qH0 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,x 12,0,0,0,0,0,0,0,0,0] 10 (by decide) rfl ⟨addL118,addL121,r9,n0,p8,p9,p10,p11,p14,p15,p17,gate.short41b,trivial⟩
 .linarith only[r10,n0,n1,p9,p10,p14,p15,p17,odd,base.hz,gate.short41b,gate.cross3]
 .linarith only[addL118,addL121,r6,n0,n3,p9,p10,p14,p15,p17,gate.short41b]
 .linarith only[addL121,r10,n0,n3,p8,p9,p10,p11,p14,p15,p17,mx0,base.hz,gate.cross3,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 .by_contra! hd; obtain ⟨d0,d1⟩:=hd; linarith only[r10,n0,n1,p9,p10,p14,p15,p17,d0,d1,base.hz,gate.short41b,gate.cross3]
theorem uCdt {x:ℕ->ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ}
 (addL485:5441*0+5438*0<=(955)*(x 10/2)+(4483)*uDegree x+(-4574)*yDegree x+(952)*(qDegree x-x 14)+(-4469)*qDegree x+(10005)*(x 4+x 5)+(-6748)*x 6+(4471)*(-16)+(10000)*((yDegree x+44)/2)+(909)*cash)
 (r14:16*0+16*0<=3*(x 10/2)+13*uDegree x+3*(qDegree x-x 14)-13*qDegree x+58*(x 4+x 5)-208*(1)+2*cash)
 (r15:256<=yDegree x)
 (r16:83*0+52*0<=26*(x 10/2)+26*uDegree x-52*yDegree x-5*(qDegree x-x 14)-26*qDegree x+47*(x 4+x 5)-79*x 6+26*(-16)+57*(((yDegree x)+44)/2))
 (r17:182*0+114*0<=57*(x 10/2)+57*uDegree x-114*yDegree x-11*(qDegree x-x 14)-57*qDegree x+129*(x 4+x 5)-138*x 6+57*(-16)+99*((yDegree x+44)/2))
 (r18:62*0+40*0<=19*(x 10/2)+21*uDegree x-40*yDegree x-3*(qDegree x-x 14)-21*qDegree x+38*(x 4+x 5)-49*x 6+21*(-16)+46*((yDegree x+44)/2)+1*cash) : FitsBare69 x z := by
 simp only[qDegree,uDegree,yDegree] at addL485 r14 r15 r16 r17 r18
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11;unfold terminalSmall.uhX at p12;unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14;unfold terminalSmall.uhi at p15;unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[directObjective,leadingObjective,uhL] at op1 op2 op3
 unfold sRow qDegree at s
 have mx0:=le_max_left (0:ℚ) (max (x 6) (x 23))
 have mx1:=(le_max_left (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 have mx2:=(le_max_right (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
 .exact QCert._qc QCert._qH0 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,x 12,0,0,0,0,0,0,0,0,0] 11 (by decide) rfl ⟨n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.short41b,r15,r16,trivial⟩
 .exact QCert._qc QCert._qH0 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,x 12,0,0,0,0,0,0,0,0,0] 12 (by decide) rfl ⟨n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.short41b,r15,r16,trivial⟩
 .exact QCert._qc QCert._qH0 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,x 12,z,0,0,0,0,0,0,0,0] 13 (by decide) rfl ⟨n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.cross3,r15,r16,trivial⟩
 .exact QCert._qc QCert._qH0 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,x 12,z,0,0,0,0,0,0,0,0] 14 (by decide) rfl ⟨base.hz,n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.crossPlus73,r15,r16,trivial⟩
 .exact QCert._qc QCert._qH0 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,x 12,z,0,0,0,0,0,0,0,0] 15 (by decide) rfl ⟨base.hz,n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.crossFour73,r15,r16,trivial⟩
 .linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,op3,r15,r17,p12,p13,p16,odd,s,op1,op2,base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.shortK9,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73]
 .exact QCert._qc QCert._qH0 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,x 12,z,0,0,0,0,0,0,0,0] 17 (by decide) rfl ⟨base.hz,n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossFour73,r15,r17,trivial⟩
 .exact QCert._qc QCert._qH0 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,x 12,0,0,0,0,0,0,0,0,0] 18 (by decide) rfl ⟨n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.wr72,r15,r16,trivial⟩
 .exact QCert._qc QCert._qH0 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,0,z,0,0,0,0,0,0,0,0] 19 (by decide) rfl ⟨n0,n1,n3,p9,p10,p14,p15,p17,gate.short41b,gate.crossFour68,r15,r16,trivial⟩
 .exact QCert._qc QCert._qH0 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,x 12,0,0,0,0,0,0,0,0,0] 20 (by decide) rfl ⟨n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.short41b,r15,r17,trivial⟩
 .linarith only[r16,n0,n1,p8,p9,p10,p11,p14,p15,p17,mx1,base.hz,gate.cross22,gate.crossPlus73,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 .by_contra! hd; obtain ⟨d0,d1⟩:=hd; exact False.elim (QCert._qc QCert._qH0 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,0,z,0,0,0,0,0,0,0,0] 21 (by decide) rfl ⟨r15,r16,r17,n0,n1,p9,p10,p14,p15,p17,d1,gate.cross3,gate.crossEven73,trivial⟩)
theorem uCdu {x:ℕ->ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ}
 (addL183:7988*0+5005*0<=(2501)*(x 10/2)+(2504)*uDegree x+(-4999)*yDegree x+(-482)*(qDegree x-x 14)+(-2499)*qDegree x+(6332)*(x 4+x 5)+(-9999)*x 6+(2500)*(-32)+(7019)*(yDegree x/3))
 (addL192:7988*0+5005*0<=(2501)*(x 10/2)+(2504)*uDegree x+(-4999)*yDegree x+(-482)*(qDegree x-x 14)+(-2499)*qDegree x+(6551)*(x 4+x 5)+(-9999)*x 6+(2500)*(-32)+(7019)*(yDegree x/3))
 (r19:512<=yDegree x)
 (r20:67*0+42*0<=21*(x 10/2)+21*uDegree x-42*yDegree x-4*(qDegree x-x 14)-21*qDegree x+28*(x 4+x 5)-58*x 6+21*(-32)+48*((yDegree x)/3))
 (r21:265*0+166*0<=83*(x 10/2)+83*uDegree x-166*yDegree x-16*(qDegree x-x 14)-83*qDegree x+99*(x 4+x 5)-202*x 6+83*(-32)+233*(yDegree x/3))
 (r22:39*0+39*0<=7*(x 10/2)+32*uDegree x-29*yDegree x+7*(qDegree x-x 14)-32*qDegree x+52*(x 4+x 5)-52*x 6+32*(-32)+52*(yDegree x/3)+5*cash) : FitsBare69 x z := by
 simp only[qDegree,uDegree,yDegree] at addL183 addL192 r19 r20 r21 r22
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11;unfold terminalSmall.uhX at p12;unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14;unfold terminalSmall.uhi at p15;unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[directObjective,leadingObjective,uhL] at op1 op2 op3
 unfold sRow qDegree at s
 have mx0:=le_max_left (0:ℚ) (max (x 6) (x 23))
 have mx1:=(le_max_left (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 have mx2:=(le_max_right (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
 .exact QCert._qc QCert._qH0 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,x 12,0,0,0,0,0,0,0,0,0] 22 (by decide) rfl ⟨n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.short41b,r19,r20,trivial⟩
 .exact QCert._qc QCert._qH0 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,x 12,0,0,0,0,0,0,0,0,0] 23 (by decide) rfl ⟨addL192,r19,r20,n0,p8,p9,p10,p11,p14,p15,p17,gate.short63,trivial⟩
 .linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,op3,r19,r20,p12,p13,p16,odd,s,op1,op2,base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.shortK9,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73]
 .exact QCert._qc QCert._qH0 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,x 12,0,0,0,0,0,0,0,0,0] 25 (by decide) rfl ⟨addL192,r19,r20,n0,p8,p9,p10,p11,p14,p15,p17,gate.short63,trivial⟩
 .linarith only[addL183,r19,r20,n0,p8,p9,p10,p11,p14,p15,p17,gate.nqFour76,gate.cross22]
 .exact QCert._qc QCert._qH0 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,x 12,z,0,0,0,0,0,0,0,0] 26 (by decide) rfl ⟨n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossPlus73,r19,r20,trivial⟩
 .exact QCert._qc QCert._qH1 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,x 12,z,0,0,0,0,0,0,0,0] 0 (by decide) rfl ⟨n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossFour73,r19,r21,trivial⟩
 .linarith only[addL183,r19,r20,n0,p8,p9,p10,p11,p14,p15,p17,gate.short41b]
 .exact QCert._qc QCert._qH1 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,0,z,0,0,0,0,0,0,0,0] 1 (by decide) rfl ⟨base.hz,n0,n1,n3,p9,p10,p14,p15,p17,op3,r19,r20,trivial⟩
 .exact QCert._qc QCert._qH1 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,0,0,0,0,0,0,0,0,0,0] 2 (by decide) rfl ⟨n0,n1,n3,p9,p10,p14,p15,p17,gate.short41b,r19,r21,trivial⟩
 .linarith only[r20,n0,n1,p8,p9,p10,p11,p14,p15,p17,odd,mx1,gate.short63,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)),addL183,addL192,r19,r21,r22,n3,p12,p13,p16,s,op1,op2,op3,base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.shortK9,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73]
 .by_contra! hd; obtain ⟨d0,d1⟩:=hd; exact False.elim (QCert._qc QCert._qH1 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,0,z,0,0,0,0,0,0,0,0] 3 (by decide) rfl ⟨n0,n1,n3,p9,p10,p14,p15,p17,gate.wr72,gate.crossPlus73,r19,r20,d0,trivial⟩)
theorem uCdv {x:ℕ->ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ}
 (addL228:7978*0+5005*0<=(2501)*(x 10/2)+(2504)*uDegree x+(-4999)*yDegree x+(-472)*(qDegree x-x 14)+(-2499)*qDegree x+(6551)*(x 4+x 5)+(-9999)*x 6+(2500)*(-64)+(7029)*(yDegree x/4))
 (newL9x349:38*0+24*0<=(12)*(x 10/2)+(12)*uDegree x+(-24)*yDegree x+(-2)*(qDegree x-x 14)+(-12)*qDegree x+(14)*(x 4+x 5)+(-40)*x 6+(12)*(-64)+(33)*((yDegree x)/4))
 (addL556:12138*0+12137*0<=(2133)*(x 10/2)+(10004)*uDegree x+(-9999)*yDegree x+(2132)*(qDegree x-x 14)+(-9999)*qDegree x+(10002)*(x 4+x 5)+(-9999)*x 6+(10000)*(-64)+(10001)*(yDegree x/4)+(1135)*cash)
 (r23:16*0+16*0<=3*(x 10/2)+13*uDegree x+3*(qDegree x-x 14)-13*qDegree x+13*(x 4+x 5)-14*x 6-832*(1)+5*(yDegree x/4)+4*cash)
 (r24:2048<=yDegree x)
 (r25:51*0+32*0<=16*(x 10/2)+16*uDegree x-32*yDegree x-3*(qDegree x-x 14)-16*qDegree x+32*(x 4+x 5)-45*x 6+16*(-64)+38*((yDegree x)/4))
 (r26:1470*0+922*0<=461*(x 10/2)+461*uDegree x-922*yDegree x-87*(qDegree x-x 14)-461*qDegree x+1185*(x 4+x 5)-1207*x 6+461*(-64)+659*(yDegree x/4))
 (r27:78*0+53*0<=23*(x 10/2)+30*uDegree x-53*yDegree x-2*(qDegree x-x 14)-30*qDegree x+64*(x 4+x 5)-43*x 6+30*(-64)+77*(yDegree x/4)+1*cash) : FitsBare69 x z := by
 simp only[qDegree,uDegree,yDegree] at addL228 addL556 r23 r24 r25 r26 r27 newL9x349
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11;unfold terminalSmall.uhX at p12;unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14;unfold terminalSmall.uhi at p15;unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[directObjective,leadingObjective,uhL] at op1 op2 op3
 unfold sRow qDegree at s
 have mx0:=le_max_left (0:ℚ) (max (x 6) (x 23))
 have mx1:=(le_max_left (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 have mx2:=(le_max_right (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
 .linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.wr72,r24,r25,n1,p12,p13,p16,odd,s,op1,op2,op3,base.hz,base.short39,base.tight42,gate.short41b,gate.highPeak72,gate.short63,gate.shortK9,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73]
 .exact QCert._qc QCert._qH1 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,x 12,0,0,0,0,0,0,0,0,0] 5 (by decide) rfl ⟨addL228,r24,r25,n0,p8,p9,p10,p11,p14,p15,p17,base.short39,trivial⟩
 .linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,op3,r24,r25,p12,p13,p16,odd,s,op1,op2,base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.shortK9,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73]
 .linarith only[addL228,r24,r25,n0,p8,p9,p10,p11,p14,p15,p17,gate.short41b]
 .linarith only[base.hz,n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.crossPlus73,r24,r25,n3,p12,p13,p16,odd,s,op1,op2,op3,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.shortK9,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,addL228,newL9x349,addL556,r23,r26,r27]
 .linarith only[r24,r25,r26,n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossEven73x77]
 .exact QCert._qc QCert._qH1 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,x 12,z,0,0,0,0,0,0,0,0] 8 (by decide) rfl ⟨n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossFour73,r24,r25,r26,trivial⟩
 .linarith only[addL228,r24,n0,p8,p9,p10,p11,p14,p15,p17,gate.short41b,newL9x349]
 .exact QCert._qc QCert._qH1 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,0,z,0,0,0,0,0,0,0,0] 9 (by decide) rfl ⟨base.hz,n0,n1,n3,p9,p10,p14,p15,p17,gate.crossFour68,r24,r25,trivial⟩
 .exact QCert._qc QCert._qH1 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,0,0,0,0,0,0,0,0,0,0] 10 (by decide) rfl ⟨n0,n3,p9,p10,p14,p15,p17,base.short39,r24,r25,r26,trivial⟩
 .linarith only[r25,n0,n1,p8,p9,p10,p11,p14,p15,p17,odd,mx1,gate.short63,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)),addL228,newL9x349,addL556,r23,r24,r26,r27,n3,p12,p13,p16,s,op1,op2,op3,base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.shortK9,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73]
 .by_contra! hd; obtain ⟨d0,d1⟩:=hd; exact False.elim (QCert._qc QCert._qH1 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,0,z,0,0,0,0,0,0,0,0] 11 (by decide) rfl ⟨r24,r25,r26,n0,n3,p9,p10,p14,p15,p17,d1,gate.cross3,gate.crossEven73,trivial⟩)
theorem uCdw {x:ℕ->ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ}
 (r28:2048<=yDegree x)
 (r29:51*0+32*0<=16*(x 10/2)+16*uDegree x-32*yDegree x-3*(qDegree x-x 14)-16*qDegree x+40*(x 4+x 5)-64*x 6+16*(-128)+15*(1))
 (r30:41*0+26*0<=13*(x 10/2)+13*uDegree x-26*yDegree x-2*(qDegree x-x 14)-13*qDegree x+15*(x 4+x 5)-31*x 6+13*(-128)+37*(1))
 (r31:22322*0+14000*0<=7000*(x 10/2)+7000*uDegree x-14000*yDegree x-1322*(qDegree x-x 14)-7000*qDegree x+12008*(x 4+x 5)-17061*x 6+7000*(-128)+19678*(1))
 (r32:46*0+33*0<=13*(x 10/2)+20*uDegree x-33*yDegree x-20*qDegree x+50*(x 4+x 5)-36*x 6+20*(-128)+2*cash) : FitsBare69 x z := by
 simp only[qDegree,uDegree,yDegree] at r28 r29 r30 r31 r32
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11;unfold terminalSmall.uhX at p12;unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14;unfold terminalSmall.uhi at p15;unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[directObjective,leadingObjective,uhL] at op1 op2 op3
 unfold sRow qDegree at s
 have mx0:=le_max_left (0:ℚ) (max (x 6) (x 23))
 have mx1:=(le_max_left (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 have mx2:=(le_max_right (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
 .exact QCert._qc QCert._qH1 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,x 12,0,0,0,0,0,0,0,0,0] 12 (by decide) rfl ⟨n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.short41b,r28,r31,trivial⟩
 .exact QCert._qc QCert._qH1 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,x 12,0,0,0,0,0,0,0,0,0] 13 (by decide) rfl ⟨n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.wr72,r28,r29,trivial⟩
 .exact QCert._qc QCert._qH1 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,x 12,z,0,0,0,0,0,0,0,0] 14 (by decide) rfl ⟨r31,n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,odd,gate.cross3,trivial⟩
 .linarith only[n0,p8,p9,p10,p11,p14,p15,p17,gate.short41b,r28,r29,r30,n1,n3,p12,p13,p16,odd,s,op1,op2,op3,base.hz,base.short39,base.tight42,gate.wr72,gate.highPeak72,gate.short63,gate.shortK9,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,r31,r32]
 .linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,op3,r28,r29,r31,n3,p12,p13,p16,odd,s,op1,op2,base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.shortK9,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73]
 .exact QCert._qc QCert._qH1 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,x 12,z,0,0,0,0,0,0,0,0] 17 (by decide) rfl ⟨n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossFour73,r28,r31,trivial⟩
 .exact QCert._qc QCert._qH1 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,x 12,z,0,0,0,0,0,0,0,0] 18 (by decide) rfl ⟨n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,op3,r28,r31,trivial⟩
 .exact QCert._qc QCert._qH1 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,x 12,0,0,0,0,0,0,0,0,0] 19 (by decide) rfl ⟨n0,p8,p9,p10,p11,p14,p15,p17,gate.short41b,r28,r29,r31,trivial⟩
 .exact QCert._qc QCert._qH1 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,0,z,0,0,0,0,0,0,0,0] 20 (by decide) rfl ⟨r28,r29,r31,n0,n1,p9,p10,p14,p15,p17,gate.short41b,gate.crossFour73,trivial⟩
 .exact QCert._qc QCert._qH1 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,0,z,0,0,0,0,0,0,0,0] 21 (by decide) rfl ⟨r31,n0,n1,p9,p10,p14,p15,p17,odd,base.hz,gate.crossEven73,gate.crossPlus73,trivial⟩
 .linarith only[r29,r31,n0,p8,p9,p10,p11,p14,p15,p17,odd,mx1,gate.highPeak72,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 .by_contra! hd; obtain ⟨d0,d1⟩:=hd; exact False.elim (QCert._qc QCert._qH1 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,x 12,z,0,0,0,0,0,0,0,0] 22 (by decide) rfl ⟨r31,n0,n1,p8,p9,p10,p11,p14,p15,p17,odd,s,d1,gate.crossPlus73,trivial⟩)
theorem uCdx {x:ℕ->ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ}
 (addL299:7948*0+5006*0<=(2501)*(x 10/2)+(2505)*uDegree x+(-4999)*yDegree x+(-441)*(qDegree x-x 14)+(-2499)*qDegree x+(2943)*(x 4+x 5)+(-9999)*x 6+(2500)*(-16))
 (addL302:7948*0+5006*0<=(2501)*(x 10/2)+(2505)*uDegree x+(-4999)*yDegree x+(-441)*(qDegree x-x 14)+(-2500)*qDegree x+(6551)*(x 4+x 5)+(-9999)*x 6+(2500)*(-16))
 (r33:22*0+14*0<=7*(x 10/2)+7*uDegree x-7*yDegree x-(qDegree x-x 14)-7*qDegree x+8*(x 4+x 5)-28*x 6-112*(1))
 (r34:22*0+14*0<=7*(x 10/2)+7*uDegree x-6*yDegree x-(qDegree x-x 14)-7*qDegree x+8*(x 4+x 5)-28*x 6-112*(1))
 (r35:4096<=yDegree x)
 (r36:35*0+22*0<=11*(x 10/2)+11*uDegree x-19*yDegree x-2*(qDegree x-x 14)-11*qDegree x+25*(x 4+x 5)-30*x 6+11*(-16))
 (r37:35*0+22*0<=11*(x 10/2)+11*uDegree x-22*yDegree x-2*(qDegree x-x 14)-11*qDegree x+23*(x 4+x 5)-28*x 6+11*(-16))
 (r38:484*0+304*0<=152*(x 10/2)+152*uDegree x-304*yDegree x-28*(qDegree x-x 14)-152*qDegree x+390*(x 4+x 5)-368*x 6+152*(-16))
 (r39:46*0+33*0<=13*(x 10/2)+20*uDegree x-33*yDegree x-20*qDegree x+50*(x 4+x 5)-36*x 6+20*(-16)+2*cash) : FitsBare69 x z := by
 simp only[qDegree,uDegree,yDegree] at addL299 addL302 r33 r34 r35 r36 r37 r38 r39
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11;unfold terminalSmall.uhX at p12;unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14;unfold terminalSmall.uhi at p15;unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[directObjective,leadingObjective,uhL] at op1 op2 op3
 unfold sRow qDegree at s
 have mx0:=le_max_left (0:ℚ) (max (x 6) (x 23))
 have mx1:=(le_max_left (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 have mx2:=(le_max_right (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
 .linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.short41b,r35,r37,n1,p12,p13,p16,odd,s,op1,op2,op3,base.hz,base.short39,base.tight42,gate.wr72,gate.highPeak72,gate.short63,gate.shortK9,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,addL299,addL302,r33,r34,r36,r38,r39]
 .exact QCert._qc QCert._qH1 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,x 12,0,0,0,0,0,0,0,0,0] 24 (by decide) rfl ⟨n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.wr72,r33,r35,trivial⟩
 .exact QCert._qc QCert._qH1 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,x 12,z,0,0,0,0,0,0,0,0] 25 (by decide) rfl ⟨n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossEven73,r33,r35,r36,trivial⟩
 .linarith only[n0,p8,p9,p10,p11,p14,p15,p17,gate.wr72,r33,r35,r37,n1,n3,p12,p13,p16,odd,s,op1,op2,op3,base.hz,base.short39,base.tight42,gate.short41b,gate.highPeak72,gate.short63,gate.shortK9,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73]
 .linarith only[addL299,addL302,r35,n0,p8,p9,p10,p11,p14,p15,p17,gate.nqFour76,gate.crossEven73x77]
 .exact QCert._qc QCert._qH2 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,x 12,z,0,0,0,0,0,0,0,0] 0 (by decide) rfl ⟨n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossPlus73,r35,r36,trivial⟩
 .exact QCert._qc QCert._qH2 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,x 12,z,0,0,0,0,0,0,0,0] 1 (by decide) rfl ⟨n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossEven73,r33,r35,r36,trivial⟩
 .exact QCert._qc QCert._qH2 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,x 12,0,0,0,0,0,0,0,0,0] 2 (by decide) rfl ⟨addL299,r35,n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.short41b,trivial⟩
 .exact QCert._qc QCert._qH2 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,0,z,0,0,0,0,0,0,0,0] 3 (by decide) rfl ⟨n0,n1,n3,p9,p10,p14,p15,p17,gate.short41b,gate.crossFour68,r35,r36,trivial⟩
 .exact QCert._qc QCert._qH2 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,0,z,0,0,0,0,0,0,0,0] 4 (by decide) rfl ⟨base.hz,n0,n3,p9,p10,p14,p15,p17,gate.cross13,r33,r35,r38,trivial⟩
 .linarith only[addL302,r35,n0,n1,p8,p9,p10,p11,p14,p15,p17,mx1,gate.wr72,(le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)))]
 .by_contra! hd; obtain ⟨d0,d1⟩:=hd; exact False.elim (QCert._qc QCert._qH2 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,0,z,0,0,0,0,0,0,0,0] 5 (by decide) rfl ⟨base.hz,n0,n1,p9,p10,p14,p15,p17,gate.cross15,r33,r35,r38,d0,trivial⟩)
theorem uCdy {x:ℕ->ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ}
 (newL9x463:144*0+90*0<=(45)*(x 10/2)+(45)*uDegree x+(-36)*yDegree x+(-9)*(qDegree x-x 14)+(-45)*qDegree x+(119)*(x 4+x 5)+(-125)*x 6+(45)*(-2))
 (r40:32<=yDegree x)
 (r41:0<=7*(x 10/2)+8*uDegree x-4*yDegree x-2*(qDegree x-x 14)-7*qDegree x+20*(x 4+x 5)-1*x 5-19*x 6-14)
 (r42:64*0+40*0<=20*(x 10/2)+20*uDegree x+(-9)*yDegree x+(-4)*(qDegree x-x 14)+(-20)*qDegree x+41*(x 4+x 5)+(-63)*x 6-40)
 (h2:0<=39*(x 10/2)+39*uDegree x-77*yDegree x-7*(qDegree x-x 14)-36*qDegree x+100*(x 4+x 5)-100*x 6-78+65*x 5) : FitsBare69 x z := by
 simp only[qDegree,uDegree,yDegree] at r40 r41 r42 h2 newL9x463
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11;unfold terminalSmall.uhX at p12;unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14;unfold terminalSmall.uhi at p15;unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[directObjective,leadingObjective,uhL] at op1 op2 op3
 unfold sRow qDegree at s
 have mx0:=le_max_left (0:ℚ) (max (x 6) (x 23))
 have mx1:=(le_max_left (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 have mx2:=(le_max_right (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
 .exact QCert._qc QCert._qH2 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,x 12,0,0,0,0,0,0,0,0,0] 6 (by decide) rfl ⟨n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.short41b,r42,trivial⟩
 .exact QCert._qc QCert._qH2 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,x 12,0,0,0,0,0,0,0,0,0] 7 (by decide) rfl ⟨n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.short41b,r42,trivial⟩
 .exact QCert._qc QCert._qH2 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,x 12,z,0,0,0,0,0,0,0,0] 8 (by decide) rfl ⟨n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,op3,r42,trivial⟩
 .exact QCert._qc QCert._qH2 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,x 12,z,0,0,0,0,0,0,0,0] 9 (by decide) rfl ⟨base.hz,n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossPlus73,r42,trivial⟩
 .exact QCert._qc QCert._qH2 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,x 12,z,0,0,0,0,0,0,0,0] 10 (by decide) rfl ⟨base.hz,n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.crossFour68,r42,trivial⟩
 .exact QCert._qc QCert._qH2 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,x 12,z,0,0,0,0,0,0,0,0] 11 (by decide) rfl ⟨r42,n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.cross3,trivial⟩
 .exact QCert._qc QCert._qH2 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,x 12,z,0,0,0,0,0,0,0,0] 12 (by decide) rfl ⟨n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossFour68,r40,r41,r42,trivial⟩
 .exact QCert._qc QCert._qH2 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,x 12,z,0,0,0,0,0,0,0,0] 13 (by decide) rfl ⟨base.hz,n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossFour68,r42,trivial⟩
 .exact QCert._qc QCert._qH2 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,x 12,z,0,0,0,0,0,0,0,0] 14 (by decide) rfl ⟨n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.short41b,gate.crossFour68,r41,r42,trivial⟩
 .linarith only[r42,h2,n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.short41b]
 .linarith only[r42,n0,n1,p8,p9,p10,p11,p14,p15,p17,mx1,gate.wr72,(le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))),newL9x463]
 .by_contra! hd; obtain ⟨d0,d1⟩:=hd; linarith only[r42,h2,n0,n3,p9,p10,p14,p15,p17,d0,d1,gate.cross22,gate.crossPlus73,gate.cross3,gate.crossEven73,gate.crossFour73]
theorem uCeK {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du<=db)
 {cash:ℚ} (cover:cash<=back)
 (addL372:12149*db+12146*(2*dt+du)<=(2135)*(x 10/2)+(10011)*uDegree x+(-9997)*yDegree x+(2132)*(qDegree x-x 14)+(-9997)*qDegree x+(10005)*(x 4+x 5)+(2)*x 6+(9999)*(-64)+(10000)*1+(1136)*cash)
 (r0:14*db+13*(2*dt+du)<=3*(x 10/2)+10*uDegree x+2*(qDegree x-x 14)-10*qDegree x+14*(x 4+x 5)-640*(1)+cash)
 (r1:yDegree x=1024)
 (r2:169*db+106*(2*dt+du)<=53*(x 10/2)+53*uDegree x-106*yDegree x-10*(qDegree x-x 14)-53*qDegree x+ 63*(x 4+x 5)-212*x 6-3392+142*1)
 (r3:166*db+104*(2*dt+du)<=52*(x 10/2)+52*uDegree x-104*yDegree x-10*(qDegree x-x 14)-52*qDegree x+ 92*(x 4+x 5)-208*x 6-3328+320*1+cash)
 (r4:46*db+33*(2*dt+du)<=13*(x 10/2)+20*uDegree x-33*yDegree x-20*qDegree x+50*(x 4+x 5)-36*x 6+20*(-64)+2*cash) : Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at addL372 r0 r1 r2 r3 r4
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11;unfold terminalSmall.uhX at p12;unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14;unfold terminalSmall.uhi at p15;unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[directObjective,leadingObjective,uhL] at op1 op2 op3
 unfold sRow qDegree at s
 refine ⟨relaxSpan77 mv.tn ?_,?_,?_,?_⟩
 .linarith only[base.hz,n0,n1,n3,p8,p10,p11,p14,p15,p17,gate.crossFour68,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,r1,r2]
 .linarith only[base.hz,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossFour68,mv.dn,mv.tn,mv.un,r1,r2]
 .intro dn tn un inz; apply or_iff_not_imp_left.mpr; intro d0; push Not at d0; refine ⟨?_,?_,?_⟩
  .linarith only[base.hz,n0,p8,p9,p10,p11,p14,p15,p17,gate.wr72,fit.den,mv.dn,mv.tn,mv.un,r1,r2]
  .have price_nonneg : 0 <= unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
   have unit_r : -2850191360+10240*(x 1)+3328*back-183040*(x 4)-129184*(x 5)-26050*(x 6) <= unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_right _ _
   linarith only[price_nonneg,unit_r,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.crossFour73,gate.crossEven73,base.short39,base.tight42,fit.volume,fit.range,fit.den,fit.low,fit.high,mv.floor71,mv.roof.low,mv.roof.ldet,mv.roof.lphi,mv.roof.ldeg,mv.roof.lbs,mv.roof.lk,mv.roof.lq,n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,mv.dn,mv.tn,mv.un,mv.bn,cover,r1,r3,d0,bound,addL372,r0,r2,r4,p12,p13,p16,odd,s,op1,op2,op3,base.hz,gate.shortK9,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,fit.area,fit.size,fit.gap,fit.width,fit.spread,mv.sn,mv.si,mv.ht,mv.ha,mv.hb,mv.hm]
  .have price_nonneg : 0 <= unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
   have unit_r : -2850191360+10240*(x 1)+3328*back-183040*(x 4)-129184*(x 5)-26050*(x 6) <= unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_right _ _
   linarith only[price_nonneg,unit_r,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.crossFour73,gate.crossEven73,base.short39,base.tight42,fit.volume,fit.range,fit.den,fit.low,fit.high,mv.floor71,mv.roof.low,mv.roof.ldet,mv.roof.lphi,mv.roof.ldeg,mv.roof.lbs,mv.roof.lk,mv.roof.lq,cover,addL372,r1,r2,n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,dn,tn,un]
 .intro j l g jn jt jm ln lm gn gm target
  try simp only[add_zero] at target ⊢
  constructor
  .by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11⟩:=h
   have price_nonneg : 0 <= work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j := le_max_left _ _
   have work_r : -3226945040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j <= work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j := work76_right _ _ _ _ _ _ _ _ _ _
   linarith only[cover,addL372,r1,r2,n3,p14,p15,p17,jn,jm,ln,lm,gm,target,d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,work_r,price_nonneg,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.crossFour73,gate.crossEven73,base.short39,base.tight42,fit.volume,fit.range,fit.den,fit.low,fit.high,mv.dn,mv.tn,mv.un,mv.sn,mv.si,mv.ht,mv.ha,mv.hb,mv.hm,mv.bn,mv.floor71,mv.roof.low,mv.roof.ldet,mv.roof.lphi,mv.roof.ldeg,mv.roof.lbs,mv.roof.lk,mv.roof.lq,d1,price_nonneg,gate.short41b,mv.tn,mv.sn,mv.ha,mv.hb,mv.roof.low,mv.roof.lk]
  .have price_nonneg : 0 <= work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j := le_max_left _ _
   have work_r : -3226945040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j <= work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j := work76_right _ _ _ _ _ _ _ _ _ _
   linarith only[price_nonneg,base.hz,n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,fit.spread,mv.dn,mv.tn,mv.un,mv.sn,mv.hm,cover,r0,r1,r2,lm,gn,target]
theorem uCeL {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du<=db)
 {cash:ℚ} (cover:cash<=back)
 (addL411:11601*db+7816*(2*dt+du)<=(3404)*(x 10/2)+(4412)*uDegree x+(-2458)*yDegree x+(-381)*(qDegree x-x 14)+(-4397)*qDegree x+(10005)*(x 4+x 5)+(-9382)*x 6+(4400)*(-4)+1000*(cash+2*(2*dt+du)))
 (addL83:10881*db+6802*(2*dt+du)<=(3399)*(x 10/2)+(3403)*uDegree x+(-2230)*yDegree x+(-680)*(qDegree x-x 14)+(-3397)*qDegree x+(8746)*(x 4+x 5)+(-9999)*x 6+(3398)*(-4))
 (r5:41*db+26*(2*dt+du)<=13*(x 10/2)+13*uDegree x+15*yDegree x-2*(qDegree x-x 14)-13*qDegree x+28*(x 4+x 5)-50*x 6-52*(1))
 (r6:45*db+28*(2*dt+du)<=14*(x 10/2)+14*uDegree x-15*yDegree x-3*(qDegree x-x 14)-13*qDegree x+17*(x 4+x 5)-56*x 6-56*(1))
 (r7:64<=yDegree x)
 (r8:76*db+47*(2*dt+du)<=24*(x 10/2)+23*uDegree x-14*yDegree x-5*(qDegree x-x 14)-23*qDegree x+50*(x 4+x 5)-64*x 6+23*(-4)+2*((yDegree x)))
 (r9:99*db+62*(2*dt+du)<=31*(x 10/2)+31*uDegree x-14*yDegree x-6*(qDegree x-x 14)-31*qDegree x+63*(x 4+x 5)-75*x 6+31*(-4))
 (r10:76*db+47*(2*dt+du)<=24*(x 10/2)+23*uDegree x-14*yDegree x-5*(qDegree x-x 14)-23*qDegree x+50*(x 4+x 5)-64*x 6+23*(-4)+qDegree x/16)
 (r11:16*db+10*(2*dt+du)<=5*(x 10/2)+5*uDegree x-6*yDegree x-(qDegree x-x 14)-5*qDegree x+14*(x 4+x 5)-2*x 6-20*(1)+cash)
 (r12:96*db+60*(2*dt+du)<=30*(x 10/2)+30*uDegree x-13*yDegree x-6*(qDegree x-x 14)-30*qDegree x+62*(x 4+x 5)-73*x 6+30*(-4))
 (l76:1272*db+883*(2*dt+du)<=(363)*(x 10/2)+(520)*uDegree x+(-263)*yDegree x+(-26)*(qDegree x-x 14)+(-514)*qDegree x+(1002)*(x 4+x 5)+(-999)*x 6+(515)*(-4)+(22)*(cash+2*(2*dt+du))) : Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at addL411 addL83 r5 r6 r7 r8 r9 r10 r11 r12 l76
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11;unfold terminalSmall.uhX at p12;unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14;unfold terminalSmall.uhi at p15;unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[directObjective,leadingObjective,uhL] at op1 op2 op3
 unfold sRow qDegree at s
 refine ⟨relaxSpan77 mv.tn ?_,?_,?_,?_⟩
 .linarith only[n0,n1,n3,p8,p10,p11,p14,p15,p17,s,base.short39,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,r12,p9,p12,p13,p16,odd,op1,op2,op3,base.hz,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.shortK9,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73]
 .exact QCert._qc QCert._qH2 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,x 12,0,dt,du,db,0,0,0,0,0] 17 (by decide) rfl ⟨n1,n3,p8,p9,p10,p11,p14,p15,p17,s,base.short39,mv.dn,mv.tn,mv.un,r12,trivial⟩
 .intro dn tn un inz; apply or_iff_not_imp_left.mpr; intro d0; push Not at d0; refine ⟨?_,?_,?_⟩
  .have price_nonneg : 0 <= unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
   have unit_r : -2850191360+10240*(x 1)+3328*back-183040*(x 4)-129184*(x 5)-26050*(x 6) <= unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_right _ _
   linarith only[price_nonneg,unit_r,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.crossFour73,gate.crossEven73,base.short39,base.tight42,fit.volume,fit.range,fit.den,fit.low,fit.high,mv.floor71,mv.roof.low,mv.roof.ldet,mv.roof.lphi,mv.roof.ldeg,mv.roof.lbs,mv.roof.lk,mv.roof.lq,n0,n1,p8,p9,p10,p11,p14,p15,p17,mv.dn,mv.tn,mv.un,mv.bn,r7,r8,d0]
  .have price_nonneg : 0 <= unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
   have unit_r : -2850191360+10240*(x 1)+3328*back-183040*(x 4)-129184*(x 5)-26050*(x 6) <= unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_right _ _
   linarith only[price_nonneg,unit_r,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.crossFour73,gate.crossEven73,base.short39,base.tight42,fit.volume,fit.range,fit.den,fit.low,fit.high,mv.floor71,mv.roof.low,mv.roof.ldet,mv.roof.lphi,mv.roof.ldeg,mv.roof.lbs,mv.roof.lk,mv.roof.lq,cover,addL411,addL83,r7,r12,n0,n1,p8,p9,p10,p11,p14,p15,p17,dn,tn,un]
  .have price_nonneg : 0 <= unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
   have unit_r : -2850191360+10240*(x 1)+3328*back-183040*(x 4)-129184*(x 5)-26050*(x 6) <= unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_right _ _
   linarith only[price_nonneg,unit_r,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.crossFour73,gate.crossEven73,base.short39,base.tight42,fit.volume,fit.range,fit.den,fit.low,fit.high,mv.floor71,mv.roof.low,mv.roof.ldet,mv.roof.lphi,mv.roof.ldeg,mv.roof.lbs,mv.roof.lk,mv.roof.lq,cover,addL411,addL83,r7,r12,n0,n1,p8,p9,p10,p11,p14,p15,p17,dn,tn,un]
 .intro j l g jn jt jm ln lm gn gm target
  try simp only[add_zero] at target ⊢
  constructor
  .by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11⟩:=h
   have price_nonneg : 0 <= work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j := le_max_left _ _
   have work_r : -3226945040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j <= work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j := work76_right _ _ _ _ _ _ _ _ _ _
   linarith only[price_nonneg,bound,cover,addL83,r7,n0,p8,p9,p10,p14,p15,p17,jn,ln,gm,target,d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,work_r,price_nonneg,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.crossFour73,gate.crossEven73,base.short39,base.tight42,fit.volume,fit.range,fit.den,fit.low,fit.high,mv.dn,mv.tn,mv.un,mv.sn,mv.si,mv.ht,mv.ha,mv.hb,mv.hm,mv.bn,mv.floor71,mv.roof.low,mv.roof.ldet,mv.roof.lphi,mv.roof.ldeg,mv.roof.lbs,mv.roof.lk,mv.roof.lq,d1,d5,gate.wr72,mv.dn,mv.roof.ldet,mv.roof.lk,l76]
  .exact QCert._qc QCert._qH2 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,0,0,dt,du,db,ix,sl,j,back,l] 18 (by decide) rfl ⟨r12,n3,p14,p15,p17,jn,ln,lm,fit.range,fit.volume,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.floor71,mv.roof.low,mv.roof.lk,trivial⟩
theorem uCeM {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du<=db)
 {cash:ℚ} (cover:cash<=back)
 (newL9x598:69*db+45*(2*dt+du)<=(21)*(x 10/2)+(24)*uDegree x+(-14)*yDegree x+(-3)*(qDegree x-x 14)+(-24)*qDegree x+(24)*(x 4+x 5)+(-49)*x 6+(24)*(-8)+(1)*(cash+2*(2*dt+du)))
 (addL118:8007*db+5006*(2*dt+du)<=(2501)*(x 10/2)+(2505)*uDegree x+(1)*yDegree x+(-500)*(qDegree x-x 14)+(-2499)*qDegree x+(3002)*(x 4+x 5)+(-9999)*x 6+(2500)*(-8))
 (addL121:7976*db+5006*(2*dt+du)<=(2501)*(x 10/2)+(2505)*uDegree x+(-2654)*yDegree x+(-469)*(qDegree x-x 14)+(-2499)*qDegree x+(6551)*(x 4+x 5)+(-9999)*x 6+(2500)*(-8))
 (addL449:196044*db+196041*(2*dt+du)<=(35516)*(x 10/2)+(160525)*uDegree x+(2700)*yDegree x+(35513)*(qDegree x-x 14)+(-160510)*qDegree x+(1000005)*(x 4+x 5)+(-176028)*x 6+(160513)*(-8)+(33334)*cash)
 (r5:41*db+26*(2*dt+du)<=13*(x 10/2)+13*uDegree x+15*yDegree x-2*(qDegree x-x 14)-13*qDegree x+28*(x 4+x 5)-50*x 6-52*(1))
 (r6:45*db+28*(2*dt+du)<=14*(x 10/2)+14*uDegree x-15*yDegree x-3*(qDegree x-x 14)-13*qDegree x+17*(x 4+x 5)-56*x 6-56*(1))
 (r7:64<=yDegree x)
 (r8:76*db+47*(2*dt+du)<=24*(x 10/2)+23*uDegree x-14*yDegree x-5*(qDegree x-x 14)-23*qDegree x+50*(x 4+x 5)-64*x 6+23*(-4)+2*((yDegree x)))
 (r9:99*db+62*(2*dt+du)<=31*(x 10/2)+31*uDegree x-14*yDegree x-6*(qDegree x-x 14)-31*qDegree x+63*(x 4+x 5)-75*x 6+31*(-4))
 (r10:76*db+47*(2*dt+du)<=24*(x 10/2)+23*uDegree x-14*yDegree x-5*(qDegree x-x 14)-23*qDegree x+50*(x 4+x 5)-64*x 6+23*(-4)+qDegree x/16)
 (r13:441*db+285*(2*dt+du)<=135*(x 10/2)+150*uDegree x-75*yDegree x-21*(qDegree x-x 14)-150*qDegree x+276*(x 4+x 5)-350*x 6+150*(-4)+4*cash)
 (m76:116577*db+77514*(2*dt+du)<=(34946)*(x 10/2)+(42568)*uDegree x+(-23215)*yDegree x+(-4117)*(qDegree x-x 14)+(-42562)*qDegree x+(100002)*(x 4+x 5)+(-25000)*x 5+(-95795)*x 6+(42563)*(-8)+(521)*(cash+2*(2*dt+du))) : Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at addL118 addL121 addL449 r5 r6 r7 r8 r9 r10 r13 m76 newL9x598
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11;unfold terminalSmall.uhX at p12;unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14;unfold terminalSmall.uhi at p15;unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[directObjective,leadingObjective,uhL] at op1 op2 op3
 unfold sRow qDegree at s
 refine ⟨relaxSpan77 mv.tn ?_,?_,?_,?_⟩
 .exact QCert._qc QCert._qH2 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,x 12,z,dt,du,db,ix,sl,0,0,0] 19 (by decide) rfl ⟨base.hz,n0,n1,p8,p10,p11,p14,p15,p17,gate.crossPlus73,fit.den,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,r9,trivial⟩
 .exact QCert._qc QCert._qH2 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,x 12,z,dt,du,db,0,0,0,0,0] 20 (by decide) rfl ⟨base.hz,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossPlus73,mv.dn,mv.tn,mv.un,r9,trivial⟩
 .intro dn tn un inz; apply or_iff_not_imp_left.mpr; intro d0; push Not at d0; refine ⟨?_,?_,?_⟩
  .have price_nonneg : 0 <= unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
   have unit_r : -2850191360+10240*(x 1)+3328*back-183040*(x 4)-129184*(x 5)-26050*(x 6) <= unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_right _ _
   linarith only[price_nonneg,unit_r,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.crossFour73,gate.crossEven73,base.short39,base.tight42,fit.volume,fit.range,fit.den,fit.low,fit.high,mv.floor71,mv.roof.low,mv.roof.ldet,mv.roof.lphi,mv.roof.ldeg,mv.roof.lbs,mv.roof.lk,mv.roof.lq,n0,n1,p8,p9,p10,p11,p14,p15,p17,base.short39,mv.dn,mv.tn,mv.un,cover,r7,r13,d0]
  .have price_nonneg : 0 <= unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
   have unit_r : -2850191360+10240*(x 1)+3328*back-183040*(x 4)-129184*(x 5)-26050*(x 6) <= unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_right _ _
   linarith only[price_nonneg,unit_r,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.crossFour73,gate.crossEven73,base.short39,base.tight42,fit.volume,fit.range,fit.den,fit.low,fit.high,mv.floor71,mv.roof.low,mv.roof.ldet,mv.roof.lphi,mv.roof.ldeg,mv.roof.lbs,mv.roof.lk,mv.roof.lq,base.hz,n0,n1,p8,p9,p10,p11,p14,p15,p17,fit.den,mv.dn,mv.tn,mv.un,mv.bn,cover,r7,r13,d0]
  .have price_nonneg : 0 <= unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
   have unit_r : -2850191360+10240*(x 1)+3328*back-183040*(x 4)-129184*(x 5)-26050*(x 6) <= unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_right _ _
   linarith only[cover,addL118,addL449,r13,m76,n0,p8,p9,p10,p11,p14,p15,p17,dn,tn,un,price_nonneg,unit_r,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.crossFour73,gate.crossEven73,base.short39,base.tight42,fit.volume,fit.range,fit.den,fit.low,fit.high,mv.floor71,mv.roof.low,mv.roof.ldet,mv.roof.lphi,mv.roof.ldeg,mv.roof.lbs,mv.roof.lk,mv.roof.lq,mv.bn]
 .intro j l g jn jt jm ln lm gn gm target
  try simp only[add_zero] at target ⊢
  constructor
  .by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11⟩:=h
   have price_nonneg : 0 <= work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j := le_max_left _ _
   have work_r : -3226945040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j <= work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j := work76_right _ _ _ _ _ _ _ _ _ _
   rcases uAAX base.row with cc|⟨cc,pp,bb⟩
   .linarith only[cc,bound,cover,addL118,addL449,m76,n0,p8,p9,p10,p14,p15,p17,jn,ln,gm,target,d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,work_r,price_nonneg,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.crossFour73,gate.crossEven73,base.short39,base.tight42,fit.volume,fit.range,fit.den,fit.low,fit.high,mv.dn,mv.tn,mv.un,mv.sn,mv.si,mv.ht,mv.ha,mv.hb,mv.hm,mv.bn,mv.floor71,mv.roof.low,mv.roof.ldet,mv.roof.lphi,mv.roof.ldeg,mv.roof.lbs,mv.roof.lk,mv.roof.lq,d5,price_nonneg,mv.dn,mv.roof.ldet,mv.roof.lbs,(show (-3226945040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j)<=work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j from work76_right _ _ _ _ _ _ _ _ _ _),newL9x598,addL121,r5,r6,r7,r8,r9,r10,r13,n1,n3,p11,p12,p13,p16,odd,s,op1,op2,op3,base.hz,gate.shortK9,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,fit.area,fit.size,fit.gap,fit.width,fit.spread]
   .unfold terminalSmall.umR at cc; unfold terminalSmall.utU at pp; linarith only[cc,pp,bound,cover,addL118,addL449,m76,n0,p8,p9,p10,p14,p15,p17,jn,ln,gm,target,d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,work_r,price_nonneg,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.crossFour73,gate.crossEven73,base.short39,base.tight42,fit.volume,fit.range,fit.den,fit.low,fit.high,mv.dn,mv.tn,mv.un,mv.sn,mv.si,mv.ht,mv.ha,mv.hb,mv.hm,mv.bn,mv.floor71,mv.roof.low,mv.roof.ldet,mv.roof.lphi,mv.roof.ldeg,mv.roof.lbs,mv.roof.lk,mv.roof.lq,d5,price_nonneg,mv.dn,mv.roof.ldet,mv.roof.lbs,(show (-3226945040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j)<=work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j from work76_right _ _ _ _ _ _ _ _ _ _),newL9x598,addL121,r5,r6,r7,r8,r9,r10,r13,n1,n3,p11,p12,p13,p16,odd,s,op1,op2,op3,base.hz,gate.shortK9,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,fit.area,fit.size,fit.gap,fit.width,fit.spread]
  .exact QCert._qc QCert._qH2 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,0,0,dt,du,db,ix,sl,j,back,l] 21 (by decide) rfl ⟨r9,n3,p14,p15,p17,jn,ln,lm,fit.range,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.bn,mv.roof.low,mv.roof.lk,trivial⟩
theorem uCeN {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du<=db)
 {cash:ℚ} (cover:cash<=back)
 (newL9x638:61*db+44*(2*dt+du)<=(17)*(x 10/2)+(27)*uDegree x+(-8)*yDegree x+(-27)*qDegree x+(75)*(x 4+x 5)+(-9)*x 6+(27)*(-16)+(14)*(((yDegree x)+44)/2)+(2)*cash)
 (addL485:5441*db+5438*(2*dt+du)<=(955)*(x 10/2)+(4483)*uDegree x+(-4574)*yDegree x+(952)*(qDegree x-x 14)+(-4469)*qDegree x+(10005)*(x 4+x 5)+(-6748)*x 6+(4471)*(-16)+(10000)*((yDegree x+44)/2)+(909)*cash)
 (r14:16*db+16*(2*dt+du)<=3*(x 10/2)+13*uDegree x+3*(qDegree x-x 14)-13*qDegree x+58*(x 4+x 5)-208*(1)+2*cash)
 (r15:256<=yDegree x)
 (r16:83*db+52*(2*dt+du)<=26*(x 10/2)+26*uDegree x-52*yDegree x-5*(qDegree x-x 14)-26*qDegree x+47*(x 4+x 5)-79*x 6+26*(-16)+57*(((yDegree x)+44)/2))
 (r17:182*db+114*(2*dt+du)<=57*(x 10/2)+57*uDegree x-114*yDegree x-11*(qDegree x-x 14)-57*qDegree x+129*(x 4+x 5)-138*x 6+57*(-16)+99*((yDegree x+44)/2))
 (r18:62*db+40*(2*dt+du)<=19*(x 10/2)+21*uDegree x-40*yDegree x-3*(qDegree x-x 14)-21*qDegree x+38*(x 4+x 5)-49*x 6+21*(-16)+46*((yDegree x+44)/2)+1*cash)
 (n78:1180*db+835*(2*dt+du)<=(335)*(x 10/2)+(500)*uDegree x+(-828)*yDegree x+(-10)*(qDegree x-x 14)+(-500)*qDegree x+(654)*(x 4+x 5)+(-1668)*x 6+(500)*(-16)+(1252)*((yDegree x+44)/2)+(32)*(cash+2*(2*dt+du))) : Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at addL485 r14 r15 r16 r17 r18 newL9x638 n78
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11;unfold terminalSmall.uhX at p12;unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14;unfold terminalSmall.uhi at p15;unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[directObjective,leadingObjective,uhL] at op1 op2 op3
 unfold sRow qDegree at s
 refine ⟨relaxSpan77 mv.tn ?_,?_,?_,?_⟩
 .exact QCert._qc QCert._qH2 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,x 12,z,dt,du,db,ix,sl,0,0,0] 22 (by decide) rfl ⟨base.hz,n0,n1,n3,p8,p10,p11,p14,p15,p17,gate.crossFour68,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,r15,r16,trivial⟩
 .exact QCert._qc QCert._qH2 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,x 12,z,dt,du,db,0,0,0,0,0] 23 (by decide) rfl ⟨base.hz,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossFour68,mv.dn,mv.tn,mv.un,r15,r16,trivial⟩
 .intro dn tn un inz; apply or_iff_not_imp_left.mpr; intro d0; push Not at d0; refine ⟨?_,?_,?_⟩
  .have price_nonneg : 0 <= unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
   have unit_r : -2850191360+10240*(x 1)+3328*back-183040*(x 4)-129184*(x 5)-26050*(x 6) <= unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_right _ _
   linarith only[price_nonneg,unit_r,dn,tn,un,inz,d0,n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.wr72,mv.dn,mv.tn,mv.un,r15,r16,n3,p12,p13,p16,odd,s,op1,op2,op3,base.hz,base.short39,base.tight42,gate.short41b,gate.highPeak72,gate.short63,gate.shortK9,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,bound,cover,newL9x638,addL485,r14,r17,r18,fit.low,fit.high,fit.den,fit.area,fit.size,fit.gap,fit.width,fit.range,fit.spread,fit.volume,mv.sn,mv.si,mv.ht,mv.ha,mv.hb,mv.hm,mv.bn,mv.floor71,mv.roof.low,mv.roof.ldet,mv.roof.lphi,mv.roof.ldeg,mv.roof.lbs,mv.roof.lk,mv.roof.lq]
  .have price_nonneg : 0 <= unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
   have unit_r : -2850191360+10240*(x 1)+3328*back-183040*(x 4)-129184*(x 5)-26050*(x 6) <= unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_right _ _
   linarith only[price_nonneg,unit_r,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.crossFour73,gate.crossEven73,base.short39,base.tight42,fit.volume,fit.range,fit.den,fit.low,fit.high,mv.floor71,mv.roof.low,mv.roof.ldet,mv.roof.lphi,mv.roof.ldeg,mv.roof.lbs,mv.roof.lk,mv.roof.lq,n0,n3,p8,p9,p10,p11,p14,p15,p17,base.short39,mv.dn,mv.tn,mv.un,cover,r14,r15,r16,d0]
  .have price_nonneg : 0 <= unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
   have unit_r : -2850191360+10240*(x 1)+3328*back-183040*(x 4)-129184*(x 5)-26050*(x 6) <= unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_right _ _
   linarith only[price_nonneg,unit_r,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.crossFour73,gate.crossEven73,base.short39,base.tight42,fit.volume,fit.range,fit.den,fit.low,fit.high,mv.floor71,mv.roof.low,mv.roof.ldet,mv.roof.lphi,mv.roof.ldeg,mv.roof.lbs,mv.roof.lk,mv.roof.lq,n0,n3,p8,p9,p10,p11,p14,p15,p17,odd,base.short39,mv.dn,mv.tn,mv.un,cover,r14,r16,d0]
 .intro j l g jn jt jm ln lm gn gm target
  try simp only[add_zero] at target ⊢
  constructor
  .by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11⟩:=h
   have price_nonneg : 0 <= work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j := le_max_left _ _
   have work_r : -3226945040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j <= work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j := work76_right _ _ _ _ _ _ _ _ _ _
   rcases uAAX base.row with cc|⟨cc,pp,bb⟩
   .linarith only[cc,bound,cover,addL485,r15,r16,n0,p8,p9,p10,p14,p15,p17,jn,ln,gm,target,d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,work_r,price_nonneg,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.crossFour73,gate.crossEven73,base.short39,base.tight42,fit.volume,fit.range,fit.den,fit.low,fit.high,mv.dn,mv.tn,mv.un,mv.sn,mv.si,mv.ht,mv.ha,mv.hb,mv.hm,mv.bn,mv.floor71,mv.roof.low,mv.roof.ldet,mv.roof.lphi,mv.roof.ldeg,mv.roof.lbs,mv.roof.lk,mv.roof.lq,d3,d5,mv.roof.ldet,mv.roof.lk,d11,(show (-3226945040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j)<=work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j from work76_right _ _ _ _ _ _ _ _ _ _),newL9x638,r14,r17,r18,n78,n1,n3,p11,p12,p13,p16,odd,s,op1,op2,op3,base.hz,gate.shortK9,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,fit.area,fit.size,fit.gap,fit.width,fit.spread]
   .unfold terminalSmall.umR at cc; unfold terminalSmall.utU at pp; linarith only[cc,pp,bound,cover,addL485,r15,r16,n0,p8,p9,p10,p14,p15,p17,jn,ln,gm,target,d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,work_r,price_nonneg,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.crossFour73,gate.crossEven73,base.short39,base.tight42,fit.volume,fit.range,fit.den,fit.low,fit.high,mv.dn,mv.tn,mv.un,mv.sn,mv.si,mv.ht,mv.ha,mv.hb,mv.hm,mv.bn,mv.floor71,mv.roof.low,mv.roof.ldet,mv.roof.lphi,mv.roof.ldeg,mv.roof.lbs,mv.roof.lk,mv.roof.lq,d3,d5,mv.roof.ldet,mv.roof.lk,d11,(show (-3226945040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j)<=work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j from work76_right _ _ _ _ _ _ _ _ _ _),newL9x638,r14,r17,r18,n78,n1,n3,p11,p12,p13,p16,odd,s,op1,op2,op3,base.hz,gate.shortK9,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,fit.area,fit.size,fit.gap,fit.width,fit.spread]
  .have price_nonneg : 0 <= work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j := le_max_left _ _
   have work_r : -3226945040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j <= work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j := work76_right _ _ _ _ _ _ _ _ _ _
   linarith only[price_nonneg,n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.short41b,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.bn,r15,r16,lm,gn,target]
theorem uCeO {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du<=db)
 {cash:ℚ} (cover:cash<=back)
 (addL183:7988*db+5005*(2*dt+du)<=(2501)*(x 10/2)+(2504)*uDegree x+(-4999)*yDegree x+(-482)*(qDegree x-x 14)+(-2499)*qDegree x+(6332)*(x 4+x 5)+(-9999)*x 6+(2500)*(-32)+(7019)*(yDegree x/3))
 (addL192:7988*db+5005*(2*dt+du)<=(2501)*(x 10/2)+(2504)*uDegree x+(-4999)*yDegree x+(-482)*(qDegree x-x 14)+(-2499)*qDegree x+(6551)*(x 4+x 5)+(-9999)*x 6+(2500)*(-32)+(7019)*(yDegree x/3))
 (r19:512<=yDegree x)
 (r20:67*db+42*(2*dt+du)<=21*(x 10/2)+21*uDegree x-42*yDegree x-4*(qDegree x-x 14)-21*qDegree x+28*(x 4+x 5)-58*x 6+21*(-32)+48*((yDegree x)/3))
 (r21:265*db+166*(2*dt+du)<=83*(x 10/2)+83*uDegree x-166*yDegree x-16*(qDegree x-x 14)-83*qDegree x+99*(x 4+x 5)-202*x 6+83*(-32)+233*(yDegree x/3))
 (r22:39*db+39*(2*dt+du)<=7*(x 10/2)+32*uDegree x-29*yDegree x+7*(qDegree x-x 14)-32*qDegree x+52*(x 4+x 5)-52*x 6+32*(-32)+52*(yDegree x/3)+5*cash) : Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at addL183 addL192 r19 r20 r21 r22
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11;unfold terminalSmall.uhX at p12;unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14;unfold terminalSmall.uhi at p15;unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[directObjective,leadingObjective,uhL] at op1 op2 op3
 unfold sRow qDegree at s
 refine ⟨relaxSpan77 mv.tn ?_,?_,?_,?_⟩
 .exact QCert._qc QCert._qH2 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,x 12,z,dt,du,db,ix,sl,0,0,0] 25 (by decide) rfl ⟨base.hz,n0,n1,p8,p10,p11,p14,p15,p17,gate.crossFour73,fit.den,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,r19,r21,trivial⟩
 .exact QCert._qc QCert._qH2 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,x 12,z,dt,du,db,0,0,0,0,0] 26 (by decide) rfl ⟨base.hz,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossFour73,mv.dn,mv.tn,mv.un,r19,r21,trivial⟩
 .intro dn tn un inz; apply or_iff_not_imp_left.mpr; intro d0; push Not at d0; refine ⟨?_,?_,?_⟩
  .have price_nonneg : 0 <= unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
   have unit_r : -2850191360+10240*(x 1)+3328*back-183040*(x 4)-129184*(x 5)-26050*(x 6) <= unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_right _ _
   linarith only[cover,addL183,r19,r21,r22,n0,p8,p9,p10,p11,p14,p15,p17,dn,tn,un,d0,price_nonneg]
  .have price_nonneg : 0 <= unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
   have unit_r : -2850191360+10240*(x 1)+3328*back-183040*(x 4)-129184*(x 5)-26050*(x 6) <= unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_right _ _
   linarith only[price_nonneg,unit_r,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.crossFour73,gate.crossEven73,base.short39,base.tight42,fit.volume,fit.range,fit.den,fit.low,fit.high,mv.floor71,mv.roof.low,mv.roof.ldet,mv.roof.lphi,mv.roof.ldeg,mv.roof.lbs,mv.roof.lk,mv.roof.lq,n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,mv.dn,mv.tn,mv.un,cover,r19,r20,r22,d0]
  .have price_nonneg : 0 <= unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
   have unit_r : -2850191360+10240*(x 1)+3328*back-183040*(x 4)-129184*(x 5)-26050*(x 6) <= unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_right _ _
   linarith only[price_nonneg,unit_r,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.crossFour73,gate.crossEven73,base.short39,base.tight42,fit.volume,fit.range,fit.den,fit.low,fit.high,mv.floor71,mv.roof.low,mv.roof.ldet,mv.roof.lphi,mv.roof.ldeg,mv.roof.lbs,mv.roof.lk,mv.roof.lq,n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,mv.dn,mv.tn,mv.un,cover,r19,r21,r22,d0]
 .intro j l g jn jt jm ln lm gn gm target
  try simp only[add_zero] at target ⊢
  constructor
  .by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11⟩:=h
   have price_nonneg : 0 <= work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j := le_max_left _ _
   have work_r : -3226945040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j <= work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j := work76_right _ _ _ _ _ _ _ _ _ _
   linarith only[cover,r19,r21,r22,n3,p14,p15,p17,jn,jm,ln,lm,gm,target,d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,work_r,price_nonneg,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.crossFour73,gate.crossEven73,base.short39,base.tight42,fit.volume,fit.range,fit.den,fit.low,fit.high,mv.dn,mv.tn,mv.un,mv.sn,mv.si,mv.ht,mv.ha,mv.hb,mv.hm,mv.bn,mv.floor71,mv.roof.low,mv.roof.ldet,mv.roof.lphi,mv.roof.ldeg,mv.roof.lbs,mv.roof.lk,mv.roof.lq,d1,d7,price_nonneg,gate.crossFour73,mv.sn,mv.ht,mv.ha,mv.hb,mv.roof.low,mv.roof.lk]
  .linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,odd,gate.wr72,mv.dn,mv.tn,mv.un,mv.bn,mv.roof.lk,r20,jn,n3,p12,p13,p16,s,op1,op2,op3,base.hz,base.short39,base.tight42,gate.short41b,gate.highPeak72,gate.short63,gate.shortK9,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73]
theorem uCeP {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du<=db)
 {cash:ℚ} (cover:cash<=back)
 (addL228:7978*db+5005*(2*dt+du)<=(2501)*(x 10/2)+(2504)*uDegree x+(-4999)*yDegree x+(-472)*(qDegree x-x 14)+(-2499)*qDegree x+(6551)*(x 4+x 5)+(-9999)*x 6+(2500)*(-64)+(7029)*(yDegree x/4))
 (addL556:12138*db+12137*(2*dt+du)<=(2133)*(x 10/2)+(10004)*uDegree x+(-9999)*yDegree x+(2132)*(qDegree x-x 14)+(-9999)*qDegree x+(10002)*(x 4+x 5)+(-9999)*x 6+(10000)*(-64)+(10001)*(yDegree x/4)+(1135)*cash)
 (r23:16*db+16*(2*dt+du)<=3*(x 10/2)+13*uDegree x+3*(qDegree x-x 14)-13*qDegree x+13*(x 4+x 5)-14*x 6-832*(1)+5*(yDegree x/4)+4*cash)
 (r24:2048<=yDegree x)
 (r25:51*db+32*(2*dt+du)<=16*(x 10/2)+16*uDegree x-32*yDegree x-3*(qDegree x-x 14)-16*qDegree x+32*(x 4+x 5)-45*x 6+16*(-64)+38*((yDegree x)/4))
 (r26:1470*db+922*(2*dt+du)<=461*(x 10/2)+461*uDegree x-922*yDegree x-87*(qDegree x-x 14)-461*qDegree x+1185*(x 4+x 5)-1207*x 6+461*(-64)+659*(yDegree x/4))
 (r27:78*db+53*(2*dt+du)<=23*(x 10/2)+30*uDegree x-53*yDegree x-2*(qDegree x-x 14)-30*qDegree x+64*(x 4+x 5)-43*x 6+30*(-64)+77*(yDegree x/4)+1*cash) : Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at addL228 addL556 r23 r24 r25 r26 r27
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11;unfold terminalSmall.uhX at p12;unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14;unfold terminalSmall.uhi at p15;unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[directObjective,leadingObjective,uhL] at op1 op2 op3
 unfold sRow qDegree at s
 refine ⟨relaxSpan77 mv.tn ?_,?_,?_,?_⟩
 .exact QCert._qc QCert._qH2 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,x 12,z,dt,du,db,ix,sl,0,0,0] 28 (by decide) rfl ⟨base.hz,n0,n1,n3,p8,p10,p11,p14,p15,p17,gate.crossFour68,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,r24,r25,trivial⟩
 .exact QCert._qc QCert._qH2 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,x 12,z,dt,du,db,0,0,0,0,0] 29 (by decide) rfl ⟨base.hz,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossFour68,mv.dn,mv.tn,mv.un,r24,r25,trivial⟩
 .intro dn tn un inz; apply or_iff_not_imp_left.mpr; intro d0; push Not at d0; refine ⟨?_,?_,?_⟩
  .have price_nonneg : 0 <= unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
   have unit_r : -2850191360+10240*(x 1)+3328*back-183040*(x 4)-129184*(x 5)-26050*(x 6) <= unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_right _ _
   linarith only[r25,r26,n0,p14,p15,p17,odd,d0,price_nonneg,unit_r,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.crossFour73,gate.crossEven73,base.short39,base.tight42,fit.volume,fit.range,fit.den,fit.low,fit.high,mv.floor71,mv.roof.low,mv.roof.ldet,mv.roof.lphi,mv.roof.ldeg,mv.roof.lbs,mv.roof.lk,mv.roof.lq,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.floor71,mv.roof.low,mv.roof.lk]
  .have price_nonneg : 0 <= unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
   have unit_r : -2850191360+10240*(x 1)+3328*back-183040*(x 4)-129184*(x 5)-26050*(x 6) <= unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_right _ _
   linarith only[price_nonneg,unit_r,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.crossFour73,gate.crossEven73,base.short39,base.tight42,fit.volume,fit.range,fit.den,fit.low,fit.high,mv.floor71,mv.roof.low,mv.roof.ldet,mv.roof.lphi,mv.roof.ldeg,mv.roof.lbs,mv.roof.lk,mv.roof.lq,n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,mv.dn,mv.tn,mv.un,cover,r23,r24,r25,d0,bound,addL228,addL556,r26,r27,p12,p13,p16,odd,s,op1,op2,op3,base.hz,gate.shortK9,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,fit.area,fit.size,fit.gap,fit.width,fit.spread,mv.sn,mv.si,mv.ht,mv.ha,mv.hb,mv.hm,mv.bn]
  .have price_nonneg : 0 <= unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
   have unit_r : -2850191360+10240*(x 1)+3328*back-183040*(x 4)-129184*(x 5)-26050*(x 6) <= unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_right _ _
   linarith only[price_nonneg,unit_r,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.crossFour73,gate.crossEven73,base.short39,base.tight42,fit.volume,fit.range,fit.den,fit.low,fit.high,mv.floor71,mv.roof.low,mv.roof.ldet,mv.roof.lphi,mv.roof.ldeg,mv.roof.lbs,mv.roof.lk,mv.roof.lq,n0,n1,p8,p9,p10,p11,p14,p15,p17,mv.dn,mv.tn,mv.un,mv.bn,cover,r24,r26,r27,d0,bound,addL228,addL556,r23,r25,n3,p12,p13,p16,odd,s,op1,op2,op3,base.hz,gate.shortK9,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,fit.area,fit.size,fit.gap,fit.width,fit.spread,mv.sn,mv.si,mv.ht,mv.ha,mv.hb,mv.hm]
 .intro j l g jn jt jm ln lm gn gm target
  try simp only[add_zero] at target ⊢
  constructor
  .by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11⟩:=h
   have price_nonneg : 0 <= work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j := le_max_left _ _
   have work_r : -3226945040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j <= work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j := work76_right _ _ _ _ _ _ _ _ _ _
   linarith only[cover,addL556,r24,r26,n3,p14,p15,p17,jn,ln,lm,gm,target,d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,work_r,price_nonneg,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.crossFour73,gate.crossEven73,base.short39,base.tight42,fit.volume,fit.range,fit.den,fit.low,fit.high,mv.dn,mv.tn,mv.un,mv.sn,mv.si,mv.ht,mv.ha,mv.hb,mv.hm,mv.bn,mv.floor71,mv.roof.low,mv.roof.ldet,mv.roof.lphi,mv.roof.ldeg,mv.roof.lbs,mv.roof.lk,mv.roof.lq,d7,price_nonneg,gate.crossFour73,fit.range,mv.un,mv.sn,mv.ht,mv.ha,mv.hb,mv.roof.low,mv.roof.lk]
  .linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.short41b,mv.dn,mv.tn,mv.un,mv.bn,mv.roof.lk,r24,r25,jn,n1,p12,p13,p16,odd,s,op1,op2,op3,base.hz,base.short39,base.tight42,gate.wr72,gate.highPeak72,gate.short63,gate.shortK9,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,bound,cover,addL228,addL556,r23,r26,r27,fit.low,fit.high,fit.den,fit.area,fit.size,fit.gap,fit.width,fit.range,fit.spread,fit.volume,mv.sn,mv.si,mv.ht,mv.ha,mv.hb,mv.hm,mv.floor71,mv.roof.low,mv.roof.ldet,mv.roof.lphi,mv.roof.ldeg,mv.roof.lbs,mv.roof.lq]
theorem uCeQ {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du<=db)
 {cash:ℚ} (cover:cash<=back)
 (r28:2048<=yDegree x)
 (r29:51*db+32*(2*dt+du)<=16*(x 10/2)+16*uDegree x-32*yDegree x-3*(qDegree x-x 14)-16*qDegree x+40*(x 4+x 5)-64*x 6+16*(-128)+15*(1))
 (r30:41*db+26*(2*dt+du)<=13*(x 10/2)+13*uDegree x-26*yDegree x-2*(qDegree x-x 14)-13*qDegree x+15*(x 4+x 5)-31*x 6+13*(-128)+37*(1))
 (r31:22322*db+14000*(2*dt+du)<=7000*(x 10/2)+7000*uDegree x-14000*yDegree x-1322*(qDegree x-x 14)-7000*qDegree x+12008*(x 4+x 5)-17061*x 6+7000*(-128)+19678*(1))
 (r32:46*db+33*(2*dt+du)<=13*(x 10/2)+20*uDegree x-33*yDegree x-20*qDegree x+50*(x 4+x 5)-36*x 6+20*(-128)+2*cash)
 (q76:126*db+125*(2*dt+du)<=(21)*(x 10/2)+(104)*uDegree x+(-99)*yDegree x+(20)*(qDegree x-x 14)+(-99)*qDegree x+(102)*(x 4+x 5)+(-99)*x 6+(100)*(-128)+(100)*1+(11)*(cash+2*(2*dt+du))) : Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at r28 r29 r30 r31 r32 q76
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11;unfold terminalSmall.uhX at p12;unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14;unfold terminalSmall.uhi at p15;unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[directObjective,leadingObjective,uhL] at op1 op2 op3
 unfold sRow qDegree at s
 refine ⟨relaxSpan77 mv.tn ?_,?_,?_,?_⟩
 .exact QCert._qc QCert._qH3 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,x 12,z,dt,du,db,ix,sl,0,0,0] 0 (by decide) rfl ⟨base.hz,n0,n1,n3,p8,p10,p11,p14,p15,p17,gate.crossPlus73,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,r28,r29,trivial⟩
 .exact QCert._qc QCert._qH3 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,x 12,z,dt,du,db,0,0,0,0,0] 1 (by decide) rfl ⟨base.hz,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossPlus73,mv.dn,mv.tn,mv.un,r28,r29,trivial⟩
 .intro dn tn un inz; apply or_iff_not_imp_left.mpr; intro d0; push Not at d0; refine ⟨?_,?_,?_⟩
  .have price_nonneg : 0 <= unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
   have unit_r : -2850191360+10240*(x 1)+3328*back-183040*(x 4)-129184*(x 5)-26050*(x 6) <= unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_right _ _
   linarith only[price_nonneg,unit_r,dn,tn,un,inz,d0,n0,p8,p9,p10,p11,p14,p15,p17,gate.short41b,mv.dn,mv.tn,mv.un,r28,r29,r31,n1,n3,p12,p13,p16,odd,s,op1,op2,op3,base.hz,base.short39,base.tight42,gate.wr72,gate.highPeak72,gate.short63,gate.shortK9,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,bound,cover,r30,r32,q76,fit.low,fit.high,fit.den,fit.area,fit.size,fit.gap,fit.width,fit.range,fit.spread,fit.volume,mv.sn,mv.si,mv.ht,mv.ha,mv.hb,mv.hm,mv.bn,mv.floor71,mv.roof.low,mv.roof.ldet,mv.roof.lphi,mv.roof.ldeg,mv.roof.lbs,mv.roof.lk,mv.roof.lq]
  .have price_nonneg : 0 <= unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
   have unit_r : -2850191360+10240*(x 1)+3328*back-183040*(x 4)-129184*(x 5)-26050*(x 6) <= unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_right _ _
   linarith only[price_nonneg,unit_r,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.crossFour73,gate.crossEven73,base.short39,base.tight42,fit.volume,fit.range,fit.den,fit.low,fit.high,mv.floor71,mv.roof.low,mv.roof.ldet,mv.roof.lphi,mv.roof.ldeg,mv.roof.lbs,mv.roof.lk,mv.roof.lq,n0,n1,p8,p9,p10,p11,p14,p15,p17,mv.dn,mv.tn,mv.un,cover,r28,r29,r31,r32,d0]
  .have price_nonneg : 0 <= unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
   have unit_r : -2850191360+10240*(x 1)+3328*back-183040*(x 4)-129184*(x 5)-26050*(x 6) <= unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_right _ _
   linarith only[price_nonneg,unit_r,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.crossFour73,gate.crossEven73,base.short39,base.tight42,fit.volume,fit.range,fit.den,fit.low,fit.high,mv.floor71,mv.roof.low,mv.roof.ldet,mv.roof.lphi,mv.roof.ldeg,mv.roof.lbs,mv.roof.lk,mv.roof.lq,n0,n1,p8,p9,p10,p11,p14,p15,p17,mv.dn,mv.tn,mv.un,cover,r28,r29,r31,r32,d0]
 .intro j l g jn jt jm ln lm gn gm target
  try simp only[add_zero] at target ⊢
  constructor
  .by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11⟩:=h
   have price_nonneg : 0 <= work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j := le_max_left _ _
   have work_r : -3226945040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j <= work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j := work76_right _ _ _ _ _ _ _ _ _ _
   linarith only[price_nonneg,bound,cover,r28,r29,r31,n0,n1,p8,p9,p10,p14,p15,p17,jn,ln,gm,target,d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,work_r,price_nonneg,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.crossFour73,gate.crossEven73,base.short39,base.tight42,fit.volume,fit.range,fit.den,fit.low,fit.high,mv.dn,mv.tn,mv.un,mv.sn,mv.si,mv.ht,mv.ha,mv.hb,mv.hm,mv.bn,mv.floor71,mv.roof.low,mv.roof.ldet,mv.roof.lphi,mv.roof.ldeg,mv.roof.lbs,mv.roof.lk,mv.roof.lq,d3,mv.dn,mv.roof.ldet,mv.roof.lbs,q76]
  .exact QCert._qc QCert._qH3 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,0,z,dt,du,db,ix,sl,j,back,l] 3 (by decide) rfl ⟨r31,p14,p15,p17,odd,jn,ln,lm,gate.crossFour68,fit.range,mv.dn,mv.tn,mv.un,mv.sn,mv.ht,mv.ha,mv.hb,mv.floor71,mv.roof.low,mv.roof.lk,trivial⟩
theorem uCeR {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du<=db)
 {cash:ℚ} (cover:cash<=back)
 (newL9x807:76*db+53*(2*dt+du)<=(22)*(x 10/2)+(31)*uDegree x+(-45)*yDegree x+(-1)*(qDegree x-x 14)+(-31)*qDegree x+(65)*(x 4+x 5)+(-60)*x 6+(31)*(-16)+(2)*cash)
 (addL299:7948*db+5006*(2*dt+du)<=(2501)*(x 10/2)+(2505)*uDegree x+(-4999)*yDegree x+(-441)*(qDegree x-x 14)+(-2499)*qDegree x+(2943)*(x 4+x 5)+(-9999)*x 6+(2500)*(-16))
 (addL302:7948*db+5006*(2*dt+du)<=(2501)*(x 10/2)+(2505)*uDegree x+(-4999)*yDegree x+(-441)*(qDegree x-x 14)+(-2500)*qDegree x+(6551)*(x 4+x 5)+(-9999)*x 6+(2500)*(-16))
 (r33:22*db+14*(2*dt+du)<=7*(x 10/2)+7*uDegree x-7*yDegree x-(qDegree x-x 14)-7*qDegree x+8*(x 4+x 5)-28*x 6-112*(1))
 (r34:22*db+14*(2*dt+du)<=7*(x 10/2)+7*uDegree x-6*yDegree x-(qDegree x-x 14)-7*qDegree x+8*(x 4+x 5)-28*x 6-112*(1))
 (r35:4096<=yDegree x)
 (r36:35*db+22*(2*dt+du)<=11*(x 10/2)+11*uDegree x-19*yDegree x-2*(qDegree x-x 14)-11*qDegree x+25*(x 4+x 5)-30*x 6+11*(-16))
 (r37:35*db+22*(2*dt+du)<=11*(x 10/2)+11*uDegree x-22*yDegree x-2*(qDegree x-x 14)-11*qDegree x+23*(x 4+x 5)-28*x 6+11*(-16))
 (r38:484*db+304*(2*dt+du)<=152*(x 10/2)+152*uDegree x-304*yDegree x-28*(qDegree x-x 14)-152*qDegree x+390*(x 4+x 5)-368*x 6+152*(-16))
 (r39:46*db+33*(2*dt+du)<=13*(x 10/2)+20*uDegree x-33*yDegree x-20*qDegree x+50*(x 4+x 5)-36*x 6+20*(-16)+2*cash)
 (r76:4232*db+4231*(2*dt+du)<=(762)*(x 10/2)+(3469)*uDegree x+(-4224)*yDegree x+(761)*(qDegree x-x 14)+(-3464)*qDegree x+(10002)*(x 4+x 5)+(-3459)*x 6+(3464)*(-16)+(652)*(cash+2*(2*dt+du)))
 (r78:1733*db+1423*(2*dt+du)<=(423)*(x 10/2)+(1000)*uDegree x+(-1392)*yDegree x+(113)*(qDegree x-x 14)+(-1000)*qDegree x+(3151)*(x 4+x 5)+(-2846)*x 6+(1000)*(-16)+(97)*(cash+2*(2*dt+du))) : Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at addL299 addL302 r33 r34 r35 r36 r37 r38 r39 r76 newL9x807 r78
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11;unfold terminalSmall.uhX at p12;unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14;unfold terminalSmall.uhi at p15;unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[directObjective,leadingObjective,uhL] at op1 op2 op3
 unfold sRow qDegree at s
 refine ⟨relaxSpan77 mv.tn ?_,?_,?_,?_⟩
 .exact QCert._qc QCert._qH3 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,0,z,dt,du,db,ix,sl,0,0,0] 4 (by decide) rfl ⟨r38,n0,p14,p15,p17,odd,gate.crossFour73,fit.spread,fit.volume,mv.tn,mv.un,mv.sn,mv.ht,mv.ha,mv.hb,mv.roof.low,mv.roof.lk,trivial⟩
 .exact QCert._qc QCert._qH3 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,x 12,z,dt,du,db,0,0,0,0,0] 5 (by decide) rfl ⟨base.hz,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.cross3,mv.dn,mv.tn,mv.un,r33,r35,trivial⟩
 .intro dn tn un inz; apply or_iff_not_imp_left.mpr; intro d0; push Not at d0; refine ⟨?_,?_,?_⟩
  .have price_nonneg : 0 <= unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
   have unit_r : -2850191360+10240*(x 1)+3328*back-183040*(x 4)-129184*(x 5)-26050*(x 6) <= unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_right _ _
   linarith only[price_nonneg,unit_r,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.crossFour73,gate.crossEven73,base.short39,base.tight42,fit.volume,fit.range,fit.den,fit.low,fit.high,mv.floor71,mv.roof.low,mv.roof.ldet,mv.roof.lphi,mv.roof.ldeg,mv.roof.lbs,mv.roof.lk,mv.roof.lq,n0,n1,p8,p9,p10,p11,p14,p15,p17,mv.dn,mv.tn,mv.un,cover,r35,r36,r37,r39,d0]
  .have price_nonneg : 0 <= unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
   have unit_r : -2850191360+10240*(x 1)+3328*back-183040*(x 4)-129184*(x 5)-26050*(x 6) <= unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_right _ _
   linarith only[price_nonneg,unit_r,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.crossFour73,gate.crossEven73,base.short39,base.tight42,fit.volume,fit.range,fit.den,fit.low,fit.high,mv.floor71,mv.roof.low,mv.roof.ldet,mv.roof.lphi,mv.roof.ldeg,mv.roof.lbs,mv.roof.lk,mv.roof.lq,n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,mv.dn,mv.tn,mv.un,cover,r35,r36,r39,d0]
  .have price_nonneg : 0 <= unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
   have unit_r : -2850191360+10240*(x 1)+3328*back-183040*(x 4)-129184*(x 5)-26050*(x 6) <= unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_right _ _
   linarith only[cover,addL299,r35,r37,r76,n3,p8,p9,p10,p11,p14,p15,p17,dn,tn,un,price_nonneg,unit_r,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.crossFour73,gate.crossEven73,base.short39,base.tight42,fit.volume,fit.range,fit.den,fit.low,fit.high,mv.floor71,mv.roof.low,mv.roof.ldet,mv.roof.lphi,mv.roof.ldeg,mv.roof.lbs,mv.roof.lk,mv.roof.lq,(show (-2850191360+10240*(x 1)+3328*back-183040*(x 4)-129184*(x 5)-26050*(x 6))<=unit76 (x 1) (x 4) (x 5) (x 6) back from le_max_right _ _)]
 .intro j l g jn jt jm ln lm gn gm target
  try simp only[add_zero] at target ⊢
  constructor
  .by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11⟩:=h
   have price_nonneg : 0 <= work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j := le_max_left _ _
   have work_r : -3226945040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j <= work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j := work76_right _ _ _ _ _ _ _ _ _ _
   rcases uAAX base.row with cc|⟨cc,pp,bb⟩
   .linarith only[cc,bound,cover,addL299,r35,r37,r38,n0,p8,p9,p10,p14,p15,p17,jn,ln,gm,target,d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,work_r,price_nonneg,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.crossFour73,gate.crossEven73,base.short39,base.tight42,fit.volume,fit.range,fit.den,fit.low,fit.high,mv.dn,mv.tn,mv.un,mv.sn,mv.si,mv.ht,mv.ha,mv.hb,mv.hm,mv.bn,mv.floor71,mv.roof.low,mv.roof.ldet,mv.roof.lphi,mv.roof.ldeg,mv.roof.lbs,mv.roof.lk,mv.roof.lq,d5,mv.roof.ldet,mv.roof.lk,d9,(show (-3226945040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j)<=work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j from work76_right _ _ _ _ _ _ _ _ _ _),newL9x807,addL302,r33,r34,r36,r39,r76,r78,n1,n3,p11,p12,p13,p16,odd,s,op1,op2,op3,base.hz,gate.shortK9,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,fit.area,fit.size,fit.gap,fit.width,fit.spread]
   .unfold terminalSmall.umR at cc; unfold terminalSmall.utU at pp; linarith only[cc,pp,bound,cover,addL299,r35,r37,r38,n0,p8,p9,p10,p14,p15,p17,jn,ln,gm,target,d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,work_r,price_nonneg,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.crossFour73,gate.crossEven73,base.short39,base.tight42,fit.volume,fit.range,fit.den,fit.low,fit.high,mv.dn,mv.tn,mv.un,mv.sn,mv.si,mv.ht,mv.ha,mv.hb,mv.hm,mv.bn,mv.floor71,mv.roof.low,mv.roof.ldet,mv.roof.lphi,mv.roof.ldeg,mv.roof.lbs,mv.roof.lk,mv.roof.lq,d5,mv.roof.ldet,mv.roof.lk,d9,(show (-3226945040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j)<=work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j from work76_right _ _ _ _ _ _ _ _ _ _),newL9x807,addL302,r33,r34,r36,r39,r76,r78,n1,n3,p11,p12,p13,p16,odd,s,op1,op2,op3,base.hz,gate.shortK9,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,fit.area,fit.size,fit.gap,fit.width,fit.spread]
  .exact QCert._qc QCert._qH3 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,0,0,dt,du,db,ix,sl,j,back,l] 6 (by decide) rfl ⟨r35,r37,n3,p14,p15,p17,jn,ln,lm,fit.range,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.floor71,mv.roof.low,mv.roof.lk,trivial⟩
theorem uCeS {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du<=db)
 {cash:ℚ} (cover:cash<=back)
 (newL9x845:27*db+18*(2*dt+du)<=(8)*(x 10/2)+(10)*uDegree x+(-5)*yDegree x+(-1)*(qDegree x-x 14)+(-10)*qDegree x+(18)*(x 4+x 5)+(-14)*x 6+(10)*(-2)+(1)*(cash+2*(2*dt+du)))
 (addL664:15061*db+10686*(2*dt+du)<=(4245)*(x 10/2)+(6441)*uDegree x+(-3179)*yDegree x+(-130)*(qDegree x-x 14)+(-6426)*qDegree x+(10005)*(x 4+x 5)+(2)*x 6+(6429)*(-2)+1094*(cash+2*(2*dt+du)))
 (r40:32<=yDegree x)
 (r41:0<=7*(x 10/2)+8*uDegree x-4*yDegree x-2*(qDegree x-x 14)-7*qDegree x+20*(x 4+x 5)-1*x 5-19*x 6-14)
 (r42:64*db+40*(2*dt+du)<=20*(x 10/2)+20*uDegree x+(-9)*yDegree x+(-4)*(qDegree x-x 14)+(-20)*qDegree x+41*(x 4+x 5)+(-63)*x 6-40) : Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at addL664 r40 r41 r42 newL9x845
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11;unfold terminalSmall.uhX at p12;unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14;unfold terminalSmall.uhi at p15;unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[directObjective,leadingObjective,uhL] at op1 op2 op3
 unfold sRow qDegree at s
 refine ⟨relaxSpan77 mv.tn ?_,?_,?_,?_⟩
 .exact QCert._qc QCert._qH3 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,x 12,z,dt,du,db,ix,sl,0,0,0] 7 (by decide) rfl ⟨base.hz,n0,n1,n3,p8,p10,p11,p14,p15,p17,gate.crossFour68,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,r42,trivial⟩
 .exact QCert._qc QCert._qH3 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,x 12,z,dt,du,db,0,0,0,0,0] 8 (by decide) rfl ⟨base.hz,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossFour68,mv.dn,mv.tn,mv.un,r42,trivial⟩
 .intro dn tn un inz; apply or_iff_not_imp_left.mpr; intro d0; push Not at d0; refine ⟨?_,?_,?_⟩
  .exact QCert._qc QCert._qH3 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,x 12,0,dt,du,db,0,0,0,0,0] 9 (by decide) rfl ⟨n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.short41b,mv.dn,mv.tn,mv.un,r42,trivial⟩
  .have price_nonneg : 0 <= unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
   have unit_r : -2850191360+10240*(x 1)+3328*back-183040*(x 4)-129184*(x 5)-26050*(x 6) <= unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_right _ _
   linarith only[price_nonneg,unit_r,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.crossFour73,gate.crossEven73,base.short39,base.tight42,fit.volume,fit.range,fit.den,fit.low,fit.high,mv.floor71,mv.roof.low,mv.roof.ldet,mv.roof.lphi,mv.roof.ldeg,mv.roof.lbs,mv.roof.lk,mv.roof.lq,n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,mv.dn,mv.tn,mv.un,mv.bn,r42,d0]
  .have price_nonneg : 0 <= unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
   have unit_r : -2850191360+10240*(x 1)+3328*back-183040*(x 4)-129184*(x 5)-26050*(x 6) <= unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_right _ _
   linarith only[r42,n0,n1,n3,p14,p15,p17,price_nonneg,unit_r,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.crossFour73,gate.crossEven73,base.short39,base.tight42,fit.volume,fit.range,fit.den,fit.low,fit.high,mv.floor71,mv.roof.low,mv.roof.ldet,mv.roof.lphi,mv.roof.ldeg,mv.roof.lbs,mv.roof.lk,mv.roof.lq,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.floor71,mv.roof.low,mv.roof.lk]
 .intro j l g jn jt jm ln lm gn gm target
  try simp only[add_zero] at target ⊢
  constructor
  .by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11⟩:=h
   have price_nonneg : 0 <= work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j := le_max_left _ _
   have work_r : -3226945040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j <= work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j := work76_right _ _ _ _ _ _ _ _ _ _
   linarith only[bound,cover,r40,r42,n0,n3,p8,p9,p10,p14,p15,p17,jn,ln,gm,target,d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,work_r,price_nonneg,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.crossFour73,gate.crossEven73,base.short39,base.tight42,fit.volume,fit.range,fit.den,fit.low,fit.high,mv.dn,mv.tn,mv.un,mv.sn,mv.si,mv.ht,mv.ha,mv.hb,mv.hm,mv.bn,mv.floor71,mv.roof.low,mv.roof.ldet,mv.roof.lphi,mv.roof.ldeg,mv.roof.lbs,mv.roof.lk,mv.roof.lq,d1,d5,mv.roof.ldet,mv.roof.lk,d11,(show (-3226945040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j)<=work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j from work76_right _ _ _ _ _ _ _ _ _ _),newL9x845]
  .exact QCert._qc QCert._qH3 [x 15,x 8,x 5,x 19,x 17,x 9,x 1,x 4,x 10,x 6,x 18,x 14,x 12,0,dt,du,db,ix,sl,j,back,0] 10 (by decide) rfl ⟨n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.short41b,mv.dn,mv.tn,mv.un,mv.sn,mv.hm,mv.floor71,r42,jn,trivial⟩
theorem uBSD {x:ℕ->ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ} (pay:uwU x z 0 0 0 cash) : FitsBare69 x z := by
 rcases pay with ⟨addL372,r0,⟨⟨r1,r2,r3⟩,r4⟩⟩|⟨r5,r6,⟨⟨r7,r8,r9,r10⟩,⟨addL411,newL9x196,addL83,r11,r12,_⟩|⟨newL9x598,addL118,addL121,addL449,r13,_⟩⟩⟩|⟨_,newL9x638,addL485,r14,⟨⟨r15,r16,r17⟩,r18⟩⟩|⟨addL183,addL192,⟨r19,r20,r21⟩,r22⟩|⟨addL228,newL9x349,addL556,r23,⟨⟨r24,r25,r26⟩,r27⟩⟩|⟨⟨r28,r29,r30,r31,_⟩,r32⟩|⟨newL9x807,addL299,addL302,r33,r34,⟨⟨r35,r36,r37,r38,_,_⟩,r39⟩⟩|⟨newL9x463,newL9x845,addL664,r40,r41,r42,h2⟩
 .exact uCdq base gate (cash:=cash) addL372 r0 r1 r2 r3 r4
 .exact uCdr base gate (cash:=cash) newL9x196 addL83 r5 r6 r7 r8 r9 r10 r11 r12
 .exact uCds base gate (cash:=cash) addL118 addL121 addL449 r5 r6 r7 r8 r9 r10 r13
 .exact uCdt base gate (cash:=cash) addL485 r14 r15 r16 r17 r18
 .exact uCdu base gate (cash:=cash) addL183 addL192 r19 r20 r21 r22
 .exact uCdv base gate (cash:=cash) addL228 newL9x349 addL556 r23 r24 r25 r26 r27
 .exact uCdw base gate (cash:=cash) r28 r29 r30 r31 r32
 .exact uCdx base gate (cash:=cash) addL299 addL302 r33 r34 r35 r36 r37 r38 r39
 .exact uCdy base gate (cash:=cash) newL9x463 r40 r41 r42 h2
theorem uBSH {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du<=db)
 {cash:ℚ} (pay:uwU x z db (2*dt+du) dt cash) (cover:cash<=back) :
 Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 rcases pay with ⟨addL372,r0,⟨⟨r1,r2,r3⟩,r4⟩⟩|⟨r5,r6,⟨⟨r7,r8,r9,r10⟩,⟨addL411,newL9x196,addL83,r11,r12,l76⟩|⟨newL9x598,addL118,addL121,addL449,r13,m76⟩⟩⟩|⟨n78,newL9x638,addL485,r14,⟨⟨r15,r16,r17⟩,r18⟩⟩|⟨addL183,addL192,⟨r19,r20,r21⟩,r22⟩|⟨addL228,newL9x349,addL556,r23,⟨⟨r24,r25,r26⟩,r27⟩⟩|⟨⟨r28,r29,r30,r31,q76⟩,r32⟩|⟨newL9x807,addL299,addL302,r33,r34,⟨⟨r35,r36,r37,r38,r76,r78⟩,r39⟩⟩|⟨newL9x463,newL9x845,addL664,r40,r41,r42,_⟩
 .exact uCeK gate fit mv bound cover addL372 r0 r1 r2 r3 r4
 .exact uCeL gate fit mv bound cover addL411 addL83 r5 r6 r7 r8 r9 r10 r11 r12 l76
 .exact uCeM gate fit mv bound cover newL9x598 addL118 addL121 addL449 r5 r6 r7 r8 r9 r10 r13 m76
 .exact uCeN gate fit mv bound cover newL9x638 addL485 r14 r15 r16 r17 r18 n78
 .exact uCeO gate fit mv bound cover addL183 addL192 r19 r20 r21 r22
 .exact uCeP gate fit mv bound cover addL228 addL556 r23 r24 r25 r26 r27
 .exact uCeQ gate fit mv bound cover r28 r29 r30 r31 r32 q76
 .exact uCeR gate fit mv bound cover newL9x807 addL299 addL302 r33 r34 r35 r36 r37 r38 r39 r76 r78
 .exact uCeS gate fit mv bound cover newL9x845 addL664 r40 r41 r42
end ProximityPrize.SubmissionBinaryLower.T60
