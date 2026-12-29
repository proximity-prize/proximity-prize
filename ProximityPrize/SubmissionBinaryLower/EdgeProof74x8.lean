import ProximityPrize.SubmissionBinaryLower.Bare69
import ProximityPrize.SubmissionBinaryLower.EdgeBill70
import ProximityPrize.SubmissionBinaryLower.Price72
set_option Elab.async false
set_option linter.all false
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
@[reducible] private def _qv22:QE:=.v 22
@[reducible] private def _qRa:QR×Nat:=((.le (.a (.a (.m 2 _qv0) _qv1) (.k 1)) (.a _qv4 _qv9)),1)
@[reducible] private def _qRb:QR×Nat:=((.le (.a _qv9 (.k 2)) _qv6),1)
@[reducible] private def _qRc:QR×Nat:=((.le _qv4 _qv6),1)
@[reducible] private def _qRd:QR×Nat:=((.le _qv8 _qv7),1)
@[reducible] private def _qRe:QR×Nat:=((.le (.k 0) _qv5),1)
@[reducible] private def _qRf:QR×Nat:=((.le (.k 0) _qv11),1)
@[reducible] private def _qRg:QR×Nat:=((.le (.a (.a _qv10 _qv11) (.k 5)) (.m 2 _qv6)),1)
@[reducible] private def _qRh:QR×Nat:=((.le (.k 0) _qv3),1)
@[reducible] private def _qRi:QR×Nat:=((.le (.k 0) _qv2),1)
@[reducible] private def _qRj:QR×Nat:=((.le (.a (.m 1000 _qv6) (.m 1278 (.a (.m 2 _qv5) _qv3))) (.a (.k 316745000) (.m 1210 _qv2))),1)
@[reducible] private def _qRk:QR×Nat:=((.le (.a (.a (.a _qv4 (.s _qv1 (.m 2 _qv8))) (.m 4 (.s (.a _qv10 _qv13) (.a (.k 524288) (.d (.s _qv7 _qv8) 2))))) (.k 2097176)) (.m 9 _qv6)),2)
@[reducible] private def _qRl:QR×Nat:=((.le (.k 0) _qv14),1)
@[reducible] private def _qRm:QR×Nat:=((.le (.k 0) _qv15),1)
@[reducible] private def _qRn:QR×Nat:=((.le (.k 4096) (.s _qv1 (.m 2 _qv8))),1)
@[reducible] private def _qRo:QR×Nat:=((.lt (.s (.s (.a (.a (.m 1000000 _qv6) (.m 2308008 _qv5)) (.m 1153875 _qv3)) (.m 1087569 _qv2)) (.m 89769 _qv12)) (.k 288774609891)),1)
@[reducible] private def _qRp:QR×Nat:=((.le (.a (.m 2 _qv7) (.k 1)) _qv1),1)
@[reducible] private def _qRq:QR×Nat:=((.le (.k 0) _qv16),1)
@[reducible] private def _qRr:QR×Nat:=((.le (.k 0) _qv18),1)
@[reducible] private def _qRs:QR×Nat:=((.le (.a (.a _qv4 (.m 4 _qv17)) _qv18) _qv6),1)
@[reducible] private def _qRt:QR×Nat:=((.le _qv12 _qv4),1)
@[reducible] private def _qRu:QR×Nat:=((.le (.a (.m 7925 (.k 0)) (.m 7001 (.k 0))) (.a (.a (.a (.s (.a (.s (.s (.a (.m 924 (.d _qv10 2)) (.m 6077 (.s (.a _qv0 _qv1) _qv8))) (.m 7000 (.s _qv1 (.m 2 _qv8)))) (.m 4155 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 1847 (.a _qv5 _qv3))) (.m 14000 _qv2)) (.m 2770 (.k (-128)))) (.m 2078 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 462 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8)))),8)
@[reducible] private def _qRv:QR×Nat:=((.le (.a (.m 1000 _qv6) (.m 1266 (.a (.m 2 _qv5) _qv3))) (.a (.k 317135000) (.m 1186 _qv2))),1)
@[reducible] private def _qRw:QR×Nat:=((.le (.a (.m 1000 _qv6) (.m 1275 (.a (.m 2 _qv5) _qv3))) (.a (.k 316847000) (.m 1200 _qv2))),1)
@[reducible] private def _qRx:QR×Nat:=((.lt (.s (.s (.a (.a (.m 1000000 _qv6) (.m 2277384 _qv5)) (.m 1138549 _qv3)) (.m 1095446 _qv2)) (.m 99008 _qv12)) (.k 285851331335)),1)
@[reducible] private def _qRy:QR×Nat:=((.lt (.a (.k 3145727) (.m 6 _qv2)) (.a (.a (.a (.a (.m 8 (.a (.a _qv6 _qv5) _qv3)) (.m 6 (.s _qv4 _qv12))) (.m 6 (.a _qv5 _qv3))) (.m 6 _qv13)) (.m 8 (.s _qv1 (.m 2 _qv8))))),1)
@[reducible] private def _qRz:QR×Nat:=((.lt (.s (.s (.a (.a (.m 1000000 _qv6) (.m 2294668 _qv5)) (.m 1147192 _qv3)) (.m 1103801 _qv2)) (.m 96674 _qv12)) (.k 286580000000)),1)
@[reducible] private def _qRA:QR×Nat:=((.le (.s _qv1 (.m 2 _qv8)) (.k 9344)),1)
@[reducible] private def _qRB:QR×Nat:=((.lt (.d (.s (.s (.a (.a (.m 1000000 _qv6) (.m 2436490 _qv5)) (.m 1218181 _qv3)) (.m 1087331 _qv2)) (.m 67688 _qv12)) 1000000) (.k 298123)),1000000)
@[reducible] private def _qRC:QR×Nat:=((.le (.k 14336) (.s _qv1 (.m 2 _qv8))),1)
@[reducible] private def _qRD:QR×Nat:=((.le (.k 0) _qv17),1)
@[reducible] private def _qRE:QR×Nat:=((.le (.k 2048) (.s _qv1 (.m 2 _qv8))),1)
@[reducible] private def _qRF:QR×Nat:=((.le (.s (.s (.m 4 _qv2) (.m 2 _qv3)) (.m 3 _qv5)) (.s (.a _qv10 _qv13) (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))),2)
@[reducible] private def _qRG:QR×Nat:=((.le (.k 8448) (.s _qv1 (.m 2 _qv8))),1)
@[reducible] private def _qRH:QR×Nat:=((.lt (.s (.s (.a (.a (.m 1000000 _qv6) (.m 2409906 _qv5)) (.m 1204858 _qv3)) (.m 1123419 _qv2)) (.m 78860 _qv12)) (.k 293082000000)),1)
@[reducible] private def _qRI:QR×Nat:=((.le (.a (.a _qv10 (.m 5 _qv17)) (.k 5)) (.m 2 _qv6)),1)
@[reducible] private def _qRJ:QR×Nat:=((.le (.a (.m 41 (.k 0)) (.m 36 (.k 0))) (.a (.a (.a (.a (.s (.a (.s (.s (.a (.m 5 (.d _qv10 2)) (.m 31 (.s (.a _qv0 _qv1) _qv8))) (.m 36 (.s _qv1 (.m 2 _qv8)))) (.m 21 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 19 (.a _qv5 _qv3))) (.m 50 _qv2)) (.m 14 (.k (-16)))) (.m 1 (.s _qv1 (.m 2 _qv8)))) (.m 11 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 3 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8)))),8)
@[reducible] private def _qRK:QR×Nat:=((.le (.a (.a (.a _qv9 (.m 2 _qv17)) _qv18) (.k 2)) _qv6),1)
@[reducible] private def _qRL:QR×Nat:=((.le (.k 1024) (.s _qv1 (.m 2 _qv8))),1)
@[reducible] private def _qRM:QR×Nat:=((.le (.a (.m 109 (.k 0)) (.m 96 (.k 0))) (.a (.a (.a (.a (.s (.a (.s (.s (.a (.m 13 (.d _qv10 2)) (.m 83 (.s (.a _qv0 _qv1) _qv8))) (.m 96 (.s _qv1 (.m 2 _qv8)))) (.m 57 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 13 (.a _qv5 _qv3))) (.m 132 _qv2)) (.m 38 (.k (-256)))) (.m 23 (.k 1))) (.m 34 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 7 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8)))),8)
@[reducible] private def _qRN:QR×Nat:=((.le (.a (.m 6495 (.k 0)) (.m 5743 (.k 0))) (.a (.a (.a (.s (.a (.s (.s (.a (.m 752 (.d _qv10 2)) (.m 4991 (.s (.a _qv0 _qv1) _qv8))) (.m 5743 (.s _qv1 (.m 2 _qv8)))) (.m 3384 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 5239 (.a _qv5 _qv3))) (.m 7000 _qv2)) (.m 2256 (.k (-32)))) (.m 1692 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 376 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8)))),8)
@[reducible] private def _qRO:QR×Nat:=((.le (.a (.m 1000 _qv6) (.m 1300 (.a (.m 2 _qv5) _qv3))) (.a (.k 317720000) (.m 1197 _qv2))),1)
@[reducible] private def _qRP:QR×Nat:=((.le (.a (.m 86 (.k 0)) (.m 76 (.k 0))) (.a (.a (.a (.s (.a (.s (.s (.a (.m 10 (.d _qv10 2)) (.m 66 (.s (.a _qv0 _qv1) _qv8))) (.m 76 (.s _qv1 (.m 2 _qv8)))) (.m 45 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 79 (.a _qv5 _qv3))) (.m 104 _qv2)) (.m 30 (.k (-64)))) (.m 23 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 5 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8)))),8)
@[reducible] private def _qRQ:QR×Nat:=((.le (.k 0) _qv21),1)
@[reducible] private def _qRR:QR×Nat:=((.le (.a (.m 8559 (.k 0)) (.m 7520 (.k 0))) (.a (.a (.a (.a (.s (.a (.s (.s (.a (.m 1039 (.d _qv10 2)) (.m 6481 (.s (.a _qv0 _qv1) _qv8))) (.m 7519 (.s _qv1 (.m 2 _qv8)))) (.m 4577 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 1039 (.a _qv5 _qv3))) (.m 9560 _qv2)) (.m 3052 (.k (-16)))) (.m 14000 (.d (.m 13 (.s _qv1 (.m 2 _qv8))) 25))) (.m 2288 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 520 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8)))),200)
@[reducible] private def _qRS:QR×Nat:=((.le (.a (.m 154 (.k 0)) (.m 136 (.k 0))) (.a (.a (.a (.s (.a (.s (.s (.a (.m 18 (.d _qv10 2)) (.m 118 (.s (.a _qv0 _qv1) _qv8))) (.m 135 (.s _qv1 (.m 2 _qv8)))) (.m 79 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 270 (.a _qv5 _qv3))) (.m 270 _qv2)) (.m 53 (.k (-8)))) (.m 39 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 9 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8)))),8)
@[reducible] private def _qRT:QR×Nat:=((.le (.a (.m 4518 (.k 0)) (.m 4000 (.k 0))) (.a (.a (.a (.s (.a (.s (.s (.a (.m 518 (.d _qv10 2)) (.m 3482 (.s (.a _qv0 _qv1) _qv8))) (.m 4000 (.s _qv1 (.m 2 _qv8)))) (.m 2329 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 4000 (.a _qv5 _qv3))) (.m 4000 _qv2)) (.m 1553 (.k (-8)))) (.m 1165 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 259 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8)))),8)
@[reducible] private def _qRU:QR×Nat:=((.le (.k 18624) (.s _qv1 (.m 2 _qv8))),1)
@[reducible] private def _qRV:QR×Nat:=((.lt (.s (.s (.a (.a (.m 1000000 _qv6) (.m 2143824 _qv5)) (.m 1071734 _qv3)) (.m 1075335 _qv2)) (.m 123822 _qv12)) (.k 279936805965)),1)
@[reducible] private def _qRW:QR×Nat:=((.le (.s _qv1 (.m 2 _qv8)) (.k 11904)),1)
@[reducible] private def _qRX:QR×Nat:=((.le (.s _qv1 (.m 2 _qv8)) (.k 8192)),1)
@[reducible] private def _qRY:QR×Nat:=((.le (.a (.m 169913 (.k 0)) (.m 150001 (.k 0))) (.a (.a (.a (.a (.s (.a (.s (.s (.a (.m 19912 (.d _qv10 2)) (.m 130089 (.s (.a _qv0 _qv1) _qv8))) (.m 150000 (.s _qv1 (.m 2 _qv8)))) (.m 89602 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 73500 (.a _qv5 _qv3))) (.m 300000 _qv2)) (.m 59735 (.k (-32)))) (.m 300000 (.d (.a (.k 400) (.m 2 (.s _qv1 (.m 2 _qv8)))) 5))) (.m 44801 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 9956 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8)))),40)
@[reducible] private def _qRZ:QR×Nat:=((.le (.a (.m 8559 (.k 0)) (.m 7520 (.k 0))) (.a (.a (.a (.a (.s (.a (.s (.s (.a (.m 1039 (.d _qv10 2)) (.m 6481 (.s (.a _qv0 _qv1) _qv8))) (.m 7519 (.s _qv1 (.m 2 _qv8)))) (.m 4577 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 1039 (.a _qv5 _qv3))) (.m 9560 _qv2)) (.m 3052 (.k (-16)))) (.m 14000 (.d (.m 11 (.s _qv1 (.m 2 _qv8))) 20))) (.m 2288 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 520 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8)))),40)
@[reducible] private def _qR0:QR×Nat:=((.le (.a _qv6 (.m 3 (.a _qv5 _qv3))) (.k 348200)),1)
@[reducible] private def _qR1:QR×Nat:=((.le (.a (.m 47 (.k 0)) (.m 41 (.k 0))) (.a (.a (.a (.s (.a (.s (.s (.a (.m 6 (.d _qv10 2)) (.m 35 (.s (.a _qv0 _qv1) _qv8))) (.m 40 (.s _qv1 (.m 2 _qv8)))) (.m 24 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 52 (.a _qv5 _qv3))) (.m 80 _qv2)) (.m 16 (.k (-256)))) (.m 12 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 3 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8)))),8)
@[reducible] private def _qR2:QR×Nat:=((.le (.a (.m 6 (.k 0)) (.m 5 (.k 0))) (.a (.a (.s (.s (.a (.s (.s (.a (.d _qv10 2) (.m 4 (.s (.a _qv0 _qv1) _qv8))) (.s _qv1 (.m 2 _qv8))) (.m 3 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 4 (.a _qv5 _qv3))) (.m 8 _qv2)) (.m 16 (.k 1))) (.m 2 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8))),8)
@[reducible] private def _qR3:QR×Nat:=((.le (.a (.m 6140 (.k 0)) (.m 5424 (.k 0))) (.a (.a (.a (.s (.s (.a (.s (.s (.a (.m 716 (.d _qv10 2)) (.m 4708 (.s (.a _qv0 _qv1) _qv8))) (.m 4708 (.s _qv1 (.m 2 _qv8)))) (.m 3222 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 716 (.a _qv5 _qv3))) (.m 4708 _qv2)) (.m 137472 (.k 1))) (.m 4708 (.d (.s _qv1 (.m 2 _qv8)) 3))) (.m 1611 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 358 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8)))),24)
@[reducible] private def _qR4:QR×Nat:=((.le _qv19 _qv20),1)
@[reducible] private def _qR5:QR×Nat:=((.le _qv2 (.k 21750)),1)
@[reducible] private def _qR6:QR×Nat:=((.le (.a (.m 22 (.k 0)) (.m 19 (.k 0))) (.a (.a (.a (.a (.s (.a (.s (.s (.a (.m 3 (.d _qv10 2)) (.m 16 (.s (.a _qv0 _qv1) _qv8))) (.m 19 (.s _qv1 (.m 2 _qv8)))) (.m 11 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 25 (.a _qv5 _qv3))) (.m 38 _qv2)) (.m 8 (.k (-16)))) (.m 7 (.d (.m 13 (.s _qv1 (.m 2 _qv8))) 25))) (.m 5 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 2 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8)))),200)
@[reducible] private def _qR7:QR×Nat:=((.lt (.s (.s (.a (.a (.m 1000000 _qv6) (.m 2350477 _qv5)) (.m 1175133 _qv3)) (.m 1103560 _qv2)) (.m 85519 _qv12)) (.k 290135000000)),1)
@[reducible] private def _qR8:QR×Nat:=((.le (.s _qv1 (.m 2 _qv8)) (.k 18560)),1)
@[reducible] private def _qR9:QR×Nat:=((.le (.a (.m 86 (.k 0)) (.m 76 (.k 0))) (.a (.a (.a (.s (.a (.s (.s (.a (.m 10 (.d _qv10 2)) (.m 66 (.s (.a _qv0 _qv1) _qv8))) (.m 75 (.s _qv1 (.m 2 _qv8)))) (.m 44 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 96 (.a _qv5 _qv3))) (.m 150 _qv2)) (.m 30 (.k (-32)))) (.m 22 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 5 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8)))),8)
@[reducible] private def _qRba:QR×Nat:=((.le (.s _qv1 (.m 2 _qv8)) (.k 3584)),1)
@[reducible] private def _qRbb:QR×Nat:=((.le (.a (.m 6 (.k 0)) (.m 5 (.k 0))) (.a (.a (.a (.s (.s (.a (.s (.a (.d _qv10 2) (.m 4 (.s (.a _qv0 _qv1) _qv8))) (.m 3 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.a _qv5 _qv3)) (.m 9 _qv2)) (.m 32 (.k 1))) (.m 2 (.d (.m 11 (.s _qv1 (.m 2 _qv8))) 20))) (.m 2 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8))),40)
@[reducible] private def _qRbc:QR×Nat:=((.le (.a (.m 41 (.k 0)) (.m 36 (.k 0))) (.a (.a (.a (.a (.s (.a (.s (.s (.a (.m 5 (.d _qv10 2)) (.m 31 (.s (.a _qv0 _qv1) _qv8))) (.m 36 (.s _qv1 (.m 2 _qv8)))) (.m 21 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 19 (.a _qv5 _qv3))) (.m 50 _qv2)) (.m 14 (.k (-16)))) (.m 1 (.d (.a (.k 13056) (.m 128 (.s _qv1 (.m 2 _qv8)))) 255))) (.m 11 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 3 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8)))),2040)
@[reducible] private def _qRbd:QR×Nat:=((.le (.k 12032) (.s _qv1 (.m 2 _qv8))),1)
@[reducible] private def _qRbe:QR×Nat:=((.le (.a (.m 7925 _qv16) (.m 7001 (.a (.m 2 _qv14) _qv15))) (.a (.a (.a (.s (.a (.s (.s (.a (.m 924 (.d _qv10 2)) (.m 6077 (.s (.a _qv0 _qv1) _qv8))) (.m 7000 (.s _qv1 (.m 2 _qv8)))) (.m 4155 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 1847 (.a _qv5 _qv3))) (.m 14000 _qv2)) (.m 2770 (.k (-128)))) (.m 2078 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 462 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8)))),8)
@[reducible] private def _qRbf:QR×Nat:=((.le (.a (.m 7490 (.k 0)) (.m 6612 (.k 0))) (.a (.a (.a (.a (.s (.a (.s (.s (.a (.m 878 (.d _qv10 2)) (.m 5734 (.s (.a _qv0 _qv1) _qv8))) (.m 6612 (.s _qv1 (.m 2 _qv8)))) (.m 3949 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 6101 (.a _qv5 _qv3))) (.m 8000 _qv2)) (.m 2633 (.k (-32)))) (.m 8000 (.d (.a (.k 400) (.m 2 (.s _qv1 (.m 2 _qv8)))) 5))) (.m 1975 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 439 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8)))),40)
@[reducible] private def _qRbg:QR×Nat:=((.lt (.s (.s (.a (.a (.m 1000000 _qv6) (.m 2244772 _qv5)) (.m 1122289 _qv3)) (.m 1101832 _qv2)) (.m 109671 _qv12)) (.k 282908000000)),1)
@[reducible] private def _qRbh:QR×Nat:=((.le (.a (.m 169913 (.k 0)) (.m 150001 (.k 0))) (.a (.a (.a (.a (.s (.a (.s (.s (.a (.m 19912 (.d _qv10 2)) (.m 130089 (.s (.a _qv0 _qv1) _qv8))) (.m 150000 (.s _qv1 (.m 2 _qv8)))) (.m 89602 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 73500 (.a _qv5 _qv3))) (.m 300000 _qv2)) (.m 59735 (.k (-32)))) (.m 300000 (.s _qv1 (.m 2 _qv8)))) (.m 44801 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 9956 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8)))),8)
@[reducible] private def _qRbi:QR×Nat:=((.le (.a (.m 85 (.k 0)) (.m 75 (.k 0))) (.a (.a (.a (.a (.s (.a (.s (.s (.a (.m 10 (.d _qv10 2)) (.m 65 (.s (.a _qv0 _qv1) _qv8))) (.m 75 (.s _qv1 (.m 2 _qv8)))) (.m 44 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 96 (.a _qv5 _qv3))) (.m 150 _qv2)) (.m 30 (.k (-64)))) (.m 140 (.d (.s _qv1 (.m 2 _qv8)) 3))) (.m 22 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 5 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8)))),24)
@[reducible] private def _qRbj:QR×Nat:=((.le (.a (.m 154 (.k 0)) (.m 136 (.k 0))) (.a (.a (.a (.a (.s (.a (.s (.s (.a (.m 18 (.d _qv10 2)) (.m 118 (.s (.a _qv0 _qv1) _qv8))) (.m 136 (.s _qv1 (.m 2 _qv8)))) (.m 81 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 155 (.a _qv5 _qv3))) (.m 175 _qv2)) (.m 54 (.k (-64)))) (.m 133 (.d (.s _qv1 (.m 2 _qv8)) 3))) (.m 68 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 9 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8)))),24)
@[reducible] private def _qRbk:QR×Nat:=((.le (.a (.m 70564 (.k 0)) (.m 62376 (.k 0))) (.a (.a (.s (.s (.a (.s (.s (.a (.m 8188 (.d _qv10 2)) (.m 54188 (.s (.a _qv0 _qv1) _qv8))) (.m 62376 (.s _qv1 (.m 2 _qv8)))) (.m 36846 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 81699 (.a _qv5 _qv3))) (.m 124752 _qv2)) (.m 1572096 (.k 1))) (.m 18423 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 4094 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8)))),8)
@[reducible] private def _qRbl:QR×Nat:=((.le (.k 195350) _qv12),1)
@[reducible] private def _qRbm:QR×Nat:=((.le (.a (.m 22 (.k 0)) (.m 19 (.k 0))) (.a (.a (.a (.a (.s (.a (.s (.s (.a (.m 3 (.d _qv10 2)) (.m 16 (.s (.a _qv0 _qv1) _qv8))) (.m 19 (.s _qv1 (.m 2 _qv8)))) (.m 11 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 25 (.a _qv5 _qv3))) (.m 38 _qv2)) (.m 8 (.k (-16)))) (.m 7 (.d (.a (.k 13056) (.m 128 (.s _qv1 (.m 2 _qv8)))) 255))) (.m 5 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 2 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8)))),2040)
@[reducible] private def _qRbn:QR×Nat:=((.le (.a (.m 17598 (.k 0)) (.m 15576 (.k 0))) (.a (.a (.a (.s (.a (.s (.s (.a (.m 2022 (.d _qv10 2)) (.m 13554 (.s (.a _qv0 _qv1) _qv8))) (.m 15576 (.s _qv1 (.m 2 _qv8)))) (.m 9097 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 20000 (.a _qv5 _qv3))) (.m 18899 _qv2)) (.m 6065 (.k (-16)))) (.m 4549 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 1011 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8)))),8)
@[reducible] private def _qRbo:QR×Nat:=((.le (.a (.m 6 _qv16) (.m 5 (.a (.m 2 _qv14) _qv15))) (.a (.a (.a (.s (.s (.a (.s (.a (.d _qv10 2) (.m 4 (.s (.a _qv0 _qv1) _qv8))) (.m 3 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.a _qv5 _qv3)) (.m 9 _qv2)) (.m 32 (.k 1))) (.m 2 (.d (.m 11 (.s _qv1 (.m 2 _qv8))) 20))) (.m 2 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8))),40)
@[reducible] private def _qRbp:QR×Nat:=((.le (.a (.a _qv5 _qv3) _qv2) (.k 24100)),1)
@[reducible] private def _qRbq:QR×Nat:=((.le (.k 0) _qv22),1)
@[reducible] private def _qRbr:QR×Nat:=((.le _qv22 _qv5),1)
@[reducible] private def _qRbs:QR×Nat:=((.le (.a _qv12 (.m 4 _qv14)) _qv4),1)
@[reducible] private def _qRbt:QR×Nat:=((.le (.a (.m 280652 (.k 0)) (.m 247934 (.k 0))) (.a (.a (.a (.s (.a (.s (.s (.a (.m 32718 (.d _qv10 2)) (.m 215216 (.s (.a _qv0 _qv1) _qv8))) (.m 247934 (.s _qv1 (.m 2 _qv8)))) (.m 147038 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 32718 (.a _qv5 _qv3))) (.m 300000 _qv2)) (.m 98026 (.k (-256)))) (.m 73519 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 16359 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8)))),8)
@[reducible] private def _qRbu:QR×Nat:=((.le (.a (.m 6502 (.k 0)) (.m 5744 (.k 0))) (.a (.a (.a (.s (.a (.s (.s (.a (.m 758 (.d _qv10 2)) (.m 4986 (.s (.a _qv0 _qv1) _qv8))) (.m 5744 (.s _qv1 (.m 2 _qv8)))) (.m 3410 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 5183 (.a _qv5 _qv3))) (.m 7000 _qv2)) (.m 2274 (.k (-256)))) (.m 1705 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 379 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8)))),8)
@[reducible] private def _qRbv:QR×Nat:=((.le (.a (.m 245 (.k 0)) (.m 215 (.k 0))) (.a (.a (.a (.a (.s (.a (.s (.s (.a (.m 30 (.d _qv10 2)) (.m 185 (.s (.a _qv0 _qv1) _qv8))) (.m 194 (.s _qv1 (.m 2 _qv8)))) (.m 132 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 270 (.a _qv5 _qv3))) (.m 259 _qv2)) (.m 88 (.k (-8)))) (.m 250 (.d (.a (.k 17408) (.s _qv1 (.m 2 _qv8))) 3))) (.m 66 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 15 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8)))),24)
@[reducible] private def _qRbw:QR×Nat:=((.le (.a (.m 35 (.k 0)) (.m 31 (.k 0))) (.a (.a (.a (.s (.a (.s (.s (.a (.m 4 (.d _qv10 2)) (.m 27 (.s (.a _qv0 _qv1) _qv8))) (.m 31 (.s _qv1 (.m 2 _qv8)))) (.m 18 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 37 (.a _qv5 _qv3))) (.m 41 _qv2)) (.m 12 (.k (-8)))) (.m 9 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 4 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8)))),8)
@[reducible] private def _qRbx:QR×Nat:=((.le (.k 512) (.s _qv1 (.m 2 _qv8))),1)
@[reducible] private def _qRby:QR×Nat:=((.le (.a (.m 8 (.k 0)) (.m 7 (.k 0))) (.a (.a (.a (.a (.s (.a (.s (.s (.a (.m 1 (.d _qv10 2)) (.m 6 (.s (.a _qv0 _qv1) _qv8))) (.m 7 (.s _qv1 (.m 2 _qv8)))) (.m 4 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 2 (.a _qv5 _qv3))) (.m 14 _qv2)) (.m 3 (.k (-64)))) (.m 13 (.d (.s _qv1 (.m 2 _qv8)) 3))) (.m 2 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 1 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8)))),24)
@[reducible] private def _qRbz:QR×Nat:=((.lt (.d (.s (.s (.a (.a (.m 1000000 _qv6) (.m 2387812 _qv5)) (.m 1193814 _qv3)) (.m 1107063 _qv2)) (.m 79247 _qv12)) 1000000) (.k 292608)),1000000)
@[reducible] private def _qRbA:QR×Nat:=((.le (.a (.m 880943 (.k 0)) (.m 778320 (.k 0))) (.a (.a (.a (.s (.a (.s (.s (.a (.m 102623 (.d _qv10 2)) (.m 675697 (.s (.a _qv0 _qv1) _qv8))) (.m 778316 (.s _qv1 (.m 2 _qv8)))) (.m 461795 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 1000000 (.a _qv5 _qv3))) (.m 942298 _qv2)) (.m 307865 (.k (-64)))) (.m 230898 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 51311 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8)))),8)
@[reducible] private def _qRbB:QR×Nat:=((.le (.a (.m 6495 _qv16) (.m 5743 (.a (.m 2 _qv14) _qv15))) (.a (.a (.a (.s (.a (.s (.s (.a (.m 752 (.d _qv10 2)) (.m 4991 (.s (.a _qv0 _qv1) _qv8))) (.m 5743 (.s _qv1 (.m 2 _qv8)))) (.m 3384 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 5239 (.a _qv5 _qv3))) (.m 7000 _qv2)) (.m 2256 (.k (-32)))) (.m 1692 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 376 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8)))),8)
@[reducible] private def _qRbC:QR×Nat:=((.le (.s _qv1 (.m 2 _qv8)) (.k 14208)),1)
@[reducible] private def _qRbD:QR×Nat:=((.le (.a (.m 8559 (.k 0)) (.m 7520 (.k 0))) (.a (.a (.a (.a (.s (.a (.s (.s (.a (.m 1039 (.d _qv10 2)) (.m 6481 (.s (.a _qv0 _qv1) _qv8))) (.m 7519 (.s _qv1 (.m 2 _qv8)))) (.m 4577 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 1039 (.a _qv5 _qv3))) (.m 9560 _qv2)) (.m 3052 (.k (-16)))) (.m 14000 (.d (.a (.k 13056) (.m 128 (.s _qv1 (.m 2 _qv8)))) 255))) (.m 2288 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 520 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8)))),2040)
@[reducible] private def _qRbE:QR×Nat:=((.le (.a _qv5 _qv3) (.k 19610)),1)
@[reducible] private def _qRbF:QR×Nat:=((.le (.k 0) _qv20),1)
@[reducible] private def _qRbG:QR×Nat:=((.le (.a (.m 22 _qv16) (.m 19 (.a (.m 2 _qv14) _qv15))) (.a (.a (.a (.a (.s (.a (.s (.s (.a (.m 3 (.d _qv10 2)) (.m 16 (.s (.a _qv0 _qv1) _qv8))) (.m 19 (.s _qv1 (.m 2 _qv8)))) (.m 11 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 25 (.a _qv5 _qv3))) (.m 38 _qv2)) (.m 8 (.k (-16)))) (.m 7 (.d (.a (.k 13056) (.m 128 (.s _qv1 (.m 2 _qv8)))) 255))) (.m 5 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 2 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8)))),2040)
@[reducible] private def _qRbH:QR×Nat:=((.le (.a (.m 1000 _qv6) (.m 1317 (.a _qv5 _qv3))) (.a (.k 321267000) (.m 1145 _qv2))),1)
@[reducible] private def _qRbI:QR×Nat:=((.le (.a (.m 1213 (.k 0)) (.m 1071 (.k 0))) (.a (.a (.a (.a (.s (.a (.s (.s (.a (.m 142 (.d _qv10 2)) (.m 929 (.s (.a _qv0 _qv1) _qv8))) (.m 1071 (.s _qv1 (.m 2 _qv8)))) (.m 637 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 1376 (.a _qv5 _qv3))) (.m 1296 _qv2)) (.m 425 (.k (-256)))) (.m 2000 (.k 1))) (.m 319 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 71 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8)))),8)
@[reducible] private def _qRbJ:QR×Nat:=((.le (.a (.m 109 _qv16) (.m 96 (.a (.m 2 _qv14) _qv15))) (.a (.a (.a (.a (.s (.a (.s (.s (.a (.m 13 (.d _qv10 2)) (.m 83 (.s (.a _qv0 _qv1) _qv8))) (.m 96 (.s _qv1 (.m 2 _qv8)))) (.m 57 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 13 (.a _qv5 _qv3))) (.m 132 _qv2)) (.m 38 (.k (-256)))) (.m 23 (.k 1))) (.m 34 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 7 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8)))),8)
@[reducible] private def _qRbK:QR×Nat:=((.le (.a (.m 6502 _qv16) (.m 5744 (.a (.m 2 _qv14) _qv15))) (.a (.a (.a (.s (.a (.s (.s (.a (.m 758 (.d _qv10 2)) (.m 4986 (.s (.a _qv0 _qv1) _qv8))) (.m 5744 (.s _qv1 (.m 2 _qv8)))) (.m 3410 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 5183 (.a _qv5 _qv3))) (.m 7000 _qv2)) (.m 2274 (.k (-256)))) (.m 1705 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 379 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8)))),8)
@[reducible] private def _qRbL:QR×Nat:=((.le (.a (.m 4518 _qv16) (.m 4000 (.a (.m 2 _qv14) _qv15))) (.a (.a (.a (.s (.a (.s (.s (.a (.m 518 (.d _qv10 2)) (.m 3482 (.s (.a _qv0 _qv1) _qv8))) (.m 4000 (.s _qv1 (.m 2 _qv8)))) (.m 2329 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 4000 (.a _qv5 _qv3))) (.m 4000 _qv2)) (.m 1553 (.k (-8)))) (.m 1165 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 259 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8)))),8)
@[reducible] private def _qRbM:QR×Nat:=((.le (.a (.m 58 (.k 0)) (.m 51 (.k 0))) (.a (.a (.a (.s (.a (.s (.s (.a (.m 7 (.d _qv10 2)) (.m 44 (.s (.a _qv0 _qv1) _qv8))) (.m 51 (.s _qv1 (.m 2 _qv8)))) (.m 30 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 58 (.a _qv5 _qv3))) (.m 64 _qv2)) (.m 20 (.k (-32)))) (.m 15 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 4 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8)))),8)
@[reducible] private def _qRbN:QR×Nat:=((.le (.a (.m 7490 _qv16) (.m 6612 (.a (.m 2 _qv14) _qv15))) (.a (.a (.a (.a (.s (.a (.s (.s (.a (.m 878 (.d _qv10 2)) (.m 5734 (.s (.a _qv0 _qv1) _qv8))) (.m 6612 (.s _qv1 (.m 2 _qv8)))) (.m 3949 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 6101 (.a _qv5 _qv3))) (.m 8000 _qv2)) (.m 2633 (.k (-32)))) (.m 8000 (.d (.a (.k 400) (.m 2 (.s _qv1 (.m 2 _qv8)))) 5))) (.m 1975 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 439 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8)))),40)
@[reducible] private def _qRbO:QR×Nat:=((.le (.a (.a (.a (.m 2 _qv13) (.m 3 (.s _qv1 (.m 2 _qv8)))) (.m 2 _qv5)) (.m 2 _qv3)) (.k 174500)),1)
@[reducible] private def _qRbP:QR×Nat:=((.le (.a (.m 44078 _qv16) (.m 38916 (.a (.m 2 _qv14) _qv15))) (.a (.a (.a (.a (.s (.a (.s (.s (.a (.m 5162 (.d _qv10 2)) (.m 33754 (.s (.a _qv0 _qv1) _qv8))) (.m 38916 (.s _qv1 (.m 2 _qv8)))) (.m 23229 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 50000 (.a _qv5 _qv3))) (.m 47115 _qv2)) (.m 15486 (.k (-64)))) (.m 41953 (.d (.s _qv1 (.m 2 _qv8)) 3))) (.m 11615 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 2581 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8)))),24)
@[reducible] private def _qRbQ:QR×Nat:=((.le (.a (.m 880943 _qv16) (.m 778320 (.a (.m 2 _qv14) _qv15))) (.a (.a (.a (.s (.a (.s (.s (.a (.m 102623 (.d _qv10 2)) (.m 675697 (.s (.a _qv0 _qv1) _qv8))) (.m 778316 (.s _qv1 (.m 2 _qv8)))) (.m 461795 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 1000000 (.a _qv5 _qv3))) (.m 942298 _qv2)) (.m 307865 (.k (-64)))) (.m 230898 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 51311 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8)))),8)
@[reducible] private def _qRbR:QR×Nat:=((.le (.a (.m 6697 (.k 0)) (.m 5899 (.k 0))) (.a (.a (.a (.a (.s (.a (.s (.s (.a (.m 798 (.d _qv10 2)) (.m 5101 (.s (.a _qv0 _qv1) _qv8))) (.m 5899 (.s _qv1 (.m 2 _qv8)))) (.m 3591 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 6665 (.a _qv5 _qv3))) (.m 7143 _qv2)) (.m 2394 (.k (-16)))) (.m 11000 (.d (.a (.k 13056) (.m 128 (.s _qv1 (.m 2 _qv8)))) 255))) (.m 1796 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 399 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8)))),2040)
@[reducible] private def _qRbS:QR×Nat:=((.le (.a (.m 17 (.k 0)) (.m 15 (.k 0))) (.a (.a (.a (.a (.s (.a (.s (.s (.a (.m 2 (.d _qv10 2)) (.m 13 (.s (.a _qv0 _qv1) _qv8))) (.m 15 (.s _qv1 (.m 2 _qv8)))) (.m 9 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 18 (.a _qv5 _qv3))) (.m 19 _qv2)) (.m 6 (.k (-16)))) (.m 18 (.d (.a (.k 13056) (.m 128 (.s _qv1 (.m 2 _qv8)))) 255))) (.m 5 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 1 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8)))),2040)
@[reducible] private def _qRbT:QR×Nat:=((.le (.a (.m 22 (.k 0)) (.m 19 (.k 0))) (.a (.a (.a (.a (.s (.a (.s (.s (.a (.m 3 (.d _qv10 2)) (.m 16 (.s (.a _qv0 _qv1) _qv8))) (.m 19 (.s _qv1 (.m 2 _qv8)))) (.m 11 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 25 (.a _qv5 _qv3))) (.m 38 _qv2)) (.m 8 (.k (-16)))) (.m 7 (.s _qv1 (.m 2 _qv8)))) (.m 5 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 2 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8)))),8)
@[reducible] private def _qRbU:QR×Nat:=((.le (.a (.m 6697 _qv16) (.m 5899 (.a (.m 2 _qv14) _qv15))) (.a (.a (.a (.a (.s (.a (.s (.s (.a (.m 798 (.d _qv10 2)) (.m 5101 (.s (.a _qv0 _qv1) _qv8))) (.m 5899 (.s _qv1 (.m 2 _qv8)))) (.m 3591 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 6665 (.a _qv5 _qv3))) (.m 7143 _qv2)) (.m 2394 (.k (-16)))) (.m 11000 (.d (.m 13 (.s _qv1 (.m 2 _qv8))) 25))) (.m 1796 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 399 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8)))),200)
@[reducible] private def _qRbV:QR×Nat:=((.le (.a (.m 6697 _qv16) (.m 5899 (.a (.m 2 _qv14) _qv15))) (.a (.a (.a (.a (.s (.a (.s (.s (.a (.m 798 (.d _qv10 2)) (.m 5101 (.s (.a _qv0 _qv1) _qv8))) (.m 5899 (.s _qv1 (.m 2 _qv8)))) (.m 3591 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 6665 (.a _qv5 _qv3))) (.m 7143 _qv2)) (.m 2394 (.k (-16)))) (.m 11000 (.d (.a (.k 13056) (.m 128 (.s _qv1 (.m 2 _qv8)))) 255))) (.m 1796 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 399 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8)))),2040)
@[reducible] private def _qRbW:QR×Nat:=((.le (.a (.m 41 _qv16) (.m 36 (.a (.m 2 _qv14) _qv15))) (.a (.a (.a (.a (.s (.a (.s (.s (.a (.m 5 (.d _qv10 2)) (.m 31 (.s (.a _qv0 _qv1) _qv8))) (.m 36 (.s _qv1 (.m 2 _qv8)))) (.m 21 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 19 (.a _qv5 _qv3))) (.m 50 _qv2)) (.m 14 (.k (-16)))) (.m 1 (.s _qv1 (.m 2 _qv8)))) (.m 11 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 3 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8)))),8)
@[reducible] private def _qRbX:QR×Nat:=((.le (.a (.m 1000 _qv6) (.m 1240 (.a (.m 2 _qv5) _qv3))) (.a (.k 317774000) (.m 1170 _qv2))),1)
@[reducible] private def _qRbY:QR×Nat:=((.le (.a (.m 137 (.k 0)) (.m 121 (.k 0))) (.a (.a (.a (.a (.s (.a (.s (.s (.a (.m 16 (.d _qv10 2)) (.m 105 (.s (.a _qv0 _qv1) _qv8))) (.m 121 (.s _qv1 (.m 2 _qv8)))) (.m 72 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 147 (.a _qv5 _qv3))) (.m 165 _qv2)) (.m 48 (.k (-128)))) (.m 172 (.d (.s _qv1 (.m 2 _qv8)) 8))) (.m 36 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 8 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8)))),8)
@[reducible] private def _qRbZ:QR×Nat:=((.le (.a (.m 5664 (.k 0)) (.m 5003 (.k 0))) (.a (.a (.a (.a (.s (.a (.a (.a (.a (.a (.m 661 (.d _qv10 2)) (.m 4342 (.s (.a _qv0 _qv1) _qv8))) (.m (-4999) (.s _qv1 (.m 2 _qv8)))) (.m (-2971) (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 6551 (.a _qv5 _qv3))) (.m (-9999) _qv2)) (.k 507136)) (.m 10001 (.k 1))) (.m 1487 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 331 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8))) (.m 0 _qv19))),8)
@[reducible] private def _qRb0:QR×Nat:=((.le (.a (.m 86 (.k 0)) (.m 76 (.k 0))) (.a (.a (.a (.s (.a (.s (.s (.a (.m 10 (.d _qv10 2)) (.m 66 (.s (.a _qv0 _qv1) _qv8))) (.m 76 (.s _qv1 (.m 2 _qv8)))) (.m 45 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 93 (.a _qv5 _qv3))) (.m 100 _qv2)) (.m 30 (.k (-256)))) (.m 28 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 5 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8)))),8)
@[reducible] private def _qRb1:QR×Nat:=((.le (.a (.m 88192 _qv16) (.m 77882 (.a (.m 2 _qv14) _qv15))) (.a (.a (.a (.a (.s (.a (.s (.s (.a (.m 10310 (.d _qv10 2)) (.m 67572 (.s (.a _qv0 _qv1) _qv8))) (.m 77881 (.s _qv1 (.m 2 _qv8)))) (.m 46395 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 100000 (.a _qv5 _qv3))) (.m 94498 _qv2)) (.m 30930 (.k (-128)))) (.m 100000 (.s (.d (.s _qv1 (.m 2 _qv8)) 8) (.k 127)))) (.m 23198 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 5155 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8)))),8)
@[reducible] private def _qRb2:QR×Nat:=((.lt (.s (.s (.a (.a (.m 1000000 _qv6) (.m 2355321 _qv5)) (.m 1177491 _qv3)) (.m 1093916 _qv2)) (.m 82106 _qv12)) (.k 291528000000)),1)
@[reducible] private def _qRb3:QR×Nat:=((.lt (.s (.s (.a (.a (.m 1000000 _qv6) (.m 2378381 _qv5)) (.m 1189100 _qv3)) (.m 1098466 _qv2)) (.m 78933 _qv12)) (.k 293160000000)),1)
@[reducible] private def _qRb4:QR×Nat:=((.le (.a (.m 6 (.k 0)) (.m 5 (.k 0))) (.a (.a (.s (.s (.a (.s (.s (.a (.d _qv10 2) (.m 4 (.s (.a _qv0 _qv1) _qv8))) (.s _qv1 (.m 2 _qv8))) (.m 3 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 4 (.a _qv5 _qv3))) (.m 7 _qv2)) (.m 16 (.k 1))) (.m 2 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8))),8)
@[reducible] private def _qRb5:QR×Nat:=((.le (.a (.m 6 (.k 0)) (.m 5 (.k 0))) (.a (.a (.a (.s (.s (.a (.s (.s (.a (.d _qv10 2) (.m 4 (.s (.a _qv0 _qv1) _qv8))) (.m 4 (.s _qv1 (.m 2 _qv8)))) (.m 3 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 4 (.a _qv5 _qv3))) (.m 8 _qv2)) (.m 16 (.k 1))) (.m 3 (.s _qv1 (.m 2 _qv8)))) (.m 2 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8))),8)
@[reducible] private def _qRb6:QR×Nat:=((.le (.s _qv1 (.m 2 _qv8)) (.k 2560)),1)
@[reducible] private def _qRb7:QR×Nat:=((.le (.a (.m 245 _qv16) (.m 215 (.a (.m 2 _qv14) _qv15))) (.a (.a (.a (.a (.s (.a (.s (.s (.a (.m 30 (.d _qv10 2)) (.m 185 (.s (.a _qv0 _qv1) _qv8))) (.m 194 (.s _qv1 (.m 2 _qv8)))) (.m 132 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 270 (.a _qv5 _qv3))) (.m 259 _qv2)) (.m 88 (.k (-8)))) (.m 250 (.d (.a (.k 17408) (.s _qv1 (.m 2 _qv8))) 3))) (.m 66 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 15 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8)))),24)
@[reducible] private def _qL0:List QItem:=[⟨[_qRe,_qRi,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRk,_qRF,_qRj,_qRbf],(.le (.a _qv5 _qv3) (.k 19610) 1 4714396 (.b 0 16945396 1 44780 2 878000 3 5726750 (.b 4 5734000 5 878000 6 1315500 7 5734000 (.b 8 3625 9 14500 10 13282 11 50 .z))))⟩,⟨[_qRe,_qRh,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRw,_qRX,_qRY],(.le _qv2 (.k 21750) 1 119998800 (.b 0 309002550 1 117751275 2 9956000 3 65044500 (.b 4 65044500 5 9956000 6 14933500 7 65044500 (.a 8 150001 (.a 9 47489250 (.a 10 25 .z))))))⟩,⟨[_qRN,_qRe,_qRh,_qRi,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRp,_qRbg],(.le (.k 195350) _qv12 1 629840553 (.b 0 125000 1 7652725596 2 1206305727 3 672178824 (.b 4 376000000 5 2495500000 6 2495500000 7 376000000 (.b 8 6119000000 9 2495500000 10 2777500000 11 5743 .z))))⟩,⟨[_qRt,_qRe,_qRi,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRo,_qRX,_qRY],(.le (.a (.a _qv5 _qv3) _qv2) (.k 24100) 1 4247217015000 (.b 0 538617590760 1 6924844165320 2 150097482240 3 362490393440 (.b 4 2906838401940 5 2368220811180 6 362490393440 7 543717385540 (.b 8 2368220811180 9 6000040 10 1729047500670 11 910231 .z))))⟩,⟨[_qRe,_qRh,_qRi,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRo,_qRX,_qRY],(.le (.a (.m 4 _qv6) (.m 5 (.a _qv5 _qv3))) (.a (.k 1048577) _qv12) 1 134654397690 (.b 0 2317683951630 1 586472910300 2 291407624310 3 63810393440 (.b 4 416885811180 5 416885811180 6 63810393440 7 95712385540 (.b 8 416885811180 9 1500010 10 304370000670 11 160231 .z))))⟩,⟨[_qRe,_qRh,_qRi,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRB,_qRX,_qRbf],(.le (.a _qv6 (.a _qv5 _qv3)) (.a (.k 106850) _qv12) 1 2237765280 (.b 0 49872416560 1 9595121020 2 1345317140 3 2046424840 (.b 4 13364692520 5 13364692520 6 2046424840 7 3066141090 (.b 8 13364692520 9 33060 10 16898155 11 116539 .z))))⟩,⟨[_qRe,_qRh,_qRi,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRx,_qRX,_qRbf],(.lt (.a (.m 2 _qv6) (.m 4 (.a _qv5 _qv3))) (.a (.m 3 _qv12) (.k 32500)) 1 818301120 (.b 0 31825901320 1 3588487495 2 858256430 3 1537588720 (.b 4 10041610160 5 10041610160 6 1537588720 7 2303756220 (.b 8 10041610160 9 24795 10 12696490 11 87562 .z))))⟩,⟨[_qRe,_qRi,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRv,_qRX,_qRY],(.le (.a _qv6 (.m 3 (.a _qv5 _qv3))) (.k 348200) 1 776008440 (.b 0 3177685320 1 491116280 2 115091360 3 751914420 (.b 4 751914420 5 115091360 6 172631260 7 751914420 (.a 8 2510020 (.a 9 548975730 (.a 10 289 .z))))))⟩,⟨[_qRbf,_qRY,_qRN,_qRe,_qRh,_qRc,_qRb,_qRd,_qRa,_qRk,_qRj,_qRo],(.le (.a (.a (.a (.a (.m 4 (.s _qv4 _qv12)) (.m 6 (.s _qv1 (.m 2 _qv8)))) (.m 8 _qv13)) (.m 8 (.a _qv5 _qv3))) (.m 12 (.a (.a _qv6 _qv5) _qv3))) (.a (.k 4380000) (.m 8 _qv2)) 1 52329650411160790110 (.b 0 19816534688123918 1 63982630194535 2 15019418722459675 3 11002806390550691166144 (.b 4 2150990928014550934272 5 2843535901819094720460 6 2738876600996773140240 7 418041427596038712640 (.b 8 2738876600996773140240 9 52329650411160790110 10 4820554957205931564 11 2331747057944760 .z))))⟩,⟨[_qRY,_qRN,_qRe,_qRh,_qRi,_qRc,_qRb,_qRd,_qRa,_qRk,_qRj],(.le (.a (.a (.a (.m 2 _qv13) (.m 3 (.s _qv1 (.m 2 _qv8)))) (.m 2 _qv5)) (.m 2 _qv3)) (.k 174500) 1 91017496000 (.b 0 230750 1 29967125 2 4941508771476 3 1412543318238 (.b 4 1105963226590 5 1153115670500 6 1198624418500 7 182030377000 (.a 8 1198624418500 (.a 9 22754374000 (.a 10 2761318821 .z))))))⟩,⟨[_qRY,_qRN,_qRe,_qRh,_qRi,_qRc,_qRb,_qRd,_qRa,_qRk,_qRy,_qRj,_qRz],(.fls (.b 0 34370023850 1 4225251970375 2 769630641009491996 3 214911642771707498 (.b 4 145502370472974890 5 193573978157703500 6 173776170989019500 7 26396388824435000 (.b 8 173776170989019500 9 3299634528114000 10 4399512704152000 11 188887184285991 (.a 12 273052488000 .z)))))⟩,⟨[_qRe,_qRi,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRO,_qRG,_qRN],(.le (.a _qv5 _qv3) (.k 19610) 1 2226900 (.b 0 7465900 1 125629 2 376000 3 2495500 (.b 4 2495500 5 376000 6 564000 7 2495500 (.a 8 5743 (.a 9 2777500 (.a 10 125 .z))))))⟩,⟨[_qRe,_qRh,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRw,_qRbh,_qR9],(.le _qv2 (.k 21750) 1 141450598800 (.b 0 266671321050 1 35432538525 2 11956942000 3 78724933500 (.b 4 78724933500 5 11956942000 6 17480291000 7 78724933500 (.a 8 181363751 (.a 9 35875 (.a 10 227489250 .z))))))⟩,⟨[_qRe,_qRh,_qRi,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRbg,_qRbh,_qR9],(.le (.k 195350) _qv12 1 19890343935921 (.b 0 211314026059772 1 7736298746039 2 159254715508168 3 11956942000000 (.b 4 78724933500000 5 78724933500000 6 11956942000000 7 17480291000000 (.b 8 78724933500000 9 181363751 10 35875000 11 227489250000 .z))))⟩,⟨[_qRbh,_qR9,_qRN,_qRe,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRj],(.le (.a (.a _qv5 _qv3) _qv2) (.k 24100) 1 440949312464570 (.b 0 231601906 1 465431987392 2 12957541439 3 1477659476300994 (.b 4 76040192753280 5 502073843358220 6 502073843358220 7 76040192753280 (.a 8 113128498747512 (.a 9 502073843358220 (.a 10 1156228072223 .z))))))⟩,⟨[_qRt,_qRe,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRH,_qRG,_qRbM,_qR9],(.le (.a (.m 4 _qv6) (.m 5 (.a _qv5 _qv3))) (.a (.k 1048577) _qv12) 1 3632576608 (.b 0 317993952 1 60368084608 2 2371396856 3 15570446904 (.b 4 15252452952 5 2371396856 6 3230079422 7 15252452952 (.b 8 50096 9 16883360821 10 45314352 11 27564875 .z))))⟩,⟨[_qRe,_qRh,_qRi,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRB,_qRG,_qRN],(.le (.a _qv6 (.a _qv5 _qv3)) (.a (.k 106850) _qv12) 1 388732184 (.b 0 8719647318 1 1722898731 2 281642067 3 350549312 (.b 4 2326584596 5 2326584596 6 350549312 7 525823968 (.b 8 2326584596 9 5743 10 2589496580 11 116539 .z))))⟩,⟨[_qRe,_qRh,_qRi,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRx,_qRG,_qRN],(.lt (.a (.m 2 _qv6) (.m 4 (.a _qv5 _qv3))) (.a (.m 3 _qv12) (.k 32500)) 1 568602944 (.b 0 22283042984 1 2662054769 2 740448866 3 1053545984 (.b 4 6992351072 5 6992351072 6 1053545984 7 1580318976 (.b 8 6992351072 9 17229 10 7782510560 11 350248 .z))))⟩,⟨[_qRG,_qRe,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRj,_qRw,((.le (.a (.m 5663 (.k 0)) (.m 5006 (.k 0))) (.a (.a (.a (.a (.s (.a (.a (.a (.a (.a (.m 657 (.d _qv10 2)) (.m 4349 (.s (.a _qv0 _qv1) _qv8))) (.m (-4999) (.s _qv1 (.m 2 _qv8)))) (.m (-2919) (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 658 (.a _qv5 _qv3))) (.m (-9999) _qv2)) (.k 62304)) (.m 1 (.s _qv1 (.m 2 _qv8)))) (.m 1461 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 329 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8))) (.m 0 _qv19))),8)],(.le (.a _qv6 (.m 3 (.a _qv5 _qv3))) (.k 348200) 1 276887600 (.b 0 201588225 1 885540000 2 27396900 3 181353300 (.b 4 181353300 5 27396900 6 40219650 7 181353300 (.a 8 65100 (.a 9 629288 (.a 10 10425 .z))))))⟩,⟨[_qRG,_qR9,_qRN,_qRe,_qRh,_qRc,_qRb,_qRd,_qRa,_qRk,_qRj,_qRo],(.le (.a (.a (.a (.a (.m 4 (.s _qv4 _qv12)) (.m 6 (.s _qv1 (.m 2 _qv8)))) (.m 8 _qv13)) (.m 8 (.a _qv5 _qv3))) (.m 12 (.a (.a _qv6 _qv5) _qv3))) (.a (.k 4380000) (.m 8 _qv2)) 1 968077424055 (.b 0 53250731067305 1 10168455275 2 2439455180 3 201754125518972 (.b 4 36164814348236 5 53321910254230 6 51385755406120 7 7724282481890 (.b 8 51385755406120 9 968077424055 10 90613608382 11 43136380 .z))))⟩,⟨[_qRe,_qRh,_qRi,_qRc,_qRb,_qRd,_qRa,_qRk,_qRG,_qRbM,_qRj],(.le (.a (.a (.a (.m 2 _qv13) (.m 3 (.s _qv1 (.m 2 _qv8)))) (.m 2 _qv5)) (.m 2 _qv3)) (.k 174500) 1 3500 (.b 0 137712 1 7356 2 4580 3 42250 (.b 4 44000 5 5500 6 44000 7 875 (.a 8 40750 (.a 9 250 (.a 10 102 .z))))))⟩,⟨[_qRG,_qRbh,_qRN,_qRe,_qRh,_qRc,_qRb,_qRd,_qRa,_qRk,_qRy,_qRj,_qRo],(.fls (.b 0 2472472615099466 1 156195009 2 146097924045 3 11812984723773416 (.b 4 2271073166750792 5 3336903347440728 6 2997975965737584 7 451902550824156 (.b 8 2997975965737584 9 56487896950524 10 75317195934032 11 2920131857760 (.a 12 5034067168 .z)))))⟩,⟨[_qRe,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRO,_qR3,_qRbx,_qRbi],(.le (.a _qv5 _qv3) (.k 19610) 1 9221141088 (.b 0 14367600000 1 731596560 2 4794403440 3 4794403440 (.b 4 731596560 5 1086687672 6 4794403440 7 11052000 (.a 8 60225 (.a 9 46562284 (.a 10 1784528 .z))))))⟩,⟨[_qRe,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRw,_qR3,_qRba,_qRbi],(.le _qv2 (.k 21750) 1 8911216800 (.b 0 14290322400 1 747174000 2 4856874000 3 4856874000 (.b 4 747174000 5 1083563400 6 4856874000 7 11208096 (.a 8 375 (.a 9 1528266700 (.a 10 6199600 .z))))))⟩,⟨[_qRbj,_qRe,_qRi,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRp,_qRbg,_qRo],(.le (.k 195350) _qv12 1 158989308084 (.b 0 493531250 1 1836305610588 2 310574773491 3 106602750000 (.b 4 698840250000 5 698840250000 6 106602750000 7 341523625000 (.b 8 698840250000 9 172242406250 10 722625 11 888261 .z))))⟩,⟨[_qRe,_qRh,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRv,_qRby,_qRba],(.le (.a (.a _qv5 _qv3) _qv2) (.k 24100) 1 17094 (.b 0 30078 1 3492 2 1500 3 9000 (.b 4 9000 5 1500 6 750 7 9000 (.a 8 21 (.a 9 125 (.a 10 2875 .z))))))⟩,⟨[_qRe,_qRh,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRbz,_qR3,_qRba,_qRbi],(.le (.a (.m 4 _qv6) (.m 5 (.a _qv5 _qv3))) (.a (.k 1048577) _qv12) 1 875837844000 (.b 0 15251098513536 1 2055032617536 2 501565174320 3 3272759137680 (.b 4 3272759137680 5 501565174320 6 735613226184 7 3272759137680 (.b 8 11052000 9 19422075 10 531741605452 11 2789089216 .z))))⟩,⟨[_qRe,_qRh,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRk,_qRF,_qRV,_qR3,_qRby],(.le (.a _qv6 (.a _qv5 _qv3)) (.a (.k 106850) _qv12) 1 401421018240 (.b 0 6021661236120 1 2551580958384 2 191580219384 3 1221732102666 (.b 4 1223119536432 5 191580219384 6 223763327196 7 1223119536432 (.b 8 693716883 9 2774867532 10 3241920 11 14894462 (.a 12 5300583490 .z)))))⟩,⟨[_qRe,_qRh,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRp,_qRbz,_qR3,_qRby],(.lt (.a (.m 2 _qv6) (.m 4 (.a _qv5 _qv3))) (.a (.m 3 _qv12) (.k 32500)) 1 81744865440 (.b 0 6555605769312 1 2860707318432 2 197685309168 3 1267849825392 (.b 4 1267849825392 5 197685309168 6 295187672272 7 1267849825392 (.b 8 27147767588 9 3094560 10 16532761 11 4636318888 .z))))⟩,⟨[_qRe,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRj,_qR3,_qRba,_qRbi],(.le (.a _qv6 (.m 3 (.a _qv5 _qv3))) (.k 348200) 1 4416145920 (.b 0 26470978848 1 1082029200 2 7066305840 3 7066305840 (.b 4 1082029200 5 1590897048 6 7066305840 7 20712816 (.a 8 51105 (.a 9 909832964 (.a 10 5357792 .z))))))⟩,⟨[_qRe,_qRh,_qRi,_qRc,_qRb,_qRd,_qRa,_qRk,_qRp,_qRbj,_qRj,_qRz],(.le (.a (.a (.a (.a (.m 4 (.s _qv4 _qv12)) (.m 6 (.s _qv1 (.m 2 _qv8)))) (.m 8 _qv13)) (.m 8 (.a _qv5 _qv3))) (.m 12 (.a (.a _qv6 _qv5) _qv3))) (.a (.k 4380000) (.m 8 _qv2)) 1 163137375 (.b 0 29576366364 1 1917498432 2 377517510 3 8881923750 (.b 4 8555649000 5 2223502000 6 8555649000 7 163137375 (.b 8 1456152125 9 6042125 10 15581694 11 6750 .z))))⟩,⟨[_qRe,_qRh,_qRi,_qRc,_qRb,_qRd,_qRa,_qRk,_qRp,_qRj,_qRbj],(.le (.a (.a (.a (.m 2 _qv13) (.m 3 (.s _qv1 (.m 2 _qv8)))) (.m 2 _qv5)) (.m 2 _qv3)) (.k 174500) 1 13500 (.b 0 550848 1 29424 2 31320 3 170250 (.b 4 177000 5 5500 6 177000 7 3375 (.a 8 9875 (.a 9 408 (.a 10 125 .z))))))⟩]
private theorem _qH0:checkChunk 94 23 _qL0=true:=by decide +kernel
@[reducible] private def _qL1:List QItem:=[⟨[_qRbj,((.le (.a (.m 44078 (.k 0)) (.m 38916 (.k 0))) (.a (.a (.a (.a (.s (.a (.s (.s (.a (.m 5162 (.d _qv10 2)) (.m 33754 (.s (.a _qv0 _qv1) _qv8))) (.m 38916 (.s _qv1 (.m 2 _qv8)))) (.m 23229 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 50000 (.a _qv5 _qv3))) (.m 47115 _qv2)) (.m 15486 (.k (-64)))) (.m 41953 (.d (.s _qv1 (.m 2 _qv8)) 3))) (.m 11615 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 2581 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8)))),24),_qRe,_qRc,_qRb,_qRd,_qRa,_qRk,_qRp,_qRy,_qRv,_qRz,_qRx],(.fls (.b 0 550749506629395 1 2562286379157 2 5772256931720896136 3 2025970395368845752 (.b 4 1817710274692007856 5 472530623662484808 6 1817710274692007856 7 34710020112806316 (.b 8 188306586833004786 9 46280026817075088 10 2021081573467968 11 551297214128 (.a 12 2266322459032 .z)))))⟩,⟨[_qRe,_qRi,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRj,_qRn,_qRP],(.le (.a _qv5 _qv3) (.k 19610) 1 18128 (.b 0 97128 1 12040 2 5000 3 33000 (.b 4 33000 5 5000 6 7250 7 33000 (.a 8 76 (.a 9 36625 (.a 10 125 .z))))))⟩,⟨[_qRbk,_qRn,_qRP,_qRe,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRO],(.le _qv2 (.k 21750) 1 22215348 (.b 0 55 1 13769015 2 1695 3 37018800 (.b 4 1869160 5 12368840 6 12368840 7 1869160 (.a 8 2800350 (.a 9 12368840 (.a 10 28476 .z))))))⟩,⟨[_qRe,_qRh,_qRi,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRz,_qRn,_qRP],(.le (.k 195350) _qv12 1 1836806 (.b 0 23848692 1 2046648 2 5027781 3 1250000 (.b 4 8250000 5 8250000 6 1250000 7 1812500 (.b 8 8250000 9 19 10 9156250 11 31250 .z))))⟩,⟨[_qRbk,_qRe,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRn,_qRP,_qRw],(.le (.a (.a _qv5 _qv3) _qv2) (.k 24100) 1 613996800 (.b 0 425 1 3634147800 2 187487600 3 1237668400 (.b 4 1237668400 5 187487600 6 272553000 7 1237668400 (.a 8 1373944900 (.a 9 4339200 (.a 10 2850312 .z))))))⟩,⟨[_qRe,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRH,_qRz,_qRbk,_qRn,_qRP],(.le (.a (.m 4 _qv6) (.m 5 (.a _qv5 _qv3))) (.a (.k 1048577) _qv12) 1 26046749684988936 (.b 0 379166641976039760 1 14010155642512264 2 92586018735509864 3 92586018735509864 (.b 4 14010155642512264 5 20645670776913846 6 92586018735509864 7 260221250412 (.b 8 57158097084 9 202091533507 10 102908854123966787 11 184781343427275 .z))))⟩,⟨[_qRe,_qRi,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRH,_qRn,_qRP,_qRbA],(.le (.a _qv6 (.a _qv5 _qv3)) (.a (.k 106850) _qv12) 1 2288946198400 (.b 0 34977048421120 1 834679283408 2 1761700748324 3 11606546152476 (.b 4 11606546152476 5 1761700748324 6 2620123281014 7 11606546152476 (.b 8 29025440 9 12916556569831 10 11188309160 11 3201447 .z))))⟩,⟨[_qRe,_qRh,_qRi,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRB,_qRn,_qRP],(.lt (.a (.m 2 _qv6) (.m 4 (.a _qv5 _qv3))) (.a (.m 3 _qv12) (.k 32500)) 1 2572144 (.b 0 154318636 1 15431410 2 25004714 3 7161560 (.b 4 47266296 5 47266296 6 7161560 7 10384262 (.b 8 47266296 9 114 10 52458427 11 179039 .z))))⟩,⟨[_qRbk,_qRn,_qRe,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRj,((.le (.a (.m 11326 (.k 0)) (.m 10006 (.k 0))) (.a (.a (.a (.a (.s (.a (.a (.a (.a (.a (.m 1320 (.d _qv10 2)) (.m 8686 (.s (.a _qv0 _qv1) _qv8))) (.m (-9999) (.s _qv1 (.m 2 _qv8)))) (.m (-5906) (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 1321 (.a _qv5 _qv3))) (.m (-9999) _qv2)) (.k 252032)) (.m 1 (.s _qv1 (.m 2 _qv8)))) (.m 2954 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 661 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8))) (.m 0 _qv19))),8)],(.le (.a _qv6 (.m 3 (.a _qv5 _qv3))) (.k 348200) 1 2243455565136 (.b 0 8752546 1 3799226284553 2 12912010105176 3 517013561152 (.b 4 3412905802280 5 3412905802280 6 517013561152 7 772117441422 (.a 8 3412905802280 (.a 9 10103294292 (.a 10 43626927 .z))))))⟩,⟨[_qRn,_qRP,_qRe,_qRh,_qRi,_qRc,_qRb,_qRd,_qRa,_qRk,_qRj,_qRz],(.le (.a (.a (.a (.a (.m 4 (.s _qv4 _qv12)) (.m 6 (.s _qv1 (.m 2 _qv8)))) (.m 8 _qv13)) (.m 8 (.a _qv5 _qv3))) (.m 12 (.a (.a _qv6 _qv5) _qv3))) (.a (.k 4380000) (.m 8 _qv2)) 1 30210625 (.b 0 1649500125 1 6042125 2 5875745492 3 726277496 (.b 4 371533530 5 1655542250 6 1595121000 7 229600750 (.b 8 1595121000 9 30210625 10 2906982 11 1250 .z))))⟩,⟨[_qRe,_qRi,_qRc,_qRb,_qRd,_qRa,_qRk,_qRj,_qRn,_qRP,_qRbA],(.le (.a (.a (.a (.m 2 _qv13) (.m 3 (.s _qv1 (.m 2 _qv8)))) (.m 2 _qv5)) (.m 2 _qv3)) (.k 174500) 1 956710072 (.b 0 37115149464 1 1377311128 2 12129018820 3 12607373856 (.b 4 1885058362 5 12607373856 6 239177518 7 29041588 (.a 8 11636430381 (.a 9 14154635 (.a 10 3282 .z))))))⟩,⟨[_qRP,_qRbA,_qRe,_qRc,_qRb,_qRd,_qRa,_qRk,_qRp,_qRy,_qRv,_qRH,_qRz],(.fls (.b 0 174183485660661109 1 57324090603586 2 639927773730682707688 3 223793119428554782048 (.b 4 200919304408699530544 5 411304346141782343372 6 200919304408699530544 7 3812302503309208584 (.b 8 190577605136039827147 9 5083070004412278112 10 211934138841294292 11 35748464902136 (.a 12 286315825188688 .z)))))⟩,⟨[_qRe,_qRh,_qRi,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRk,_qRF,_qRj,_qRl,_qRm,_qRr,_qRs,_qRbN],(.le (.a (.a (.a (.m 150 _qv16) (.m 230 _qv14)) (.m 90 _qv5)) (.m 183 _qv17)) (.k 1640000) 1 299600 (.b 0 38015376 1 14143188 2 134340 3 2634000 (.b 4 3473550 5 17202000 6 2634000 7 3946500 (.b 8 17202000 9 10875 10 43500 11 39846 (.b 12 10436000 13 39672000 14 13706700 15 13706700 (.a 16 150 .z))))))⟩,⟨[_qRh,_qRi,_qRf,_qRb,_qRg,_qRd,_qRa,_qRF,_qRj,_qRbO,_qRq,_qRl,_qRm,_qRr,_qRs,_qRD,_qRbN],(.le _qv5 (.k 15000) 1 64840756 (.b 0 14117378 1 19790 2 2648500 3 17202000 (.b 4 2648500 5 3953750 6 17202000 7 7250 (.b 8 39701 9 7250 10 44940000 11 79344000 (.b 12 39672000 13 17202000 14 17202000 15 68808000 (.a 16 150 .z))))))⟩,⟨[_qRt,_qRe,_qRf,_qRb,_qRg,_qRd,_qRa,_qRj,_qRbl,_qRq,_qRl,_qRm,_qRr,_qRs,_qRD,_qRX,((.le (.a (.m 169913 _qv16) (.m 150001 (.a (.m 2 _qv14) _qv15))) (.a (.a (.a (.a (.s (.a (.s (.s (.a (.m 19912 (.d _qv10 2)) (.m 130089 (.s (.a _qv0 _qv1) _qv8))) (.m 150000 (.s _qv1 (.m 2 _qv8)))) (.m 89602 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 73500 (.a _qv5 _qv3))) (.m 300000 _qv2)) (.m 59735 (.k (-32)))) (.m 300000 (.d (.a (.k 400) (.m 2 (.s _qv1 (.m 2 _qv8)))) 5))) (.m 44801 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 9956 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8)))),40)],(.le (.a (.a _qv5 _qv3) _qv2) (.k 16500) 1 1472325000 (.b 0 1487560 1 2386665000 2 123852640 3 809153580 (.b 4 123852640 5 185772740 6 809153580 7 1867500 (.b 8 1487560 9 2113717720 10 3732024880 11 1866012440 (.b 12 810641140 13 810641140 14 3242564560 15 590766270 (.a 16 311 .z))))))⟩,⟨[_qRe,_qRh,_qRi,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRj,_qRl,_qRm,_qRr,_qRs,_qRG,_qRbB],(.le (.a (.a (.a (.m 150 _qv16) (.m 230 _qv14)) (.m 90 _qv5)) (.m 183 _qv17)) (.k 1640000) 1 43300 (.b 0 5543108 1 2100554 2 50970 3 376000 (.b 4 514525 5 2495500 6 376000 7 564000 (.b 8 2495500 9 5743 10 1527000 11 5743000 (.b 12 1980975 13 1980975 14 2777500 15 125 .z)))))⟩,⟨[_qRh,_qRi,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRj,_qRq,_qRl,_qRm,_qRG,_qRbB],(.le _qv5 (.k 15000) 1 9440108 (.b 0 2100554 1 50970 2 376000 3 2495500 (.b 4 2495500 5 376000 6 564000 7 2495500 (.b 8 5743 9 6495000 10 11486000 11 5743000 (.a 12 2777500 (.a 13 125 .z))))))⟩,⟨[_qRe,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRj,_qRq,_qRl,_qRm,_qRI,_qR4,_qRG,((.le (.a (.m 86 _qv16) (.m 76 (.a (.m 2 _qv14) _qv15))) (.a (.a (.a (.s (.a (.s (.s (.a (.m 10 (.d _qv10 2)) (.m 66 (.s (.a _qv0 _qv1) _qv8))) (.m 75 (.s _qv1 (.m 2 _qv8)))) (.m 44 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 96 (.a _qv5 _qv3))) (.m 150 _qv2)) (.m 30 (.k (-32)))) (.m 22 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 5 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8)))),8),_qRbB,((.le (.a (.m 125 _qv16) (.m 125 (.a (.m 2 _qv14) _qv15))) (.a (.a (.a (.a (.s (.a (.s (.s (.m 125 (.s (.a _qv0 _qv1) _qv8)) (.m 125 (.s _qv1 (.m 2 _qv8)))) (.m 74 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 114 (.a _qv5 _qv3))) (.m 152 _qv2)) (.m 50 (.k (-32)))) (.m 37 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 8 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8))) (.m 3 _qv19))),8),_qRQ],(.le (.s (.a (.s (.s (.s (.a (.a (.a (.s (.a (.k (-1698485929350144)) (.m 3601720800 _qv6)) (.m 80038240 _qv20)) (.m 8753350682 _qv5)) (.m 34526071400 _qv3)) (.m 12915231162 _qv2)) (.m 7225152160 _qv16)) (.m 6883288640 _qv14)) (.m 3521682560 _qv15)) (.m 8003824000 _qv17)) (.m 10525441118 _qv21)) (.k 0) 1 731151960 (.b 0 118097681777705046384 1 3587301335874900504 2 32757325543464691496 3 32757325543464691496 (.b 4 3587301335874900504 5 7328221506649788694 6 32757325543464691496 7 77663463623009968 (.b 8 89828149877587250608 9 155092846781816134400 10 77604943506959017600 11 1170402321019008000 (.b 12 58520116050950400 13 35943072271799256457 14 26083897785017031 15 1234823053687908 (.a 16 2438338168789600 (.a 17 7695696903290291280 .z)))))))⟩,⟨[_qRt,_qRe,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRj,_qR5,_qRbl,_qRl,_qRm,_qRr,_qRs,_qRbx,_qRbP],(.le (.a (.a (.a (.m 150 _qv16) (.m 230 _qv14)) (.m 90 _qv5)) (.m 183 _qv17)) (.k 1640000) 1 37554456 (.b 0 26535200 1 3010098960 2 329851800 3 465299438 (.b 4 2156880600 5 329851800 6 494745750 7 2156880600 (.b 8 5000000 9 28703000 10 26535200 11 1309404720 (.b 12 4973464800 13 1718116362 14 1718116362 15 617055675 (.a 16 5325 .z))))))⟩,⟨[_qRh,_qRi,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRO,_qRq,_qRl,_qRm,_qRbx,_qRbP],(.le _qv5 (.k 15000) 1 153544800 (.b 0 1772400 1 1597644 2 7743000 3 50631000 (.b 4 50631000 5 7743000 6 11613750 7 50631000 (.b 8 116748 9 132234000 10 233496000 11 116748000 (.a 12 14484875 (.a 13 125 .z))))))⟩,⟨[_qRe,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRj,_qRq,_qRl,_qRm,_qRr,_qRs,_qR4,((.le (.a (.m 6140 _qv16) (.m 5424 (.a (.m 2 _qv14) _qv15))) (.a (.a (.a (.s (.s (.a (.s (.s (.a (.m 716 (.d _qv10 2)) (.m 4708 (.s (.a _qv0 _qv1) _qv8))) (.m 4708 (.s _qv1 (.m 2 _qv8)))) (.m 3222 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 716 (.a _qv5 _qv3))) (.m 4708 _qv2)) (.m 137472 (.k 1))) (.m 4708 (.d (.s _qv1 (.m 2 _qv8)) 3))) (.m 1611 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 358 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8)))),24),((.le (.a (.m 1970 _qv16) (.m 1970 (.a (.m 2 _qv14) _qv15))) (.a (.a (.a (.a (.s (.a (.s (.s (.m 1970 (.s (.a _qv0 _qv1) _qv8)) (.m 1970 (.s _qv1 (.m 2 _qv8)))) (.m 1179 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 1541 (.a _qv5 _qv3))) (.m 2400 _qv2)) (.m 786 (.k (-64)))) (.m 590 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 134 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8))) (.m 34 _qv19))),8),_qRba,((.le (.a (.m 85 _qv16) (.m 75 (.a (.m 2 _qv14) _qv15))) (.a (.a (.a (.a (.s (.a (.s (.s (.a (.m 10 (.d _qv10 2)) (.m 65 (.s (.a _qv0 _qv1) _qv8))) (.m 75 (.s _qv1 (.m 2 _qv8)))) (.m 44 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 96 (.a _qv5 _qv3))) (.m 150 _qv2)) (.m 30 (.k (-64)))) (.m 140 (.d (.s _qv1 (.m 2 _qv8)) 3))) (.m 22 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 5 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8)))),24),_qRQ],(.le (.s (.a (.s (.s (.s (.a (.a (.a (.s (.a (.k (-1698485929350144)) (.m 3601720800 _qv6)) (.m 80038240 _qv20)) (.m 8753350682 _qv5)) (.m 34526071400 _qv3)) (.m 12915231162 _qv2)) (.m 7225152160 _qv16)) (.m 6883288640 _qv14)) (.m 3521682560 _qv15)) (.m 8003824000 _qv17)) (.m 10525441118 _qv21)) (.k 0) 1 37537240320 (.b 0 4070138126371256612448 1 140631436007016667440 2 930548271529381132560 3 1005658637771127052560 (.b 4 140631436007016667440 5 224051460518090907528 6 1005658637771127052560 7 2427778806791430096 (.b 8 2845055292548807866080 9 4843539954984180844800 10 2424774392141760259200 11 75110366241745920000 (.b 12 75110366241745920000 13 3004414649669836800 14 6967043243593275 15 11045642094374400 (.a 16 37349819357361095084 (.a 17 673088337150527072 (.a 18 395096012720375477760 .z))))))))⟩,⟨[_qRt,_qRe,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRj,_qR5,_qRbl,_qRl,_qRm,_qRr,_qRs,_qRn,_qRbQ],(.le (.a (.a (.a (.m 150 _qv16) (.m 230 _qv14)) (.m 90 _qv5)) (.m 183 _qv17)) (.k 1640000) 1 750563436 (.b 0 530704000 1 60249290760 2 6557609700 3 9369465103 (.b 4 43177038300 5 6557609700 6 9836158950 7 43177038300 (.b 8 100000000 9 574315600 10 530704000 11 26309001720 (.b 12 99469296000 13 34338277197 14 34338277197 15 48094862175 (.a 16 15975 .z))))))⟩,⟨[_qRh,_qRi,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRO,_qRq,_qRl,_qRm,_qRn,_qRbQ],(.le _qv5 (.k 15000) 1 204726400 (.b 0 2363200 1 2129792 2 10262300 3 67569700 (.b 4 67569700 5 10262300 6 15393050 7 67569700 (.b 8 155664 9 176188600 10 311328000 11 155664000 (.a 12 75265825 (.a 13 25 .z))))))⟩,⟨[_qRe,_qRi,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRw,_qRA,_qRZ],(.le (.a _qv5 _qv3) (.k 19610) 1 1709800 (.b 0 1917600 1 107200 2 103900 3 648100 (.b 4 648100 5 103900 6 150900 7 648100 (.a 8 1504 (.a 9 811700 (.a 10 5 .z))))))⟩,⟨[_qRe,_qRh,_qRf,_qRc,_qRb,_qRg,_qRa,_qRw,_qRbb,_qRA,_qRZ],(.le _qv2 (.k 21750) 1 1918000 (.b 0 10719700 1 4954150 2 405700 3 1855300 (.b 4 1855300 5 405700 6 1855300 7 4522 (.a 8 15090 (.a 9 3060110 (.a 10 5 .z))))))⟩,⟨[_qRe,_qRh,_qRi,_qRf,_qRc,_qRb,_qRg,_qRa,_qRo,_qRbb,_qRA,_qRZ],(.le (.k 195350) _qv12 1 202967709 (.b 0 4812706088 1 2203211375 2 1213206491 3 202850000 (.b 4 927650000 5 927650000 6 202850000 7 927650000 (.b 8 2261 9 7545000 10 1530055000 11 2500 .z))))⟩,⟨[_qRt,_qRe,_qRh,_qRf,_qRc,_qRb,_qRg,_qRa,_qRp,_qRo,_qRbb,_qRA],(.le (.a (.a _qv5 _qv3) _qv2) (.k 24100) 1 110169360 (.b 0 17953800 1 315023000 2 84196400 3 18204620 (.b 4 90772280 5 72818480 6 18204620 7 72818480 (.b 8 4551155 9 200 10 910231 11 140175574 .z))))⟩,⟨[_qRe,_qRh,_qRi,_qRf,_qRc,_qRb,_qRg,_qRa,_qRp,_qRo,_qRbb,_qRA],(.le (.a (.m 4 _qv6) (.m 5 (.a _qv5 _qv3))) (.a (.k 1048577) _qv12) 1 4488450 (.b 0 86548910 1 28842260 2 3304710 3 3204620 (.b 4 12818480 5 12818480 6 3204620 7 12818480 (.b 8 801155 9 50 10 160231 11 24675574 .z))))⟩,⟨[_qRe,_qRh,_qRi,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRo,_qRA,_qRZ],(.le (.a _qv6 (.a _qv5 _qv3)) (.a (.k 106850) _qv12) 1 27002515200 (.b 0 629417090840 1 282253884440 2 20931579200 3 18914600180 (.b 4 117984142220 5 117984142220 6 18914600180 7 27470771580 (.b 8 117984142220 9 300800 10 147766900540 11 910231 .z))))⟩,⟨[_qRe,_qRh,_qRi,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRo,_qRA,_qRZ],(.lt (.a (.m 2 _qv6) (.m 4 (.a _qv5 _qv3))) (.a (.m 3 _qv12) (.k 32500)) 1 4500419200 (.b 0 309586326280 1 136004723080 2 16187067200 3 9768200060 (.b 4 60931380740 5 60931380740 6 9768200060 7 14186923860 (.b 8 60931380740 9 150400 10 76312300180 11 470077 .z))))⟩,⟨[_qRt,_qRe,_qRh,_qRf,_qRc,_qRb,_qRg,_qRa,_qRp,_qRo,_qRbb,_qRA],(.le (.a _qv6 (.m 3 (.a _qv5 _qv3))) (.k 348200) 1 12241040 (.b 0 3590760 1 50763560 2 4598240 3 2416820 (.b 4 13258040 5 9667280 6 2416820 7 9667280 (.b 8 604205 9 40 10 120841 11 18609514 .z))))⟩,⟨[_qRt,_qRe,_qRh,_qRi,_qRc,_qRb,_qRd,_qRa,_qRk,_qRo,_qRA,_qRZ],(.le (.a (.a (.a (.a (.m 4 (.s _qv4 _qv12)) (.m 6 (.s _qv1 (.m 2 _qv8)))) (.m 8 _qv13)) (.m 8 (.a _qv5 _qv3))) (.m 12 (.a (.a _qv6 _qv5) _qv3))) (.a (.k 4380000) (.m 8 _qv2)) 1 4728650045 (.b 0 40686629680 1 1362147429900 2 595872365880 3 11893307300 (.b 4 286112214210 5 235968284440 6 36026942980 7 235968284440 (.b 8 4728650045 9 663940 10 314448401260 11 1820462 .z))))⟩]
private theorem _qH1:checkChunk 93 23 _qL1=true:=by decide +kernel
@[reducible] private def _qL2:List QItem:=[⟨[_qRe,_qRh,_qRi,_qRc,_qRb,_qRa,_qRk,_qRj,_qRA,((.le (.a (.m 17 (.k 0)) (.m 15 (.k 0))) (.a (.a (.a (.a (.s (.a (.s (.s (.a (.m 2 (.d _qv10 2)) (.m 13 (.s (.a _qv0 _qv1) _qv8))) (.m 15 (.s _qv1 (.m 2 _qv8)))) (.m 9 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 18 (.a _qv5 _qv3))) (.m 19 _qv2)) (.m 6 (.k (-16)))) (.m 18 (.d (.m 11 (.s _qv1 (.m 2 _qv8))) 20))) (.m 5 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 2 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8)))),40)],(.le (.a (.a (.a (.m 2 _qv13) (.m 3 (.s _qv1 (.m 2 _qv8)))) (.m 2 _qv5)) (.m 2 _qv3)) (.k 174500) 1 100 (.b 0 3868 1 34 2 170 3 1250 (.b 4 1300 5 1300 6 25 7 3 (.a 8 830 (.a 9 5 .z)))))⟩,⟨[((.le (.a (.m 41 (.k 0)) (.m 36 (.k 0))) (.a (.a (.a (.a (.s (.a (.s (.s (.a (.m 5 (.d _qv10 2)) (.m 31 (.s (.a _qv0 _qv1) _qv8))) (.m 36 (.s _qv1 (.m 2 _qv8)))) (.m 21 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 19 (.a _qv5 _qv3))) (.m 50 _qv2)) (.m 14 (.k (-16)))) (.m 1 (.d (.m 11 (.s _qv1 (.m 2 _qv8))) 20))) (.m 11 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 3 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8)))),40),_qRZ,_qRe,_qRh,_qRi,_qRc,_qRb,_qRd,_qRa,_qRk,_qRy,_qRj,_qRz],(.fls (.b 0 1340276251750 1 4094143900 2 7095278212141828 3 2697314730466414 (.b 4 261910504584770 5 1525982159965750 6 1361654208403000 7 161439682886000 (.b 8 1361654208403000 9 27387991927125 10 36517322569500 11 1406338303613 (.a 12 2266420500 .z)))))⟩,⟨[_qRe,_qRi,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRj,_qR6,_qRR],(.le (.a _qv5 _qv3) (.k 19610) 1 476168986 (.b 0 1446679386 1 573141730 2 85020200 3 480973300 (.b 4 480973300 5 85020200 6 98791200 7 480973300 (.a 8 1131987 (.a 9 181925 (.a 10 293 .z))))))⟩,⟨[_qRe,_qRh,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRj,_qR6,_qRR],(.le _qv2 (.k 21750) 1 573141730 (.b 0 1922848372 1 476168986 2 85020200 3 480973300 (.b 4 480973300 5 85020200 6 98791200 7 480973300 (.a 8 1131987 (.a 9 181925 (.a 10 293 .z))))))⟩,⟨[_qRe,_qRh,_qRi,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRH,_qR6,_qRR],(.le (.k 195350) _qv12 1 89268494820 (.b 0 1757471863222 1 393373192846 2 671150296447 3 85020200000 (.b 4 480973300000 5 480973300000 6 85020200000 7 98791200000 (.b 8 480973300000 9 1131987 10 181925000 11 293000 .z))))⟩,⟨[_qRe,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRj,_qR6,((.le (.k 9472) (.s _qv1 (.m 2 _qv8))),1),((.le (.a (.m 41 (.k 0)) (.m 36 (.k 0))) (.a (.a (.a (.a (.s (.a (.s (.s (.a (.m 5 (.d _qv10 2)) (.m 31 (.s (.a _qv0 _qv1) _qv8))) (.m 36 (.s _qv1 (.m 2 _qv8)))) (.m 21 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 19 (.a _qv5 _qv3))) (.m 50 _qv2)) (.m 14 (.k (-16)))) (.m 1 (.d (.m 13 (.s _qv1 (.m 2 _qv8))) 25))) (.m 11 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 3 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8)))),200)],(.le (.a (.a _qv5 _qv3) _qv2) (.k 24100) 1 10250350 (.b 0 30576150 1 1754300 2 10208200 3 10208200 (.b 4 1754300 5 1852600 6 10208200 7 23925 (.a 8 2571 (.a 9 9640598 (.a 10 1966 .z))))))⟩,⟨[_qRe,_qRh,_qRi,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRo,_qR6,_qRR],(.le (.a (.m 4 _qv6) (.m 5 (.a _qv5 _qv3))) (.a (.k 1048577) _qv12) 1 25404335250750 (.b 0 370631234817850 1 44015346750100 2 3525665025250 3 13622871666200 (.b 4 77066832832300 5 77066832832300 6 13622871666200 7 15829412767200 (.b 8 77066832832300 9 282996750 10 29150024675 11 46947683 .z))))⟩,⟨[_qRe,_qRh,_qRi,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRB,_qRW,_qRR],(.le (.a _qv6 (.a _qv5 _qv3)) (.a (.k 106850) _qv12) 1 12725344000 (.b 0 421117971800 1 192075879800 2 18404340000 3 12108402100 (.b 4 75528925900 5 75528925900 6 12108402100 7 17585735100 (.b 8 75528925900 9 188000 10 84805430300 11 116539 .z))))⟩,⟨[_qRe,_qRi,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRx,_qRW,((.le (.a (.m 6697 (.k 0)) (.m 5899 (.k 0))) (.a (.a (.a (.a (.s (.a (.s (.s (.a (.m 798 (.d _qv10 2)) (.m 5101 (.s (.a _qv0 _qv1) _qv8))) (.m 5899 (.s _qv1 (.m 2 _qv8)))) (.m 3591 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 6665 (.a _qv5 _qv3))) (.m 7143 _qv2)) (.m 2394 (.k (-16)))) (.m 11000 (.d (.m 13 (.s _qv1 (.m 2 _qv8))) 25))) (.m 1796 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 399 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8)))),200),_qRR],(.lt (.a (.m 2 _qv6) (.m 4 (.a _qv5 _qv3))) (.a (.m 3 _qv12) (.k 32500)) 1 290368939660800 (.b 0 10019866416813000 1 338565439790000 2 556451826395900 3 3552353133943300 (.b 4 3552353133943300 5 556451826395900 6 832924653319700 7 3552353133943300 (.b 8 8798347800 9 3997393409030100 10 6598747808 11 287504825 .z))))⟩,⟨[_qRe,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRv,_qR6,_qRW,_qRR],(.le (.a _qv6 (.m 3 (.a _qv5 _qv3))) (.k 348200) 1 13177874600 (.b 0 64803754800 1 2793512900 2 16211449800 3 16211449800 (.b 4 2793512900 5 3450102900 6 16211449800 7 51187800 (.a 8 4473433 (.a 9 4923105524 (.a 10 13970 .z))))))⟩,⟨[_qRt,_qRe,_qRh,_qRc,_qRb,_qRd,_qRa,_qRk,_qRj,_qRz,_qRW,_qRR],(.le (.a (.a (.a (.a (.m 4 (.s _qv4 _qv12)) (.m 6 (.s _qv1 (.m 2 _qv8)))) (.m 8 _qv13)) (.m 8 (.a _qv5 _qv3))) (.m 12 (.a (.a _qv6 _qv5) _qv3))) (.a (.k 4380000) (.m 8 _qv2)) 1 13996031325 (.b 0 16342527800 1 4057523905120 2 1776727151410 3 742762147850 (.b 4 698427557400 5 106633863300 6 698427557400 7 13996031325 (.b 8 1112920645 9 748150 10 840192941100 11 1077654 .z))))⟩,⟨[_qRe,_qRh,_qRi,_qRc,_qRb,_qRd,_qRa,_qRk,_qRj,_qRW,_qRR],(.le (.a (.a (.a (.m 2 _qv13) (.m 3 (.s _qv1 (.m 2 _qv8)))) (.m 2 _qv5)) (.m 2 _qv3)) (.k 174500) 1 103900 (.b 0 7065048 1 3220824 2 184320 3 1244250 (.b 4 1296200 5 197900 6 1296200 7 25975 (.a 8 3008 (.a 9 1715150 (.a 10 2 .z))))))⟩,⟨[_qRy,_qRe,_qRh,_qRi,_qRc,_qRb,_qRd,_qRa,_qRk,_qRj,_qRW,_qRR,_qRx],(.fls (.b 0 6429332000 1 1381632312008 2 607179123629 3 8513374970 (.b 4 269558562000 5 240626568000 6 36738156000 7 240626568000 (.b 8 4821999000 9 258790768 10 311971114000 11 371280 (.a 12 389625 .z)))))⟩,⟨[_qRe,_qRi,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRj,_qRbc,_qRbR],(.le (.a _qv5 _qv3) (.k 19610) 1 9042072044382 (.b 0 26024077544382 1 1799395260510 2 1395405466500 3 8786158518000 (.b 4 8786158518000 5 1395405466500 6 1814680317000 7 8786158518000 (.a 8 20363127969 (.a 9 136269125 (.a 10 860525 .z))))))⟩,⟨[_qRe,_qRh,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRw,_qRbm,_qRbR],(.le _qv2 (.k 21750) 1 4265417558400 (.b 0 11736418791150 1 317825718075 2 665485510500 3 3812394126000 (.b 4 3812394126000 5 665485510500 6 789580801500 7 3812394126000 (.a 8 8955759273 (.a 9 136269125 (.a 10 305300 .z))))))⟩,⟨[_qRe,_qRh,_qRi,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRH,_qRbC,_qRbS],(.le (.k 195350) _qv12 1 12065580 (.b 0 185115618 1 743274 2 21916893 3 10200000 (.b 4 66300000 5 66300000 6 10200000 7 12750000 (.b 8 66300000 9 153 10 19485000 11 5000 .z))))⟩,⟨[_qRe,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRj,_qRbm,_qRbd,_qRbc],(.le (.a (.a _qv5 _qv3) _qv2) (.k 24100) 1 104553570 (.b 0 311876730 1 17893860 2 104123640 3 104123640 (.b 4 17893860 5 18896520 6 104123640 7 244035 (.a 8 2571 (.a 9 99068738 (.a 10 1966 .z))))))⟩,⟨[_qRbm,_qRbd,_qRbc,_qRe,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRV,_qRo],(.le (.a (.m 4 _qv6) (.m 5 (.a _qv5 _qv3))) (.a (.k 1048577) _qv12) 1 30897105237900 (.b 0 3237169142 1 68897464172661 2 853117417 3 352736794279980 (.b 4 14256636401220 5 79806173122980 6 79806173122980 7 14256636401220 (.b 8 14691726283890 9 79806173122980 10 85597380 11 226116660 .z))))⟩,⟨[_qRe,_qRh,_qRi,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRp,_qRbg,_qRbc],(.le (.a _qv6 (.a _qv5 _qv3)) (.a (.k 106850) _qv12) 1 8054238240 (.b 0 122292665400 1 39857513880 2 9895015920 3 4540677900 (.b 4 28152202980 5 28152202980 6 4540677900 7 66286774708 (.b 8 28152202980 9 30646014509 10 73440 11 890329 .z))))⟩,⟨[_qRt,_qRe,_qRi,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRH,_qRbC,_qRbS],(.lt (.a (.m 2 _qv6) (.m 4 (.a _qv5 _qv3))) (.a (.m 3 _qv12) (.k 32500)) 1 507399000 (.b 0 569170200 1 31957872960 2 1792568400 3 1662402120 (.b 4 11374783980 5 10805613780 6 1662402120 7 2078002650 (.b 8 10805613780 9 26520 10 3175676991 11 814903 .z))))⟩,⟨[_qRe,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRj,_qRbm,_qRbd,_qRbc],(.le (.a _qv6 (.m 3 (.a _qv5 _qv3))) (.k 348200) 1 418214280 (.b 0 2322943920 1 101158500 2 598554360 3 598554360 (.b 4 101158500 5 107971080 6 598554360 7 1817640 (.a 8 10795 (.a 9 591624258 (.a 10 13358 .z))))))⟩,⟨[_qRbn,_qRbD,_qRe,_qRh,_qRc,_qRb,_qRd,_qRa,_qRk,_qRw,_qRv,_qRo],(.le (.a (.a (.a (.a (.m 4 (.s _qv4 _qv12)) (.m 6 (.s _qv1 (.m 2 _qv8)))) (.m 8 _qv13)) (.m 8 (.a _qv5 _qv3))) (.m 12 (.a (.a _qv6 _qv5) _qv3))) (.a (.k 4380000) (.m 8 _qv2)) 1 156772765929420375 (.b 0 77890481651500 1 588993858950 2 35396922895909678700 3 9274390201243063100 (.b 4 8430070468928613750 5 8116524937069773000 6 1223976484607068500 7 8116524937069773000 (.b 8 156772765929420375 9 196921632541848 10 14067248537839150 11 6985608213500 .z))))⟩,⟨[_qRe,_qRh,_qRi,_qRc,_qRb,_qRd,_qRa,_qRk,_qRj,_qRbC,_qRbD],(.le (.a (.a (.a (.m 2 _qv13) (.m 3 (.s _qv1 (.m 2 _qv8)))) (.m 2 _qv5)) (.m 2 _qv3)) (.k 174500) 1 5298900 (.b 0 360317448 1 164262024 2 9400320 3 63456750 (.b 4 66106200 5 10092900 6 66106200 7 1324725 (.a 8 153408 (.a 9 82320650 (.a 10 10 .z))))))⟩,⟨[_qRbn,_qRbD,_qRe,_qRh,_qRc,_qRb,_qRd,_qRa,_qRk,_qRy,_qRv,_qRV,_qRo],(.fls (.b 0 302567092289753250 1 1935160442838950 2 121252858966973420994028 3 29116077813452181243562 (.b 4 32570093034634821888750 5 29196587802221281851000 6 4398485323238709612000 7 29196587802221281851000 (.b 8 562250872068923339625 9 749667829425231119500 10 36012698716793146809 11 21707741783469102 (.a 12 20164098669236324 .z)))))⟩,⟨[_qRe,_qRi,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRj,_qRC,_qRJ],(.le (.a _qv5 _qv3) (.k 19610) 1 27008 (.b 0 46008 1 6440 2 2500 3 15500 (.b 4 15500 5 2500 6 2750 7 15500 (.a 8 36 (.a 9 16375 (.a 10 125 .z))))))⟩,⟨[_qRbT,_qRC,_qRJ,_qRe,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRw],(.le _qv2 (.k 21750) 1 3313200 (.b 0 26900 1 639525 2 775 3 5497800 (.b 4 338300 5 1817700 6 1817700 7 338300 (.a 8 339850 (.a 9 1817700 (.a 10 4312 .z))))))⟩,⟨[_qRe,_qRh,_qRi,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRB,_qRC,_qRJ],(.le (.k 195350) _qv12 1 609192 (.b 0 17178410 1 6213629 2 2714021 3 625000 (.b 4 3875000 5 3875000 6 625000 7 687500 (.b 8 3875000 9 9 10 4093750 11 31250 .z))))⟩,⟨[_qRe,_qRh,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRw,_qRC,_qRJ],(.le (.a (.a _qv5 _qv3) _qv2) (.k 24100) 1 6800 (.b 0 66000 1 20100 2 2500 3 15500 (.b 4 15500 5 2500 6 2750 7 15500 (.a 8 36 (.a 9 16375 (.a 10 125 .z))))))⟩,⟨[_qRe,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRbT,_qRC,_qRJ,_qRV,_qRo],(.le (.a (.m 4 _qv6) (.m 5 (.a _qv5 _qv3))) (.a (.k 1048577) _qv12) 1 121165118580 (.b 0 1383281546196 1 55908378044 2 312965384796 3 312965384796 (.b 4 55908378044 5 57614612878 6 312965384796 7 3237169142 (.b 8 176501764467 9 853117417 10 335676 11 886732 .z))))⟩,⟨[_qRe,_qRh,_qRi,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRo,_qRC,_qRJ],(.le (.a _qv6 (.a _qv5 _qv3)) (.a (.k 106850) _qv12) 1 25853472 (.b 0 500497720 1 168107416 2 50872528 3 18204620 (.b 4 112868644 5 112868644 6 18204620 7 20025082 (.b 8 112868644 9 288 10 119240261 11 910231 .z))))⟩,⟨[_qRe,_qRh,_qRi,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRB,_qRC,_qRJ],(.lt (.a (.m 2 _qv6) (.m 4 (.a _qv5 _qv3))) (.a (.m 3 _qv12) (.k 32500)) 1 1218384 (.b 0 99482996 1 33694310 2 12899726 3 3580780 (.b 4 22200836 5 22200836 6 3580780 7 3938858 (.b 8 22200836 9 54 10 23454109 11 179039 .z))))⟩,⟨[_qRe,_qRh,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRC,_qRJ,_qRv],(.le (.a _qv6 (.m 3 (.a _qv5 _qv3))) (.k 348200) 1 29216 (.b 0 328616 1 75416 2 11860 3 73532 (.b 4 73532 5 11860 6 13046 7 73532 (.a 8 77683 (.a 9 593 (.a 10 200 .z))))))⟩]
private theorem _qH2:checkChunk 98 23 _qL2=true:=by decide +kernel
@[reducible] private def _qL3:List QItem:=[⟨[_qRC,_qRJ,_qRbn,_qRe,_qRh,_qRc,_qRb,_qRd,_qRa,_qRk,_qRj,_qRx],(.le (.a (.a (.a (.a (.m 4 (.s _qv4 _qv12)) (.m 6 (.s _qv1 (.m 2 _qv8)))) (.m 8 _qv13)) (.m 8 (.a _qv5 _qv3))) (.m 12 (.a (.a _qv6 _qv5) _qv3))) (.a (.k 4380000) (.m 8 _qv2)) 1 157936076480 (.b 0 8428333745405 1 19769610410 2 107331405 3 30082257169456 (.b 4 3371852582948 5 8586383297280 6 8270511144320 7 1104687740130 (.b 8 8270511144320 9 157936076480 10 15214236736 11 6380740 .z))))⟩,⟨[_qRe,_qRh,_qRi,_qRc,_qRb,_qRd,_qRa,_qRk,_qRj,_qRC,_qRJ],(.le (.a (.a (.a (.m 2 _qv13) (.m 3 (.s _qv1 (.m 2 _qv8)))) (.m 2 _qv5)) (.m 2 _qv3)) (.k 174500) 1 2500 (.b 0 141032 1 49016 2 12880 3 29750 (.b 4 31000 5 3000 6 31000 7 625 (.a 8 72 (.a 9 26500 (.a 10 250 .z))))))⟩,⟨[_qRC,_qRJ,_qRbn,_qRe,_qRh,_qRc,_qRb,_qRd,_qRa,_qRk,_qRy,_qRv,_qR7],(.fls (.b 0 80834465233263 1 99110466870 2 1358637983 3 287321000216576 (.b 4 12288378978392 5 95677769786136 6 85949614778208 7 12169837781046 (.b 8 85949614778208 9 1621359167988 10 2161812223984 11 76433931380 (.a 12 151672416 .z)))))⟩,⟨[_qRe,_qRh,_qRi,_qRf,_qRc,_qRb,_qRg,_qRa,_qRp,_qRj,_qRl,_qRm,_qRr,_qRs,_qRbo,_qRA],(.le (.a (.a (.a (.m 150 _qv16) (.m 230 _qv14)) (.m 90 _qv5)) (.m 183 _qv17)) (.k 1640000) 1 8 (.b 0 1636 1 1078 2 590 3 100 (.b 4 34 5 400 6 100 7 400 (.b 8 25 9 1 10 160 11 1000 (.b 12 366 13 366 14 5 15 770 .z)))))⟩,⟨[_qRh,_qRi,_qRf,_qRc,_qRb,_qRg,_qRa,_qRp,_qRj,_qRq,_qRl,_qRm,_qRbo,_qRA],(.le _qv5 (.k 15000) 1 2356 (.b 0 1078 1 590 2 100 3 400 (.b 4 400 5 100 6 400 7 25 (.b 8 1 9 1200 10 2000 11 1000 (.a 12 5 (.a 13 770 .z))))))⟩,⟨[_qRe,_qRh,_qRf,_qRc,_qRb,_qRg,_qRa,_qRp,_qRj,_qRq,_qRl,_qRm,_qRbo,_qRA],(.le (.a (.a _qv5 _qv3) _qv2) (.k 16500) 1 590 (.b 0 1766 1 488 2 100 3 400 (.b 4 400 5 100 6 400 7 25 (.b 8 1 9 1200 10 2000 11 1000 (.a 12 5 (.a 13 770 .z))))))⟩,⟨[_qRe,_qRc,_qRa,_qRp,_qRbE,_qRbp,_qR0,_qRq,_qRl,_qRm,_qRr,_qRK,_qRI,_qR4,_qRbo,((.le (.a (.m 39 _qv16) (.m 39 (.a (.m 2 _qv14) _qv15))) (.a (.a (.a (.a (.s (.s (.s (.s (.m 39 (.s (.a _qv0 _qv1) _qv8)) (.m 38 (.s _qv1 (.m 2 _qv8)))) (.m 24 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 44 _qv2)) (.m 256 (.k 1))) (.m 75 (.d (.m 11 (.s _qv1 (.m 2 _qv8))) 20))) (.m 12 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 2 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8))) (.m 4 _qv19))),40),_qRA,_qRQ],(.le (.s (.a (.s (.s (.s (.a (.a (.a (.s (.a (.k (-1698485929350144)) (.m 3601720800 _qv6)) (.m 80038240 _qv20)) (.m 8753350682 _qv5)) (.m 34526071400 _qv3)) (.m 12915231162 _qv2)) (.m 7225152160 _qv16)) (.m 6883288640 _qv14)) (.m 3521682560 _qv15)) (.m 8003824000 _qv17)) (.m 10525441118 _qv21)) (.k 0) 1 13 (.b 0 335045369334 1 33966228100 2 33966228100 3 1220583160 (.b 4 49250227854 5 26430415906 6 129201728920 7 190753238920 (.b 8 254241469360 9 128161231800 10 33966228100 11 33966228100 (.b 12 7223451160 13 1040497120 14 361172558 15 6503107 (.a 16 61798525582 (.a 17 136830734534 .z)))))))⟩,⟨[_qRe,_qRh,_qRi,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRj,_qRl,_qRm,_qRr,_qRs,_qRW,_qRbU],(.le (.a (.a (.a (.m 150 _qv16) (.m 230 _qv14)) (.m 90 _qv5)) (.m 183 _qv17)) (.k 1640000) 1 133940 (.b 0 13183932 1 2621766 2 15630 3 1197000 (.b 4 1523745 5 7651500 6 1197000 7 1794750 (.b 8 7651500 9 17697 10 4587800 11 17697000 (.b 12 6127755 13 6127755 14 8611125 15 15 .z)))))⟩,⟨[_qRh,_qRi,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRj,_qRq,_qRl,_qRm,_qRW,_qRbU],(.le _qv5 (.k 15000) 1 8412844 (.b 0 873922 1 5210 2 399000 3 2550500 (.b 4 2550500 5 399000 6 598250 7 2550500 (.b 8 5899 9 6697000 10 11798000 11 5899000 (.a 12 2870375 (.a 13 5 .z))))))⟩,⟨[((.le (.a (.m 41 _qv16) (.m 36 (.a (.m 2 _qv14) _qv15))) (.a (.a (.a (.a (.s (.a (.s (.s (.a (.m 5 (.d _qv10 2)) (.m 31 (.s (.a _qv0 _qv1) _qv8))) (.m 36 (.s _qv1 (.m 2 _qv8)))) (.m 21 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 19 (.a _qv5 _qv3))) (.m 50 _qv2)) (.m 14 (.k (-16)))) (.m 1 (.d (.m 13 (.s _qv1 (.m 2 _qv8))) 25))) (.m 11 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 3 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8)))),200),((.le (.a (.m 8559 _qv16) (.m 7520 (.a (.m 2 _qv14) _qv15))) (.a (.a (.a (.a (.s (.a (.s (.s (.a (.m 1039 (.d _qv10 2)) (.m 6481 (.s (.a _qv0 _qv1) _qv8))) (.m 7519 (.s _qv1 (.m 2 _qv8)))) (.m 4577 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 1039 (.a _qv5 _qv3))) (.m 9560 _qv2)) (.m 3052 (.k (-16)))) (.m 14000 (.d (.m 13 (.s _qv1 (.m 2 _qv8))) 25))) (.m 2288 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 520 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8)))),200),_qRd,_qRa,_qRF,_qRQ,_qRbq,_qRbr,_qR0,((.le (.a (.a (.a (.a (.m 4 (.s _qv4 _qv12)) (.m 6 (.s _qv1 (.m 2 _qv8)))) (.m 8 _qv13)) (.m 8 (.a _qv5 _qv3))) (.m 12 (.a (.a _qv6 _qv5) _qv3))) (.a (.k 4380000) (.m 8 _qv2))),1),_qRq,_qRl,_qRm,_qRr,_qRbs,_qRs,_qRK,_qRbF,_qRD,_qRI],(.le (.s (.a (.s (.s (.s (.a (.a (.a (.s (.a (.k (-1698485929350144)) (.m 3601720800 _qv6)) (.m 80038240 _qv20)) (.m 8753350682 _qv5)) (.m 34526071400 _qv3)) (.m 12915231162 _qv2)) (.m 7225152160 _qv16)) (.m 6883288640 _qv14)) (.m 3521682560 _qv15)) (.m 8003824000 _qv17)) (.m 10525441118 _qv21)) (.k 0) 1 24093275300 (.b 0 12655884517557450 1 73663291367748 2 25371054098465807800 3 86974421139865573800 (.b 4 7294526946416037100 5 253592350509913785400 6 606360201595955591200 7 606360201595955591200 (.b 8 295983736478058909100 9 1823631736604009275 10 403952655282551764400 11 598842993445560004400 (.b 12 286760826180795400000 13 173948842279731147600 14 7294526946416037100 15 86974421139865573800 (.b 16 86974421139865573800 17 1928383350847472000 18 471861252378045324800 19 28570612124719816400 .z))))))⟩,⟨[_qRe,_qRh,_qRi,_qRc,_qRd,_qRa,_qRj,_qRl,_qRm,_qRr,_qRs,_qRK,_qRI,_qRbG,_qRbV],(.le (.a (.a (.a (.m 150 _qv16) (.m 230 _qv14)) (.m 90 _qv5)) (.m 183 _qv17)) (.k 1640000) 1 68578201960 (.b 0 5618115170388 1 344692995894 2 4175859965670 3 3412995337455 (.b 4 789580801500 5 3812394126000 6 8955759273 7 2138532095200 (.b 8 8955759273000 9 4211792914545 10 399398788545 11 3812394126000 (.a 12 665485510500 (.a 13 136269125 (.a 14 305300 .z)))))))⟩,⟨[_qRh,_qRi,_qRd,_qRa,_qRj,_qRq,_qRl,_qRm,_qRr,_qRs,_qRK,_qRD,_qRI,_qRbG,_qRbV],(.le _qv5 (.k 15000) 1 11790153346788 (.b 0 344692995894 1 4175859965670 2 789580801500 3 3812394126000 (.b 4 8955759273 5 10286730294000 6 17911518546000 7 8955759273000 (.b 8 7624788252000 9 3812394126000 10 3812394126000 11 26201792308500 (.a 12 665485510500 (.a 13 136269125 (.a 14 305300 .z)))))))⟩,⟨[_qRe,_qRd,_qRa,_qRj,_qRq,_qRl,_qRm,_qRr,_qRs,_qRK,_qRD,_qRI,_qRbG,_qRbd,((.le (.a (.m 41 _qv16) (.m 36 (.a (.m 2 _qv14) _qv15))) (.a (.a (.a (.a (.s (.a (.s (.s (.a (.m 5 (.d _qv10 2)) (.m 31 (.s (.a _qv0 _qv1) _qv8))) (.m 36 (.s _qv1 (.m 2 _qv8)))) (.m 21 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 19 (.a _qv5 _qv3))) (.m 50 _qv2)) (.m 14 (.k (-16)))) (.m 1 (.d (.a (.k 13056) (.m 128 (.s _qv1 (.m 2 _qv8)))) 255))) (.m 11 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 3 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8)))),2040)],(.le (.a (.a _qv5 _qv3) _qv2) (.k 16500) 1 104553570 (.b 0 311876730 1 18896520 2 104123640 3 244035 (.b 4 279822720 5 488070000 6 244035000 7 208247280 (.b 8 104123640 9 104123640 10 714211140 11 17893860 (.a 12 2571 (.a 13 99068738 (.a 14 1966 .z)))))))⟩,⟨[_qRe,_qRb,_qRd,_qRa,_qRbE,_qRbp,_qR0,_qRq,_qRl,_qRm,_qRr,_qRs,_qR4,((.le (.a (.m 50 _qv16) (.m 50 (.a (.m 2 _qv14) _qv15))) (.a (.a (.a (.a (.s (.s (.a (.s (.s (.m 50 (.s (.a _qv0 _qv1) _qv8)) (.m 50 (.s _qv1 (.m 2 _qv8)))) (.m 30 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 17 (.a _qv5 _qv3))) (.m 61 _qv2)) (.m 320 (.k 1))) (.m 40 (.d (.a (.k 13056) (.m 128 (.s _qv1 (.m 2 _qv8)))) 255))) (.m 15 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 4 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8))) _qv19)),2040),_qRbd,_qRQ],(.le (.s (.a (.s (.s (.s (.a (.a (.a (.s (.a (.k (-1698485929350144)) (.m 3601720800 _qv6)) (.m 80038240 _qv20)) (.m 8753350682 _qv5)) (.m 34526071400 _qv3)) (.m 12915231162 _qv2)) (.m 7225152160 _qv16)) (.m 6883288640 _qv14)) (.m 3521682560 _qv15)) (.m 8003824000 _qv17)) (.m 10525441118 _qv21)) (.k 0) 1 51 (.b 0 1314408756618 1 102048756000 2 18368776080 3 102048756000 (.b 4 257189152458 5 409677824622 6 387785272800 7 572580272160 (.b 8 759242744640 9 383703322560 10 102048756000 11 102048756000 (.b 12 4081950240 13 2000956 14 2741309720 15 536797497018 .z)))))⟩,⟨[_qRe,_qRh,_qRi,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRj,_qRl,_qRm,_qRr,_qRs,_qRC,_qRbW],(.le (.a (.a (.a (.m 150 _qv16) (.m 230 _qv14)) (.m 90 _qv5)) (.m 183 _qv17)) (.k 1640000) 1 820 (.b 0 145248 1 81024 2 19320 3 7500 (.b 4 8985 5 46500 6 7500 7 8250 (.b 8 46500 9 108 10 27400 11 108000 (.b 12 37515 13 37515 14 49125 15 375 .z)))))⟩,⟨[_qRh,_qRi,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRj,_qRq,_qRl,_qRm,_qRC,_qRbW],(.le _qv5 (.k 15000) 1 73016 (.b 0 27008 1 6440 2 2500 3 15500 (.b 4 15500 5 2500 6 2750 7 15500 (.b 8 36 9 41000 10 72000 11 36000 (.a 12 16375 (.a 13 125 .z))))))⟩,⟨[_qRe,_qRi,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRj,_qRL,_qRu],(.le (.a _qv5 _qv3) (.k 19610) 1 7100278 (.b 0 8947278 1 5528790 2 462000 3 3038500 (.b 4 3038500 5 462000 6 692000 7 3038500 (.a 8 7001 (.a 9 3384250 (.a 10 125 .z))))))⟩,⟨[_qRe,_qRh,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRj,_qRL,_qRu],(.le _qv2 (.k 21750) 1 5528790 (.b 0 16047556 1 7100278 2 462000 3 3038500 (.b 4 3038500 5 462000 6 692000 7 3038500 (.a 8 7001 (.a 9 3384250 (.a 10 125 .z))))))⟩,⟨[_qRe,_qRh,_qRi,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRB,_qRL,_qRu],(.le (.k 195350) _qv12 1 473883688 (.b 0 15210866490 1 6681485181 2 6387595669 3 462000000 (.b 4 3038500000 5 3038500000 6 462000000 7 692000000 (.b 8 3038500000 9 7001 10 3384250000 11 125000 .z))))⟩,⟨[_qRu,_qRe,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRk,_qRp,_qRF,_qRbX],(.le (.a (.a _qv5 _qv3) _qv2) (.k 24100) 1 34226400 (.b 0 590 1 47045880 2 2180640 3 13316310 (.b 4 14341720 5 2180640 6 37264380 7 14341720 (.b 8 512705 9 16999070 10 2050820 11 41248 .z))))⟩,⟨[_qRe,_qRh,_qRi,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRB,_qRL,_qRu],(.le (.a (.m 4 _qv6) (.m 5 (.a _qv5 _qv3))) (.a (.k 1048577) _qv12) 1 473883688 (.b 0 13341526994 1 4812145685 2 2597067669 3 336912576 (.b 4 2215820048 5 2215820048 6 336912576 7 504639616 (.b 8 2215820048 9 7001 10 2467957544 11 91156 .z))))⟩,⟨[_qRe,_qRh,_qRi,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRH,_qRL,_qRbY],(.le (.a _qv6 (.a _qv5 _qv3)) (.a (.k 106850) _qv12) 1 1734920 (.b 0 26663452 1 152396 2 2918982 3 1339840 (.b 4 8792700 5 8792700 6 1339840 7 2009760 (.b 8 8792700 9 22 10 6196760 11 20935 .z))))⟩,⟨[_qRu,_qRe,_qRh,_qRi,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRp,_qRV],(.lt (.a (.m 2 _qv6) (.m 4 (.a _qv5 _qv3))) (.a (.m 3 _qv12) (.k 32500)) 1 577918548 (.b 0 229363 1 24317081768 2 9305677588 3 10631815330 (.b 4 847725648 5 5575355804 6 5575355804 7 847725648 (.b 8 13689301292 9 5575355804 10 6209773862 11 14002 .z))))⟩,⟨[_qRe,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRw,_qRL,((.le (.a (.m 93579 (.k 0)) (.m 82645 (.k 0))) (.a (.a (.a (.a (.s (.a (.s (.s (.a (.m 10934 (.d _qv10 2)) (.m 71711 (.s (.a _qv0 _qv1) _qv8))) (.m 82645 (.s _qv1 (.m 2 _qv8)))) (.m 49074 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 10934 (.a _qv5 _qv3))) (.m 100000 _qv2)) (.m 32716 (.k (-128)))) (.m 10934 (.s (.d (.s _qv1 (.m 2 _qv8)) 8) (.k 127)))) (.m 24537 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 5467 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8)))),8),_qRu],(.le (.a _qv6 (.m 3 (.a _qv5 _qv3))) (.k 348200) 1 10457881856 (.b 0 35761557000 1 1161107640 2 7634091432 3 7634091432 (.b 4 1161107640 5 1738673430 6 7634091432 7 28048280 (.a 8 8471833509 (.a 9 2907 (.a 10 279753 .z))))))⟩,⟨[((.le (.a (.m 88192 (.k 0)) (.m 77882 (.k 0))) (.a (.a (.a (.a (.s (.a (.s (.s (.a (.m 10310 (.d _qv10 2)) (.m 67572 (.s (.a _qv0 _qv1) _qv8))) (.m 77881 (.s _qv1 (.m 2 _qv8)))) (.m 46395 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 100000 (.a _qv5 _qv3))) (.m 94498 _qv2)) (.m 30930 (.k (-128)))) (.m 100000 (.s (.d (.s _qv1 (.m 2 _qv8)) 8) (.k 127)))) (.m 23198 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 5155 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8)))),8),_qRu,_qRe,_qRh,_qRc,_qRb,_qRd,_qRa,_qRk,_qRp,_qRj,_qRx],(.le (.a (.a (.a (.a (.m 4 (.s _qv4 _qv12)) (.m 6 (.s _qv1 (.m 2 _qv8)))) (.m 8 _qv13)) (.m 8 (.a _qv5 _qv3))) (.m 12 (.a (.a _qv6 _qv5) _qv3))) (.a (.k 4380000) (.m 8 _qv2)) 1 23415748503056 (.b 0 4240860050 1 3363885163 2 4018591449103620 3 53806555877377 (.b 4 1274854398742716 5 1228022901736604 6 1888710680605620 7 1228022901736604 (.b 8 23415748503056 9 850710042691288 10 2259335352571 11 946014403 .z))))⟩,⟨[_qRt,_qRe,_qRi,_qRc,_qRb,_qRd,_qRa,_qRk,_qRj,_qRH,_qRL,_qRbY],(.le (.a (.a (.a (.m 2 _qv13) (.m 3 (.s _qv1 (.m 2 _qv8)))) (.m 2 _qv5)) (.m 2 _qv3)) (.k 174500) 1 110564320 (.b 0 28547320 1 4284436180 2 510647742 3 1424421860 (.b 4 1451156700 5 221128640 6 1451156700 7 27641080 (.b 8 3011118 9 362 10 746309160 11 3455135 .z))))⟩,⟨[_qRu,_qRe,_qRh,_qRi,_qRc,_qRb,_qRd,_qRa,_qRk,_qRp,_qRy,_qRv,_qR7],(.fls (.b 0 1527125 1 202196051076 2 83223700038 3 65063738402 (.b 4 41354545000 5 37121354500 6 76093584500 7 37121354500 (.b 8 705531750 9 35230773750 10 940709000 11 32701143 (.a 12 66000 .z)))))⟩,⟨[_qRe,_qRi,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRj,_qRn,_qRu],(.le (.a _qv5 _qv3) (.k 19610) 1 7100278 (.b 0 8947278 1 5528790 2 462000 3 3038500 (.b 4 3038500 5 462000 6 692000 7 3038500 (.a 8 7001 (.a 9 3384250 (.a 10 125 .z))))))⟩,⟨[_qRe,_qRh,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRj,_qRn,_qRu],(.le _qv2 (.k 21750) 1 5528790 (.b 0 16047556 1 7100278 2 462000 3 3038500 (.b 4 3038500 5 462000 6 692000 7 3038500 (.a 8 7001 (.a 9 3384250 (.a 10 125 .z))))))⟩,⟨[_qRe,_qRh,_qRi,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRB,_qRn,_qRu],(.le (.k 195350) _qv12 1 473883688 (.b 0 15210866490 1 6681485181 2 6387595669 3 462000000 (.b 4 3038500000 5 3038500000 6 462000000 7 692000000 (.b 8 3038500000 9 7001 10 3384250000 11 125000 .z))))⟩,⟨[_qRt,_qRe,_qRh,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRx,_qRn,_qRu],(.le (.a (.a _qv5 _qv3) _qv2) (.k 24100) 1 4944670554 (.b 0 693155008 1 9335162606 2 1362178771 3 416258304 (.b 4 3430819200 5 2737664192 6 416258304 7 623486464 (.b 8 2737664192 9 7001 10 3049182176 11 112624 .z))))⟩,⟨[_qRe,_qRh,_qRi,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRz,_qRn,_qRu],(.le (.a (.m 4 _qv6) (.m 5 (.a _qv5 _qv3))) (.a (.k 1048577) _qv12) 1 676814674 (.b 0 11548124810 1 3514645334 2 858545199 3 283346448 (.b 4 1863524204 5 1863524204 6 283346448 7 424406368 (.b 8 1863524204 9 7001 10 2075574062 11 76663 .z))))⟩]
private theorem _qH3:checkChunk 90 23 _qL3=true:=by decide +kernel
@[reducible] private def _qL4:List QItem:=[⟨[_qRe,_qRh,_qRi,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRx,_qRn,_qRu],(.le (.a _qv6 (.a _qv5 _qv3)) (.a (.k 106850) _qv12) 1 693155008 (.b 0 13586678152 1 5613694317 2 4944670554 3 416258304 (.b 4 2737664192 5 2737664192 6 416258304 7 623486464 (.b 8 2737664192 9 7001 10 3049182176 11 112624 .z))))⟩,⟨[_qRe,_qRh,_qRi,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRx,_qRn,_qRu],(.lt (.a (.m 2 _qv6) (.m 4 (.a _qv5 _qv3))) (.a (.m 3 _qv12) (.k 32500)) 1 693155008 (.b 0 39884011672 1 15965060167 2 16220123662 3 1294516608 (.b 4 8513828384 5 8513828384 6 1294516608 7 1938972928 (.b 8 8513828384 9 21003 10 9482614352 11 350248 .z))))⟩,⟨[_qRt,_qRe,_qRi,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRx,_qRn,_qRu],(.le (.a _qv6 (.m 3 (.a _qv5 _qv3))) (.k 348200) 1 50454794600 (.b 0 15172777984 1 174524186080 2 7340915392 3 5782122192 (.b 4 53200869500 5 38028091516 6 5782122192 7 8660667872 (.b 8 38028091516 9 153248 10 42355296598 11 1564427 .z))))⟩,⟨[_qRn,_qRu,_qRe,_qRh,_qRi,_qRc,_qRb,_qRd,_qRa,_qRk,_qRj,_qRo],(.le (.a (.a (.a (.a (.m 4 (.s _qv4 _qv12)) (.m 6 (.s _qv1 (.m 2 _qv8)))) (.m 8 _qv13)) (.m 8 (.a _qv5 _qv3))) (.m 12 (.a (.a _qv6 _qv5) _qv3))) (.a (.k 4380000) (.m 8 _qv2)) 1 69122130 (.b 0 3774187990 1 149615 2 19888201396 3 8147126458 (.b 4 6209379410 5 3775085680 6 3636841420 7 551780120 (.b 8 3636841420 9 69122130 10 6405591 11 3080 .z))))⟩,⟨[_qRe,_qRh,_qRi,_qRc,_qRb,_qRd,_qRa,_qRk,_qRj,_qRn,_qRu],(.le (.a (.a (.a (.m 2 _qv13) (.m 3 (.s _qv1 (.m 2 _qv8)))) (.m 2 _qv5)) (.m 2 _qv3)) (.k 174500) 1 231000 (.b 0 15585556 1 6638278 2 5528790 3 2923000 (.b 4 3038500 5 461000 6 3038500 7 57750 (.a 8 7001 (.a 9 2806750 (.a 10 125 .z))))))⟩,⟨[_qRu,_qRe,_qRh,_qRi,_qRc,_qRb,_qRd,_qRa,_qRk,_qRp,_qRy,_qRv,_qR7],(.fls (.b 0 1527125 1 202196051076 2 83223700038 3 65063738402 (.b 4 41354545000 5 37121354500 6 76093584500 7 37121354500 (.b 8 705531750 9 35230773750 10 940709000 11 32701143 (.a 12 66000 .z)))))⟩,⟨[_qRe,_qRi,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRj,_qRE,_qRM],(.le (.a _qv5 _qv3) (.k 19610) 1 109688 (.b 0 122688 1 15840 2 6500 3 41500 (.b 4 41500 5 6500 6 6250 7 41500 (.a 8 96 (.a 9 45125 (.a 10 125 .z))))))⟩,⟨[_qRbZ,_qRM,_qRe,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRp,_qRw],(.le _qv2 (.k 21750) 1 3519914400 (.b 0 109400 1 172175 2 5751341400 3 298206700 (.b 4 1957221300 5 1957221300 6 298206700 7 4792046300 (.a 8 1957221300 (.a 9 2175653775 (.a 10 4510856 .z))))))⟩,⟨[_qRe,_qRh,_qRi,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qR7,_qRE,_qRM],(.le (.k 195350) _qv12 1 1026228 (.b 0 26580724 1 12476596 2 3257280 3 812500 (.b 4 5187500 5 5187500 6 812500 7 781250 (.b 8 5187500 9 12 10 5640625 11 15625 .z))))⟩,⟨[_qRbZ,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRE,_qRM,_qRbH],(.le (.a (.a _qv5 _qv3) _qv2) (.k 24100) 1 1934323084 (.b 0 45676 1 230815308 2 1495914692 3 1495914692 (.b 4 230815308 5 286235550 6 1495914692 7 1646401471 (.a 8 2116307 (.a 9 3453460 .z)))))⟩,⟨[_qRE,_qRM,_qRe,_qRh,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRv,_qRo],(.le (.a (.m 4 _qv6) (.m 5 (.a _qv5 _qv3))) (.a (.k 1048577) _qv12) 1 814384368 (.b 0 7387710131 1 20464571 2 39810705848 3 16804064024 (.b 4 1064157692 5 6794237572 6 6794237572 7 1064157692 (.b 8 1023228550 9 6794237572 10 9902328 11 9072 .z))))⟩,⟨[_qRe,_qRh,_qRi,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRo,_qRE,_qRM],(.le (.a _qv6 (.a _qv5 _qv3)) (.a (.k 106850) _qv12) 1 68942592 (.b 0 1608943528 1 722569384 2 125950944 3 47332012 (.b 4 302196692 5 302196692 6 47332012 7 45511550 (.b 8 302196692 9 768 10 328593391 11 910231 .z))))⟩,⟨[_qRe,_qRi,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRx,_qRE,_qRM,_qRbI],(.lt (.a (.m 2 _qv6) (.m 4 (.a _qv5 _qv3))) (.a (.m 3 _qv12) (.k 32500)) 1 8509143552 (.b 0 293628105720 1 16120086576 2 16025716132 3 104381140316 (.b 4 104381140316 5 16025716132 6 22318267978 7 104381140316 (.b 8 257832 9 115858448693 10 56502029 11 23041568 .z))))⟩,⟨[_qRE,_qRM,_qRe,_qRh,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRv],(.le (.a _qv6 (.m 3 (.a _qv5 _qv3))) (.k 348200) 1 72576 (.b 0 214073 1 593 2 1057496 3 389048 (.b 4 30836 5 196876 6 196876 7 30836 (.a 8 29650 (.a 9 196876 (.a 10 528 .z))))))⟩,⟨[_qRe,_qRh,_qRc,_qRb,_qRd,_qRa,_qRk,_qRE,_qRM,_qRbI,_qRj,_qRo],(.le (.a (.a (.a (.a (.m 4 (.s _qv4 _qv12)) (.m 6 (.s _qv1 (.m 2 _qv8)))) (.m 8 _qv13)) (.m 8 (.a _qv5 _qv3))) (.m 12 (.a (.a _qv6 _qv5) _qv3))) (.a (.k 4380000) (.m 8 _qv2)) 1 100905293295 (.b 0 20520399615532 1 3550396841836 2 5444499624870 3 5242689038280 (.b 4 669803038960 5 5242689038280 6 100905293295 7 5398529590010 (.b 8 4696130870 9 991273840 10 9218127462 11 4496220 .z))))⟩,⟨[_qRe,_qRh,_qRi,_qRc,_qRb,_qRd,_qRa,_qRk,_qRj,_qRE,_qRM],(.le (.a (.a (.a (.m 2 _qv13) (.m 3 (.s _qv1 (.m 2 _qv8)))) (.m 2 _qv5)) (.m 2 _qv3)) (.k 174500) 1 6500 (.b 0 451752 1 206376 2 31680 3 79750 (.b 4 83000 5 6000 6 83000 7 1625 (.a 8 192 (.a 9 74000 (.a 10 250 .z))))))⟩,⟨[_qRM,_qRbI,_qRe,_qRc,_qRb,_qRd,_qRa,_qRk,_qRp,_qRF,_qRy,_qRbX,_qRo],(.fls (.b 0 5369527960 1 7397101955 2 92605178212560 3 32593030535340 (.b 4 29270314147500 5 59822613604080 6 29270314147500 7 579026488260 (.b 8 27768286817165 9 75721270860 10 746794894060 11 28345740624 (.a 12 49914440 .z)))))⟩,⟨[_qRe,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRj,_qRn,_qRbt,_qR1],(.le (.a _qv5 _qv3) (.k 19610) 1 6908051888 (.b 0 7703497728 1 397720344 2 2616167656 3 2616167656 (.b 4 397720344 5 595407378 6 2616167656 7 6027776 (.a 8 2915044371 (.a 9 3039 (.a 10 14 .z))))))⟩,⟨[_qRe,_qRh,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRj,_qRn,_qR1],(.le _qv2 (.k 21750) 1 30390 (.b 0 52796 1 398 2 3000 3 17500 (.b 4 17500 5 3000 6 3750 7 17500 (.a 8 41 (.a 9 19125 (.a 10 125 .z))))))⟩,⟨[_qRt,_qRe,_qRi,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRH,_qRn,_qRb0],(.le (.k 195350) _qv12 1 23612752 (.b 0 5723168 1 448277856 2 64031332 3 24097160 (.b 4 164764424 5 159041256 6 24097160 7 22892302 (.b 8 159041256 9 372 10 170487407 11 602429 .z))))⟩,⟨[_qRe,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRj,_qRn,_qRbt,_qR1],(.le (.a (.a _qv5 _qv3) _qv2) (.k 24100) 1 8635064860 (.b 0 24391716300 1 1343064504 2 8199860496 3 8199860496 (.b 4 1343064504 5 1800043298 6 8199860496 7 19085850 (.a 8 9030293811 (.a 9 3749 (.a 10 35517724 .z))))))⟩,⟨[_qRe,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRn,_qRbt,_qR1,_qRV,_qRo],(.le (.a (.m 4 _qv6) (.m 5 (.a _qv5 _qv3))) (.a (.k 1048577) _qv12) 1 282586594003854792 (.b 0 3187976330507863560 1 121502001148049400 2 724873800692241016 3 724873800692241016 (.b 4 121502001148049400 5 157223518642780298 6 724873800692241016 7 795227497863119703 (.b 8 165347556839 9 4160943153725658 10 856309619256 11 1966788360440 .z))))⟩,⟨[_qRe,_qRh,_qRi,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRB,_qRn,_qRbu],(.le (.a _qv6 (.a _qv5 _qv3)) (.a (.k 106850) _qv12) 1 388799872 (.b 0 8774225592 1 1776258696 2 280554736 3 353346248 (.b 4 2324253816 5 2324253816 6 353346248 7 529786294 (.b 8 2324253816 9 5744 10 2589380041 11 116539 .z))))⟩,⟨[_qRe,_qRh,_qRi,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRx,_qRn,_qRbu],(.lt (.a (.m 2 _qv6) (.m 4 (.a _qv5 _qv3))) (.a (.m 3 _qv12) (.k 32500)) 1 71087744 (.b 0 2805798776 1 352748186 2 92145316 3 132743992 (.b 4 873168264 5 873168264 6 132743992 7 199028426 (.b 8 873168264 9 2154 10 972770039 11 43781 .z))))⟩,⟨[_qRe,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRj,_qRn,_qRbt,_qR1],(.le (.a _qv6 (.m 3 (.a _qv5 _qv3))) (.k 348200) 1 6908051888 (.b 0 36383862528 1 1503719256 2 9276942800 3 9276942800 (.b 4 1503719256 5 2047290490 6 9276942800 7 28469376 (.a 8 10233827127 (.a 9 5185 (.a 10 34381164 .z))))))⟩,⟨[_qRn,_qRbu,_qR1,_qRe,_qRh,_qRc,_qRb,_qRd,_qRa,_qRk,_qRj,_qRo],(.le (.a (.a (.a (.a (.m 4 (.s _qv4 _qv12)) (.m 6 (.s _qv1 (.m 2 _qv8)))) (.m 8 _qv13)) (.m 8 (.a _qv5 _qv3))) (.m 12 (.a (.a _qv6 _qv5) _qv3))) (.a (.k 4380000) (.m 8 _qv2)) 1 510270784785 (.b 0 27637580514045 1 1264655235 2 10322150240 3 105484036512764 (.b 4 19270537745852 5 27687926610010 6 26667385040440 7 4017704066370 (.b 8 26667385040440 9 510270784785 10 46926375194 11 22737060 .z))))⟩,⟨[_qRe,_qRi,_qRc,_qRb,_qRd,_qRa,_qRk,_qRn,_qRb0,_qRO,_qRj],(.le (.a (.a (.a (.m 2 _qv13) (.m 3 (.s _qv1 (.m 2 _qv8)))) (.m 2 _qv5)) (.m 2 _qv3)) (.k 174500) 1 27500 (.b 0 1078000 1 94108 2 349250 3 363000 (.b 4 24750 5 363000 6 6875 7 320375 (.a 8 1375 (.a 9 436 (.a 10 400 .z))))))⟩,⟨[_qRbu,_qR1,_qRe,_qRh,_qRc,_qRb,_qRd,_qRa,_qRk,_qRp,_qRy,_qRv,_qRo],(.fls (.b 0 439291728 1 996927005 2 34773824865736 3 6488371883824 (.b 4 9917698079494 5 8900804003932 6 18237610098256 7 8900804003932 (.b 8 169482345927 9 8444305738163 10 225976461236 11 8573132000 (.a 12 15103864 .z)))))⟩,⟨[_qRt,_qRe,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRj,_qR5,_qRbl,_qRl,_qRm,_qRr,_qRs,_qRL,_qRb1],(.le (.a (.a (.a (.m 150 _qv16) (.m 230 _qv14)) (.m 90 _qv5)) (.m 183 _qv17)) (.k 1640000) 1 75139584 (.b 0 46680400 1 6017437440 2 658809000 3 926895232 (.b 4 4317850800 5 658809000 6 988181550 7 4317850800 (.b 8 10000000 9 23155600 10 46680400 11 2624534880 (.b 12 9953319600 13 3437635968 14 3437635968 15 3214313775 (.a 16 15975 .z))))))⟩,⟨[_qRh,_qRi,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRO,_qRq,_qRl,_qRm,_qRL,_qRb1],(.le _qv5 (.k 15000) 1 102493200 (.b 0 1246600 1 1273246 2 5155000 3 33786000 (.b 4 33786000 5 5155000 6 7732250 7 33786000 (.b 8 77882 9 88192000 10 155764000 11 77882000 (.a 12 25151125 (.a 13 125 .z))))))⟩,⟨[_qRe,_qRh,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRw,_qRq,_qRl,_qRm,_qRL,_qRbe],(.le (.a (.a _qv5 _qv3) _qv2) (.k 16500) 1 5598800 (.b 0 10406750 1 1480475 2 462000 3 3038500 (.b 4 3038500 5 462000 6 692000 7 3038500 (.b 8 7001 9 7925000 10 14002000 11 7001000 (.a 12 3384250 (.a 13 125 .z))))))⟩,⟨[_qRe,_qRc,_qRd,_qRa,_qRbE,_qRbp,_qR0,_qRq,_qRl,_qRm,_qRr,_qRs,_qRK,_qR4,((.le (.a (.m 45 _qv16) (.m 45 (.a (.m 2 _qv14) _qv15))) (.a (.a (.a (.a (.s (.s (.a (.s (.s (.m 45 (.s (.a _qv0 _qv1) _qv8)) (.m 36 (.s _qv1 (.m 2 _qv8)))) (.m 27 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 18 (.a _qv5 _qv3))) (.m 55 _qv2)) (.m 2304 (.k 1))) (.m 9 (.d (.s (.s _qv1 (.m 2 _qv8)) (.k 1016)) 8))) (.m 14 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 3 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8))) _qv19)),8),_qRL,_qRQ],(.le (.s (.a (.s (.s (.s (.a (.a (.a (.s (.a (.k (-1698485929350144)) (.m 3601720800 _qv6)) (.m 80038240 _qv20)) (.m 8753350682 _qv5)) (.m 34526071400 _qv3)) (.m 12915231162 _qv2)) (.m 7225152160 _qv16)) (.m 6883288640 _qv14)) (.m 3521682560 _qv15)) (.m 8003824000 _qv17)) (.m 10525441118 _qv21)) (.k 0) 1 1 (.b 0 25772720718 1 700334600 2 340162520 3 1800860400 (.b 4 5843306958 5 8513127962 6 7203441600 7 10826872960 (.b 8 14086730240 9 7123403360 10 2901386200 11 1100525800 (.b 12 1800860400 13 80038240 14 10004780 15 680325040 (.a 16 10525441118 .z))))))⟩]
private theorem _qH4:checkChunk 83 23 _qL4=true:=by decide +kernel
@[reducible] private def _qL5:List QItem:=[⟨[_qRe,_qRh,_qRi,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRj,_qRl,_qRm,_qRr,_qRs,_qRn,_qRbe],(.le (.a (.a (.a (.m 150 _qv16) (.m 230 _qv14)) (.m 90 _qv5)) (.m 183 _qv17)) (.k 1640000) 1 158500 (.b 0 33877668 1 21300834 2 16586370 3 1386000 (.b 4 1864125 5 9115500 6 1386000 7 2076000 (.b 8 9115500 9 21003 10 5551000 11 21003000 (.b 12 7251375 13 7251375 14 10152750 15 375 .z)))))⟩,⟨[_qRh,_qRi,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRj,_qRq,_qRl,_qRm,_qRn,_qRbe],(.le _qv5 (.k 15000) 1 16047556 (.b 0 7100278 1 5528790 2 462000 3 3038500 (.b 4 3038500 5 462000 6 692000 7 3038500 (.b 8 7001 9 7925000 10 14002000 11 7001000 (.a 12 3384250 (.a 13 125 .z))))))⟩,⟨[_qRe,_qRh,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRj,_qRq,_qRl,_qRm,_qRn,_qRbe],(.le (.a (.a _qv5 _qv3) _qv2) (.k 16500) 1 5528790 (.b 0 10518766 1 1571488 2 462000 3 3038500 (.b 4 3038500 5 462000 6 692000 7 3038500 (.b 8 7001 9 7925000 10 14002000 11 7001000 (.a 12 3384250 (.a 13 125 .z))))))⟩,⟨[_qRbe,_qRi,_qRd,_qRa,_qRp,_qRQ,_qRbq,_qRbr,_qR0,_qRq,_qRl,_qRm,_qRr,_qRs,_qRK,_qRbF,_qRD,_qRI],(.le (.s (.a (.s (.s (.s (.a (.a (.a (.s (.a (.k (-1698485929350144)) (.m 3601720800 _qv6)) (.m 80038240 _qv20)) (.m 8753350682 _qv5)) (.m 34526071400 _qv3)) (.m 12915231162 _qv2)) (.m 7225152160 _qv16)) (.m 6883288640 _qv14)) (.m 3521682560 _qv15)) (.m 8003824000 _qv17)) (.m 10525441118 _qv21)) (.k 0) 1 19156 (.b 0 2965113625 1 84688557860728 2 176969841594500 3 72075981996500 (.b 4 80277486283250 5 201625350056408 6 493702238074008 7 493702238074008 (.b 8 235064647553800 9 326393218601960 10 463996445005840 11 233531435028360 (.b 12 144151963993000 13 72075981996500 14 72075981996500 15 1533212525440 (.a 16 333929939225000 (.a 17 10959059958000 .z)))))))⟩,⟨[_qRe,_qRh,_qRi,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRj,_qRl,_qRm,_qRr,_qRs,_qRE,_qRbJ],(.le (.a (.a (.a (.m 150 _qv16) (.m 230 _qv14)) (.m 90 _qv5)) (.m 183 _qv17)) (.k 1640000) 1 2180 (.b 0 500928 1 329064 2 47520 3 19500 (.b 4 24765 5 124500 6 19500 7 18750 (.b 8 124500 9 288 10 74600 11 288000 (.b 12 99735 13 99735 14 135375 15 375 .z)))))⟩,⟨[_qRh,_qRi,_qRf,_qRb,_qRg,_qRd,_qRa,_qRj,_qRq,_qRl,_qRm,_qRr,_qRs,_qRD,_qRE,_qRbJ],(.le _qv5 (.k 15000) 1 232376 (.b 0 109688 1 15840 2 6500 3 41500 (.b 4 6500 5 6250 6 41500 7 96 (.b 8 109000 9 192000 10 96000 11 41500 (.b 12 41500 13 166000 14 45125 15 125 .z)))))⟩,⟨[_qRe,_qRh,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRj,_qRq,_qRl,_qRm,_qRr,_qRs,_qR4,((.le (.a (.m 35 _qv16) (.m 35 (.a (.m 2 _qv14) _qv15))) (.a (.a (.a (.a (.s (.s (.s (.s (.m 35 (.s (.a _qv0 _qv1) _qv8)) (.m 33 (.s _qv1 (.m 2 _qv8)))) (.m 21 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 43 _qv2)) (.m 3584 (.k 1))) (.m 26 (.k 1))) (.m 11 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 2 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8))) _qv19)),8),_qRE,_qRbJ,_qRQ],(.le (.s (.a (.s (.s (.s (.a (.a (.a (.s (.a (.k (-1698485929350144)) (.m 3601720800 _qv6)) (.m 80038240 _qv20)) (.m 8753350682 _qv5)) (.m 34526071400 _qv3)) (.m 12915231162 _qv2)) (.m 7225152160 _qv16)) (.m 6883288640 _qv14)) (.m 3521682560 _qv15)) (.m 8003824000 _qv17)) (.m 10525441118 _qv21)) (.k 0) 1 7920 (.b 0 2061200984792056 1 735848088068248 2 55969187540500 3 352587464379500 (.b 4 368435035899500 5 55969187540500 6 56035186494050 7 368435035899500 (.b 8 877334075616 9 1017970027068200 10 1752132539788800 11 876700172755200 (.b 12 15847571520000 13 15847571520000 14 633902860800 15 79237857600 (.a 16 396479106954625 (.a 17 1076330529625 (.a 18 83361493654560 .z))))))))⟩,⟨[_qRe,_qRh,_qRi,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRj,_qRl,_qRm,_qRr,_qRs,_qRn,_qRbK],(.le (.a (.a (.a (.m 150 _qv16) (.m 230 _qv14)) (.m 90 _qv5)) (.m 183 _qv17)) (.k 1640000) 1 130040 (.b 0 16792392 1 6473496 2 149280 3 1137000 (.b 4 1529670 5 7479000 6 1137000 7 1704750 (.b 8 7479000 9 17232 10 4554800 11 17232000 (.b 12 5949330 13 5949330 14 8332125 15 375 .z)))))⟩,⟨[_qRh,_qRi,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRj,_qRq,_qRl,_qRm,_qRn,_qRbK],(.le _qv5 (.k 15000) 1 9498664 (.b 0 2157832 1 49760 2 379000 3 2493000 (.b 4 2493000 5 379000 6 568250 7 2493000 (.b 8 5744 9 6502000 10 11488000 11 5744000 (.a 12 2777375 (.a 13 125 .z))))))⟩,⟨[_qRe,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRO,_qRq,_qRl,_qRm,_qRn,((.le (.a (.m 280652 _qv16) (.m 247934 (.a (.m 2 _qv14) _qv15))) (.a (.a (.a (.s (.a (.s (.s (.a (.m 32718 (.d _qv10 2)) (.m 215216 (.s (.a _qv0 _qv1) _qv8))) (.m 247934 (.s _qv1 (.m 2 _qv8)))) (.m 147038 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 32718 (.a _qv5 _qv3))) (.m 300000 _qv2)) (.m 98026 (.k (-256)))) (.m 73519 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 16359 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8)))),8),((.le (.a (.m 47 _qv16) (.m 41 (.a (.m 2 _qv14) _qv15))) (.a (.a (.a (.s (.a (.s (.s (.a (.m 6 (.d _qv10 2)) (.m 35 (.s (.a _qv0 _qv1) _qv8))) (.m 40 (.s _qv1 (.m 2 _qv8)))) (.m 24 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 52 (.a _qv5 _qv3))) (.m 80 _qv2)) (.m 16 (.k (-256)))) (.m 12 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 3 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8)))),8)],(.le (.a (.a _qv5 _qv3) _qv2) (.k 16500) 1 71607947120 (.b 0 198492840000 1 10749778008 2 65593621992 3 65593621992 (.b 4 10749778008 5 14394993346 6 65593621992 7 152686800 (.b 8 174186356016 9 305373600000 10 152686800000 11 72229806747 (.a 12 29623 (.a 13 286373198 .z))))))⟩,⟨[_qRbK,_qRd,_qRa,_qRp,_qRQ,_qRbq,_qRbr,_qR7,_qR0,_qRq,_qRl,_qRm,_qRr,_qRbs,_qRs,_qRK,((.le (.a _qv15 (.m 9 _qv14)) _qv20),1),_qRD,_qRI],(.le (.s (.a (.s (.s (.s (.a (.a (.a (.s (.a (.k (-1698485929350144)) (.m 3601720800 _qv6)) (.m 80038240 _qv20)) (.m 8753350682 _qv5)) (.m 34526071400 _qv3)) (.m 12915231162 _qv2)) (.m 7225152160 _qv16)) (.m 6883288640 _qv14)) (.m 3521682560 _qv15)) (.m 8003824000 _qv17)) (.m 10525441118 _qv21)) (.k 0) 1 4637248880 (.b 0 1480590038090945 1 72525222425846849880 2 29528887719685807080 3 32897230056342706955 (.b 4 48809090035951447840 5 144033942048391590496 6 144033942048391590496 7 20861485458124 (.b 8 65660717092997114996 9 110519200183128175920 10 178468298046014698704 11 84738149176227808640 (.b 12 60841828814264920516 13 1784053374893306356 14 31312941094579113436 15 29528887719685807080 (.a 16 371157238797171200 (.a 17 169639560915429674104 (.a 18 4489148995491745240 .z))))))))⟩,⟨[((.le (.a (.m 107 (.k 0)) (.m 87 (.k 0))) (.a (.a (.a (.a (.s (.a (.s (.s (.a (.m 20 (.d _qv10 2)) (.m 67 (.s (.a _qv0 _qv1) _qv8))) (.m 87 (.s _qv1 (.m 2 _qv8)))) (.m 53 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 103 (.a _qv5 _qv3))) (.m 103 _qv2)) (.m 36 (.k (-4)))) (.m 51 (.s _qv1 (.m 2 _qv8)))) (.m 26 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 4 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8)))),8),((.le (.a (.m 6 (.k 0)) (.m 5 (.k 0))) (.a (.a (.a (.s (.a (.s (.s (.a (.m 1 (.d _qv10 2)) (.m 4 (.s (.a _qv0 _qv1) _qv8))) (.m 3 (.s _qv1 (.m 2 _qv8)))) (.m 3 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 6 (.a _qv5 _qv3))) (.m 6 _qv2)) (.m 2 (.k (-4)))) (.m 2 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 1 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8)))),8),_qRe,_qRh,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRt,_qRv,_qRo],(.fls (.b 0 573931 1 6887172 2 906693880 3 51546736 (.b 4 73463168 5 297761404 6 264008260 7 73463168 (.b 8 34435860 9 264008260 10 33753144 11 332696 (.a 12 376 .z)))))⟩,⟨[_qRe,_qRi,_qRf,_qRc,_qRb,_qRg,_qRa,_qRp,_qRj,_qR2,_qR8],(.le (.a _qv5 _qv3) (.k 19610) 1 478 (.b 0 1278 1 390 2 100 3 400 (.b 4 400 5 100 6 400 7 25 (.a 8 1 (.a 9 25 (.a 10 350 .z))))))⟩,⟨[_qRS,_qRe,_qRh,_qRf,_qRc,_qRb,_qRg,_qRa,_qR2,_qR8,_qRv],(.le _qv2 (.k 21750) 1 218414 (.b 0 125 1 533332 2 25666 3 35500 (.b 4 165000 5 165000 6 35500 7 165000 (.a 8 6625 (.a 9 21000 (.a 10 401 .z))))))⟩,⟨[_qRe,_qRh,_qRi,_qRf,_qRc,_qRb,_qRg,_qRa,_qRp,_qRz,_qR2,_qR8],(.le (.k 195350) _qv12 1 96674 (.b 0 1494668 1 347192 2 496199 3 100000 (.b 4 400000 5 400000 6 100000 7 400000 (.b 8 25000 9 1 10 25000 11 350000 .z))))⟩,⟨[_qRt,_qRe,_qRh,_qRf,_qRc,_qRb,_qRg,_qRa,_qRp,_qRo,_qR2,_qR8],(.le (.a (.a _qv5 _qv3) _qv2) (.k 24100) 1 14752024 (.b 0 3590760 1 48440904 2 2275584 3 3640924 (.b 4 18154456 5 14563696 6 3640924 7 14563696 (.b 8 910231 9 40 10 910231 11 12743234 .z))))⟩,⟨[_qRe,_qRh,_qRf,_qRc,_qRb,_qRg,_qRa,_qRp,_qRB,_qRbz,_qR2,_qR8],(.le (.a (.m 4 _qv6) (.m 5 (.a _qv5 _qv3))) (.a (.k 1048577) _qv12) 1 72615605870 (.b 0 1364157780350 1 241804220324 2 64663357652 3 258653430608 (.b 4 258653430608 5 64663357652 6 258653430608 7 16165839413 (.b 8 142438 9 794658 10 16165839413 11 226321751782 .z))))⟩,⟨[_qRt,_qRe,_qRi,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRk,_qRF,_qRB,_qRbv],(.le (.a _qv6 (.a _qv5 _qv3)) (.a (.k 106850) _qv12) 1 63966740 (.b 0 24027660 1 1579140140 2 53928788 3 83908080 (.b 4 540295430 5 517433160 6 83908080 7 121666716 (.b 8 517433160 9 582695 10 2330780 11 1300 (.a 12 233078 .z)))))⟩,⟨[_qRe,_qRh,_qRi,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRz,_qR2,_qRT],(.lt (.a (.m 2 _qv6) (.m 4 (.a _qv5 _qv3))) (.a (.m 3 _qv12) (.k 32500)) 1 1924779340 (.b 0 80166406024 1 11627664544 2 10006742782 3 4796568268 (.b 4 23143652392 5 23143652392 6 4796568268 7 505197360 (.b 8 23143652392 9 59730 10 835680633 11 701663 .z))))⟩,⟨[_qR2,_qRe,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRj,_qRw,((.le (.a (.m 5955 (.k 0)) (.m 5243 (.k 0))) (.a (.a (.a (.a (.s (.a (.a (.a (.a (.a (.m 712 (.d _qv10 2)) (.m 4531 (.s (.a _qv0 _qv1) _qv8))) (.m (-5237) (.s _qv1 (.m 2 _qv8)))) (.m (-3066) (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 713 (.a _qv5 _qv3))) (.m (-9999) _qv2)) (.k 16360)) (.m 712 (.d (.a (.k 17408) (.s _qv1 (.m 2 _qv8))) 3))) (.m 1535 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 357 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8))) (.m 0 _qv19))),24)],(.le (.a _qv6 (.m 3 (.a _qv5 _qv3))) (.k 348200) 1 17636451200 (.b 0 576909075 1 73689547800 2 3465561900 3 16599310500 (.b 4 16599310500 5 3465561900 6 465163500 7 16599310500 (.a 8 12549300 (.a 9 45216896 (.a 10 135525 .z))))))⟩,⟨[((.le (.a (.m 17 (.k 0)) (.m 15 (.k 0))) (.a (.a (.a (.a (.s (.a (.s (.s (.a (.m 2 (.d _qv10 2)) (.m 13 (.s (.a _qv0 _qv1) _qv8))) (.m 9 (.s _qv1 (.m 2 _qv8)))) (.m 9 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 18 (.a _qv5 _qv3))) (.m 20 _qv2)) (.m 6 (.k (-8)))) (.m 4 (.d (.a (.k 17408) (.s _qv1 (.m 2 _qv8))) 3))) (.m 5 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 1 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8)))),24),_qRT,_qRbv,_qRS,_qRe,_qRc,_qRb,_qRd,_qRa,_qRk,_qRO,_qRb2],(.le (.a (.a (.a (.a (.m 4 (.s _qv4 _qv12)) (.m 6 (.s _qv1 (.m 2 _qv8)))) (.m 8 _qv13)) (.m 8 (.a _qv5 _qv3))) (.m 12 (.a (.a _qv6 _qv5) _qv3))) (.a (.k 4380000) (.m 8 _qv2)) 1 618452389919736 (.b 0 44627267155712 1 103903071717 2 9733791752440 3 2182118224233 (.b 4 102771485312183520 5 32284897931259696 6 31047993151420224 7 4499659610000928 (.b 8 31047993151420224 9 618452389919736 10 51757001356272 11 30129461424 .z))))⟩,⟨[_qRe,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRk,_qR8,_qRbv,_qRt,_qRO,_qRH],(.le (.a (.a (.a (.m 2 _qv13) (.m 3 (.s _qv1 (.m 2 _qv8)))) (.m 2 _qv5)) (.m 2 _qv3)) (.k 174500) 1 1786132 (.b 0 99235344 1 1742056 2 34086654 3 32771640 (.b 4 1742056 5 5919632 6 32771640 7 446533 (.b 8 4539140 9 14762 10 2208080 11 50380 (.a 12 28 .z)))))⟩,⟨[_qRT,_qRbv,_qRS,_qRe,_qRc,_qRb,_qRd,_qRa,_qRk,_qRB,_qRy,_qRbH,_qRb3],(.fls (.b 0 129524113252281075 1 5989862216157889360 2 1470230675946392775 3 39821604820099889830944 (.b 4 17693390575152762709200 5 15795454848294982581600 6 2419045843221458356320 7 15795454848294982581600 (.b 8 316322621142963354600 9 8532981474899808 10 421763494857284472800 11 9281269376316641456 (.a 12 24742509711662912 .z)))))⟩,⟨[_qRe,_qRi,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRw,_qRb4,_qRT],(.le (.a _qv5 _qv3) (.k 19610) 1 785725 (.b 0 2538525 1 78200 2 170900 3 824600 (.b 4 824600 5 170900 6 18000 7 824600 (.a 8 1991 (.a 9 29775 (.a 10 25 .z))))))⟩,⟨[_qRS,_qRe,_qRh,_qRf,_qRc,_qRb,_qRg,_qRa,_qRb5,_qRbw,_qRv],(.le _qv2 (.k 21750) 1 1441804 (.b 0 625 1 4629152 2 469076 3 282500 (.b 4 1360500 5 1360500 6 282500 7 1360500 (.a 8 48875 (.a 9 2625 (.a 10 3286 .z))))))⟩,⟨[_qRT,_qRS,_qRe,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRp,_qRV,_qRo],(.le (.k 195350) _qv12 1 4573902239736000 (.b 0 1080663775857 1 2655249239500 2 40329729405528000 3 2430313288819704 (.b 4 16304762711180296 5 16304762711180296 6 2430313288819704 7 39864279642842276 (.b 8 16304762711180296 9 18115302095373431 10 35540016000 11 1930136000 .z))))⟩,⟨[_qRe,_qRh,_qRf,_qRc,_qRb,_qRg,_qRa,_qRp,_qRv,_qRb5,_qRbw],(.le (.a (.a _qv5 _qv3) _qv2) (.k 24100) 1 157978 (.b 0 669386 1 2204 2 45000 3 218500 (.b 4 218500 5 45000 6 218500 7 2500 (.a 8 527 (.a 9 7750 (.a 10 875 .z))))))⟩,⟨[_qRU,_qRbw,_qRS,_qRe,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRw,_qRo],(.le (.a (.m 4 _qv6) (.m 5 (.a _qv5 _qv3))) (.a (.k 1048577) _qv12) 1 152427762000 (.b 0 1746770296475 1 14246890800 2 125983075 3 5251780012800 (.b 4 237021034200 5 1598128217800 6 1598128217800 7 237021034200 (.b 8 184316895550 9 1598128217800 10 2582009552 11 1698000 .z))))⟩,⟨[_qRe,_qRh,_qRi,_qRf,_qRc,_qRb,_qRg,_qRa,_qRp,_qRV,_qRb4,_qRbw],(.le (.a _qv6 (.a _qv5 _qv3)) (.a (.k 106850) _qv12) 1 261016776 (.b 0 2481275232 1 221309512 2 260091172 3 157712040 (.b 4 765779572 5 765779572 6 157712040 7 765779572 (.b 8 8761780 9 2108 10 27161518 11 3066623 .z))))⟩,⟨[_qRe,_qRh,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRk,_qRF,_qRz,_qRU,_qRT],(.lt (.a (.m 2 _qv6) (.m 4 (.a _qv5 _qv3))) (.a (.m 3 _qv12) (.k 32500)) 1 3093568000 (.b 0 110024976000 1 7943296000 2 4769538872 3 30041873128 (.b 4 32060877128 5 4769538872 6 7140496902 7 32060877128 (.b 8 1009502000 9 4038008000 10 96000 11 37659337183 (.a 12 2301901 .z)))))⟩,⟨[_qRU,_qRS,_qRe,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRw,((.le (.a (.m 5882 (.k 0)) (.m 5182 (.k 0))) (.a (.a (.a (.a (.s (.a (.a (.a (.a (.a (.m 700 (.d _qv10 2)) (.m 4482 (.s (.a _qv0 _qv1) _qv8))) (.m (-5174) (.s _qv1 (.m 2 _qv8)))) (.m (-3011) (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 701 (.a _qv5 _qv3))) (.m (-9999) _qv2)) (.k 16064)) (.m 1 (.s _qv1 (.m 2 _qv8)))) (.m 1507 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 350 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8))) (.m 0 _qv19))),8)],(.le (.a _qv6 (.m 3 (.a _qv5 _qv3))) (.k 348200) 1 2655925600 (.b 0 2108452175 1 188575 2 8936179200 3 293717400 (.b 4 1882703800 5 1882703800 6 293717400 7 411784750 (.a 8 1882703800 (.a 9 7008768 (.a 10 100050 .z))))))⟩,⟨[_qRU,_qRT,_qRS,_qRe,_qRc,_qRb,_qRd,_qRa,_qRk,_qRbH,_qRv,_qRb3],(.le (.a (.a (.a (.a (.m 4 (.s _qv4 _qv12)) (.m 6 (.s _qv1 (.m 2 _qv8)))) (.m 8 _qv13)) (.m 8 (.a _qv5 _qv3))) (.m 12 (.a (.a _qv6 _qv5) _qv3))) (.a (.k 4380000) (.m 8 _qv2)) 1 63319582790784 (.b 0 3502563597167128 1 184454337789 2 1727323255937 3 10583955889739472 (.b 4 3511015759109024 5 3384376593527456 6 501995289787664 7 3384376593527456 (.b 8 63319582790784 9 240374788640 10 5345828855720 11 3208776192 .z))))⟩]
private theorem _qH5:checkChunk 97 23 _qL5=true:=by decide +kernel
@[reducible] private def _qL6:List QItem:=[⟨[_qRU,_qRT,_qRS,_qRe,_qRi,_qRc,_qRb,_qRd,_qRa,_qRk,_qRj],(.le (.a (.a (.a (.m 2 _qv13) (.m 3 (.s _qv1 (.m 2 _qv8)))) (.m 2 _qv5)) (.m 2 _qv3)) (.k 174500) 1 17460864 (.b 0 215485432 1 13149 2 106625 3 685999728 (.b 4 1579040 5 224735840 6 233466272 7 34629584 (.a 8 233466272 (.a 9 4365216 (.a 10 536776 .z))))))⟩,⟨[_qRU,_qRT,_qRS,_qRe,_qRc,_qRb,_qRd,_qRa,_qRk,_qRy,_qRj,_qRb2,_qRo],(.fls (.b 0 814771938539569528 1 46883949189903 2 438163862710091 3 2747485255720690224 (.b 4 956331493143586112 5 859812987516131936 6 127533709416045968 7 859812987516131936 (.b 8 16086417604575696 9 21448556806100928 10 748187651382888 11 1118949358368 (.a 12 410151442240 .z)))))⟩,⟨[((.le (.a (.m 6096 (.k 0)) (.m 5369 (.k 0))) (.a (.a (.a (.a (.s (.a (.a (.a (.a (.a (.m 727 (.d _qv10 2)) (.m 4642 (.s (.a _qv0 _qv1) _qv8))) (.m (-5362) (.s _qv1 (.m 2 _qv8)))) (.m (-3264) (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 6856 (.a _qv5 _qv3))) (.m (-6488) _qv2)) (.k 34832)) (.m 10001 (.d (.a (.k 40) (.m 11 (.s _qv1 (.m 2 _qv8)))) 20))) (.m 1633 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 364 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8))) (.m 0 _qv19))),40),_qRb6,((.le (.a (.m 8559 (.k 0)) (.m 7520 (.k 0))) (.a (.a (.a (.a (.s (.a (.s (.s (.a (.m 1039 (.d _qv10 2)) (.m 6481 (.s (.a _qv0 _qv1) _qv8))) (.m 7519 (.s _qv1 (.m 2 _qv8)))) (.m 4577 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 1039 (.a _qv5 _qv3))) (.m 9560 _qv2)) (.m 3052 (.k (-16)))) (.m 14000 (.s _qv1 (.m 2 _qv8)))) (.m 2288 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 520 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8)))),8),_qRe,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRt,_qRx,_qRo],(.fls (.b 0 16039586971442 1 1919703125071492244 2 610343873575 3 4404836612688907640 (.b 4 235752183703344380 5 1874907191786077660 6 1504937809007233580 7 235752183703344380 (.b 8 351743072901190100 9 1504937809007233580 10 369969382778844080 11 2623400946520 (.a 12 1227948421680 .z)))))⟩,⟨[_qRe,_qRh,_qRd,_qRa,_qR5,_qRq,_qRl,_qRm,((.le (.a (.m 107 _qv16) (.m 87 (.a (.m 2 _qv14) _qv15))) (.a (.a (.a (.a (.s (.a (.s (.s (.a (.m 20 (.d _qv10 2)) (.m 67 (.s (.a _qv0 _qv1) _qv8))) (.m 87 (.s _qv1 (.m 2 _qv8)))) (.m 53 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 103 (.a _qv5 _qv3))) (.m 103 _qv2)) (.m 36 (.k (-4)))) (.m 51 (.s _qv1 (.m 2 _qv8)))) (.m 26 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 4 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8)))),8),((.le (.a (.m 6 _qv16) (.m 5 (.a (.m 2 _qv14) _qv15))) (.a (.a (.a (.s (.a (.s (.s (.a (.m 1 (.d _qv10 2)) (.m 4 (.s (.a _qv0 _qv1) _qv8))) (.m 3 (.s _qv1 (.m 2 _qv8)))) (.m 3 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 6 (.a _qv5 _qv3))) (.m 6 _qv2)) (.m 2 (.k (-4)))) (.m 2 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 1 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8)))),8),_qRt,_qRo,_qRr,_qRs,_qRK,_qRD,_qRI],(.fls (.b 0 205699144 1 11804800 2 7801980 3 59815180 (.b 4 665392 5 186207256 6 305837616 7 152918808 (.b 8 130033 9 1560396 10 15081192 11 168 (.b 12 134711552 13 74896372 14 59815180 15 502436968 (.a 16 16644224 .z))))))⟩,⟨[_qRe,_qRh,_qRi,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRk,_qRF,_qRj,_qRl,_qRm,_qRr,_qRs,_qRb7],(.le (.a (.a (.a (.m 150 _qv16) (.m 230 _qv14)) (.m 90 _qv5)) (.m 183 _qv17)) (.k 1640000) 1 392 (.b 0 32232 1 1256 2 40 3 3600 (.b 4 4216 5 22200 6 3600 7 5220 (.b 8 22200 9 25 10 100 11 52 (.b 12 13040 13 51600 14 17934 15 17934 (.a 16 10 .z))))))⟩,⟨[_qRt,_qRh,_qRf,_qRb,_qRg,_qRd,_qRa,_qRF,_qR7,_qR5,_qRbO,_qRq,_qRl,_qRm,_qRr,_qRs,_qRD,_qRb7],(.le _qv5 (.k 15000) 1 18636593240 (.b 0 1325544500 1 427906050 2 996784290 3 6090443460 (.b 4 996784290 5 1436649651 6 6090443460 7 4572405 (.b 8 15500 9 15359072 10 4572405 11 16131444840 (.b 12 28312331760 13 14156165880 14 7415987960 15 7415987960 (.a 16 29663951840 (.a 17 2743443 .z)))))))⟩,⟨[_qRe,_qRh,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRj,_qR5,_qRl,_qRm,_qRr,_qRs,_qRU,_qRbL],(.le (.a (.a (.a (.m 150 _qv16) (.m 230 _qv14)) (.m 90 _qv5)) (.m 183 _qv17)) (.k 1640000) 1 6024 (.b 0 702640 1 222400 2 51800 3 72602 (.b 4 348200 5 51800 6 77550 7 348200 (.b 8 800 9 168000 10 214480 11 800000 (.b 12 275598 13 275598 14 387075 15 25 .z)))))⟩,⟨[_qRh,_qRf,_qRc,_qRb,_qRg,_qRd,_qRa,_qRj,_qRbp,_qRq,_qRl,_qRm,_qRU,_qRbL],(.le _qv5 (.k 15000) 1 56512 (.b 0 15616 1 2072 2 13928 3 13928 (.b 4 2072 5 3102 6 13928 7 32 (.b 8 6720 9 36144 10 64000 11 32000 (.a 12 15483 (.a 13 1 .z))))))⟩,⟨[_qRU,_qRbL,_qRd,_qRa,_qRQ,_qRbq,_qRbr,((.le (.a (.m 4 _qv6) (.m 5 (.a _qv5 _qv3))) (.a (.k 1048577) _qv12)),1),_qR0,_qRq,_qRl,_qRm,_qRr,_qRbs,_qRs,_qRK,_qRbF,_qRD,_qRI],(.le (.s (.a (.s (.s (.s (.a (.a (.a (.s (.a (.k (-1698485929350144)) (.m 3601720800 _qv6)) (.m 80038240 _qv20)) (.m 8753350682 _qv5)) (.m 34526071400 _qv3)) (.m 12915231162 _qv2)) (.m 7225152160 _qv16)) (.m 6883288640 _qv14)) (.m 3521682560 _qv15)) (.m 8003824000 _qv17)) (.m 10525441118 _qv21)) (.k 0) 1 16000 (.b 0 99983262040623 1 6457615581 2 20031523532262 3 89941669812168 (.b 4 168407057888000 5 412363531488000 6 412363531488000 7 8438213296000 (.b 8 238956591504000 9 349006492119664 10 557172868608000 11 262990619552000 (.b 12 188321552920336 13 8438213296000 14 98379883108168 15 89941669812168 (.a 16 1280611840000 (.a 17 512242585476168 (.a 18 13380179483832 .z))))))))⟩,⟨[((.le (.a (.m 6096 _qv16) (.m 5369 (.a (.m 2 _qv14) _qv15))) (.a (.a (.a (.a (.s (.a (.a (.a (.a (.a (.m 727 (.d _qv10 2)) (.m 4642 (.s (.a _qv0 _qv1) _qv8))) (.m (-5362) (.s _qv1 (.m 2 _qv8)))) (.m (-3264) (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 6856 (.a _qv5 _qv3))) (.m (-6488) _qv2)) (.k 34832)) (.m 10001 (.d (.a (.k 40) (.m 11 (.s _qv1 (.m 2 _qv8)))) 20))) (.m 1633 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 364 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8))) (.m 0 _qv19))),40),_qRb6,((.le (.a (.m 8559 _qv16) (.m 7520 (.a (.m 2 _qv14) _qv15))) (.a (.a (.a (.a (.s (.a (.s (.s (.a (.m 1039 (.d _qv10 2)) (.m 6481 (.s (.a _qv0 _qv1) _qv8))) (.m 7519 (.s _qv1 (.m 2 _qv8)))) (.m 4577 (.a (.k 524288) (.d (.s _qv7 _qv8) 2)))) (.m 1039 (.a _qv5 _qv3))) (.m 9560 _qv2)) (.m 3052 (.k (-16)))) (.m 14000 (.s _qv1 (.m 2 _qv8)))) (.m 2288 (.a (.d (.s _qv7 _qv8) 2) (.d (.s _qv1 (.m 2 _qv8)) 4)))) (.m 520 (.d (.a (.m 6 (.s _qv7 _qv8)) (.s _qv1 (.m 2 _qv8))) 8)))),8),_qRe,_qRd,_qRa,_qRz,_qRo,_qRq,_qRl,_qRm,_qRr,_qRbs,_qRs,_qRK,_qRD,_qRI],(.fls (.b 0 63455309421739 1 7529056918092656888 2 1622855632555 3 17419583619871961400 (.b 4 1386775771049838280 5 5933261836132604580 6 7870202839560 7 7268412519480 (.b 8 15584062820269143720 9 33103874943625647120 10 13725293246267176440 11 13279845785038032720 (.b 12 1413322112772823560 13 7346583948905428140 14 5933261836132604580 15 45899783402891839920 (.a 16 929384787000983640 .z))))))⟩]
private theorem _qH6:checkChunk 85 23 _qL6=true:=by decide +kernel
private theorem _qc {sh:Nat} {cs:List QItem} (h:checkChunk sh 23 cs=true) (e:List ℚ) (i:Nat) (hi:i<cs.length) (he:e.length=23) (hb:AllQR e (getItem cs i).base):goalProp e (getItem cs i).goal:=proveChunk e sh 23 cs h i hi he hb
end ProximityPrize.SubmissionBinaryLower.QCert
section
set_option maxHeartbeats 4800000
set_option maxRecDepth 9500
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl ube BetaKernel.Table
theorem uCdo {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ} 
 (r59:56*0+55*0≤(x 10/2)+54*uDegree x-51*yDegree x-33*qDegree x+44*(x 4+x 5)-67*x 6-704*(1)+47*((400+2*yDegree x)/5)+17*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+cash)
 (r60:55*0+55*0≤55*uDegree x-55*yDegree x-33*qDegree x+55*(x 4+x 5)-55*x 6+22*(-32)+55*((400+2*(x 15-2*x 19))/5)+17*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+1*cash)
 (r61:519*0+519*0≤519*uDegree x-518*yDegree x-308*qDegree x+630*(x 4+x 5)-630*x 6+206*(-32)+154*((x 18-x 19)/2+yDegree x/4)+36*((6*(x 18-x 19)+yDegree x)/8)+9*cash)
 (r62:256≤yDegree x)
 (r63:yDegree x≤8192)
 (r64:166*0+146*0≤20*(x 10/2)+126*uDegree x-137*yDegree x-87*qDegree x+175*(x 4+x 5)-184*x 6+58*(-32)+147*((400+2*yDegree x)/5)+44*((x 18-x 19)/2+yDegree x/4)+24*((6*(x 18-x 19)+yDegree x)/8))
 (r65:7490*0+6612*0≤878*(x 10/2)+5734*uDegree x-6612*yDegree x-3949*qDegree x+6101*(x 4+x 5)-8000*x 6+2633*(-32)+8000*((400+2*(yDegree x))/5)+1975*((x 18-x 19)/2+yDegree x/4)+439*((6*(x 18-x 19)+yDegree x)/8))
 (r66:169913*0+150001*0≤19912*(x 10/2)+130089*uDegree x-150000*yDegree x-89602*qDegree x+73500*(x 4+x 5)-300000*x 6+59735*(-32)+300000*((400+2*(yDegree x))/5)+44801*((x 18-x 19)/2+yDegree x/4)+9956*((6*(x 18-x 19)+yDegree x)/8))
 (r67:86*0+76*0≤10*(x 10/2)+66*uDegree x-75*yDegree x-44*qDegree x+96*(x 4+x 5)-150*x 6+30*(-32)+22*((x 18-x 19)/2+yDegree x/4)+5*((6*(x 18-x 19)+yDegree x)/8))
 (r68:6495*0+5743*0≤752*(x 10/2)+4991*uDegree x-5743*yDegree x-3384*qDegree x+5239*(x 4+x 5)-7000*x 6+2256*(-32)+1692*((x 18-x 19)/2+yDegree x/4)+376*((6*(x 18-x 19)+yDegree x)/8))
 (r69:25*0+25*0≤25*uDegree x-25*yDegree x-15*qDegree x+23*(x 4+x 5)-30*x 6+10*(-32)+21*((400+2*yDegree x)/5)+8*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+1*cash) : FitsBare69 x z := by
 simp only[qDegree,uDegree,yDegree] at r59 r60 r61 r62 r63 r64 r65 r66 r67 r68 r69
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
 ·exact QCert._qc QCert._qH0 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,x 14,0,0,0,0,0,0,0,0,0] 0 (by decide) rfl ⟨n0,n3,p8,p9,p10,p11,p14,p15,p17,s,gate.short41b,r65,trivial⟩
 ·exact QCert._qc QCert._qH0 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,0,0,0,0,0,0,0,0,0,0] 1 (by decide) rfl ⟨n0,n1,p8,p9,p10,p11,p14,p15,gate.wr72,r63,r66,trivial⟩
 ·exact QCert._qc QCert._qH0 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,z,0,0,0,0,0,0,0,0,0,0] 2 (by decide) rfl ⟨r68,n0,n1,n3,p8,p9,p10,p11,p14,p15,odd,gate.cross3,trivial⟩
 ·exact QCert._qc QCert._qH0 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,z,0,0,0,0,0,0,0,0,0,0] 3 (by decide) rfl ⟨base.hz,n0,n3,p8,p9,p10,p11,p14,p15,gate.crossPlus73,r63,r66,trivial⟩
 ·exact QCert._qc QCert._qH0 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,z,0,0,0,0,0,0,0,0,0,0] 4 (by decide) rfl ⟨n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.crossPlus73,r63,r66,trivial⟩
 ·exact QCert._qc QCert._qH0 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,z,0,0,0,0,0,0,0,0,0,0] 5 (by decide) rfl ⟨n0,n1,n3,p8,p9,p10,p11,p14,p15,op3,r63,r65,trivial⟩
 ·exact QCert._qc QCert._qH0 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,z,0,0,0,0,0,0,0,0,0,0] 6 (by decide) rfl ⟨n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.crossFour73,r63,r65,trivial⟩
 ·exact QCert._qc QCert._qH0 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,0,0,0,0,0,0,0,0,0,0] 7 (by decide) rfl ⟨n0,n3,p8,p9,p10,p11,p14,p15,gate.short63,r63,r66,trivial⟩
 ·exact QCert._qc QCert._qH0 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,0,z,x 14,0,0,0,0,0,0,0,0,0] 8 (by decide) rfl ⟨r65,r66,r68,n0,n1,p9,p10,p14,p15,p17,gate.short41b,gate.crossPlus73,trivial⟩
 ·exact QCert._qc QCert._qH0 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,0,0,x 14,0,0,0,0,0,0,0,0,0] 9 (by decide) rfl ⟨r66,r68,n0,n1,n3,p9,p10,p14,p15,p17,gate.short41b,trivial⟩
 ·linarith only[r67,r68,n0,p8,p9,p10,p11,p14,p15,p17,mx1,base.hz,gate.crossEven73,gate.crossPlus73,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! hd; obtain ⟨d0,d1⟩:=hd; exact False.elim (QCert._qc QCert._qH0 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,0,z,x 14,0,0,0,0,0,0,0,0,0] 10 (by decide) rfl ⟨r66,r68,n0,n1,n3,p9,p10,p14,p15,p17,d1,gate.short41b,gate.crossFour68,trivial⟩)
theorem uCdp {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ} 
 (f105:5663*0+5006*0≤657*(x 10/2)+4349*uDegree x+(-4999)*yDegree x+(-2919)*qDegree x+658*(x 4+x 5)+(-9999)*x 6-62304+1*(yDegree x)+1461*((x 18-x 19)/2+yDegree x/4)+329*((6*(x 18-x 19)+yDegree x)/8)+0*cash)
 (r70:519*0+519*0≤519*uDegree x-518*yDegree x-308*qDegree x+630*(x 4+x 5)-630*x 6+206*(-32)+154*((x 18-x 19)/2+yDegree x/4)+36*((6*(x 18-x 19)+yDegree x)/8)+9*cash)
 (r71:8448≤yDegree x)
 (r72:58*0+51*0≤7*(x 10/2)+44*uDegree x-51*yDegree x-30*qDegree x+58*(x 4+x 5)-64*x 6+20*(-32)+15*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8))
 (r73:169913*0+150001*0≤19912*(x 10/2)+130089*uDegree x-150000*yDegree x-89602*qDegree x+73500*(x 4+x 5)-300000*x 6+59735*(-32)+300000*((yDegree x))+44801*((x 18-x 19)/2+yDegree x/4)+9956*((6*(x 18-x 19)+yDegree x)/8))
 (r74:705*0+623*0≤82*(x 10/2)+541*uDegree x-623*yDegree x-367*qDegree x+800*(x 4+x 5)-754*x 6+245*(-32)+183*((x 18-x 19)/2+yDegree x/4)+41*((6*(x 18-x 19)+yDegree x)/8))
 (r75:86*0+76*0≤10*(x 10/2)+66*uDegree x-75*yDegree x-44*qDegree x+96*(x 4+x 5)-150*x 6+30*(-32)+22*((x 18-x 19)/2+yDegree x/4)+5*((6*(x 18-x 19)+yDegree x)/8))
 (r76:6495*0+5743*0≤752*(x 10/2)+4991*uDegree x-5743*yDegree x-3384*qDegree x+5239*(x 4+x 5)-7000*x 6+2256*(-32)+1692*((x 18-x 19)/2+yDegree x/4)+376*((6*(x 18-x 19)+yDegree x)/8))
 (r77:125*0+125*0≤125*uDegree x-125*yDegree x-74*qDegree x+114*(x 4+x 5)-152*x 6+50*(-32)+37*((x 18-x 19)/2+yDegree x/4)+8*((6*(x 18-x 19)+yDegree x)/8)+3*cash) : FitsBare69 x z := by
 simp only[qDegree,uDegree,yDegree] at r70 r71 r72 r73 r74 r75 r76 r77 f105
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
 ·exact QCert._qc QCert._qH0 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,0,0,0,0,0,0,0,0,0,0] 11 (by decide) rfl ⟨n0,n3,p8,p9,p10,p11,p14,p15,base.short39,r71,r76,trivial⟩
 ·exact QCert._qc QCert._qH0 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,0,0,0,0,0,0,0,0,0,0] 12 (by decide) rfl ⟨n0,n1,p8,p9,p10,p11,p14,p15,gate.wr72,r73,r75,trivial⟩
 ·exact QCert._qc QCert._qH0 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,z,0,0,0,0,0,0,0,0,0,0] 13 (by decide) rfl ⟨n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.cross3,r73,r75,trivial⟩
 ·exact QCert._qc QCert._qH0 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,0,0,0,0,0,0,0,0,0,0] 14 (by decide) rfl ⟨r73,r75,r76,n0,p8,p9,p10,p11,p14,p15,gate.short41b,trivial⟩
 ·exact QCert._qc QCert._qH0 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,z,0,0,0,0,0,0,0,0,0,0] 15 (by decide) rfl ⟨base.hz,n0,p8,p9,p10,p11,p14,p15,gate.cross13,r71,r72,r75,trivial⟩
 ·exact QCert._qc QCert._qH0 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,z,0,0,0,0,0,0,0,0,0,0] 16 (by decide) rfl ⟨n0,n1,n3,p8,p9,p10,p11,p14,p15,op3,r71,r76,trivial⟩
 ·exact QCert._qc QCert._qH0 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,z,0,0,0,0,0,0,0,0,0,0] 17 (by decide) rfl ⟨n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.crossFour73,r71,r76,trivial⟩
 ·exact QCert._qc QCert._qH0 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,0,0,0,0,0,0,cash,0,0,0] 18 (by decide) rfl ⟨r71,n0,p8,p9,p10,p11,p14,p15,gate.short41b,gate.wr72,f105,trivial⟩
 ·exact QCert._qc QCert._qH0 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,0,z,x 14,0,0,0,0,0,0,0,0,0] 19 (by decide) rfl ⟨r71,r75,r76,n0,n1,p9,p10,p14,p15,p17,gate.short41b,gate.crossPlus73,trivial⟩
 ·first | (first | linarith only[base.hz,n0,n1,n3,p9,p10,p14,p15,p17,gate.cross13,r71,r72] | exact QCert._qc QCert._qH0 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,0,0,x 14,0,0,0,0,0,0,0,0,0] 20 (by decide) rfl ⟨n0,n1,n3,p9,p10,p14,p15,p17,r71,r72,gate.short41b,trivial⟩) | (rcases gate.crossCubic with hC|hC <;> rcases gate.crossEven75 with hE|hE <;> linarith [base.hz,n0,n1,n3,p9,p10,p14,p15,p17,gate.cross13,r71,r72,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73])
 ·linarith only[r75,r76,n0,p8,p9,p10,p11,p14,p15,p17,mx1,base.hz,gate.crossEven73,gate.crossPlus73,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! hd; obtain ⟨d0,d1⟩:=hd; exact False.elim (QCert._qc QCert._qH0 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,0,z,x 14,0,0,0,0,0,0,0,0,0] 21 (by decide) rfl ⟨r71,r73,r76,n0,n1,p9,p10,p14,p15,p17,d1,gate.short41b,gate.crossPlus73,trivial⟩)
theorem uCdc {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ} 
 (r78:51*0+50*0≤(x 10/2)+49*uDegree x-43*yDegree x-30*qDegree x+40*(x 4+x 5)-61*x 6-1280*(1)+26*(yDegree x/3)+15*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)+cash)
 (r79:6140*0+5424*0≤716*(x 10/2)+4708*uDegree x-4708*yDegree x-3222*qDegree x+716*(x 4+x 5)-4708*x 6-137472*(1)+4708*(yDegree x/3)+1611*((x 18-x 19)/2+yDegree x/4)+358*((6*(x 18-x 19)+yDegree x)/8))
 (r80:8*0+7*0≤1*(x 10/2)+6*uDegree x-7*yDegree x-4*qDegree x+2*(x 4+x 5)-14*x 6+3*(-64)+13*((x 15-2*x 19)/3)+2*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8))
 (r81:1970*0+1970*0≤1970*uDegree x-1970*yDegree x-1179*qDegree x+1541*(x 4+x 5)-2400*x 6+786*(-64)+590*((x 18-x 19)/2+yDegree x/4)+134*((6*(x 18-x 19)+yDegree x)/8)+34*cash)
 (r82:512≤yDegree x)
 (r83:yDegree x≤3584)
 (r84:154*0+136*0≤18*(x 10/2)+118*uDegree x-136*yDegree x-81*qDegree x+155*(x 4+x 5)-175*x 6+54*(-64)+133*((yDegree x)/3)+68*((x 18-x 19)/2+yDegree x/4)+9*((6*(x 18-x 19)+yDegree x)/8))
 (r85:85*0+75*0≤10*(x 10/2)+65*uDegree x-75*yDegree x-44*qDegree x+96*(x 4+x 5)-150*x 6+30*(-64)+140*((yDegree x)/3)+22*((x 18-x 19)/2+yDegree x/4)+5*((6*(x 18-x 19)+yDegree x)/8))
 (r86:44078*0+38916*0≤5162*(x 10/2)+33754*uDegree x-38916*yDegree x-23229*qDegree x+50000*(x 4+x 5)-47115*x 6+15486*(-64)+41953*((yDegree x)/3)+11615*((x 18-x 19)/2+yDegree x/4)+2581*((6*(x 18-x 19)+yDegree x)/8))
 (r87:25*0+25*0≤25*uDegree x-25*yDegree x-15*qDegree x+23*(x 4+x 5)-30*x 6+10*(-64)+21*(yDegree x/3)+8*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+1*cash) : FitsBare69 x z := by
 simp only[qDegree,uDegree,yDegree] at r78 r79 r80 r81 r82 r83 r84 r85 r86 r87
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
 ·exact QCert._qc QCert._qH0 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,0,0,0,0,0,0,0,0,0,0] 22 (by decide) rfl ⟨n0,p8,p9,p10,p11,p14,p15,base.short39,r79,r82,r85,trivial⟩
 ·exact QCert._qc QCert._qH0 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,0,0,0,0,0,0,0,0,0,0] 23 (by decide) rfl ⟨n0,p8,p9,p10,p11,p14,p15,gate.wr72,r79,r83,r85,trivial⟩
 ·exact QCert._qc QCert._qH0 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,z,0,0,0,0,0,0,0,0,0,0] 24 (by decide) rfl ⟨r84,n0,n3,p8,p9,p10,p11,p14,p15,odd,gate.cross3,gate.crossPlus73,trivial⟩
 ·exact QCert._qc QCert._qH0 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,0,0,0,0,0,0,0,0,0,0] 25 (by decide) rfl ⟨n0,n1,p8,p9,p10,p11,p14,p15,gate.short63,r80,r83,trivial⟩
 ·exact QCert._qc QCert._qH0 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,z,0,0,0,0,0,0,0,0,0,0] 26 (by decide) rfl ⟨n0,n1,p8,p9,p10,p11,p14,p15,op1,r79,r83,r85,trivial⟩
 ·exact QCert._qc QCert._qH0 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,z,x 14,0,0,0,0,0,0,0,0,0] 27 (by decide) rfl ⟨n0,n1,p8,p9,p10,p11,p14,p15,p17,s,gate.crossEven73,r79,r80,trivial⟩
 ·exact QCert._qc QCert._qH0 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,z,0,0,0,0,0,0,0,0,0,0] 28 (by decide) rfl ⟨n0,n1,p8,p9,p10,p11,p14,p15,odd,op1,r79,r80,trivial⟩
 ·exact QCert._qc QCert._qH0 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,0,0,0,0,0,0,0,0,0,0] 29 (by decide) rfl ⟨n0,p8,p9,p10,p11,p14,p15,gate.short41b,r79,r83,r85,trivial⟩
 ·first | (first | linarith only[base.hz,n0,n1,n3,p9,p10,p14,p15,p17,odd,gate.crossPlus73,r84] | exact QCert._qc QCert._qH0 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,0,z,x 14,0,0,0,0,0,0,0,0,0] 30 (by decide) rfl ⟨n0,n1,n3,p9,p10,p14,p15,p17,odd,r84,gate.short41b,gate.crossFour68,trivial⟩) | (rcases gate.crossCubic with hC|hC <;> rcases gate.crossEven75 with hE|hE <;> linarith [base.hz,n0,n1,n3,p9,p10,p14,p15,p17,odd,gate.crossPlus73,r84,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73])
 ·exact QCert._qc QCert._qH0 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,0,0,x 14,0,0,0,0,0,0,0,0,0] 31 (by decide) rfl ⟨n0,n1,n3,p9,p10,p14,p15,p17,odd,gate.short41b,r84,trivial⟩
 ·linarith only[r83,r85,n0,p8,p9,p10,p11,p14,p15,p17,mx1,gate.highPeak72,gate.short63,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! hd; obtain ⟨d0,d1⟩:=hd; exact False.elim (QCert._qc QCert._qH1 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,0,z,x 14,0,0,0,0,0,0,0,0,0] 0 (by decide) rfl ⟨r84,r86,n0,p9,p10,p14,p15,p17,odd,d1,gate.short63,gate.crossFour68,gate.crossFour73,trivial⟩)
theorem uCdd {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ} 
 (f183:11326*0+10006*0≤1320*(x 10/2)+8686*uDegree x+(-9999)*yDegree x+(-5906)*qDegree x+1321*(x 4+x 5)+(-9999)*x 6-252032+1*(yDegree x)+2954*((x 18-x 19)/2+yDegree x/4)+661*((6*(x 18-x 19)+yDegree x)/8)+0*cash)
 (r88:70564*0+62376*0≤8188*(x 10/2)+54188*uDegree x-62376*yDegree x-36846*qDegree x+81699*(x 4+x 5)-124752*x 6-1572096*(1)+18423*((x 18-x 19)/2+yDegree x/4)+4094*((6*(x 18-x 19)+yDegree x)/8))
 (r89:1970*0+1970*0≤1970*uDegree x-1970*yDegree x-1179*qDegree x+1541*(x 4+x 5)-2400*x 6+786*(-64)+590*((x 18-x 19)/2+yDegree x/4)+134*((6*(x 18-x 19)+yDegree x)/8)+34*cash)
 (r90:4096≤yDegree x)
 (r91:86*0+76*0≤10*(x 10/2)+66*uDegree x-76*yDegree x-45*qDegree x+79*(x 4+x 5)-104*x 6+30*(-64)+23*((x 18-x 19)/2+yDegree x/4)+5*((6*(x 18-x 19)+yDegree x)/8))
 (r92:880943*0+778320*0≤102623*(x 10/2)+675697*uDegree x-778316*yDegree x-461795*qDegree x+1000000*(x 4+x 5)-942298*x 6+307865*(-64)+230898*((x 18-x 19)/2+yDegree x/4)+51311*((6*(x 18-x 19)+yDegree x)/8))
 (r93:62*0+62*0≤62*uDegree x-62*yDegree x-37*qDegree x+57*(x 4+x 5)-76*x 6+25*(-64)+19*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+2*cash) : FitsBare69 x z := by
 simp only[qDegree,uDegree,yDegree] at r88 r89 r90 r91 r92 r93 f183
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
 ·exact QCert._qc QCert._qH1 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,0,0,0,0,0,0,0,0,0,0] 1 (by decide) rfl ⟨n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,r90,r91,trivial⟩
 ·exact QCert._qc QCert._qH1 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,0,0,0,0,0,0,0,0,0,0] 2 (by decide) rfl ⟨r88,r90,r91,n0,p8,p9,p10,p11,p14,p15,base.short39,trivial⟩
 ·exact QCert._qc QCert._qH1 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,z,0,0,0,0,0,0,0,0,0,0] 3 (by decide) rfl ⟨n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.crossFour68,r90,r91,trivial⟩
 ·first | (first | linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.short41b,r90,r91] | exact QCert._qc QCert._qH1 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,0,0,0,0,0,0,0,0,0,0] 4 (by decide) rfl ⟨r88,n0,p8,p9,p10,p11,p14,p15,r90,r91,gate.wr72,trivial⟩) | (rcases gate.crossCubic with hC|hC <;> rcases gate.crossEven75 with hE|hE <;> linarith [n0,n1,p8,p9,p10,p11,p14,p15,gate.short41b,r90,r91,base.hz,base.short39,base.tight42,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73])
 ·exact QCert._qc QCert._qH1 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,z,0,0,0,0,0,0,0,0,0,0] 5 (by decide) rfl ⟨n0,p8,p9,p10,p11,p14,p15,gate.cross13,gate.crossFour68,r88,r90,r91,trivial⟩
 ·exact QCert._qc QCert._qH1 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,z,0,0,0,0,0,0,0,0,0,0] 6 (by decide) rfl ⟨n0,n3,p8,p9,p10,p11,p14,p15,gate.cross13,r90,r91,r92,trivial⟩
 ·exact QCert._qc QCert._qH1 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,z,0,0,0,0,0,0,0,0,0,0] 7 (by decide) rfl ⟨n0,n1,n3,p8,p9,p10,p11,p14,p15,op3,r90,r91,trivial⟩
 ·exact QCert._qc QCert._qH1 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,0,0,0,0,0,0,cash,0,0,0] 8 (by decide) rfl ⟨r88,r90,n0,p8,p9,p10,p11,p14,p15,gate.short41b,f183,trivial⟩
 ·exact QCert._qc QCert._qH1 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,0,z,x 14,0,0,0,0,0,0,0,0,0] 9 (by decide) rfl ⟨r90,r91,n0,n1,n3,p9,p10,p14,p15,p17,gate.short41b,gate.crossFour68,trivial⟩
 ·exact QCert._qc QCert._qH1 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,0,0,x 14,0,0,0,0,0,0,0,0,0] 10 (by decide) rfl ⟨n0,n3,p9,p10,p14,p15,p17,gate.short41b,r90,r91,r92,trivial⟩
 ·linarith only[r90,r91,n0,n1,p8,p9,p10,p11,p14,p15,p17,mx1,gate.short63,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! hd; obtain ⟨d0,d1⟩:=hd; exact False.elim (QCert._qc QCert._qH1 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,0,z,x 14,0,0,0,0,0,0,0,0,0] 11 (by decide) rfl ⟨r91,r92,n0,p9,p10,p14,p15,p17,odd,d1,gate.short63,gate.cross13,gate.crossFour68,trivial⟩)
theorem uCeI {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 {cash:ℚ} (cover:cash≤back) 
 (extra75:8231*db+8230*(2*dt+du)≤1*(x 10/2)+8229*uDegree x+(-8226)*yDegree x+(-4957)*qDegree x+8959*(x 4+x 5)+(-9999)*x 6-105760+10001*((400+2*yDegree x)/5)+2480*((x 18-x 19)/2+yDegree x/4)+577*((6*(x 18-x 19)+yDegree x)/8)+144*cash)
 (f229:EdgeLow128Price76 x db (2*dt+du) cash)
 (r59:56*db+55*(2*dt+du)≤(x 10/2)+54*uDegree x-51*yDegree x-33*qDegree x+44*(x 4+x 5)-67*x 6-704*(1)+47*((400+2*yDegree x)/5)+17*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+cash)
 (r60:55*db+55*(2*dt+du)≤55*uDegree x-55*yDegree x-33*qDegree x+55*(x 4+x 5)-55*x 6+22*(-32)+55*((400+2*(x 15-2*x 19))/5)+17*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+1*cash)
 (r61:519*db+519*(2*dt+du)≤519*uDegree x-518*yDegree x-308*qDegree x+630*(x 4+x 5)-630*x 6+206*(-32)+154*((x 18-x 19)/2+yDegree x/4)+36*((6*(x 18-x 19)+yDegree x)/8)+9*cash)
 (r62:256≤yDegree x)
 (r63:yDegree x≤8192)
 (r64:166*db+146*(2*dt+du)≤20*(x 10/2)+126*uDegree x-137*yDegree x-87*qDegree x+175*(x 4+x 5)-184*x 6+58*(-32)+147*((400+2*yDegree x)/5)+44*((x 18-x 19)/2+yDegree x/4)+24*((6*(x 18-x 19)+yDegree x)/8))
 (r65:7490*db+6612*(2*dt+du)≤878*(x 10/2)+5734*uDegree x-6612*yDegree x-3949*qDegree x+6101*(x 4+x 5)-8000*x 6+2633*(-32)+8000*((400+2*(yDegree x))/5)+1975*((x 18-x 19)/2+yDegree x/4)+439*((6*(x 18-x 19)+yDegree x)/8))
 (r66:169913*db+150001*(2*dt+du)≤19912*(x 10/2)+130089*uDegree x-150000*yDegree x-89602*qDegree x+73500*(x 4+x 5)-300000*x 6+59735*(-32)+300000*((400+2*(yDegree x))/5)+44801*((x 18-x 19)/2+yDegree x/4)+9956*((6*(x 18-x 19)+yDegree x)/8))
 (r67:86*db+76*(2*dt+du)≤10*(x 10/2)+66*uDegree x-75*yDegree x-44*qDegree x+96*(x 4+x 5)-150*x 6+30*(-32)+22*((x 18-x 19)/2+yDegree x/4)+5*((6*(x 18-x 19)+yDegree x)/8))
 (r68:6495*db+5743*(2*dt+du)≤752*(x 10/2)+4991*uDegree x-5743*yDegree x-3384*qDegree x+5239*(x 4+x 5)-7000*x 6+2256*(-32)+1692*((x 18-x 19)/2+yDegree x/4)+376*((6*(x 18-x 19)+yDegree x)/8))
 (r69:25*db+25*(2*dt+du)≤25*uDegree x-25*yDegree x-15*qDegree x+23*(x 4+x 5)-30*x 6+10*(-32)+21*((400+2*yDegree x)/5)+8*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+1*cash) : Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at r59 r60 r61 r62 r63 r64 r65 r66 r67 r68 r69 extra75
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
 refine ⟨?_,?_,?_,?_⟩
 ·exact QCert._qc QCert._qH1 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,x 14,dt,du,db,ix,sl,0,0,0,0] 12 (by decide) rfl ⟨n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,s,gate.short41b,mv.tn,mv.un,mv.sn,mv.ha,r65,trivial⟩
 ·exact QCert._qc QCert._qH1 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,x 14,dt,du,db,ix,sl,0,0,0,0] 13 (by decide) rfl ⟨n1,n3,p8,p10,p11,p14,p15,s,gate.short41b,fit.volume,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.roof.low,r65,trivial⟩
 ·have nn : 0 ≤ unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
  intro dn tn un inz; apply or_iff_not_imp_left.mpr; intro d0; push Not at d0; refine ⟨?_,?_,?_⟩
  ·exact QCert._qc QCert._qH1 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,z,0,dt,du,db,ix,sl,0,0,0,0] 14 (by decide) rfl ⟨base.hz,n0,p8,p10,p11,p14,p15,gate.short41b,fit.den,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.roof.low,r63,r66,trivial⟩
  ·linarith only[nn,n0,n1,p8,p10,p11,p14,p15,odd,fit.high,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.roof.low,cover,r59,d0]
  ·linarith only[nn,n0,n1,n3,p8,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.roof.low,cover,r59,r66,r69,d0]
 ·intro j l g jn jt jm ln lm gn gm target
  have nn : 0 ≤ work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j := le_max_left _ _
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   unfold EdgeLow128Price76 at f229
   simp only[qDegree,uDegree,yDegree] at f229
   rcases f229 with h|⟨lo,hi,h⟩|⟨lo,hi,h⟩|⟨lo,hi,h⟩|⟨lo,h⟩
   ·linarith only[nn,cover,extra75,r66,n0,p8,p9,p10,p14,p15,jn,lm,gm,target,d1,d5,gate.short41b,mv.un,mv.floor71,mv.roof.ldet,mv.roof.lbs,h]
   ·linarith only[nn,cover,n0,n1,n3,p8,p9,p10,p14,p15,jn,lm,gm,target,d1,gate.short41b,mv.un,mv.floor71,mv.roof.ldet,mv.roof.lbs,h,lo]
   ·linarith only[nn,cover,n0,n1,p8,p9,p10,p14,p15,jn,lm,gm,target,d1,d5,gate.short41b,mv.un,mv.floor71,mv.roof.ldet,mv.roof.lbs,h,hi]
   ·linarith only[nn,cover,n0,n1,p8,p9,p10,p14,p15,jn,lm,gm,target,d1,d5,gate.short41b,mv.un,mv.floor71,mv.roof.ldet,mv.roof.lbs,h,hi]
   ·linarith only[nn,cover,r63,n0,n1,p8,p9,p10,p14,p15,jn,lm,gm,target,d1,d5,gate.short41b,mv.un,mv.floor71,mv.roof.ldet,mv.roof.lbs,h]
  ·linarith only[r68,n3,p14,p15,odd,ln,lm,gn,nn,target,fit.range,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.bn,mv.roof.low,mv.roof.lk]
theorem uCeJ {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 {cash:ℚ} (cover:cash≤back) 
 (extra75:82344*db+82344*(2*dt+du)≤0*(x 10/2)+82344*uDegree x+(-82344)*yDegree x+(-48957)*qDegree x+97943*(x 4+x 5)+(-100000)*x 6-1044416+0*(yDegree x)+24479*((x 18-x 19)/2+yDegree x/4)+5692*((6*(x 18-x 19)+yDegree x)/8)+1423*cash)
 (f269:EdgeMid128Price76 x db (2*dt+du) cash)
 (r70:519*db+519*(2*dt+du)≤519*uDegree x-518*yDegree x-308*qDegree x+630*(x 4+x 5)-630*x 6+206*(-32)+154*((x 18-x 19)/2+yDegree x/4)+36*((6*(x 18-x 19)+yDegree x)/8)+9*cash)
 (r71:8448≤yDegree x)
 (r72:58*db+51*(2*dt+du)≤7*(x 10/2)+44*uDegree x-51*yDegree x-30*qDegree x+58*(x 4+x 5)-64*x 6+20*(-32)+15*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8))
 (r73:169913*db+150001*(2*dt+du)≤19912*(x 10/2)+130089*uDegree x-150000*yDegree x-89602*qDegree x+73500*(x 4+x 5)-300000*x 6+59735*(-32)+300000*((yDegree x))+44801*((x 18-x 19)/2+yDegree x/4)+9956*((6*(x 18-x 19)+yDegree x)/8))
 (r74:705*db+623*(2*dt+du)≤82*(x 10/2)+541*uDegree x-623*yDegree x-367*qDegree x+800*(x 4+x 5)-754*x 6+245*(-32)+183*((x 18-x 19)/2+yDegree x/4)+41*((6*(x 18-x 19)+yDegree x)/8))
 (r75:86*db+76*(2*dt+du)≤10*(x 10/2)+66*uDegree x-75*yDegree x-44*qDegree x+96*(x 4+x 5)-150*x 6+30*(-32)+22*((x 18-x 19)/2+yDegree x/4)+5*((6*(x 18-x 19)+yDegree x)/8))
 (r76:6495*db+5743*(2*dt+du)≤752*(x 10/2)+4991*uDegree x-5743*yDegree x-3384*qDegree x+5239*(x 4+x 5)-7000*x 6+2256*(-32)+1692*((x 18-x 19)/2+yDegree x/4)+376*((6*(x 18-x 19)+yDegree x)/8))
 (r77:125*db+125*(2*dt+du)≤125*uDegree x-125*yDegree x-74*qDegree x+114*(x 4+x 5)-152*x 6+50*(-32)+37*((x 18-x 19)/2+yDegree x/4)+8*((6*(x 18-x 19)+yDegree x)/8)+3*cash) : Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at r70 r71 r72 r73 r74 r75 r76 r77 extra75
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
 refine ⟨?_,?_,?_,?_⟩
 ·exact QCert._qc QCert._qH1 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,0,dt,du,db,ix,sl,0,0,0,0] 15 (by decide) rfl ⟨n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.short41b,mv.tn,mv.un,mv.sn,mv.ha,r71,r76,trivial⟩
 ·exact QCert._qc QCert._qH1 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,0,dt,du,db,0,0,0,0,0,0] 16 (by decide) rfl ⟨n1,n3,p8,p9,p10,p11,p14,p15,gate.short41b,mv.dn,mv.tn,mv.un,r71,r76,trivial⟩
 ·have nn : 0 ≤ unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
  intro dn tn un inz; apply or_iff_not_imp_left.mpr; intro d0; push Not at d0; refine ⟨?_,?_,?_⟩
  ·linarith only[nn,n0,n1,p8,p9,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,cover,r71,r75,r77,d0]
  ·first | (first | linarith only[nn,n0,n1,n3,p8,p9,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,cover,r71,r75,r77,d0] | linarith only[r76,nn,n0,n1,p14,p15,mv.dn,mv.tn,mv.un,cover,r71,r77,fit.range,mv.sn,mv.ha,mv.hb,mv.roof.low,mv.roof.lk]) | (rcases gate.crossCubic with hC|hC <;> rcases gate.crossEven75 with hE|hE <;> linarith [n0,n1,n3,p8,p9,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,cover,r71,r75,r77,d0,base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,fit.low,fit.high,fit.den,fit.area,fit.size,fit.gap,fit.width,fit.range,fit.spread,fit.volume,mv.sn,mv.si,mv.ht,mv.ha,mv.hb,mv.hm,mv.bn,mv.floor71,mv.roof.ldeg,mv.roof.low,mv.roof.lk,mv.roof.ldet,mv.roof.lphi,mv.roof.lq,mv.tail.1,mv.tail.2])
  ·linarith only[nn,n0,n1,p9,p10,p14,p15,base.short39,fit.high,mv.dn,mv.tn,mv.un,cover,r70,r71,d0]
 ·intro j l g jn jt jm ln lm gn gm target
  have nn : 0 ≤ work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j := le_max_left _ _
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   unfold EdgeMid128Price76 at f269
   simp only[qDegree,uDegree,yDegree] at f269
   rcases f269 with h|h
   ·linarith only[nn,cover,extra75,r76,n0,p9,p10,p14,p15,jn,lm,gm,target,d1,d3,d5,gate.short41b,mv.un,mv.roof.lbs,mv.roof.lk,h]
   ·linarith only[nn,cover,r71,n0,n1,p9,p10,p14,p15,jn,lm,gm,target,d1,d5,gate.short41b,mv.un,mv.floor71,mv.roof.lbs,mv.roof.lk,h]
  ·exact QCert._qc QCert._qH1 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,0,dt,du,db,ix,0,cash,back,j,0] 17 (by decide) rfl ⟨n0,p8,p9,p10,p11,p14,p15,gate.short41b,mv.dn,mv.tn,mv.un,mv.roof.lk,cover,r71,r75,r76,r77,jn,trivial⟩
theorem uCd6 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 {cash:ℚ} (cover:cash≤back) 
 (extra75:8217*db+8216*(2*dt+du)≤1*(x 10/2)+8215*uDegree x+(-8212)*yDegree x+(-4949)*qDegree x+7502*(x 4+x 5)+(-9999)*x 6-211200+10001*(yDegree x/3)+2476*((x 18-x 19)/2+yDegree x/4)+563*((6*(x 18-x 19)+yDegree x)/8)+141*cash)
 (r78:51*db+50*(2*dt+du)≤(x 10/2)+49*uDegree x-43*yDegree x-30*qDegree x+40*(x 4+x 5)-61*x 6-1280*(1)+26*(yDegree x/3)+15*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)+cash)
 (r79:6140*db+5424*(2*dt+du)≤716*(x 10/2)+4708*uDegree x-4708*yDegree x-3222*qDegree x+716*(x 4+x 5)-4708*x 6-137472*(1)+4708*(yDegree x/3)+1611*((x 18-x 19)/2+yDegree x/4)+358*((6*(x 18-x 19)+yDegree x)/8))
 (r80:8*db+7*(2*dt+du)≤1*(x 10/2)+6*uDegree x-7*yDegree x-4*qDegree x+2*(x 4+x 5)-14*x 6+3*(-64)+13*((x 15-2*x 19)/3)+2*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8))
 (r81:1970*db+1970*(2*dt+du)≤1970*uDegree x-1970*yDegree x-1179*qDegree x+1541*(x 4+x 5)-2400*x 6+786*(-64)+590*((x 18-x 19)/2+yDegree x/4)+134*((6*(x 18-x 19)+yDegree x)/8)+34*cash)
 (r82:512≤yDegree x)
 (r83:yDegree x≤3584)
 (r84:154*db+136*(2*dt+du)≤18*(x 10/2)+118*uDegree x-136*yDegree x-81*qDegree x+155*(x 4+x 5)-175*x 6+54*(-64)+133*((yDegree x)/3)+68*((x 18-x 19)/2+yDegree x/4)+9*((6*(x 18-x 19)+yDegree x)/8))
 (r85:85*db+75*(2*dt+du)≤10*(x 10/2)+65*uDegree x-75*yDegree x-44*qDegree x+96*(x 4+x 5)-150*x 6+30*(-64)+140*((yDegree x)/3)+22*((x 18-x 19)/2+yDegree x/4)+5*((6*(x 18-x 19)+yDegree x)/8))
 (r86:44078*db+38916*(2*dt+du)≤5162*(x 10/2)+33754*uDegree x-38916*yDegree x-23229*qDegree x+50000*(x 4+x 5)-47115*x 6+15486*(-64)+41953*((yDegree x)/3)+11615*((x 18-x 19)/2+yDegree x/4)+2581*((6*(x 18-x 19)+yDegree x)/8))
 (r87:25*db+25*(2*dt+du)≤25*uDegree x-25*yDegree x-15*qDegree x+23*(x 4+x 5)-30*x 6+10*(-64)+21*(yDegree x/3)+8*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+1*cash) : Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at r78 r79 r80 r81 r82 r83 r84 r85 r86 r87 extra75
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
 refine ⟨?_,?_,?_,?_⟩
 ·exact QCert._qc QCert._qH1 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,z,0,dt,du,db,ix,sl,0,0,0,0] 18 (by decide) rfl ⟨base.hz,n0,p8,p9,p10,p11,p14,p15,gate.short41b,fit.high,fit.den,mv.tn,mv.un,mv.sn,mv.ha,r82,r86,trivial⟩
 ·exact QCert._qc QCert._qH1 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,0,dt,du,db,0,0,0,0,0,0] 19 (by decide) rfl ⟨n1,n3,p8,p9,p10,p11,p14,p15,base.short39,mv.dn,mv.tn,mv.un,r82,r86,trivial⟩
 ·have nn : 0 ≤ unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
  intro dn tn un inz; apply or_iff_not_imp_left.mpr; intro d0; push Not at d0; refine ⟨?_,?_,?_⟩
  ·linarith only[nn,n0,p8,p9,p10,p11,p14,p15,odd,gate.short41b,mv.dn,mv.tn,mv.un,cover,r81,r85,d0]
  ·linarith only[nn,n0,n1,n3,p8,p9,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,cover,r78,r82,r85,d0]
  ·linarith only[nn,n0,n1,p8,p9,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,cover,r78,r82,r85,r86,d0]
 ·intro j l g jn jt jm ln lm gn gm target
  have nn : 0 ≤ work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j := le_max_left _ _
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   linarith only[cover,extra75,r84,p14,p15,odd,jn,ln,lm,gm,nn,target,d1,gate.crossFour73,mv.tn,mv.un,mv.sn,mv.ht,mv.ha,mv.hb,mv.bn,mv.roof.low,mv.roof.lk]
  ·exact QCert._qc QCert._qH1 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,0,dt,du,db,ix,sl,cash,back,j,0] 20 (by decide) rfl ⟨n0,p8,p9,p10,p11,p14,p15,gate.short41b,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,cover,r79,r81,r83,r85,jn,trivial⟩
theorem uCd7 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 {cash:ℚ} (cover:cash≤back) 
 (f348:EdgeHigh256Price76 x db (2*dt+du) cash)
 (r88:70564*db+62376*(2*dt+du)≤8188*(x 10/2)+54188*uDegree x-62376*yDegree x-36846*qDegree x+81699*(x 4+x 5)-124752*x 6-1572096*(1)+18423*((x 18-x 19)/2+yDegree x/4)+4094*((6*(x 18-x 19)+yDegree x)/8))
 (r89:1970*db+1970*(2*dt+du)≤1970*uDegree x-1970*yDegree x-1179*qDegree x+1541*(x 4+x 5)-2400*x 6+786*(-64)+590*((x 18-x 19)/2+yDegree x/4)+134*((6*(x 18-x 19)+yDegree x)/8)+34*cash)
 (r90:4096≤yDegree x)
 (r91:86*db+76*(2*dt+du)≤10*(x 10/2)+66*uDegree x-76*yDegree x-45*qDegree x+79*(x 4+x 5)-104*x 6+30*(-64)+23*((x 18-x 19)/2+yDegree x/4)+5*((6*(x 18-x 19)+yDegree x)/8))
 (r92:880943*db+778320*(2*dt+du)≤102623*(x 10/2)+675697*uDegree x-778316*yDegree x-461795*qDegree x+1000000*(x 4+x 5)-942298*x 6+307865*(-64)+230898*((x 18-x 19)/2+yDegree x/4)+51311*((6*(x 18-x 19)+yDegree x)/8))
 (r93:62*db+62*(2*dt+du)≤62*uDegree x-62*yDegree x-37*qDegree x+57*(x 4+x 5)-76*x 6+25*(-64)+19*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+2*cash) : Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at r88 r89 r90 r91 r92 r93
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
 refine ⟨?_,?_,?_,?_⟩
 ·exact QCert._qc QCert._qH1 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,z,0,dt,du,db,ix,sl,0,0,0,0] 21 (by decide) rfl ⟨base.hz,n0,p8,p9,p10,p11,p14,p15,gate.short41b,fit.high,fit.den,mv.tn,mv.un,mv.sn,mv.ha,r90,r92,trivial⟩
 ·exact QCert._qc QCert._qH1 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,0,dt,du,db,0,0,0,0,0,0] 22 (by decide) rfl ⟨n1,n3,p8,p9,p10,p11,p14,p15,base.short39,mv.dn,mv.tn,mv.un,r90,r92,trivial⟩
 ·have nn : 0 ≤ unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
  intro dn tn un inz; apply or_iff_not_imp_left.mpr; intro d0; push Not at d0; refine ⟨?_,?_,?_⟩
  ·linarith only[r90,r91,n0,n1,p14,p15,nn,d0,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.floor71,mv.roof.low,mv.roof.lk]
  ·linarith only[nn,n0,n1,p8,p9,p10,p11,p14,p15,gate.short41b,mv.dn,mv.tn,mv.un,cover,r88,r89,r90,d0]
  ·linarith only[nn,n0,n1,p8,p9,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,mv.bn,cover,r88,r89,r90,d0]
 ·intro j l g jn jt jm ln lm gn gm target
  have nn : 0 ≤ work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j := le_max_left _ _
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   unfold EdgeHigh256Price76 at f348
   simp only[qDegree,uDegree,yDegree] at f348
   rcases f348 with h|h
   ·linarith only[nn,cover,r89,n0,n1,n3,p9,p10,p14,p15,jn,lm,gm,target,d1,gate.short41b,mv.un,mv.floor71,mv.roof.lbs,h]
   ·linarith only[nn,cover,r90,n0,n1,p9,p10,p14,p15,jn,lm,gm,target,d1,d5,gate.short41b,mv.dn,mv.un,mv.roof.lbs,mv.roof.lk,h]
  ·linarith only[r90,r91,n3,p14,p15,ln,lm,gn,nn,target,fit.range,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.bn,mv.roof.low,mv.roof.lk]
end ProximityPrize.SubmissionBinaryLower.T60
end

section
set_option maxHeartbeats 4800000
set_option maxRecDepth 9500
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl ube BetaKernel.Table
theorem uCdk {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ} 
 (r25:6*0+5*0≤(x 10/2)+4*uDegree x-3*qDegree x+(x 4+x 5)-9*x 6-32*(1)+2*(11*yDegree x/20)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8))
 (r26:39*0+39*0≤39*uDegree x-38*yDegree x-24*qDegree x-44*x 6-256*(1)+75*(11*yDegree x/20)+12*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+4*cash)
 (r27:2560≤yDegree x)
 (r28:yDegree x≤9344)
 (r29:17*0+15*0≤2*(x 10/2)+13*uDegree x-15*yDegree x-9*qDegree x+18*(x 4+x 5)-19*x 6+6*(-16)+18*(11*yDegree x/20)+5*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8))
 (r30:41*0+36*0≤5*(x 10/2)+31*uDegree x-36*yDegree x-21*qDegree x+19*(x 4+x 5)-50*x 6+14*(-16)+1*(11*(yDegree x)/20)+11*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8))
 (r31:6697*0+5899*0≤798*(x 10/2)+5101*uDegree x-5899*yDegree x-3591*qDegree x+6665*(x 4+x 5)-7143*x 6+2394*(-16)+11000*(11*(yDegree x)/20)+1796*((x 18-x 19)/2+yDegree x/4)+399*((6*(x 18-x 19)+yDegree x)/8))
 (r32:8559*0+7520*0≤1039*(x 10/2)+6481*uDegree x-7519*yDegree x-4577*qDegree x+1039*(x 4+x 5)-9560*x 6+3052*(-16)+14000*(11*(yDegree x)/20)+2288*((x 18-x 19)/2+yDegree x/4)+520*((6*(x 18-x 19)+yDegree x)/8)) : FitsBare69 x z := by
 simp only[qDegree,uDegree,yDegree] at r25 r26 r27 r28 r29 r30 r31 r32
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
 ·exact QCert._qc QCert._qH1 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,0,0,0,0,0,0,0,0,0,0] 23 (by decide) rfl ⟨n0,n3,p8,p9,p10,p11,p14,p15,gate.wr72,r28,r32,trivial⟩
 ·exact QCert._qc QCert._qH1 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,0,0,0,0,0,0,0,0,0,0] 24 (by decide) rfl ⟨n0,n1,p8,p9,p10,p11,p15,gate.wr72,r25,r28,r32,trivial⟩
 ·exact QCert._qc QCert._qH1 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,z,0,0,0,0,0,0,0,0,0,0] 25 (by decide) rfl ⟨n0,n1,n3,p8,p9,p10,p11,p15,gate.crossPlus73,r25,r28,r32,trivial⟩
 ·exact QCert._qc QCert._qH1 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,z,0,0,0,0,0,0,0,0,0,0] 26 (by decide) rfl ⟨base.hz,n0,n1,p8,p9,p10,p11,p15,odd,gate.crossPlus73,r25,r28,trivial⟩
 ·exact QCert._qc QCert._qH1 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,z,0,0,0,0,0,0,0,0,0,0] 27 (by decide) rfl ⟨n0,n1,n3,p8,p9,p10,p11,p15,odd,gate.crossPlus73,r25,r28,trivial⟩
 ·exact QCert._qc QCert._qH1 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,z,0,0,0,0,0,0,0,0,0,0] 28 (by decide) rfl ⟨n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.crossPlus73,r28,r32,trivial⟩
 ·exact QCert._qc QCert._qH1 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,z,0,0,0,0,0,0,0,0,0,0] 29 (by decide) rfl ⟨n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.crossPlus73,r28,r32,trivial⟩
 ·exact QCert._qc QCert._qH1 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,z,0,0,0,0,0,0,0,0,0,0] 30 (by decide) rfl ⟨base.hz,n0,n1,p8,p9,p10,p11,p15,odd,gate.crossPlus73,r25,r28,trivial⟩
 ·exact QCert._qc QCert._qH1 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,0,z,x 14,0,0,0,0,0,0,0,0,0] 31 (by decide) rfl ⟨base.hz,n0,n1,n3,p9,p10,p14,p15,p17,gate.crossPlus73,r28,r32,trivial⟩
 ·exact QCert._qc QCert._qH2 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,0,0,x 14,0,0,0,0,0,0,0,0,0] 0 (by decide) rfl ⟨n0,n1,n3,p9,p10,p15,p17,gate.short41b,r28,r29,trivial⟩
 ·linarith only[r25,r30,n0,n1,p8,p9,p10,p11,p14,p15,p17,mx1,gate.short63,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! hd; obtain ⟨d0,d1⟩:=hd; exact False.elim (QCert._qc QCert._qH2 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,0,z,x 14,0,0,0,0,0,0,0,0,0] 1 (by decide) rfl ⟨r30,r32,n0,n1,n3,p9,p10,p14,p15,p17,d1,gate.short41b,gate.crossFour68,trivial⟩)
theorem uCdl {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ} 
 (r33:39*0+39*0≤39*uDegree x-36*yDegree x-24*qDegree x-47*x 6-256*(1)+73*(13*yDegree x/25)+12*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+cash)
 (r34:22*0+19*0≤3*(x 10/2)+16*uDegree x-19*yDegree x-11*qDegree x+25*(x 4+x 5)-38*x 6+8*(-16)+7*(13*(x 15-2*x 19)/25)+5*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8))
 (r35:45*0+45*0≤45*uDegree x-45*yDegree x-27*qDegree x+39*(x 4+x 5)-55*x 6+18*(-16)+38*(13*(x 15-2*x 19)/25)+14*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+1*cash)
 (r36:9472≤yDegree x)
 (r37:yDegree x≤11904)
 (r38:17*0+15*0≤2*(x 10/2)+13*uDegree x-15*yDegree x-9*qDegree x+17*(x 4+x 5)-19*x 6+6*(-16)+18*(13*yDegree x/25)+5*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8))
 (r39:41*0+36*0≤5*(x 10/2)+31*uDegree x-36*yDegree x-21*qDegree x+19*(x 4+x 5)-50*x 6+14*(-16)+1*(13*(yDegree x)/25)+11*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8))
 (r40:6697*0+5899*0≤798*(x 10/2)+5101*uDegree x-5899*yDegree x-3591*qDegree x+6665*(x 4+x 5)-7143*x 6+2394*(-16)+11000*(13*(yDegree x)/25)+1796*((x 18-x 19)/2+yDegree x/4)+399*((6*(x 18-x 19)+yDegree x)/8))
 (r41:8559*0+7520*0≤1039*(x 10/2)+6481*uDegree x-7519*yDegree x-4577*qDegree x+1039*(x 4+x 5)-9560*x 6+3052*(-16)+14000*(13*(yDegree x)/25)+2288*((x 18-x 19)/2+yDegree x/4)+520*((6*(x 18-x 19)+yDegree x)/8)) : FitsBare69 x z := by
 simp only[qDegree,uDegree,yDegree] at r33 r34 r35 r36 r37 r38 r39 r40 r41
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
 ·exact QCert._qc QCert._qH2 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,0,0,0,0,0,0,0,0,0,0] 2 (by decide) rfl ⟨n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,r34,r41,trivial⟩
 ·exact QCert._qc QCert._qH2 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,0,0,0,0,0,0,0,0,0,0] 3 (by decide) rfl ⟨n0,n1,p8,p9,p10,p11,p14,p15,gate.short41b,r34,r41,trivial⟩
 ·exact QCert._qc QCert._qH2 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,z,0,0,0,0,0,0,0,0,0,0] 4 (by decide) rfl ⟨n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.cross13,r34,r41,trivial⟩
 ·exact QCert._qc QCert._qH2 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,0,0,0,0,0,0,0,0,0,0] 5 (by decide) rfl ⟨n0,p8,p9,p10,p11,p14,p15,gate.short41b,r34,r36,r39,trivial⟩
 ·exact QCert._qc QCert._qH2 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,z,0,0,0,0,0,0,0,0,0,0] 6 (by decide) rfl ⟨n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.crossPlus73,r34,r41,trivial⟩
 ·exact QCert._qc QCert._qH2 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,z,0,0,0,0,0,0,0,0,0,0] 7 (by decide) rfl ⟨n0,n1,n3,p8,p9,p10,p11,p14,p15,op3,r37,r41,trivial⟩
 ·exact QCert._qc QCert._qH2 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,z,0,0,0,0,0,0,0,0,0,0] 8 (by decide) rfl ⟨n0,n3,p8,p9,p10,p11,p14,p15,gate.crossFour73,r37,r40,r41,trivial⟩
 ·exact QCert._qc QCert._qH2 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,0,0,0,0,0,0,0,0,0,0] 9 (by decide) rfl ⟨n0,p8,p9,p10,p11,p14,p15,gate.short63,r34,r37,r41,trivial⟩
 ·exact QCert._qc QCert._qH2 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,0,z,x 14,0,0,0,0,0,0,0,0,0] 10 (by decide) rfl ⟨base.hz,n0,n1,p9,p10,p14,p15,p17,gate.short41b,gate.crossFour68,r37,r41,trivial⟩
 ·exact QCert._qc QCert._qH2 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,0,0,x 14,0,0,0,0,0,0,0,0,0] 11 (by decide) rfl ⟨n0,n1,n3,p9,p10,p14,p15,p17,gate.short41b,r37,r41,trivial⟩
 ·linarith only[r34,r39,n0,n3,p8,p9,p10,p11,p14,p15,p17,mx0,base.hz,gate.crossFour73,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! hd; obtain ⟨d0,d1⟩:=hd; first | (first | linarith only[n0,n1,n3,p9,p10,p14,p15,p17,gate.short41b,gate.crossFour68,r37,r41,d0] | exact False.elim (QCert._qc QCert._qH2 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,0,z,x 14,0,0,0,0,0,0,0,0,0] 12 (by decide) rfl ⟨d1,n0,n1,n3,p9,p10,p14,p15,p17,gate.short41b,r37,r41,gate.crossFour73,trivial⟩)) | (rcases gate.crossCubic with hC|hC <;> rcases gate.crossEven75 with hE|hE <;> linarith [n0,n1,n3,p9,p10,p14,p15,p17,gate.short41b,gate.crossFour68,r37,r41,d0,base.hz,base.short39,base.tight42,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73])
theorem uCdm {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ} 
 (r42:50*0+50*0≤50*uDegree x-50*yDegree x-30*qDegree x+17*(x 4+x 5)-61*x 6-320*(1)+40*((13056+128*yDegree x)/255)+15*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+cash)
 (r43:22*0+19*0≤3*(x 10/2)+16*uDegree x-19*yDegree x-11*qDegree x+25*(x 4+x 5)-38*x 6+8*(-16)+7*((13056+128*(x 15-2*x 19))/255)+5*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8))
 (r44:45*0+45*0≤45*uDegree x-45*yDegree x-27*qDegree x+39*(x 4+x 5)-55*x 6+18*(-16)+38*((13056+128*(x 15-2*x 19))/255)+14*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+1*cash)
 (r45:12032≤yDegree x)
 (r46:yDegree x≤14208)
 (r47:17*0+15*0≤2*(x 10/2)+13*uDegree x-15*yDegree x-9*qDegree x+18*(x 4+x 5)-19*x 6+6*(-16)+18*((13056+128*yDegree x)/255)+5*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8))
 (r48:41*0+36*0≤5*(x 10/2)+31*uDegree x-36*yDegree x-21*qDegree x+19*(x 4+x 5)-50*x 6+14*(-16)+1*((13056+128*(yDegree x))/255)+11*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8))
 (r49:6697*0+5899*0≤798*(x 10/2)+5101*uDegree x-5899*yDegree x-3591*qDegree x+6665*(x 4+x 5)-7143*x 6+2394*(-16)+11000*((13056+128*(yDegree x))/255)+1796*((x 18-x 19)/2+yDegree x/4)+399*((6*(x 18-x 19)+yDegree x)/8))
 (r50:17598*0+15576*0≤2022*(x 10/2)+13554*uDegree x-15576*yDegree x-9097*qDegree x+20000*(x 4+x 5)-18899*x 6+6065*(-16)+4549*((x 18-x 19)/2+yDegree x/4)+1011*((6*(x 18-x 19)+yDegree x)/8))
 (r51:8559*0+7520*0≤1039*(x 10/2)+6481*uDegree x-7519*yDegree x-4577*qDegree x+1039*(x 4+x 5)-9560*x 6+3052*(-16)+14000*((13056+128*(yDegree x))/255)+2288*((x 18-x 19)/2+yDegree x/4)+520*((6*(x 18-x 19)+yDegree x)/8))
 (r52:25*0+25*0≤25*uDegree x-25*yDegree x-15*qDegree x+23*(x 4+x 5)-30*x 6+10*(-16)+21*((13056+128*yDegree x)/255)+8*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+1*cash) : FitsBare69 x z := by
 simp only[qDegree,uDegree,yDegree] at r42 r43 r44 r45 r46 r47 r48 r49 r50 r51 r52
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
 ·exact QCert._qc QCert._qH2 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,0,0,0,0,0,0,0,0,0,0] 13 (by decide) rfl ⟨n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,r48,r49,trivial⟩
 ·exact QCert._qc QCert._qH2 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,0,0,0,0,0,0,0,0,0,0] 14 (by decide) rfl ⟨n0,n1,p8,p9,p10,p11,p14,p15,gate.wr72,r43,r49,trivial⟩
 ·exact QCert._qc QCert._qH2 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,z,0,0,0,0,0,0,0,0,0,0] 15 (by decide) rfl ⟨n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.cross13,r46,r47,trivial⟩
 ·exact QCert._qc QCert._qH2 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,0,0,0,0,0,0,0,0,0,0] 16 (by decide) rfl ⟨n0,p8,p9,p10,p11,p14,p15,gate.short41b,r43,r45,r48,trivial⟩
 ·exact QCert._qc QCert._qH2 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,z,0,0,0,0,0,0,0,0,0,0] 17 (by decide) rfl ⟨r43,r45,r48,n0,p8,p9,p10,p11,p14,p15,gate.crossEven73,gate.crossPlus73,trivial⟩
 ·exact QCert._qc QCert._qH2 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,z,0,0,0,0,0,0,0,0,0,0] 18 (by decide) rfl ⟨n0,n1,n3,p8,p9,p10,p11,p14,p15,odd,gate.cross3,r48,trivial⟩
 ·exact QCert._qc QCert._qH2 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,z,0,0,0,0,0,0,0,0,0,0] 19 (by decide) rfl ⟨base.hz,n0,n3,p8,p9,p10,p11,p14,p15,gate.cross13,r46,r47,trivial⟩
 ·exact QCert._qc QCert._qH2 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,0,0,0,0,0,0,0,0,0,0] 20 (by decide) rfl ⟨n0,p8,p9,p10,p11,p14,p15,gate.short41b,r43,r45,r48,trivial⟩
 ·exact QCert._qc QCert._qH2 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,0,z,x 14,0,0,0,0,0,0,0,0,0] 21 (by decide) rfl ⟨r50,r51,n0,n1,p9,p10,p14,p15,p17,gate.wr72,gate.short63,gate.crossPlus73,trivial⟩
 ·exact QCert._qc QCert._qH2 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,0,0,x 14,0,0,0,0,0,0,0,0,0] 22 (by decide) rfl ⟨n0,n1,n3,p9,p10,p14,p15,p17,gate.short41b,r46,r51,trivial⟩
 ·linarith only[r43,r48,n0,p8,p9,p10,p11,p14,p15,p17,mx0,base.hz,gate.cross3,gate.crossEven73,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! hd; obtain ⟨d0,d1⟩:=hd; exact False.elim (QCert._qc QCert._qH2 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,0,z,x 14,0,0,0,0,0,0,0,0,0] 23 (by decide) rfl ⟨r50,r51,n0,n1,p9,p10,p14,p15,p17,d1,gate.short63,gate.crossEven73,gate.crossPlus73,trivial⟩)
theorem uCdn {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ} 
 (r53:107*0+107*0≤107*uDegree x-107*yDegree x-63*qDegree x+66*(x 4+x 5)-129*x 6-672*(1)+32*((x 18-x 19)/2+yDegree x/4)+8*((6*(x 18-x 19)+yDegree x)/8)+2*cash)
 (r54:22*0+19*0≤3*(x 10/2)+16*uDegree x-19*yDegree x-11*qDegree x+25*(x 4+x 5)-38*x 6+8*(-16)+7*(((x 15-2*x 19)))+5*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8))
 (r55:14336≤yDegree x)
 (r56:41*0+36*0≤5*(x 10/2)+31*uDegree x-36*yDegree x-21*qDegree x+19*(x 4+x 5)-50*x 6+14*(-16)+1*((yDegree x))+11*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8))
 (r57:17598*0+15576*0≤2022*(x 10/2)+13554*uDegree x-15576*yDegree x-9097*qDegree x+20000*(x 4+x 5)-18899*x 6+6065*(-16)+4549*((x 18-x 19)/2+yDegree x/4)+1011*((6*(x 18-x 19)+yDegree x)/8))
 (r58:56*0+56*0≤56*uDegree x-56*yDegree x-33*qDegree x+51*(x 4+x 5)-68*x 6+22*(-16)+17*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+2*cash) : FitsBare69 x z := by
 simp only[qDegree,uDegree,yDegree] at r53 r54 r55 r56 r57 r58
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
 ·exact QCert._qc QCert._qH2 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,0,0,0,0,0,0,0,0,0,0] 24 (by decide) rfl ⟨n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,r55,r56,trivial⟩
 ·exact QCert._qc QCert._qH2 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,0,0,0,0,0,0,0,0,0,0] 25 (by decide) rfl ⟨r54,r55,r56,n0,p8,p9,p10,p11,p14,p15,gate.wr72,trivial⟩
 ·exact QCert._qc QCert._qH2 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,z,0,0,0,0,0,0,0,0,0,0] 26 (by decide) rfl ⟨n0,n1,n3,p8,p9,p10,p11,p14,p15,op3,r55,r56,trivial⟩
 ·exact QCert._qc QCert._qH2 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,0,0,0,0,0,0,0,0,0,0] 27 (by decide) rfl ⟨n0,n1,p8,p9,p10,p11,p14,p15,gate.wr72,r55,r56,trivial⟩
 ·first | (first | linarith only[n0,n1,p8,p9,p10,p11,p14,p15,op3,r54,r55,r56] | exact QCert._qc QCert._qH2 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,z,0,0,0,0,0,0,0,0,0,0] 28 (by decide) rfl ⟨n0,p8,p9,p10,p11,p14,p15,r54,r55,r56,gate.crossEven73,gate.crossPlus73,trivial⟩) | (rcases gate.crossCubic with hC|hC <;> rcases gate.crossEven75 with hE|hE <;> linarith [n0,n1,p8,p9,p10,p11,p14,p15,op3,r54,r55,r56,base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73])
 ·exact QCert._qc QCert._qH2 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,z,0,0,0,0,0,0,0,0,0,0] 29 (by decide) rfl ⟨n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.crossPlus73,r55,r56,trivial⟩
 ·exact QCert._qc QCert._qH2 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,z,0,0,0,0,0,0,0,0,0,0] 30 (by decide) rfl ⟨n0,n1,n3,p8,p9,p10,p11,p14,p15,op3,r55,r56,trivial⟩
 ·first | (first | linarith only[base.hz,n0,n1,p8,p9,p10,p11,p14,p15,gate.crossFour73,r55,r56] | exact QCert._qc QCert._qH2 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,0,0,0,0,0,0,0,0,0,0] 31 (by decide) rfl ⟨n0,n1,p8,p9,p10,p11,p14,p15,r55,r56,gate.short63,trivial⟩) | (rcases gate.crossCubic with hC|hC <;> rcases gate.crossEven75 with hE|hE <;> linarith [base.hz,n0,n1,p8,p9,p10,p11,p14,p15,gate.crossFour73,r55,r56,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossEven73,gate.crossPlus73])
 ·exact QCert._qc QCert._qH3 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,0,z,x 14,0,0,0,0,0,0,0,0,0] 0 (by decide) rfl ⟨r55,r56,r57,n0,n1,p9,p10,p14,p15,p17,gate.short41b,gate.crossFour73,trivial⟩
 ·exact QCert._qc QCert._qH3 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,0,0,x 14,0,0,0,0,0,0,0,0,0] 1 (by decide) rfl ⟨n0,n1,n3,p9,p10,p14,p15,p17,gate.short41b,r55,r56,trivial⟩
 ·linarith only[r55,r56,n0,n1,p8,p9,p10,p11,p14,p15,p17,mx1,gate.short63,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! hd; obtain ⟨d0,d1⟩:=hd; exact False.elim (QCert._qc QCert._qH3 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,0,z,x 14,0,0,0,0,0,0,0,0,0] 2 (by decide) rfl ⟨r55,r56,r57,n0,n1,p9,p10,p14,p15,p17,d1,gate.short63,gate.cross15,trivial⟩)
theorem uCeE {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 {cash:ℚ} (cover:cash≤back) 
 (extra75:5004*db+5003*(2*dt+du)≤1*(x 10/2)+5002*uDegree x+(-4999)*yDegree x+(-3079)*qDegree x+4517*(x 4+x 5)+(-6088)*x 6-32864+10001*(11*yDegree x/20)+1541*((x 18-x 19)/2+yDegree x/4)+377*((6*(x 18-x 19)+yDegree x)/8)+94*cash)
 (r25:6*db+5*(2*dt+du)≤(x 10/2)+4*uDegree x-3*qDegree x+(x 4+x 5)-9*x 6-32*(1)+2*(11*yDegree x/20)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8))
 (r26:39*db+39*(2*dt+du)≤39*uDegree x-38*yDegree x-24*qDegree x-44*x 6-256*(1)+75*(11*yDegree x/20)+12*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+4*cash)
 (r27:2560≤yDegree x)
 (r28:yDegree x≤9344)
 (r29:17*db+15*(2*dt+du)≤2*(x 10/2)+13*uDegree x-15*yDegree x-9*qDegree x+18*(x 4+x 5)-19*x 6+6*(-16)+18*(11*yDegree x/20)+5*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8))
 (r30:41*db+36*(2*dt+du)≤5*(x 10/2)+31*uDegree x-36*yDegree x-21*qDegree x+19*(x 4+x 5)-50*x 6+14*(-16)+1*(11*(yDegree x)/20)+11*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8))
 (r31:6697*db+5899*(2*dt+du)≤798*(x 10/2)+5101*uDegree x-5899*yDegree x-3591*qDegree x+6665*(x 4+x 5)-7143*x 6+2394*(-16)+11000*(11*(yDegree x)/20)+1796*((x 18-x 19)/2+yDegree x/4)+399*((6*(x 18-x 19)+yDegree x)/8))
 (r32:8559*db+7520*(2*dt+du)≤1039*(x 10/2)+6481*uDegree x-7519*yDegree x-4577*qDegree x+1039*(x 4+x 5)-9560*x 6+3052*(-16)+14000*(11*(yDegree x)/20)+2288*((x 18-x 19)/2+yDegree x/4)+520*((6*(x 18-x 19)+yDegree x)/8)) : Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at r25 r26 r27 r28 r29 r30 r31 r32 extra75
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
 refine ⟨?_,?_,?_,?_⟩
 ·exact QCert._qc QCert._qH3 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,0,dt,du,db,ix,sl,0,0,0,0] 3 (by decide) rfl ⟨n0,n1,n3,p8,p9,p10,p11,p15,odd,gate.short41b,mv.tn,mv.un,mv.sn,mv.ha,r25,r28,trivial⟩
 ·exact QCert._qc QCert._qH3 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,0,dt,du,db,0,0,0,0,0,0] 4 (by decide) rfl ⟨n1,n3,p8,p9,p10,p11,p15,odd,gate.short41b,mv.dn,mv.tn,mv.un,r25,r28,trivial⟩
 ·have nn : 0 ≤ unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
  intro dn tn un inz; apply or_iff_not_imp_left.mpr; intro d0; push Not at d0; refine ⟨?_,?_,?_⟩
  ·exact QCert._qc QCert._qH3 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,0,dt,du,db,0,0,0,0,0,0] 5 (by decide) rfl ⟨n0,n1,p8,p9,p10,p11,p15,odd,gate.short41b,mv.dn,mv.tn,mv.un,r25,r28,trivial⟩
  ·linarith only[nn,n0,n1,n3,p8,p9,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,cover,r26,r28,r29,d0]
  ·linarith only[nn,base.hz,n0,n1,p8,p9,p10,p11,p14,p15,fit.den,mv.dn,mv.tn,mv.un,cover,r26,r28,r32]
 ·intro j l g jn jt jm ln lm gn gm target
  have nn : 0 ≤ work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j := le_max_left _ _
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   linarith only[cover,extra75,r28,r32,p14,p15,jn,jm,ln,lm,gm,nn,target,d1,d4,gate.crossFour73,mv.un,mv.sn,mv.ht,mv.ha,mv.hb,mv.roof.low,mv.roof.lk]
  ·exact QCert._qc QCert._qH3 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,0,0,0,dt,du,db,ix,sl,cash,back,j,0] 6 (by decide) rfl ⟨n0,p9,p15,odd,fit.low,fit.area,fit.range,mv.dn,mv.tn,mv.un,mv.sn,mv.hb,mv.roof.lk,cover,r25,r26,r28,jn,trivial⟩
theorem uCeF {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 {cash:ℚ} (cover:cash≤back) 
 (extra75:5004*db+5003*(2*dt+du)≤1*(x 10/2)+5002*uDegree x+(-4999)*yDegree x+(-3079)*qDegree x+4509*(x 4+x 5)+(-6095)*x 6-32864+10001*(13*yDegree x/25)+1541*((x 18-x 19)/2+yDegree x/4)+377*((6*(x 18-x 19)+yDegree x)/8)+94*cash)
 (f595:50444*db+50152*(2*dt+du)≤292*(x 10/2)+49860*uDegree x+(-50144)*yDegree x+(-30877)*qDegree x+45770*(x 4+x 5)+(-61055)*x 6-329360+100001*((4550+yDegree x)/3)+15440*((x 18-x 19)/2+yDegree x/4)+3751*((6*(x 18-x 19)+yDegree x)/8)+901*cash)
 (r33:39*db+39*(2*dt+du)≤39*uDegree x-36*yDegree x-24*qDegree x-47*x 6-256*(1)+73*(13*yDegree x/25)+12*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+cash)
 (r34:22*db+19*(2*dt+du)≤3*(x 10/2)+16*uDegree x-19*yDegree x-11*qDegree x+25*(x 4+x 5)-38*x 6+8*(-16)+7*(13*(x 15-2*x 19)/25)+5*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8))
 (r35:45*db+45*(2*dt+du)≤45*uDegree x-45*yDegree x-27*qDegree x+39*(x 4+x 5)-55*x 6+18*(-16)+38*(13*(x 15-2*x 19)/25)+14*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+1*cash)
 (r36:9472≤yDegree x)
 (r37:yDegree x≤11904)
 (r38:17*db+15*(2*dt+du)≤2*(x 10/2)+13*uDegree x-15*yDegree x-9*qDegree x+17*(x 4+x 5)-19*x 6+6*(-16)+18*(13*yDegree x/25)+5*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8))
 (r39:41*db+36*(2*dt+du)≤5*(x 10/2)+31*uDegree x-36*yDegree x-21*qDegree x+19*(x 4+x 5)-50*x 6+14*(-16)+1*(13*(yDegree x)/25)+11*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8))
 (r40:6697*db+5899*(2*dt+du)≤798*(x 10/2)+5101*uDegree x-5899*yDegree x-3591*qDegree x+6665*(x 4+x 5)-7143*x 6+2394*(-16)+11000*(13*(yDegree x)/25)+1796*((x 18-x 19)/2+yDegree x/4)+399*((6*(x 18-x 19)+yDegree x)/8))
 (r41:8559*db+7520*(2*dt+du)≤1039*(x 10/2)+6481*uDegree x-7519*yDegree x-4577*qDegree x+1039*(x 4+x 5)-9560*x 6+3052*(-16)+14000*(13*(yDegree x)/25)+2288*((x 18-x 19)/2+yDegree x/4)+520*((6*(x 18-x 19)+yDegree x)/8)) : Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at r33 r34 r35 r36 r37 r38 r39 r40 r41 extra75 f595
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
 refine ⟨?_,?_,?_,?_⟩
 ·exact QCert._qc QCert._qH3 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,0,dt,du,db,ix,sl,0,0,0,0] 7 (by decide) rfl ⟨n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.short41b,mv.tn,mv.un,mv.sn,mv.ha,r37,r40,trivial⟩
 ·exact QCert._qc QCert._qH3 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,0,dt,du,db,0,0,0,0,0,0] 8 (by decide) rfl ⟨n1,n3,p8,p9,p10,p11,p14,p15,gate.short41b,mv.dn,mv.tn,mv.un,r37,r40,trivial⟩
 ·have nn : 0 ≤ unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
  intro dn tn un inz; apply or_iff_not_imp_left.mpr; intro d0; push Not at d0; refine ⟨?_,?_,?_⟩
  ·linarith only[r39,r41,n0,n1,p14,p15,nn,d0,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.floor71,mv.roof.low,mv.roof.lk]
  ·linarith only[nn,n0,n1,n3,p8,p9,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,cover,r33,r34,r35]
  ·linarith only[nn,n0,n1,p8,p9,p10,p11,p14,p15,fit.high,mv.dn,mv.tn,mv.un,cover,r33,r37,r40,d0]
 ·intro j l g jn jt jm ln lm gn gm target
  have nn : 0 ≤ work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j := le_max_left _ _
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   linarith only[nn,cover,r37,n0,n1,p8,p9,p10,p14,p15,jn,lm,gm,target,d1,d5,gate.short41b,gate.wr72,mv.un,mv.roof.ldet,mv.roof.lbs,f595]
  ·exact QCert._qc QCert._qH3 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,0,z,x 14,dt,du,db,ix,sl,0,back,j,l] 9 (by decide) rfl ⟨r39,r41,p14,p15,s,jn,ln,lm,fit.range,fit.spread,mv.dn,mv.tn,mv.un,mv.sn,mv.ht,mv.ha,mv.hb,mv.bn,mv.roof.low,mv.roof.lk,trivial⟩
theorem uCeG {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 {cash:ℚ} (cover:cash≤back) 
 (extra75:503137*db+501049*(2*dt+du)≤2088*(x 10/2)+498961*uDegree x+(-501043)*yDegree x+(-308566)*qDegree x+455142*(x 4+x 5)+(-610751)*x 6-3291376+1000001*((4550+yDegree x)/3)+154284*((x 18-x 19)/2+yDegree x/4)+37515*((6*(x 18-x 19)+yDegree x)/8)+9118*cash)
 (r42:50*db+50*(2*dt+du)≤50*uDegree x-50*yDegree x-30*qDegree x+17*(x 4+x 5)-61*x 6-320*(1)+40*((13056+128*yDegree x)/255)+15*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+cash)
 (r43:22*db+19*(2*dt+du)≤3*(x 10/2)+16*uDegree x-19*yDegree x-11*qDegree x+25*(x 4+x 5)-38*x 6+8*(-16)+7*((13056+128*(x 15-2*x 19))/255)+5*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8))
 (r44:45*db+45*(2*dt+du)≤45*uDegree x-45*yDegree x-27*qDegree x+39*(x 4+x 5)-55*x 6+18*(-16)+38*((13056+128*(x 15-2*x 19))/255)+14*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+1*cash)
 (r45:12032≤yDegree x)
 (r46:yDegree x≤14208)
 (r47:17*db+15*(2*dt+du)≤2*(x 10/2)+13*uDegree x-15*yDegree x-9*qDegree x+18*(x 4+x 5)-19*x 6+6*(-16)+18*((13056+128*yDegree x)/255)+5*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8))
 (r48:41*db+36*(2*dt+du)≤5*(x 10/2)+31*uDegree x-36*yDegree x-21*qDegree x+19*(x 4+x 5)-50*x 6+14*(-16)+1*((13056+128*(yDegree x))/255)+11*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8))
 (r49:6697*db+5899*(2*dt+du)≤798*(x 10/2)+5101*uDegree x-5899*yDegree x-3591*qDegree x+6665*(x 4+x 5)-7143*x 6+2394*(-16)+11000*((13056+128*(yDegree x))/255)+1796*((x 18-x 19)/2+yDegree x/4)+399*((6*(x 18-x 19)+yDegree x)/8))
 (r50:17598*db+15576*(2*dt+du)≤2022*(x 10/2)+13554*uDegree x-15576*yDegree x-9097*qDegree x+20000*(x 4+x 5)-18899*x 6+6065*(-16)+4549*((x 18-x 19)/2+yDegree x/4)+1011*((6*(x 18-x 19)+yDegree x)/8))
 (r51:8559*db+7520*(2*dt+du)≤1039*(x 10/2)+6481*uDegree x-7519*yDegree x-4577*qDegree x+1039*(x 4+x 5)-9560*x 6+3052*(-16)+14000*((13056+128*(yDegree x))/255)+2288*((x 18-x 19)/2+yDegree x/4)+520*((6*(x 18-x 19)+yDegree x)/8))
 (r52:25*db+25*(2*dt+du)≤25*uDegree x-25*yDegree x-15*qDegree x+23*(x 4+x 5)-30*x 6+10*(-16)+21*((13056+128*yDegree x)/255)+8*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+1*cash) : Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at r42 r43 r44 r45 r46 r47 r48 r49 r50 r51 r52 extra75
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
 refine ⟨?_,?_,?_,?_⟩
 ·exact QCert._qc QCert._qH3 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,0,0,0,dt,du,db,ix,sl,0,0,0,0] 10 (by decide) rfl ⟨n0,n1,n3,p9,p14,p15,gate.short41b,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.roof.lk,r43,r49,trivial⟩
 ·exact QCert._qc QCert._qH3 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,0,0,0,dt,du,db,ix,sl,0,0,0,0] 11 (by decide) rfl ⟨n1,n3,p14,p15,gate.short41b,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.roof.low,mv.roof.lk,r43,r49,trivial⟩
 ·have nn : 0 ≤ unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
  intro dn tn un inz; apply or_iff_not_imp_left.mpr; intro d0; push Not at d0; refine ⟨?_,?_,?_⟩
  ·exact QCert._qc QCert._qH3 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,0,0,0,dt,du,db,ix,sl,0,0,0,0] 12 (by decide) rfl ⟨n0,p14,p15,gate.short41b,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.roof.low,mv.roof.lk,r43,r45,r48,trivial⟩
  ·first | (first | linarith only[nn,n0,n1,n3,p14,p15,s,fit.volume,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.roof.low,mv.roof.lk,cover,r42,r51,d0] | linarith only[r50,nn,n0,n1,p14,p15,s,fit.volume,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.roof.low,mv.roof.lk,cover,r42,r51]) | (rcases gate.crossCubic with hC|hC <;> rcases gate.crossEven75 with hE|hE <;> linarith [n0,n1,n3,p14,p15,s,fit.volume,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.roof.low,mv.roof.lk,cover,r42,r51,d0,base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,fit.low,fit.high,fit.den,fit.area,fit.size,fit.gap,fit.width,fit.range,fit.spread,mv.si,mv.ht,mv.hm,mv.bn,mv.floor71,mv.roof.ldeg,mv.roof.ldet,mv.roof.lphi,mv.roof.lq,mv.tail.1,mv.tail.2])
  ·linarith only[nn,n0,n1,n3,p14,p15,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.roof.low,mv.roof.lk,cover,r42,r46,r51,d0]
 ·intro j l g jn jt jm ln lm gn gm target
  have nn : 0 ≤ work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j := le_max_left _ _
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   linarith only[cover,extra75,r46,r50,p14,p15,jn,ln,lm,nn,target,d1,gate.crossPlus73,fit.den,mv.dn,mv.un,mv.sn,mv.ht,mv.ha,mv.hb,mv.floor71,mv.roof.low,mv.roof.lk]
  ·exact QCert._qc QCert._qH3 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,0,0,0,0,dt,du,db,ix,sl,cash,back,j,0] 13 (by decide) rfl ⟨n0,p10,p14,p15,fit.low,fit.area,fit.range,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,cover,r42,r45,jn,trivial⟩
theorem uCeH {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 {cash:ℚ} (cover:cash≤back) 
 (extra75:8036*db+8018*(2*dt+du)≤18*(x 10/2)+8000*uDegree x+(-8010)*yDegree x+(-4853)*qDegree x+7283*(x 4+x 5)+(-9765)*x 6-51776+10001*((4550+yDegree x)/3)+2428*((x 18-x 19)/2+yDegree x/4)+592*((6*(x 18-x 19)+yDegree x)/8)+146*cash)
 (f676:EdgeWide64Price76 x db (2*dt+du) cash)
 (r53:107*db+107*(2*dt+du)≤107*uDegree x-107*yDegree x-63*qDegree x+66*(x 4+x 5)-129*x 6-672*(1)+32*((x 18-x 19)/2+yDegree x/4)+8*((6*(x 18-x 19)+yDegree x)/8)+2*cash)
 (r54:22*db+19*(2*dt+du)≤3*(x 10/2)+16*uDegree x-19*yDegree x-11*qDegree x+25*(x 4+x 5)-38*x 6+8*(-16)+7*(((x 15-2*x 19)))+5*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8))
 (r55:14336≤yDegree x)
 (r56:41*db+36*(2*dt+du)≤5*(x 10/2)+31*uDegree x-36*yDegree x-21*qDegree x+19*(x 4+x 5)-50*x 6+14*(-16)+1*((yDegree x))+11*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8))
 (r57:17598*db+15576*(2*dt+du)≤2022*(x 10/2)+13554*uDegree x-15576*yDegree x-9097*qDegree x+20000*(x 4+x 5)-18899*x 6+6065*(-16)+4549*((x 18-x 19)/2+yDegree x/4)+1011*((6*(x 18-x 19)+yDegree x)/8))
 (r58:56*db+56*(2*dt+du)≤56*uDegree x-56*yDegree x-33*qDegree x+51*(x 4+x 5)-68*x 6+22*(-16)+17*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+2*cash) : Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at r53 r54 r55 r56 r57 r58 extra75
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
 refine ⟨?_,?_,?_,?_⟩
 ·exact QCert._qc QCert._qH3 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,0,dt,du,db,ix,sl,0,0,0,0] 14 (by decide) rfl ⟨n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.short41b,mv.tn,mv.un,mv.sn,mv.ha,r55,r56,trivial⟩
 ·exact QCert._qc QCert._qH3 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,0,dt,du,db,0,0,0,0,0,0] 15 (by decide) rfl ⟨n1,n3,p8,p9,p10,p11,p14,p15,gate.short41b,mv.dn,mv.tn,mv.un,r55,r56,trivial⟩
 ·have nn : 0 ≤ unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
  intro dn tn un inz; apply or_iff_not_imp_left.mpr; intro d0; push Not at d0; refine ⟨?_,?_,?_⟩
  ·first | (first | linarith only[nn,n0,p8,p9,p10,p11,p14,p15,gate.wr72,mv.dn,mv.tn,mv.un,r54,r55,r56] | linarith only[nn,d0,n0,p14,p15,mv.dn,mv.tn,mv.un,r54,r55,r56,mv.sn,mv.ha,mv.hb,mv.floor71,mv.roof.low,mv.roof.lk]) | (rcases gate.crossCubic with hC|hC <;> rcases gate.crossEven75 with hE|hE <;> linarith [n0,p8,p9,p10,p11,p14,p15,gate.wr72,mv.dn,mv.tn,mv.un,r54,r55,r56,base.hz,base.short39,base.tight42,gate.short41b,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,fit.low,fit.high,fit.den,fit.area,fit.size,fit.gap,fit.width,fit.range,fit.spread,fit.volume,mv.sn,mv.si,mv.ht,mv.ha,mv.hb,mv.hm,mv.bn,mv.floor71,mv.roof.ldeg,mv.roof.low,mv.roof.lk,mv.roof.ldet,mv.roof.lphi,mv.roof.lq,mv.tail.1,mv.tail.2])
  ·first | (first | linarith only[nn,n0,n1,n3,p8,p9,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,mv.bn,r55,r56,d0] | linarith only[r57,nn,n0,p14,p15,mv.dn,mv.tn,mv.un,mv.bn,r55,r56,fit.high,mv.sn,mv.ha,mv.hb,mv.roof.low,mv.roof.lk]) | (rcases gate.crossCubic with hC|hC <;> rcases gate.crossEven75 with hE|hE <;> linarith [n0,n1,n3,p8,p9,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,mv.bn,r55,r56,d0,base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,fit.low,fit.high,fit.den,fit.area,fit.size,fit.gap,fit.width,fit.range,fit.spread,fit.volume,mv.sn,mv.si,mv.ht,mv.ha,mv.hb,mv.hm,mv.floor71,mv.roof.ldeg,mv.roof.low,mv.roof.lk,mv.roof.ldet,mv.roof.lphi,mv.roof.lq,mv.tail.1,mv.tail.2])
  ·linarith only[nn,n0,n1,n3,p9,p10,p14,p15,p17,s,mv.dn,mv.tn,mv.un,cover,r53,r55,d0]
 ·intro j l g jn jt jm ln lm gn gm target
  have nn : 0 ≤ work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j := le_max_left _ _
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   unfold EdgeWide64Price76 at f676
   simp only[qDegree,uDegree,yDegree] at f676
   rcases f676 with h|h
   ·linarith only[nn,cover,r53,r56,n0,n1,p9,p10,p14,p15,jn,lm,gm,target,d1,d5,gate.short41b,mv.un,mv.roof.lbs,mv.roof.lk,h]
   ·linarith only[nn,cover,r55,n0,n1,p9,p10,p14,p15,jn,lm,gm,target,d1,d5,gate.short41b,gate.wr72,mv.un,mv.roof.lbs,mv.roof.lk,h]
  ·linarith only[nn,base.hz,n0,p8,p9,p10,p11,p14,p15,gate.short41b,fit.high,fit.den,mv.un,mv.sn,mv.ha,cover,r53,r55,r56,jt,lm,gn,target]
end ProximityPrize.SubmissionBinaryLower.T60
end

section
set_option maxHeartbeats 4800000
set_option maxRecDepth 9500
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl ube BetaKernel.Table
theorem uCde {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ} 
 (r94:45*0+45*0≤45*uDegree x-36*yDegree x-27*qDegree x+18*(x 4+x 5)-55*x 6-2304*(1)+9*((yDegree x-1016)/8)+14*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)+cash)
 (r95:45*0+45*0≤45*uDegree x-45*yDegree x-27*qDegree x+55*(x 4+x 5)-55*x 6+18*(-128)+55*((x 15-2*x 19)/8)+14*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)+1*cash)
 (r96:1024≤yDegree x)
 (r97:yDegree x≤3072)
 (r98:137*0+121*0≤16*(x 10/2)+105*uDegree x-121*yDegree x-72*qDegree x+147*(x 4+x 5)-165*x 6+48*(-128)+172*(yDegree x/8)+36*((x 18-x 19)/2+yDegree x/4)+8*((6*(x 18-x 19)+yDegree x)/8))
 (r99:93579*0+82645*0≤10934*(x 10/2)+71711*uDegree x-82645*yDegree x-49074*qDegree x+10934*(x 4+x 5)-100000*x 6+32716*(-128)+10934*((yDegree x)/8-127)+24537*((x 18-x 19)/2+yDegree x/4)+5467*((6*(x 18-x 19)+yDegree x)/8))
 (r100:88192*0+77882*0≤10310*(x 10/2)+67572*uDegree x-77881*yDegree x-46395*qDegree x+100000*(x 4+x 5)-94498*x 6+30930*(-128)+100000*((yDegree x)/8-127)+23198*((x 18-x 19)/2+yDegree x/4)+5155*((6*(x 18-x 19)+yDegree x)/8))
 (r101:7925*0+7001*0≤924*(x 10/2)+6077*uDegree x-7000*yDegree x-4155*qDegree x+1847*(x 4+x 5)-14000*x 6+2770*(-128)+2078*((x 18-x 19)/2+yDegree x/4)+462*((6*(x 18-x 19)+yDegree x)/8))
 (r102:25*0+25*0≤25*uDegree x-25*yDegree x-15*qDegree x+23*(x 4+x 5)-30*x 6+10*(-128)+21*(yDegree x/8-127)+8*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+1*cash) : FitsBare69 x z := by
 simp only[qDegree,uDegree,yDegree] at r94 r95 r96 r97 r98 r99 r100 r101 r102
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
 ·exact QCert._qc QCert._qH3 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,0,0,0,0,0,0,0,0,0,0] 16 (by decide) rfl ⟨n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,r96,r101,trivial⟩
 ·exact QCert._qc QCert._qH3 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,0,0,0,0,0,0,0,0,0,0] 17 (by decide) rfl ⟨n0,n1,p8,p9,p10,p11,p14,p15,gate.short41b,r96,r101,trivial⟩
 ·exact QCert._qc QCert._qH3 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,z,0,0,0,0,0,0,0,0,0,0] 18 (by decide) rfl ⟨n0,n1,n3,p8,p9,p10,p11,p14,p15,op3,r96,r101,trivial⟩
 ·exact QCert._qc QCert._qH3 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,x 14,0,0,0,0,0,0,0,0,0] 19 (by decide) rfl ⟨r101,n0,p8,p9,p10,p11,p14,p15,p17,odd,s,gate.highPeak72,trivial⟩
 ·exact QCert._qc QCert._qH3 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,z,0,0,0,0,0,0,0,0,0,0] 20 (by decide) rfl ⟨n0,n1,n3,p8,p9,p10,p11,p14,p15,op3,r96,r101,trivial⟩
 ·exact QCert._qc QCert._qH3 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,z,0,0,0,0,0,0,0,0,0,0] 21 (by decide) rfl ⟨n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.cross13,r96,r98,trivial⟩
 ·exact QCert._qc QCert._qH3 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,z,0,0,0,0,0,0,0,0,0,0] 22 (by decide) rfl ⟨r101,n0,n1,n3,p8,p9,p10,p11,p14,p15,odd,gate.crossEven73,trivial⟩
 ·exact QCert._qc QCert._qH3 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,0,0,0,0,0,0,0,0,0,0] 23 (by decide) rfl ⟨n0,p8,p9,p10,p11,p14,p15,gate.wr72,r96,r99,r101,trivial⟩
 ·exact QCert._qc QCert._qH3 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,0,z,x 14,0,0,0,0,0,0,0,0,0] 24 (by decide) rfl ⟨r100,r101,n0,n1,p9,p10,p14,p15,p17,odd,gate.short41b,gate.crossFour73,trivial⟩
 ·exact QCert._qc QCert._qH3 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,0,z,x 14,0,0,0,0,0,0,0,0,0] 25 (by decide) rfl ⟨base.hz,n0,n3,p9,p10,p14,p15,p17,gate.short41b,gate.cross13,r96,r98,trivial⟩
 ·linarith only[r101,n0,n1,p8,p9,p10,p11,p14,p15,p17,mx1,base.hz,gate.crossEven73,gate.crossPlus73,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! hd; obtain ⟨d0,d1⟩:=hd; exact False.elim (QCert._qc QCert._qH3 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,0,z,x 14,0,0,0,0,0,0,0,0,0] 26 (by decide) rfl ⟨r101,n0,n1,n3,p9,p10,p14,p15,p17,odd,d1,gate.short63,gate.cross15,trivial⟩)
theorem uCdf {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ} 
 (r103:50*0+50*0≤50*uDegree x-30*yDegree x-30*qDegree x+20*(x 4+x 5)-56*x 6-2560*(1)+15*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+cash)
 (r104:4096≤yDegree x)
 (r105:86*0+76*0≤10*(x 10/2)+66*uDegree x-76*yDegree x-45*qDegree x+91*(x 4+x 5)-100*x 6+30*(-128)+31*((x 18-x 19)/2+yDegree x/4)+5*((6*(x 18-x 19)+yDegree x)/8))
 (r106:93579*0+82645*0≤10934*(x 10/2)+71711*uDegree x-82645*yDegree x-49074*qDegree x+10934*(x 4+x 5)-100000*x 6+32716*(-128)+10934*((yDegree x))+24537*((x 18-x 19)/2+yDegree x/4)+5467*((6*(x 18-x 19)+yDegree x)/8))
 (r107:7925*0+7001*0≤924*(x 10/2)+6077*uDegree x-7000*yDegree x-4155*qDegree x+1847*(x 4+x 5)-14000*x 6+2770*(-128)+2078*((x 18-x 19)/2+yDegree x/4)+462*((6*(x 18-x 19)+yDegree x)/8))
 (r108:62*0+62*0≤62*uDegree x-62*yDegree x-37*qDegree x+57*(x 4+x 5)-76*x 6+25*(-128)+19*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+2*cash) : FitsBare69 x z := by
 simp only[qDegree,uDegree,yDegree] at r103 r104 r105 r106 r107 r108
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
 ·exact QCert._qc QCert._qH3 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,0,0,0,0,0,0,0,0,0,0] 27 (by decide) rfl ⟨n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,r104,r107,trivial⟩
 ·exact QCert._qc QCert._qH3 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,0,0,0,0,0,0,0,0,0,0] 28 (by decide) rfl ⟨n0,n1,p8,p9,p10,p11,p14,p15,gate.short41b,r104,r107,trivial⟩
 ·exact QCert._qc QCert._qH3 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,z,0,0,0,0,0,0,0,0,0,0] 29 (by decide) rfl ⟨n0,n1,n3,p8,p9,p10,p11,p14,p15,op3,r104,r107,trivial⟩
 ·exact QCert._qc QCert._qH3 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,z,0,0,0,0,0,0,0,0,0,0] 30 (by decide) rfl ⟨base.hz,n0,n1,p8,p9,p10,p11,p14,p15,gate.crossFour73,r104,r107,trivial⟩
 ·exact QCert._qc QCert._qH3 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,z,0,0,0,0,0,0,0,0,0,0] 31 (by decide) rfl ⟨n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.crossFour68,r104,r107,trivial⟩
 ·exact QCert._qc QCert._qH4 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,z,0,0,0,0,0,0,0,0,0,0] 0 (by decide) rfl ⟨n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.crossFour73,r104,r107,trivial⟩
 ·exact QCert._qc QCert._qH4 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,z,0,0,0,0,0,0,0,0,0,0] 1 (by decide) rfl ⟨n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.crossFour73,r104,r107,trivial⟩
 ·exact QCert._qc QCert._qH4 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,z,0,0,0,0,0,0,0,0,0,0] 2 (by decide) rfl ⟨base.hz,n0,n3,p8,p9,p10,p11,p14,p15,gate.crossFour73,r104,r107,trivial⟩
 ·exact QCert._qc QCert._qH4 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,0,z,x 14,0,0,0,0,0,0,0,0,0] 3 (by decide) rfl ⟨r104,r107,n0,n1,n3,p9,p10,p14,p15,p17,gate.short41b,gate.crossPlus73,trivial⟩
 ·exact QCert._qc QCert._qH4 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,0,0,x 14,0,0,0,0,0,0,0,0,0] 4 (by decide) rfl ⟨n0,n1,n3,p9,p10,p14,p15,p17,gate.short41b,r104,r107,trivial⟩
 ·linarith only[r107,n0,n1,p8,p9,p10,p11,p14,p15,p17,mx1,base.hz,gate.crossEven73,gate.crossPlus73,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! hd; obtain ⟨d0,d1⟩:=hd; exact False.elim (QCert._qc QCert._qH4 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,0,z,x 14,0,0,0,0,0,0,0,0,0] 5 (by decide) rfl ⟨r107,n0,n1,n3,p9,p10,p14,p15,p17,odd,d1,gate.short63,gate.cross15,trivial⟩)
theorem uCdg {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ} 
 (extra75:5664*0+5003*0≤661*(x 10/2)+4342*uDegree x+(-4999)*yDegree x+(-2971)*qDegree x+6551*(x 4+x 5)+(-9999)*x 6-507136+10001*1+1487*((x 18-x 19)/2+yDegree x/4)+331*((6*(x 18-x 19)+yDegree x)/8)+0*cash)
 (r109:35*0+35*0≤35*uDegree x-33*yDegree x-21*qDegree x-43*x 6-3584*(1)+26*(1)+11*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+cash)
 (extra75:5664*0+5003*0≤661*(x 10/2)+4342*uDegree x+(-4999)*yDegree x+(-2971)*qDegree x+6551*(x 4+x 5)+(-9999)*x 6-507136+10001*1+1487*((x 18-x 19)/2+yDegree x/4)+331*((6*(x 18-x 19)+yDegree x)/8)+0*cash)
 (r110:2048≤yDegree x)
 (r111:yDegree x≤2048)
 (r112:109*0+96*0≤13*(x 10/2)+83*uDegree x-96*yDegree x-57*qDegree x+13*(x 4+x 5)-132*x 6+38*(-256)+23*(1)+34*((x 18-x 19)/2+yDegree x/4)+7*((6*(x 18-x 19)+yDegree x)/8))
 (r113:1213*0+1071*0≤142*(x 10/2)+929*uDegree x-1071*yDegree x-637*qDegree x+1376*(x 4+x 5)-1296*x 6+425*(-256)+2000*(1)+319*((x 18-x 19)/2+yDegree x/4)+71*((6*(x 18-x 19)+yDegree x)/8))
 (r114:25*0+25*0≤25*uDegree x-25*yDegree x-15*qDegree x+23*(x 4+x 5)-30*x 6+10*(-256)+21*(1)+8*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+1*cash) : FitsBare69 x z := by
 simp only[qDegree,uDegree,yDegree] at r109 r110 r111 r112 r113 r114 extra75 extra75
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
 ·exact QCert._qc QCert._qH4 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,0,0,0,0,0,0,0,0,0,0] 6 (by decide) rfl ⟨n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,r110,r112,trivial⟩
 ·exact QCert._qc QCert._qH4 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,0,0,0,0,0,0,cash,0,0,0] 7 (by decide) rfl ⟨extra75,r112,n0,p8,p9,p10,p11,p14,p15,odd,gate.wr72,trivial⟩
 ·exact QCert._qc QCert._qH4 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,z,0,0,0,0,0,0,0,0,0,0] 8 (by decide) rfl ⟨n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.cross15,r110,r112,trivial⟩
 ·first | (first | linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.short41b,r110,r112] | exact QCert._qc QCert._qH4 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,0,0,0,0,0,0,cash,0,0,0] 9 (by decide) rfl ⟨extra75,p8,p9,p10,p11,p14,p15,r110,r112,base.tight42,trivial⟩) | (rcases gate.crossCubic with hC|hC <;> rcases gate.crossEven75 with hE|hE <;> linarith [n0,n1,p8,p9,p10,p11,p14,p15,gate.short41b,r110,r112,base.hz,base.short39,base.tight42,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73])
 ·exact QCert._qc QCert._qH4 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,z,0,0,0,0,0,0,0,0,0,0] 10 (by decide) rfl ⟨r110,r112,n0,n1,p8,p9,p10,p11,p14,p15,gate.short63,gate.crossPlus73,trivial⟩
 ·exact QCert._qc QCert._qH4 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,z,0,0,0,0,0,0,0,0,0,0] 11 (by decide) rfl ⟨n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.crossPlus73,r110,r112,trivial⟩
 ·exact QCert._qc QCert._qH4 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,z,0,0,0,0,0,0,0,0,0,0] 12 (by decide) rfl ⟨n0,n3,p8,p9,p10,p11,p14,p15,gate.crossFour73,r110,r112,r113,trivial⟩
 ·exact QCert._qc QCert._qH4 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,0,0,0,0,0,0,0,0,0,0] 13 (by decide) rfl ⟨r110,r112,n0,n1,p8,p9,p10,p11,p14,p15,gate.short63,trivial⟩
 ·first | (first | linarith only[n0,n1,p9,p10,p14,p15,p17,base.short39,gate.cross13,r110,r112,r113] | exact QCert._qc QCert._qH4 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,0,z,x 14,0,0,0,0,0,0,0,0,0] 14 (by decide) rfl ⟨n0,n1,p9,p10,p14,p15,p17,r110,r112,r113,gate.short41b,gate.crossPlus73,trivial⟩) | (rcases gate.crossCubic with hC|hC <;> rcases gate.crossEven75 with hE|hE <;> linarith [n0,n1,p9,p10,p14,p15,p17,base.short39,gate.cross13,r110,r112,r113,base.hz,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73])
 ·exact QCert._qc QCert._qH4 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,0,0,x 14,0,0,0,0,0,0,0,0,0] 15 (by decide) rfl ⟨n0,n1,n3,p9,p10,p14,p15,p17,gate.short41b,r110,r112,trivial⟩
 ·linarith only[r112,n0,n1,p8,p9,p10,p11,p14,p15,p17,odd,mx1,gate.highPeak72,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! hd; obtain ⟨d0,d1⟩:=hd; exact False.elim (QCert._qc QCert._qH4 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,0,z,x 14,0,0,0,0,0,0,0,0,0] 16 (by decide) rfl ⟨r112,r113,n0,p9,p10,p14,p15,p17,odd,s,d1,gate.highPeak72,gate.crossPlus73,trivial⟩)
theorem uCdh {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ} 
 (r115:176*0+176*0≤176*uDegree x-175*yDegree x-105*qDegree x+213*(x 4+x 5)-213*x 6+70*(-256)+53*((x 18-x 19)/2+yDegree x/4)+12*((6*(x 18-x 19)+yDegree x)/8)+3*cash)
 (r116:4096≤yDegree x)
 (r117:86*0+76*0≤10*(x 10/2)+66*uDegree x-76*yDegree x-45*qDegree x+93*(x 4+x 5)-100*x 6+30*(-256)+28*((x 18-x 19)/2+yDegree x/4)+5*((6*(x 18-x 19)+yDegree x)/8))
 (r118:280652*0+247934*0≤32718*(x 10/2)+215216*uDegree x-247934*yDegree x-147038*qDegree x+32718*(x 4+x 5)-300000*x 6+98026*(-256)+73519*((x 18-x 19)/2+yDegree x/4)+16359*((6*(x 18-x 19)+yDegree x)/8))
 (r119:6502*0+5744*0≤758*(x 10/2)+4986*uDegree x-5744*yDegree x-3410*qDegree x+5183*(x 4+x 5)-7000*x 6+2274*(-256)+1705*((x 18-x 19)/2+yDegree x/4)+379*((6*(x 18-x 19)+yDegree x)/8))
 (r120:47*0+41*0≤6*(x 10/2)+35*uDegree x-40*yDegree x-24*qDegree x+52*(x 4+x 5)-80*x 6+16*(-256)+12*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)) : FitsBare69 x z := by
 simp only[qDegree,uDegree,yDegree] at r115 r116 r117 r118 r119 r120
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
 ·exact QCert._qc QCert._qH4 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,0,0,0,0,0,0,0,0,0,0] 17 (by decide) rfl ⟨n0,p8,p9,p10,p11,p14,p15,gate.short41b,r116,r118,r120,trivial⟩
 ·exact QCert._qc QCert._qH4 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,0,0,0,0,0,0,0,0,0,0] 18 (by decide) rfl ⟨n0,n1,p8,p9,p10,p11,p14,p15,gate.short41b,r116,r120,trivial⟩
 ·exact QCert._qc QCert._qH4 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,z,0,0,0,0,0,0,0,0,0,0] 19 (by decide) rfl ⟨base.hz,n0,n3,p8,p9,p10,p11,p14,p15,gate.cross13,r116,r117,trivial⟩
 ·exact QCert._qc QCert._qH4 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,0,0,0,0,0,0,0,0,0,0] 20 (by decide) rfl ⟨n0,p8,p9,p10,p11,p14,p15,gate.short41b,r116,r118,r120,trivial⟩
 ·first | (first | linarith only[n0,n1,p8,p9,p10,p11,p14,p15,op3,r116,r118,r120] | exact QCert._qc QCert._qH4 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,z,0,0,0,0,0,0,0,0,0,0] 21 (by decide) rfl ⟨n0,p8,p9,p10,p11,p14,p15,r116,r118,r120,gate.crossEven73,gate.crossPlus73,trivial⟩) | (rcases gate.crossCubic with hC|hC <;> rcases gate.crossEven75 with hE|hE <;> linarith [n0,n1,p8,p9,p10,p11,p14,p15,op3,r116,r118,r120,base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73])
 ·exact QCert._qc QCert._qH4 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,z,0,0,0,0,0,0,0,0,0,0] 22 (by decide) rfl ⟨n0,n1,n3,p8,p9,p10,p11,p14,p15,op3,r116,r119,trivial⟩
 ·exact QCert._qc QCert._qH4 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,z,0,0,0,0,0,0,0,0,0,0] 23 (by decide) rfl ⟨n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.crossFour73,r116,r119,trivial⟩
 ·exact QCert._qc QCert._qH4 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,0,0,0,0,0,0,0,0,0,0] 24 (by decide) rfl ⟨n0,p8,p9,p10,p11,p14,p15,gate.short41b,r116,r118,r120,trivial⟩
 ·exact QCert._qc QCert._qH4 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,0,z,x 14,0,0,0,0,0,0,0,0,0] 25 (by decide) rfl ⟨r116,r119,r120,n0,n1,p9,p10,p14,p15,p17,gate.short41b,gate.crossPlus73,trivial⟩
 ·first | (first | linarith only[base.hz,n0,n1,n3,p9,p10,p14,p15,p17,gate.cross13,r116,r117] | exact QCert._qc QCert._qH4 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,0,0,x 14,0,0,0,0,0,0,0,0,0] 26 (by decide) rfl ⟨n0,n3,p9,p10,p14,p15,p17,r116,r117,base.short39,gate.short41b,trivial⟩) | (rcases gate.crossCubic with hC|hC <;> rcases gate.crossEven75 with hE|hE <;> linarith [base.hz,n0,n1,n3,p9,p10,p14,p15,p17,gate.cross13,r116,r117,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73])
 ·linarith only[r120,n0,p8,p9,p10,p11,p14,p15,p17,mx1,base.hz,gate.crossFour68,gate.crossFour73,gate.crossEven73,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! hd; obtain ⟨d0,d1⟩:=hd; exact False.elim (QCert._qc QCert._qH4 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,0,z,x 14,0,0,0,0,0,0,0,0,0] 27 (by decide) rfl ⟨r119,r120,n0,n1,p9,p10,p14,p15,p17,odd,d1,gate.short63,gate.crossPlus73,trivial⟩)
theorem uCd8 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 {cash:ℚ} (cover:cash≤back) 
 (extra75:8160*db+8159*(2*dt+du)≤1*(x 10/2)+8158*uDegree x+(-8155)*yDegree x+(-4904)*qDegree x+10002*(x 4+x 5)+(-9900)*x 6-418560+10001*((yDegree x-1016)/8)+2453*((x 18-x 19)/2+yDegree x/4)+552*((6*(x 18-x 19)+yDegree x)/8)+138*cash)
 (f878:81567*db+81566*(2*dt+du)≤1*(x 10/2)+81565*uDegree x+(-81559)*yDegree x+(-49048)*qDegree x+100002*(x 4+x 5)+(-99013)*x 6-4185472+100001*((yDegree x-1016)/8)+24526*((x 18-x 19)/2+yDegree x/4)+5512*((6*(x 18-x 19)+yDegree x)/8)+1378*cash)
 (r94:45*db+45*(2*dt+du)≤45*uDegree x-36*yDegree x-27*qDegree x+18*(x 4+x 5)-55*x 6-2304*(1)+9*((yDegree x-1016)/8)+14*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)+cash)
 (r95:45*db+45*(2*dt+du)≤45*uDegree x-45*yDegree x-27*qDegree x+55*(x 4+x 5)-55*x 6+18*(-128)+55*((x 15-2*x 19)/8)+14*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)+1*cash)
 (r96:1024≤yDegree x)
 (r97:yDegree x≤3072)
 (r98:137*db+121*(2*dt+du)≤16*(x 10/2)+105*uDegree x-121*yDegree x-72*qDegree x+147*(x 4+x 5)-165*x 6+48*(-128)+172*(yDegree x/8)+36*((x 18-x 19)/2+yDegree x/4)+8*((6*(x 18-x 19)+yDegree x)/8))
 (r99:93579*db+82645*(2*dt+du)≤10934*(x 10/2)+71711*uDegree x-82645*yDegree x-49074*qDegree x+10934*(x 4+x 5)-100000*x 6+32716*(-128)+10934*((yDegree x)/8-127)+24537*((x 18-x 19)/2+yDegree x/4)+5467*((6*(x 18-x 19)+yDegree x)/8))
 (r100:88192*db+77882*(2*dt+du)≤10310*(x 10/2)+67572*uDegree x-77881*yDegree x-46395*qDegree x+100000*(x 4+x 5)-94498*x 6+30930*(-128)+100000*((yDegree x)/8-127)+23198*((x 18-x 19)/2+yDegree x/4)+5155*((6*(x 18-x 19)+yDegree x)/8))
 (r101:7925*db+7001*(2*dt+du)≤924*(x 10/2)+6077*uDegree x-7000*yDegree x-4155*qDegree x+1847*(x 4+x 5)-14000*x 6+2770*(-128)+2078*((x 18-x 19)/2+yDegree x/4)+462*((6*(x 18-x 19)+yDegree x)/8))
 (r102:25*db+25*(2*dt+du)≤25*uDegree x-25*yDegree x-15*qDegree x+23*(x 4+x 5)-30*x 6+10*(-128)+21*(yDegree x/8-127)+8*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+1*cash) : Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at r94 r95 r96 r97 r98 r99 r100 r101 r102 extra75 f878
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
 refine ⟨?_,?_,?_,?_⟩
 ·exact QCert._qc QCert._qH4 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,z,0,dt,du,db,ix,sl,0,0,0,0] 28 (by decide) rfl ⟨base.hz,n0,p8,p9,p10,p11,p14,p15,gate.short41b,fit.high,fit.den,mv.tn,mv.un,mv.sn,mv.ha,r96,r100,trivial⟩
 ·exact QCert._qc QCert._qH4 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,0,dt,du,db,0,0,0,0,0,0] 29 (by decide) rfl ⟨n1,n3,p8,p9,p10,p11,p14,p15,base.short39,mv.dn,mv.tn,mv.un,r96,r100,trivial⟩
 ·have nn : 0 ≤ unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
  intro dn tn un inz; apply or_iff_not_imp_left.mpr; intro d0; push Not at d0; refine ⟨?_,?_,?_⟩
  ·exact QCert._qc QCert._qH4 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,0,dt,du,db,0,0,0,0,0,0] 30 (by decide) rfl ⟨n0,n1,p8,p9,p10,p11,p14,p15,gate.wr72,mv.dn,mv.tn,mv.un,r96,r101,trivial⟩
  ·linarith only[nn,n0,n1,n3,p8,p9,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,cover,r96,r101,r102,d0]
  ·linarith only[nn,n0,n1,n3,p8,p9,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,cover,r95,r96,r98,d0]
 ·intro j l g jn jt jm ln lm gn gm target
  have nn : 0 ≤ work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j := le_max_left _ _
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   linarith only[nn,cover,r96,r101,n0,n1,p8,p9,p10,p14,p15,jn,lm,gm,target,d5,gate.short41b,mv.un,mv.floor71,mv.roof.ldet,mv.roof.lbs,f878]
  ·exact QCert._qc QCert._qH4 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,0,0,0,0,dt,du,db,ix,sl,cash,back,j,0] 31 (by decide) rfl ⟨n0,p9,p14,p15,fit.low,fit.area,fit.range,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,cover,r94,r96,jn,trivial⟩
theorem uCd9 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 {cash:ℚ} (cover:cash≤back) 
 (extra75:821300*db+821299*(2*dt+du)≤1*(x 10/2)+821298*uDegree x+(-821295)*yDegree x+(-492226)*qDegree x+749856*(x 4+x 5)+(-999999)*x 6-42003456+1*(yDegree x)+246115*((x 18-x 19)/2+yDegree x/4)+55305*((6*(x 18-x 19)+yDegree x)/8)+13826*cash)
 (r103:50*db+50*(2*dt+du)≤50*uDegree x-30*yDegree x-30*qDegree x+20*(x 4+x 5)-56*x 6-2560*(1)+15*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+cash)
 (r104:4096≤yDegree x)
 (r105:86*db+76*(2*dt+du)≤10*(x 10/2)+66*uDegree x-76*yDegree x-45*qDegree x+91*(x 4+x 5)-100*x 6+30*(-128)+31*((x 18-x 19)/2+yDegree x/4)+5*((6*(x 18-x 19)+yDegree x)/8))
 (r106:93579*db+82645*(2*dt+du)≤10934*(x 10/2)+71711*uDegree x-82645*yDegree x-49074*qDegree x+10934*(x 4+x 5)-100000*x 6+32716*(-128)+10934*((yDegree x))+24537*((x 18-x 19)/2+yDegree x/4)+5467*((6*(x 18-x 19)+yDegree x)/8))
 (r107:7925*db+7001*(2*dt+du)≤924*(x 10/2)+6077*uDegree x-7000*yDegree x-4155*qDegree x+1847*(x 4+x 5)-14000*x 6+2770*(-128)+2078*((x 18-x 19)/2+yDegree x/4)+462*((6*(x 18-x 19)+yDegree x)/8))
 (r108:62*db+62*(2*dt+du)≤62*uDegree x-62*yDegree x-37*qDegree x+57*(x 4+x 5)-76*x 6+25*(-128)+19*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+2*cash) : Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at r103 r104 r105 r106 r107 r108 extra75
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
 refine ⟨?_,?_,?_,?_⟩
 ·exact QCert._qc QCert._qH5 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,0,dt,du,db,ix,sl,0,0,0,0] 0 (by decide) rfl ⟨n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.short41b,mv.tn,mv.un,mv.sn,mv.ha,r104,r107,trivial⟩
 ·exact QCert._qc QCert._qH5 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,0,dt,du,db,0,0,0,0,0,0] 1 (by decide) rfl ⟨n1,n3,p8,p9,p10,p11,p14,p15,gate.short41b,mv.dn,mv.tn,mv.un,r104,r107,trivial⟩
 ·have nn : 0 ≤ unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
  intro dn tn un inz; apply or_iff_not_imp_left.mpr; intro d0; push Not at d0; refine ⟨?_,?_,?_⟩
  ·exact QCert._qc QCert._qH5 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,0,dt,du,db,0,0,0,0,0,0] 2 (by decide) rfl ⟨n0,n1,p8,p9,p10,p11,p14,p15,gate.short41b,mv.dn,mv.tn,mv.un,r104,r107,trivial⟩
  ·linarith only[nn,n0,n1,n3,p8,p9,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,mv.bn,r104,r107,d0]
  ·linarith only[nn,n0,n1,p8,p9,p10,p11,p14,p15,fit.high,mv.dn,mv.tn,mv.un,cover,r103,r104,r107,d0]
 ·intro j l g jn jt jm ln lm gn gm target
  have nn : 0 ≤ work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j := le_max_left _ _
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   linarith only[cover,extra75,r104,r107,p14,p15,jn,ln,lm,gm,nn,target,d1,gate.short41b,gate.crossFour68,mv.un,mv.sn,mv.ht,mv.ha,mv.hb,mv.floor71,mv.roof.low,mv.roof.lk]
  ·exact QCert._qc QCert._qH5 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,0,0,0,dt,du,db,ix,sl,0,back,j,l] 3 (by decide) rfl ⟨r107,n3,p14,p15,odd,jn,ln,lm,fit.range,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.bn,mv.roof.low,mv.roof.lk,trivial⟩
theorem uCeA {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 {cash:ℚ} (cover:cash≤back) 
 (extra75:8225*db+8224*(2*dt+du)≤1*(x 10/2)+8223*uDegree x+(-8220)*yDegree x+(-4932)*qDegree x+8339*(x 4+x 5)+(-9999)*x 6-841728+10001*1+2468*((x 18-x 19)/2+yDegree x/4)+552*((6*(x 18-x 19)+yDegree x)/8)+138*cash)
 (f954:500007*db+500006*(2*dt+du)≤1*(x 10/2)+500005*uDegree x+(-499999)*yDegree x+(-300501)*qDegree x+456491*(x 4+x 5)+(-608794)*x 6-51285760+1000001*(1)+150252*((x 18-x 19)/2+yDegree x/4)+33576*((6*(x 18-x 19)+yDegree x)/8)+8394*cash)
 (r109:35*db+35*(2*dt+du)≤35*uDegree x-33*yDegree x-21*qDegree x-43*x 6-3584*(1)+26*(1)+11*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+cash)
 (r110:2048≤yDegree x)
 (r111:yDegree x≤2048)
 (r112:109*db+96*(2*dt+du)≤13*(x 10/2)+83*uDegree x-96*yDegree x-57*qDegree x+13*(x 4+x 5)-132*x 6+38*(-256)+23*(1)+34*((x 18-x 19)/2+yDegree x/4)+7*((6*(x 18-x 19)+yDegree x)/8))
 (r113:1213*db+1071*(2*dt+du)≤142*(x 10/2)+929*uDegree x-1071*yDegree x-637*qDegree x+1376*(x 4+x 5)-1296*x 6+425*(-256)+2000*(1)+319*((x 18-x 19)/2+yDegree x/4)+71*((6*(x 18-x 19)+yDegree x)/8))
 (r114:25*db+25*(2*dt+du)≤25*uDegree x-25*yDegree x-15*qDegree x+23*(x 4+x 5)-30*x 6+10*(-256)+21*(1)+8*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+1*cash) : Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at r109 r110 r111 r112 r113 r114 extra75 f954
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
 refine ⟨?_,?_,?_,?_⟩
 ·exact QCert._qc QCert._qH5 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,0,dt,du,db,ix,sl,0,0,0,0] 4 (by decide) rfl ⟨n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.short41b,mv.tn,mv.un,mv.sn,mv.ha,r110,r112,trivial⟩
 ·exact QCert._qc QCert._qH5 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,0,dt,du,db,ix,sl,0,0,0,0] 5 (by decide) rfl ⟨n1,n3,p8,p10,p11,p14,p15,gate.short41b,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.roof.low,r110,r112,trivial⟩
 ·have nn : 0 ≤ unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
  intro dn tn un inz; apply or_iff_not_imp_left.mpr; intro d0; push Not at d0; refine ⟨?_,?_,?_⟩
  ·linarith only[nn,n0,n1,n3,p8,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.roof.low,cover,r109,r110,r112,d0]
  ·linarith only[nn,n0,n1,p8,p10,p11,p14,p15,fit.high,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.roof.low,cover,r109,r110,r113,d0]
  ·linarith only[nn,n0,n1,n3,p8,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.roof.low,cover,r109,r110,r112,d0]
 ·intro j l g jn jt jm ln lm gn gm target
  have nn : 0 ≤ work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j := le_max_left _ _
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   linarith only[nn,cover,r110,n0,n1,p9,p10,p14,p15,jn,lm,gm,target,d1,d5,gate.short41b,mv.un,mv.floor71,mv.roof.lbs,mv.roof.lk,f954]
  ·exact QCert._qc QCert._qH5 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,0,dt,du,db,ix,sl,cash,back,j,0] 6 (by decide) rfl ⟨n0,n1,p8,p9,p10,p11,p14,p15,gate.short41b,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,cover,r109,r110,r112,jn,trivial⟩
theorem uCeB {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 {cash:ℚ} (cover:cash≤back) 
 (extra75:821298*db+821297*(2*dt+du)≤1*(x 10/2)+821296*uDegree x+(-821293)*yDegree x+(-492088)*qDegree x+749795*(x 4+x 5)+(-999999)*x 6-84004864+1*(yDegree x)+246109*((x 18-x 19)/2+yDegree x/4)+54996*((6*(x 18-x 19)+yDegree x)/8)+13749*cash)
 (r115:176*db+176*(2*dt+du)≤176*uDegree x-175*yDegree x-105*qDegree x+213*(x 4+x 5)-213*x 6+70*(-256)+53*((x 18-x 19)/2+yDegree x/4)+12*((6*(x 18-x 19)+yDegree x)/8)+3*cash)
 (r116:4096≤yDegree x)
 (r117:86*db+76*(2*dt+du)≤10*(x 10/2)+66*uDegree x-76*yDegree x-45*qDegree x+93*(x 4+x 5)-100*x 6+30*(-256)+28*((x 18-x 19)/2+yDegree x/4)+5*((6*(x 18-x 19)+yDegree x)/8))
 (r118:280652*db+247934*(2*dt+du)≤32718*(x 10/2)+215216*uDegree x-247934*yDegree x-147038*qDegree x+32718*(x 4+x 5)-300000*x 6+98026*(-256)+73519*((x 18-x 19)/2+yDegree x/4)+16359*((6*(x 18-x 19)+yDegree x)/8))
 (r119:6502*db+5744*(2*dt+du)≤758*(x 10/2)+4986*uDegree x-5744*yDegree x-3410*qDegree x+5183*(x 4+x 5)-7000*x 6+2274*(-256)+1705*((x 18-x 19)/2+yDegree x/4)+379*((6*(x 18-x 19)+yDegree x)/8))
 (r120:47*db+41*(2*dt+du)≤6*(x 10/2)+35*uDegree x-40*yDegree x-24*qDegree x+52*(x 4+x 5)-80*x 6+16*(-256)+12*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)) : Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at r115 r116 r117 r118 r119 r120 extra75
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
 refine ⟨?_,?_,?_,?_⟩
 ·exact QCert._qc QCert._qH5 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,0,dt,du,db,ix,sl,0,0,0,0] 7 (by decide) rfl ⟨n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.short41b,mv.tn,mv.un,mv.sn,mv.ha,r116,r119,trivial⟩
 ·exact QCert._qc QCert._qH5 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,0,dt,du,db,0,0,0,0,0,0] 8 (by decide) rfl ⟨n1,n3,p8,p9,p10,p11,p14,p15,gate.short41b,mv.dn,mv.tn,mv.un,r116,r119,trivial⟩
 ·have nn : 0 ≤ unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
  intro dn tn un inz; apply or_iff_not_imp_left.mpr; intro d0; push Not at d0; refine ⟨?_,?_,?_⟩
  ·exact QCert._qc QCert._qH5 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,0,dt,du,db,0,0,0,0,0,0] 9 (by decide) rfl ⟨n0,p8,p9,p10,p11,p14,p15,base.short39,mv.dn,mv.tn,mv.un,r116,r118,r120,trivial⟩
  ·linarith only[nn,n0,n1,p8,p9,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,mv.bn,r116,r118,r120]
  ·linarith only[nn,n0,n1,p9,p10,p14,p15,gate.short41b,fit.high,mv.dn,mv.tn,mv.un,cover,r115,r116,d0]
 ·intro j l g jn jt jm ln lm gn gm target
  have nn : 0 ≤ work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j := le_max_left _ _
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   linarith only[cover,extra75,r116,r119,r120,p14,p15,jn,jm,ln,lm,nn,target,d7,gate.crossPlus73,mv.dn,mv.un,mv.sn,mv.ht,mv.ha,mv.hb,mv.roof.low,mv.roof.lk]
  ·exact QCert._qc QCert._qH5 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,0,z,0,dt,du,db,ix,sl,0,back,j,l] 10 (by decide) rfl ⟨r119,p14,p15,odd,jn,ln,lm,gate.cross15,fit.range,mv.dn,mv.tn,mv.un,mv.sn,mv.ht,mv.ha,mv.hb,mv.floor71,mv.roof.low,mv.roof.lk,trivial⟩
end ProximityPrize.SubmissionBinaryLower.T60
end

section
set_option maxHeartbeats 4800000
set_option maxRecDepth 9500
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl ube BetaKernel.Table
theorem uCda {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ} 
 (r0:107*0+87*0≤20*(x 10/2)+67*uDegree x-87*yDegree x-53*qDegree x+103*(x 4+x 5)-103*x 6+36*(-4)+51*(((x 15-2*x 19)))+26*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8))
 (r1:32≤yDegree x)
 (r2:6*0+5*0≤1*(x 10/2)+4*uDegree x-3*yDegree x-3*qDegree x+6*(x 4+x 5)-6*x 6+2*(-4)+2*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8)) : FitsBare69 x z := by
 simp only[qDegree,uDegree,yDegree] at r0 r1 r2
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
 exfalso;exact False.elim (QCert._qc QCert._qH5 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,z,0,0,0,0,0,0,0,0,0,0] 11 (by decide) rfl ⟨r0,r2,n0,n1,p8,p9,p10,p11,p14,p15,base.hz,gate.short63,gate.crossPlus73,trivial⟩)
theorem uCdb {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ} 
 (f1057:5955*0+5243*0≤712*(x 10/2)+4531*uDegree x+(-5237)*yDegree x+(-3066)*qDegree x+713*(x 4+x 5)+(-9999)*x 6-16360+712*((17408+yDegree x)/3)+1535*((x 18-x 19)/2+yDegree x/4)+357*((6*(x 18-x 19)+yDegree x)/8)+0*cash)
 (r3:6*0+5*0≤(x 10/2)+4*uDegree x-3*qDegree x+4*(x 4+x 5)-7*x 6-16*(1)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8))
 (r4:6*0+5*0≤(x 10/2)+4*uDegree x-yDegree x-3*qDegree x+4*(x 4+x 5)-8*x 6-16*(1)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8))
 (r5:6*0+5*0≤(x 10/2)+4*uDegree x-yDegree x-3*qDegree x+4*(x 4+x 5)-7*x 6-16*(1)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8))
 (r6:64≤yDegree x)
 (r7:yDegree x≤18560)
 (r8:17*0+15*0≤2*(x 10/2)+13*uDegree x-9*yDegree x-9*qDegree x+18*(x 4+x 5)-20*x 6+6*(-8)+4*((17408+yDegree x)/3)+5*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8))
 (r9:67*0+59*0≤8*(x 10/2)+51*uDegree x-54*yDegree x-36*qDegree x+75*(x 4+x 5)-71*x 6+24*(-8)+70*((17408+(yDegree x))/3)+18*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8))
 (r10:4518*0+4000*0≤518*(x 10/2)+3482*uDegree x-4000*yDegree x-2329*qDegree x+4000*(x 4+x 5)-4000*x 6+1553*(-8)+1165*((x 18-x 19)/2+yDegree x/4)+259*((6*(x 18-x 19)+yDegree x)/8))
 (r11:245*0+215*0≤30*(x 10/2)+185*uDegree x-194*yDegree x-132*qDegree x+270*(x 4+x 5)-259*x 6+88*(-8)+250*((17408+(yDegree x))/3)+66*((x 18-x 19)/2+yDegree x/4)+15*((6*(x 18-x 19)+yDegree x)/8))
 (r12:154*0+136*0≤18*(x 10/2)+118*uDegree x-135*yDegree x-79*qDegree x+270*(x 4+x 5)-270*x 6+53*(-8)+39*((x 18-x 19)/2+yDegree x/4)+9*((6*(x 18-x 19)+yDegree x)/8)) : FitsBare69 x z := by
 simp only[qDegree,uDegree,yDegree] at r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 f1057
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
 ·exact QCert._qc QCert._qH5 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,0,0,0,0,0,0,0,0,0,0] 12 (by decide) rfl ⟨n0,n3,p8,p9,p10,p11,p15,odd,gate.short41b,r4,r7,trivial⟩
 ·first | (first | linarith only[n0,n1,p8,p9,p10,p11,p15,odd,gate.short41b,r4,r7] | exact QCert._qc QCert._qH5 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,0,0,0,0,0,0,0,0,0,0] 13 (by decide) rfl ⟨r12,n0,n1,p8,p9,p10,p11,p15,r4,r7,gate.short63,trivial⟩) | (rcases gate.crossCubic with hC|hC <;> rcases gate.crossEven75 with hE|hE <;> linarith [n0,n1,p8,p9,p10,p11,p15,odd,gate.short41b,r4,r7,base.hz,base.short39,base.tight42,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73])
 ·exact QCert._qc QCert._qH5 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,z,0,0,0,0,0,0,0,0,0,0] 14 (by decide) rfl ⟨n0,n1,n3,p8,p9,p10,p11,p15,odd,gate.crossFour68,r4,r7,trivial⟩
 ·exact QCert._qc QCert._qH5 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,z,0,0,0,0,0,0,0,0,0,0] 15 (by decide) rfl ⟨base.hz,n0,n1,p8,p9,p10,p11,p15,odd,gate.crossPlus73,r4,r7,trivial⟩
 ·exact QCert._qc QCert._qH5 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,z,0,0,0,0,0,0,0,0,0,0] 16 (by decide) rfl ⟨n0,n1,p8,p9,p10,p11,p15,odd,op3,op1,r4,r7,trivial⟩
 ·exact QCert._qc QCert._qH5 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,z,x 14,0,0,0,0,0,0,0,0,0] 17 (by decide) rfl ⟨base.hz,n0,n3,p8,p9,p10,p11,p14,p15,p17,s,op3,r11,trivial⟩
 ·exact QCert._qc QCert._qH5 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,z,0,0,0,0,0,0,0,0,0,0] 18 (by decide) rfl ⟨n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.crossFour68,r4,r10,trivial⟩
 ·exact QCert._qc QCert._qH5 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,0,0,0,0,0,0,cash,0,0,0] 19 (by decide) rfl ⟨r4,n0,p8,p9,p10,p11,p14,p15,gate.short41b,gate.wr72,f1057,trivial⟩
 ·exact QCert._qc QCert._qH5 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,0,z,x 14,0,0,0,0,0,0,0,0,0] 20 (by decide) rfl ⟨r8,r10,r11,r12,n0,p9,p10,p14,p15,p17,base.short39,gate.cross22,trivial⟩
 ·first | (first | linarith only[n0,p8,p9,p10,p11,p14,p15,p17,s,gate.short41b,r7,r11] | exact QCert._qc QCert._qH5 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,z,x 14,0,0,0,0,0,0,0,0,0] 21 (by decide) rfl ⟨n0,p8,p9,p10,p11,p14,p15,p17,r7,r11,base.hz,base.short39,gate.cross13,trivial⟩) | (rcases gate.crossCubic with hC|hC <;> rcases gate.crossEven75 with hE|hE <;> linarith [n0,p8,p9,p10,p11,p14,p15,p17,s,gate.short41b,r7,r11,base.hz,base.short39,base.tight42,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73])
 ·linarith only[r8,r10,r12,n0,p8,p9,p10,p11,p14,p15,p17,mx1,gate.short41b,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! hd; obtain ⟨d0,d1⟩:=hd; exact False.elim (QCert._qc QCert._qH5 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,0,z,x 14,0,0,0,0,0,0,0,0,0] 22 (by decide) rfl ⟨r10,r11,r12,n0,p9,p10,p14,p15,p17,op3,d1,base.tight42,gate.cross18,trivial⟩)
theorem uCdi {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ} 
 (f1095:5882*0+5182*0≤700*(x 10/2)+4482*uDegree x+(-5174)*yDegree x+(-3011)*qDegree x+701*(x 4+x 5)+(-9999)*x 6-16064+1*(yDegree x)+1507*((x 18-x 19)/2+yDegree x/4)+350*((6*(x 18-x 19)+yDegree x)/8)+0*cash)
 (r13:6*0+5*0≤(x 10/2)+4*uDegree x-yDegree x-3*qDegree x+4*(x 4+x 5)-7*x 6-16*(1)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8))
 (r14:6*0+5*0≤(x 10/2)+4*uDegree x-4*yDegree x-3*qDegree x+4*(x 4+x 5)-8*x 6-16*(1)+3*yDegree x+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8))
 (r15:30*0+30*0≤30*uDegree x-18*yDegree x-18*qDegree x+12*(x 4+x 5)-38*x 6-96*(1)+9*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)+cash)
 (r16:18624≤yDegree x)
 (r17:35*0+31*0≤4*(x 10/2)+27*uDegree x-31*yDegree x-18*qDegree x+37*(x 4+x 5)-41*x 6+12*(-8)+9*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8))
 (r18:4518*0+4000*0≤518*(x 10/2)+3482*uDegree x-4000*yDegree x-2329*qDegree x+4000*(x 4+x 5)-4000*x 6+1553*(-8)+1165*((x 18-x 19)/2+yDegree x/4)+259*((6*(x 18-x 19)+yDegree x)/8))
 (r19:154*0+136*0≤18*(x 10/2)+118*uDegree x-135*yDegree x-79*qDegree x+270*(x 4+x 5)-270*x 6+53*(-8)+39*((x 18-x 19)/2+yDegree x/4)+9*((6*(x 18-x 19)+yDegree x)/8)) : FitsBare69 x z := by
 simp only[qDegree,uDegree,yDegree] at r13 r14 r15 r16 r17 r18 r19 f1095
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
 ·exact QCert._qc QCert._qH5 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,0,0,0,0,0,0,0,0,0,0] 23 (by decide) rfl ⟨n0,n3,p8,p9,p10,p11,p14,p15,gate.wr72,r13,r18,trivial⟩
 ·first | (first | linarith only[n0,n1,p8,p9,p10,p11,p15,odd,gate.wr72,r14,r17] | exact QCert._qc QCert._qH5 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,0,0,0,0,0,0,0,0,0,0] 24 (by decide) rfl ⟨r19,n0,n1,p8,p9,p10,p11,p15,r14,r17,gate.short63,trivial⟩) | (rcases gate.crossCubic with hC|hC <;> rcases gate.crossEven75 with hE|hE <;> linarith [n0,n1,p8,p9,p10,p11,p15,odd,gate.wr72,r14,r17,base.hz,base.short39,base.tight42,gate.short41b,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73])
 ·exact QCert._qc QCert._qH5 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,z,0,0,0,0,0,0,0,0,0,0] 25 (by decide) rfl ⟨r18,r19,n0,p8,p9,p10,p11,p14,p15,odd,gate.crossEven73,gate.crossPlus73,trivial⟩
 ·exact QCert._qc QCert._qH5 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,0,0,0,0,0,0,0,0,0,0] 26 (by decide) rfl ⟨n0,n1,p8,p9,p10,p11,p15,odd,gate.short63,r14,r17,trivial⟩
 ·exact QCert._qc QCert._qH5 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,z,0,0,0,0,0,0,0,0,0,0] 27 (by decide) rfl ⟨r16,r17,r19,n0,p8,p9,p10,p11,p14,p15,gate.wr72,gate.crossPlus73,trivial⟩
 ·exact QCert._qc QCert._qH5 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,z,0,0,0,0,0,0,0,0,0,0] 28 (by decide) rfl ⟨n0,n1,n3,p8,p9,p10,p11,p15,odd,gate.crossEven73,r13,r17,trivial⟩
 ·exact QCert._qc QCert._qH5 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,z,x 14,0,0,0,0,0,0,0,0,0] 29 (by decide) rfl ⟨n0,n1,p8,p9,p10,p11,p14,p15,p17,s,gate.crossFour68,r16,r18,trivial⟩
 ·exact QCert._qc QCert._qH5 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,0,0,0,0,0,0,cash,0,0,0] 30 (by decide) rfl ⟨r16,r19,n0,p8,p9,p10,p11,p14,p15,gate.wr72,f1095,trivial⟩
 ·exact QCert._qc QCert._qH5 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,0,z,x 14,0,0,0,0,0,0,0,0,0] 31 (by decide) rfl ⟨r16,r18,r19,n0,p9,p10,p14,p15,p17,base.tight42,gate.short63,gate.cross18,trivial⟩
 ·exact QCert._qc QCert._qH6 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,0,0,x 14,0,0,0,0,0,0,0,0,0] 0 (by decide) rfl ⟨r16,r18,r19,n0,n3,p9,p10,p14,p15,p17,gate.short41b,trivial⟩
 ·linarith only[r16,r17,r19,n0,p8,p9,p10,p11,p14,p15,p17,mx1,gate.wr72,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! hd; obtain ⟨d0,d1⟩:=hd; exact False.elim (QCert._qc QCert._qH6 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,0,z,x 14,0,0,0,0,0,0,0,0,0] 1 (by decide) rfl ⟨r16,r18,r19,n0,p9,p10,p14,p15,p17,d1,gate.short41b,gate.cross22,gate.crossPlus73,trivial⟩)
theorem uCdj {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ} 
 (extra75:6096*0+5369*0≤727*(x 10/2)+4642*uDegree x+(-5362)*yDegree x+(-3264)*qDegree x+6856*(x 4+x 5)+(-6488)*x 6-34832+10001*((40+11*yDegree x)/20)+1633*((x 18-x 19)/2+yDegree x/4)+364*((6*(x 18-x 19)+yDegree x)/8)+0*cash)
 (r20:128≤yDegree x)
 (r21:yDegree x≤2560)
 (r22:17*0+15*0≤2*(x 10/2)+13*uDegree x+3*yDegree x-9*qDegree x+18*(x 4+x 5)-19*x 6+6*(-16)+5*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8))
 (r23:6697*0+5899*0≤798*(x 10/2)+5101*uDegree x-5899*yDegree x-3591*qDegree x+6665*(x 4+x 5)-7143*x 6+2394*(-16)+11000*((yDegree x))+1796*((x 18-x 19)/2+yDegree x/4)+399*((6*(x 18-x 19)+yDegree x)/8))
 (r24:8559*0+7520*0≤1039*(x 10/2)+6481*uDegree x-7519*yDegree x-4577*qDegree x+1039*(x 4+x 5)-9560*x 6+3052*(-16)+14000*((yDegree x))+2288*((x 18-x 19)/2+yDegree x/4)+520*((6*(x 18-x 19)+yDegree x)/8)) : FitsBare69 x z := by
 simp only[qDegree,uDegree,yDegree] at r20 r21 r22 r23 r24 extra75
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
 exfalso;exact False.elim (QCert._qc QCert._qH6 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,z,0,0,0,0,0,0,cash,0,0,0] 2 (by decide) rfl ⟨extra75,r21,r24,n0,p8,p9,p10,p11,p14,p15,base.hz,gate.crossFour73,gate.crossPlus73,trivial⟩)
theorem uCd4 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 {cash:ℚ} (cover:cash≤back) 
 (r0:107*db+87*(2*dt+du)≤20*(x 10/2)+67*uDegree x-87*yDegree x-53*qDegree x+103*(x 4+x 5)-103*x 6+36*(-4)+51*(((x 15-2*x 19)))+26*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8))
 (r1:32≤yDegree x)
 (r2:6*db+5*(2*dt+du)≤1*(x 10/2)+4*uDegree x-3*yDegree x-3*qDegree x+6*(x 4+x 5)-6*x 6+2*(-4)+2*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8)) : Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at r0 r1 r2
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
 exfalso;first | (first | linarith only[n0,n1,p8,p9,p10,p11,p14,p15,base.short39,fit.high,mv.dn,mv.tn,mv.un,r0,r2] | exact False.elim (QCert._qc QCert._qH6 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,0,z,0,dt,du,db,ix,sl,0,0,0,0] 3 (by decide) rfl ⟨n0,n1,p14,p15,fit.high,mv.dn,mv.tn,mv.un,r0,r2,base.hz,gate.crossPlus73,mv.sn,mv.ha,mv.hb,mv.roof.low,mv.roof.lk,trivial⟩)) | (rcases gate.crossCubic with hC|hC <;> rcases gate.crossEven75 with hE|hE <;> linarith [n0,n1,p8,p9,p10,p11,p14,p15,base.short39,fit.high,mv.dn,mv.tn,mv.un,r0,r2,base.hz,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,fit.low,fit.den,fit.area,fit.size,fit.gap,fit.width,fit.range,fit.spread,fit.volume,mv.sn,mv.si,mv.ht,mv.ha,mv.hb,mv.hm,mv.bn,mv.floor71,mv.roof.ldeg,mv.roof.low,mv.roof.lk,mv.roof.ldet,mv.roof.lphi,mv.roof.lq,mv.tail.1,mv.tail.2])
theorem uCd5 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 {cash:ℚ} (cover:cash≤back) 
 (extra75:5004*db+5003*(2*dt+du)≤1*(x 10/2)+5002*uDegree x+(-4999)*yDegree x+(-3073)*qDegree x+4754*(x 4+x 5)+(-9999)*x 6-16392+4753*((17408+yDegree x)/3)+1538*((x 18-x 19)/2+yDegree x/4)+415*((6*(x 18-x 19)+yDegree x)/8)+105*cash)
 (r3:6*db+5*(2*dt+du)≤(x 10/2)+4*uDegree x-3*qDegree x+4*(x 4+x 5)-7*x 6-16*(1)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8))
 (r4:6*db+5*(2*dt+du)≤(x 10/2)+4*uDegree x-yDegree x-3*qDegree x+4*(x 4+x 5)-8*x 6-16*(1)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8))
 (r5:6*db+5*(2*dt+du)≤(x 10/2)+4*uDegree x-yDegree x-3*qDegree x+4*(x 4+x 5)-7*x 6-16*(1)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8))
 (r6:64≤yDegree x)
 (r7:yDegree x≤18560)
 (r8:17*db+15*(2*dt+du)≤2*(x 10/2)+13*uDegree x-9*yDegree x-9*qDegree x+18*(x 4+x 5)-20*x 6+6*(-8)+4*((17408+yDegree x)/3)+5*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8))
 (r9:67*db+59*(2*dt+du)≤8*(x 10/2)+51*uDegree x-54*yDegree x-36*qDegree x+75*(x 4+x 5)-71*x 6+24*(-8)+70*((17408+(yDegree x))/3)+18*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8))
 (r10:4518*db+4000*(2*dt+du)≤518*(x 10/2)+3482*uDegree x-4000*yDegree x-2329*qDegree x+4000*(x 4+x 5)-4000*x 6+1553*(-8)+1165*((x 18-x 19)/2+yDegree x/4)+259*((6*(x 18-x 19)+yDegree x)/8))
 (r11:245*db+215*(2*dt+du)≤30*(x 10/2)+185*uDegree x-194*yDegree x-132*qDegree x+270*(x 4+x 5)-259*x 6+88*(-8)+250*((17408+(yDegree x))/3)+66*((x 18-x 19)/2+yDegree x/4)+15*((6*(x 18-x 19)+yDegree x)/8))
 (r12:154*db+136*(2*dt+du)≤18*(x 10/2)+118*uDegree x-135*yDegree x-79*qDegree x+270*(x 4+x 5)-270*x 6+53*(-8)+39*((x 18-x 19)/2+yDegree x/4)+9*((6*(x 18-x 19)+yDegree x)/8)) : Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 extra75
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
 refine ⟨?_,?_,?_,?_⟩
 ·exact QCert._qc QCert._qH6 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,x 14,dt,du,db,ix,sl,0,0,0,0] 4 (by decide) rfl ⟨n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,s,gate.short41b,mv.tn,mv.un,mv.sn,mv.ha,r11,trivial⟩
 ·exact QCert._qc QCert._qH6 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,z,x 14,dt,du,db,ix,sl,0,0,0,0] 5 (by decide) rfl ⟨base.hz,n1,p8,p10,p11,p14,p15,s,gate.cross15,fit.high,fit.volume,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.roof.low,r11,trivial⟩
 ·have nn : 0 ≤ unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
  intro dn tn un inz; apply or_iff_not_imp_left.mpr; intro d0; push Not at d0; refine ⟨?_,?_,?_⟩
  ·linarith only[nn,n0,n1,p8,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.bn,mv.roof.low,r4,r11,r12,d0]
  ·linarith only[nn,n0,n1,n3,p8,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.bn,mv.roof.low,r7,r8]
  ·linarith only[nn,n0,n1,p8,p10,p11,p14,p15,fit.high,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.bn,mv.roof.low,r7,r11,d0]
 ·intro j l g jn jt jm ln lm gn gm target
  have nn : 0 ≤ work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j := le_max_left _ _
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   linarith only[cover,extra75,r11,n3,p14,p15,odd,jn,ln,lm,gm,nn,target,d1,d5,gate.crossFour68,mv.un,mv.sn,mv.ht,mv.ha,mv.hb,mv.roof.low,mv.roof.lk]
  ·linarith only[r11,n3,p14,p15,s,ln,lm,gn,nn,target,fit.range,fit.volume,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.bn,mv.roof.low,mv.roof.lk]
theorem uCeC {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 {cash:ℚ} (cover:cash≤back) 
 (extra75:891848*db+891847*(2*dt+du)≤1*(x 10/2)+891846*uDegree x+(-891843)*yDegree x+(-525550)*qDegree x+833787*(x 4+x 5)+(-999999)*x 6-2802936+1*(yDegree x)+262776*((x 18-x 19)/2+yDegree x/4)+70961*((6*(x 18-x 19)+yDegree x)/8)+17740*cash)
 (r13:6*db+5*(2*dt+du)≤(x 10/2)+4*uDegree x-yDegree x-3*qDegree x+4*(x 4+x 5)-7*x 6-16*(1)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8))
 (r14:6*db+5*(2*dt+du)≤(x 10/2)+4*uDegree x-4*yDegree x-3*qDegree x+4*(x 4+x 5)-8*x 6-16*(1)+3*yDegree x+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8))
 (r15:30*db+30*(2*dt+du)≤30*uDegree x-18*yDegree x-18*qDegree x+12*(x 4+x 5)-38*x 6-96*(1)+9*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)+cash)
 (r16:18624≤yDegree x)
 (r17:35*db+31*(2*dt+du)≤4*(x 10/2)+27*uDegree x-31*yDegree x-18*qDegree x+37*(x 4+x 5)-41*x 6+12*(-8)+9*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8))
 (r18:4518*db+4000*(2*dt+du)≤518*(x 10/2)+3482*uDegree x-4000*yDegree x-2329*qDegree x+4000*(x 4+x 5)-4000*x 6+1553*(-8)+1165*((x 18-x 19)/2+yDegree x/4)+259*((6*(x 18-x 19)+yDegree x)/8))
 (r19:154*db+136*(2*dt+du)≤18*(x 10/2)+118*uDegree x-135*yDegree x-79*qDegree x+270*(x 4+x 5)-270*x 6+53*(-8)+39*((x 18-x 19)/2+yDegree x/4)+9*((6*(x 18-x 19)+yDegree x)/8)) : Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at r13 r14 r15 r16 r17 r18 r19 extra75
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
 refine ⟨?_,?_,?_,?_⟩
 ·exact QCert._qc QCert._qH6 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,0,dt,du,db,ix,sl,0,0,0,0] 6 (by decide) rfl ⟨n0,n1,p8,p9,p10,p11,p14,p15,gate.short41b,fit.high,mv.tn,mv.un,mv.sn,mv.ha,r16,r18,trivial⟩
 ·exact QCert._qc QCert._qH6 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,x 12,0,0,dt,du,db,0,0,0,0,0,0] 7 (by decide) rfl ⟨n1,p8,p9,p10,p11,p14,p15,gate.short41b,fit.area,mv.dn,mv.tn,mv.un,r16,r18,trivial⟩
 ·have nn : 0 ≤ unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
  intro dn tn un inz; apply or_iff_not_imp_left.mpr; intro d0; push Not at d0; refine ⟨?_,?_,?_⟩
  ·linarith only[nn,n0,n1,p8,p9,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,cover,r14,r15,r17,d0]
  ·linarith only[nn,n0,n3,p8,p9,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,mv.bn,cover,r15,r16,r19,d0]
  ·linarith only[nn,n0,n1,n3,p8,p9,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,cover,r13,r15,r17]
 ·intro j l g jn jt jm ln lm gn gm target
  have nn : 0 ≤ work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j := le_max_left _ _
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   linarith only[cover,extra75,r16,r19,p14,p15,jn,ln,lm,gm,nn,target,d1,d2,d3,gate.crossFour73,mv.un,mv.sn,mv.ht,mv.ha,mv.hb,mv.roof.low,mv.roof.lk]
  ·exact QCert._qc QCert._qH6 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,0,z,0,dt,du,db,ix,sl,0,back,j,l] 8 (by decide) rfl ⟨r16,r18,p14,p15,jn,ln,lm,fit.size,fit.range,mv.dn,mv.tn,mv.un,mv.sn,mv.ht,mv.ha,mv.hb,mv.bn,mv.roof.low,mv.roof.lk,trivial⟩
theorem uCeD {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 {cash:ℚ} (cover:cash≤back) 
 (extra75:6096*db+5369*(2*dt+du)≤727*(x 10/2)+4642*uDegree x+(-5362)*yDegree x+(-3264)*qDegree x+6856*(x 4+x 5)+(-6488)*x 6-34832+10001*((40+11*yDegree x)/20)+1633*((x 18-x 19)/2+yDegree x/4)+364*((6*(x 18-x 19)+yDegree x)/8)+0*cash)
 (r20:128≤yDegree x)
 (r21:yDegree x≤2560)
 (r22:17*db+15*(2*dt+du)≤2*(x 10/2)+13*uDegree x+3*yDegree x-9*qDegree x+18*(x 4+x 5)-19*x 6+6*(-16)+5*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8))
 (r23:6697*db+5899*(2*dt+du)≤798*(x 10/2)+5101*uDegree x-5899*yDegree x-3591*qDegree x+6665*(x 4+x 5)-7143*x 6+2394*(-16)+11000*((yDegree x))+1796*((x 18-x 19)/2+yDegree x/4)+399*((6*(x 18-x 19)+yDegree x)/8))
 (r24:8559*db+7520*(2*dt+du)≤1039*(x 10/2)+6481*uDegree x-7519*yDegree x-4577*qDegree x+1039*(x 4+x 5)-9560*x 6+3052*(-16)+14000*((yDegree x))+2288*((x 18-x 19)/2+yDegree x/4)+520*((6*(x 18-x 19)+yDegree x)/8)) : Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at r20 r21 r22 r23 r24 extra75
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
 exfalso;exact False.elim (QCert._qc QCert._qH6 [x 17,x 15,x 6,x 5,x 8,x 4,x 1,x 18,x 19,x 9,x 10,0,z,0,dt,du,db,ix,sl,cash,0,0,0] 9 (by decide) rfl ⟨extra75,r21,r24,n0,p14,p15,gate.crossFour68,gate.crossPlus73,mv.dn,mv.tn,mv.un,mv.sn,mv.ht,mv.ha,mv.hb,mv.roof.low,mv.roof.lk,trivial⟩)
end ProximityPrize.SubmissionBinaryLower.T60
end
