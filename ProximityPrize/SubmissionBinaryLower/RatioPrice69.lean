import ProximityPrize.SubmissionBinaryLower.RatioBill69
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
@[reducible] private def _qRa:QR×Nat:=((.le (.k 0) _qv1),1)
@[reducible] private def _qRb:QR×Nat:=((.le (.k 0) _qv11),1)
@[reducible] private def _qRc:QR×Nat:=((.le _qv5 _qv3),1)
@[reducible] private def _qRd:QR×Nat:=((.le (.a _qv12 (.k 2)) _qv3),1)
@[reducible] private def _qRe:QR×Nat:=((.le (.a (.a _qv4 _qv11) (.k 5)) (.m 2 _qv3)),1)
@[reducible] private def _qRf:QR×Nat:=((.le _qv8 _qv6),1)
@[reducible] private def _qRg:QR×Nat:=((.le (.a (.a (.m 2 _qv9) _qv10) (.k 1)) (.a _qv5 _qv12)),1)
@[reducible] private def _qRh:QR×Nat:=((.le (.a (.a (.a _qv5 (.s _qv10 (.m 2 _qv8))) (.m 4 (.s (.a _qv4 _qv0) (.a (.k 524288) (.d (.s _qv6 _qv8) 2))))) (.k 2097176)) (.m 9 _qv3)),2)
@[reducible] private def _qRi:QR×Nat:=((.le (.a (.m 1000 _qv3) (.m 1278 (.a (.m 2 _qv1) _qv7))) (.a (.k 316745000) (.m 1210 _qv2))),1)
@[reducible] private def _qRj:QR×Nat:=((.le (.k 0) (.s (.s (.a (.s (.s (.s (.a (.m 1828 (.d _qv4 2)) (.m 1172 (.s (.a _qv9 _qv10) _qv8))) (.m 455 (.s _qv10 (.m 2 _qv8)))) (.m 514 (.s (.a (.k 524288) (.d (.s _qv6 _qv8) 2)) _qv0))) (.m 1272 (.a (.k 524288) (.d (.s _qv6 _qv8) 2)))) (.m 6000 (.a _qv1 _qv7))) (.m 2179 _qv7)) (.m 6000 _qv2))),2)
@[reducible] private def _qRk:QR×Nat:=((.le (.a (.m 721 (.k 0)) (.m 373 (.k 0))) (.s (.s (.a (.s (.s (.s (.a (.m 443 (.d _qv4 2)) (.m 294 (.s (.a _qv9 _qv10) _qv8))) (.m 115 (.s _qv10 (.m 2 _qv8)))) (.m 128 (.s (.a (.k 524288) (.d (.s _qv6 _qv8) 2)) _qv0))) (.m 311 (.a (.k 524288) (.d (.s _qv6 _qv8) 2)))) (.m 900 (.a _qv1 _qv7))) (.m 328 _qv7)) (.m 891 _qv2))),2)
@[reducible] private def _qRl:QR×Nat:=((.le (.k 0) _qv7),1)
@[reducible] private def _qRm:QR×Nat:=((.le (.s (.s (.m 4 _qv2) (.m 2 _qv7)) (.m 3 _qv1)) (.s (.a _qv4 _qv0) (.a (.k 524288) (.d (.s _qv6 _qv8) 2)))),2)
@[reducible] private def _qRn:QR×Nat:=((.le (.k 0) (.s (.s (.a (.s (.s (.s (.a (.m 1729 (.d _qv4 2)) (.m 1271 (.s (.a _qv9 _qv10) _qv8))) (.m 1226 (.s _qv10 (.m 2 _qv8)))) (.m 813 (.s (.a (.k 524288) (.d (.s _qv6 _qv8) 2)) _qv0))) (.m 887 (.a (.k 524288) (.d (.s _qv6 _qv8) 2)))) (.m 6000 (.a _qv1 _qv7))) (.m 2073 _qv7)) (.m 6000 _qv2))),2)
@[reducible] private def _qRo:QR×Nat:=((.le (.k 0) _qv2),1)
@[reducible] private def _qRp:QR×Nat:=((.le (.k 0) _qv15),1)
@[reducible] private def _qRq:QR×Nat:=((.le (.k 0) _qv16),1)
@[reducible] private def _qRr:QR×Nat:=((.le (.a (.m 2 _qv6) (.k 1)) _qv10),1)
@[reducible] private def _qRs:QR×Nat:=((.le (.a (.m 1000 _qv3) (.m 1275 (.a (.m 2 _qv1) _qv7))) (.a (.k 316847000) (.m 1200 _qv2))),1)
@[reducible] private def _qRt:QR×Nat:=((.le (.k 0) _qv14),1)
@[reducible] private def _qRu:QR×Nat:=((.lt (.s (.s (.a (.a (.m 1000000 _qv3) (.m 2308008 _qv1)) (.m 1153875 _qv7)) (.m 1087569 _qv2)) (.m 89769 _qv13)) (.k 288774609891)),1)
@[reducible] private def _qRv:QR×Nat:=((.lt (.s (.s (.a (.a (.m 1000000 _qv3) (.m 2409906 _qv1)) (.m 1204858 _qv7)) (.m 1123419 _qv2)) (.m 78860 _qv13)) (.k 293082000000)),1)
@[reducible] private def _qRw:QR×Nat:=((.le (.a (.m 721 _qv15) (.m 373 (.a (.m 2 _qv14) _qv16))) (.s (.s (.a (.s (.s (.s (.a (.m 443 (.d _qv4 2)) (.m 294 (.s (.a _qv9 _qv10) _qv8))) (.m 115 (.s _qv10 (.m 2 _qv8)))) (.m 128 (.s (.a (.k 524288) (.d (.s _qv6 _qv8) 2)) _qv0))) (.m 311 (.a (.k 524288) (.d (.s _qv6 _qv8) 2)))) (.m 900 (.a _qv1 _qv7))) (.m 328 _qv7)) (.m 891 _qv2))),2)
@[reducible] private def _qRx:QR×Nat:=((.le (.k 0) (.s (.a (.s (.s (.s (.a (.m 24 (.d _qv4 2)) (.m 18 (.s (.a _qv9 _qv10) _qv8))) (.m 8 (.s _qv10 (.m 2 _qv8)))) (.m 3 (.s (.a (.k 524288) (.d (.s _qv6 _qv8) 2)) _qv0))) (.m 23 (.a (.k 524288) (.d (.s _qv6 _qv8) 2)))) (.m 72 (.a _qv1 _qv7))) (.m 36 _qv2))),2)
@[reducible] private def _qRy:QR×Nat:=((.le (.k 0) (.a (.a (.s (.s (.a (.s (.s (.s (.a (.m 7 (.d _qv4 2)) (.m 7 (.s (.a _qv9 _qv10) _qv8))) (.m 6 (.s _qv10 (.m 2 _qv8)))) (.m 3 (.s (.a (.k 524288) (.d (.s _qv6 _qv8) 2)) _qv0))) (.m 7 (.a (.k 524288) (.d (.s _qv6 _qv8) 2)))) (.m 48 (.a _qv1 _qv7))) (.m 8 _qv7)) (.m 20 _qv2)) (.m 3 _qv12)) (.m 35 (.d (.s _qv6 _qv8) 2)))),2)
@[reducible] private def _qRz:QR×Nat:=((.le _qv13 _qv5),1)
@[reducible] private def _qL0:List QItem:=[⟨[_qRa,_qRl,_qRo,_qRb,_qRc,_qRd,_qRe,_qRf,_qRg,_qRh,_qRm,_qRi,((.le (.s (.a (.m 106 (.k 0)) (.m 62 (.k 0))) (.m 49 (.k 0))) (.s (.a (.s (.s (.s (.a (.m 38 (.d _qv4 2)) (.m 24 (.s (.a _qv9 _qv10) _qv8))) (.m 10 (.s _qv10 (.m 2 _qv8)))) (.m 6 (.s (.a (.k 524288) (.d (.s _qv6 _qv8) 2)) _qv0))) (.m 32 (.a (.k 524288) (.d (.s _qv6 _qv8) 2)))) (.m 75 (.a _qv1 _qv7))) (.m 75 _qv2))),2)],(.fls (.b 0 43848 1 2674 2 1570 3 6500 (.b 4 5000 5 6000 6 6500 7 8000 (.b 8 6000 9 500 10 500 11 33 (.a 12 250 .z)))))⟩,⟨[_qRk,_qRn,_qRj,_qRx,_qRa,_qRb,_qRc,_qRd,_qRe,_qRf,_qRg,_qRh,_qRi],(.fls (.b 0 27594220980 1 186319606 2 3314534058 3 558419408470 (.b 4 105454177603440 5 17882486841538 6 18754463027612 7 22285696455782 (.b 8 17882486841538 9 25806801931888 10 22285696455782 11 1765616714085 (.a 12 108586234020 .z)))))⟩,⟨[((.le (.s (.a (.m 27 (.k 0)) (.m 16 (.k 0))) (.m 32 (.k 0))) (.a (.s (.a (.s (.s (.s (.a (.m 9 (.d _qv4 2)) (.m 7 (.s (.a _qv9 _qv10) _qv8))) (.m 2 (.s _qv10 (.m 2 _qv8)))) (.m 2 (.s (.a (.k 524288) (.d (.s _qv6 _qv8) 2)) _qv0))) (.m 9 (.a (.k 524288) (.d (.s _qv6 _qv8) 2)))) (.m 17 (.a _qv1 _qv7))) (.m 22 _qv2)) (.m 2 _qv12))),2),_qRa,_qRl,_qRo,_qRb,_qRc,_qRd,_qRe,_qRf,_qRg,_qRh,_qRi,_qRy],(.fls (.b 0 3250 1 179456 2 2478 3 290 (.b 4 17250 5 25000 6 48750 7 17250 (.b 8 1250 9 29750 10 2375 11 151 (.a 12 1000 .z)))))⟩,⟨[_qRa,_qRb,_qRc,_qRd,_qRe,_qRf,_qRg,_qRh,_qRr,_qRm,_qRi,_qRk],(.le (.a _qv1 _qv7) (.k 19610) 1 2339392 (.b 0 3884552 1 590920 2 726030 3 929040 (.b 4 590920 5 984300 6 929040 7 101505 (.b 8 770 9 1540 10 4664 11 3160 .z))))⟩,⟨[_qRz,_qRa,_qRb,_qRc,_qRd,_qRe,_qRf,_qRg,_qRh,_qRm,_qRs,_qRu,_qRj],(.le _qv2 (.k 21750) 1 32316600600 (.b 0 1705611000 1 22041012600 2 5335620000 3 7774878750 (.b 4 7816683300 5 5335620000 6 8483635800 7 7816683300 (.b 8 873707775 9 66695250 10 22989542 11 19000 (.a 12 6669525 .z)))))⟩,⟨[_qRa,_qRl,_qRo,_qRb,_qRc,_qRd,_qRe,_qRf,_qRg,_qRh,_qRv,_qRk],(.le (.k 195350) _qv13 1 58119820 (.b 0 876100722 1 315980346 2 63040197 3 93500000 (.b 4 115000000 5 147000000 6 93500000 7 155500000 (.b 8 147000000 9 16000000 10 737 11 500000 .z))))⟩,⟨[_qRa,_qRb,_qRc,_qRd,_qRe,_qRf,_qRg,_qRh,_qRi,_qRk,_qRn,_qRj],(.le (.a (.a _qv1 _qv7) _qv2) (.k 24100) 1 50765400770 (.b 0 119332837858 1 21326033188 2 25517004392 3 32648563176 (.b 4 21326033188 5 34865815412 6 32648563176 7 3565779392 (.b 8 165001663 9 68255500 10 33696 11 10698480 .z))))⟩,⟨[_qRa,_qRl,_qRb,_qRc,_qRd,_qRe,_qRf,_qRg,_qRh,((.lt (.d (.s (.s (.a (.a (.m 1000000 _qv3) (.m 2436490 _qv1)) (.m 1218181 _qv7)) (.m 1087331 _qv2)) (.m 67688 _qv13)) 1000000) (.k 298123)),1000000),_qRk,_qRn,_qRj],(.le (.a (.m 4 _qv3) (.m 5 (.a _qv1 _qv7))) (.a (.k 1048577) _qv13) 1 150824161488000 (.b 0 2239343020824000 1 410766177407938 2 209683954450674 3 251485394874166 (.b 4 321744460413998 5 209683954450674 6 343312855847626 7 321744460413998 (.b 8 35129532769916 9 2228226000 10 709296315000 11 303205958 (.a 12 96267891665 .z)))))⟩,⟨[_qRa,_qRl,_qRb,_qRc,_qRd,_qRe,_qRf,_qRg,_qRh,_qRr,_qRm,_qRv,_qRk],(.le (.a _qv3 (.a _qv1 _qv7)) (.a (.k 106850) _qv13) 1 66873280 (.b 0 1019911016 1 346246224 2 97765096 3 118932374 (.b 4 153705552 5 97765096 6 165220220 7 153705552 (.b 8 17386589 9 1313466 10 2626932 11 848 (.a 12 522808 .z)))))⟩,⟨[_qRa,_qRb,_qRc,_qRd,_qRe,_qRf,_qRg,_qRh,_qRi,_qRk,_qRn,_qRj],(.le (.a _qv3 (.m 3 (.a _qv1 _qv7))) (.k 348200) 1 558419408470 (.b 0 2776905889434 1 356221558979 2 428636748126 3 548324885758 (.b 4 356221558979 5 584419049631 6 548324885758 7 59844068816 (.b 8 3325017399 9 1294961345 10 448888 11 142521940 .z))))⟩,⟨[_qRa,_qRb,_qRc,_qRd,_qRe,_qRf,_qRg,_qRh,_qRr,_qRm,_qRi,_qRk],(.le (.a _qv1 _qv7) (.k 19610) 1 2339392 (.b 0 3884552 1 590920 2 726030 3 929040 (.b 4 590920 5 984300 6 929040 7 101505 (.b 8 770 9 1540 10 4664 11 3160 .z))))⟩,⟨[_qRz,_qRa,_qRb,_qRc,_qRd,_qRe,_qRf,_qRg,_qRh,_qRm,_qRs,_qRu,_qRj],(.le _qv2 (.k 21750) 1 32316600600 (.b 0 1705611000 1 22041012600 2 5335620000 3 7774878750 (.b 4 7816683300 5 5335620000 6 8483635800 7 7816683300 (.b 8 873707775 9 66695250 10 22989542 11 19000 (.a 12 6669525 .z)))))⟩,⟨[_qRa,_qRl,_qRo,_qRb,_qRc,_qRd,_qRe,_qRf,_qRg,_qRh,_qRv,_qRk],(.le (.k 195350) _qv13 1 58119820 (.b 0 876100722 1 315980346 2 63040197 3 93500000 (.b 4 115000000 5 147000000 6 93500000 7 155500000 (.b 8 147000000 9 16000000 10 737 11 500000 .z))))⟩,⟨[_qRa,_qRb,_qRc,_qRd,_qRe,_qRf,_qRg,_qRh,_qRm,_qRs,_qRk,_qRj],(.le (.a (.a _qv1 _qv7) _qv2) (.k 24100) 1 1776480200 (.b 0 4143844000 1 738875500 2 882073250 3 1130690900 (.b 4 738875500 5 1207708900 6 1130690900 7 124308825 (.b 8 3610750 9 5728074 10 2406500 11 361075 .z))))⟩,⟨[_qRa,_qRl,_qRb,_qRc,_qRd,_qRe,_qRf,_qRg,_qRh,_qRm,_qRu,_qRk,_qRj],(.le (.a (.m 4 _qv3) (.m 5 (.a _qv1 _qv7))) (.a (.k 1048577) _qv13) 1 316105375080 (.b 0 2711077879020 1 40916128022 2 294097177660 3 344678506190 (.b 4 442613219388 5 294097177660 6 475635010148 7 442613219388 (.b 8 48967356599 9 2304750690 10 3521320 11 586722580 (.a 12 230475069 .z)))))⟩,⟨[_qRa,_qRb,_qRc,_qRd,_qRe,_qRf,_qRg,_qRh,_qRm,_qRs,_qRk,_qRj],(.le (.a _qv3 (.m 3 (.a _qv1 _qv7))) (.k 348200) 1 1776480200 (.b 0 8777808000 1 1121069400 2 1347066750 3 1725677700 (.b 4 1121069400 5 1839315600 6 1725677700 7 189305475 (.b 8 4298250 9 10498862 10 4156200 11 429825 .z))))⟩,⟨[_qRa,_qRl,_qRb,_qRc,_qRd,_qRe,_qRf,_qRg,_qRh,_qRr,_qRi,_qRn,((.le (.s (.a (.m 404 (.k 0)) (.m 316 (.k 0))) (.m 632 (.k 0))) (.a (.s (.a (.s (.a (.m 157 (.d _qv4 2)) (.m 159 (.s (.a _qv9 _qv10) _qv8))) (.m 2 (.s _qv10 (.m 2 _qv8)))) (.m 69 (.s (.a (.k 524288) (.d (.s _qv6 _qv8) 2)) _qv0))) (.m 298 (.a (.k 524288) (.d (.s _qv6 _qv8) 2)))) (.m 88 (.a _qv1 _qv7)))),2)],(.fls (.b 0 5932800 1 1805064 2 934852 3 998918 (.b 4 1092164 5 934852 6 1723008 7 1092164 (.b 8 46623 9 199850 10 4800 11 484 (.a 12 3000 .z)))))⟩,⟨[_qRa,_qRl,_qRo,_qRb,_qRc,_qRd,_qRe,_qRf,_qRg,_qRh,_qRm,_qRi,_qRp,_qRt,_qRq,((.le (.s (.a (.m 106 _qv15) (.m 62 (.a (.m 2 _qv14) _qv16))) (.m 49 _qv14)) (.s (.a (.s (.s (.s (.a (.m 38 (.d _qv4 2)) (.m 24 (.s (.a _qv9 _qv10) _qv8))) (.m 10 (.s _qv10 (.m 2 _qv8)))) (.m 6 (.s (.a (.k 524288) (.d (.s _qv6 _qv8) 2)) _qv0))) (.m 32 (.a (.k 524288) (.d (.s _qv6 _qv8) 2)))) (.m 75 (.a _qv1 _qv7))) (.m 75 _qv2))),2)],(.fls (.b 0 43848 1 2674 2 1570 3 6500 (.b 4 5000 5 6000 6 6500 7 8000 (.b 8 6000 9 500 10 500 11 33 (.b 12 53000 13 37500 14 31000 15 250 .z)))))⟩,⟨[_qRa,_qRb,_qRc,_qRd,_qRe,_qRf,_qRg,_qRh,_qRi,_qRp,_qRt,_qRq,_qRw,_qRn,_qRj,_qRx],(.fls (.b 0 105454177603440 1 17882486841538 2 18754463027612 3 22285696455782 (.b 4 17882486841538 5 25806801931888 6 22285696455782 7 1765616714085 (.b 8 108586234020 9 39790866653160 10 41170577702160 11 20585288851080 (.b 12 27594220980 13 186319606 14 3314534058 15 558419408470 .z)))))⟩,⟨[((.le (.s (.a (.m 27 _qv15) (.m 16 (.a (.m 2 _qv14) _qv16))) (.m 32 _qv14)) (.a (.s (.a (.s (.s (.s (.a (.m 9 (.d _qv4 2)) (.m 7 (.s (.a _qv9 _qv10) _qv8))) (.m 2 (.s _qv10 (.m 2 _qv8)))) (.m 2 (.s (.a (.k 524288) (.d (.s _qv6 _qv8) 2)) _qv0))) (.m 9 (.a (.k 524288) (.d (.s _qv6 _qv8) 2)))) (.m 17 (.a _qv1 _qv7))) (.m 22 _qv2)) (.m 2 _qv12))),2),_qRa,_qRl,_qRo,_qRb,_qRc,_qRd,_qRe,_qRf,_qRg,_qRh,_qRi,_qRp,_qRq,_qRy],(.fls (.b 0 3250 1 179456 2 2478 3 290 (.b 4 17250 5 25000 6 48750 7 17250 (.b 8 1250 9 29750 10 2375 11 151 (.a 12 175500 (.a 13 104000 (.a 14 1000 .z)))))))⟩,⟨[_qRa,_qRb,_qRc,_qRd,_qRe,_qRf,_qRg,_qRh,_qRi,((.le (.a (.a (.a (.m 2 _qv0) (.m 3 (.s _qv10 (.m 2 _qv8)))) (.m 2 _qv1)) (.m 2 _qv7)) (.k 174500)),1),_qRp,_qRt,_qRq,_qRw,_qRj],(.le (.a (.a _qv1 _qv7) _qv2) (.k 16500) 1 292213790 (.b 0 686379070 1 123065404 2 146861816 3 187796472 (.b 4 123065404 5 200770124 6 187796472 7 20467328 (.b 8 949201 9 123552 10 565985000 11 585610000 (.a 12 292805000 (.a 13 392500 (.a 14 61776 .z)))))))⟩,⟨[_qRa,_qRb,_qRc,_qRd,_qRe,_qRf,_qRg,_qRh,_qRi,_qRp,_qRt,_qRq,((.le (.k 0) _qv19),1),((.le (.a (.a _qv5 (.m 4 _qv18)) _qv19) _qv3),1),((.le (.a _qv16 (.m 9 _qv14)) _qv17),1),_qRw,_qRn,_qRj,((.le (.k 0) _qv20),1)],(.le (.s (.a (.s (.s (.s (.a (.a (.a (.s (.a (.k (-1698485929350144)) (.m 3601720800 _qv3)) (.m 80038240 _qv17)) (.m 8753350682 _qv1)) (.m 34526071400 _qv7)) (.m 12915231162 _qv2)) (.m 7225152160 _qv15)) (.m 6883288640 _qv14)) (.m 3521682560 _qv16)) (.m 8003824000 _qv18)) (.m 10525441118 _qv20)) (.k 0) 1 39887100605 (.b 0 3669298806359512257554 1 417153456081813846714 2 423574316983669668026 3 643883203980340272578 (.b 4 417153456081813846714 5 685592065162637133586 6 643883203980340272578 7 70248276859246112276 (.b 8 3389707949772967119 9 2607502374435184917800 10 2703018842176568230000 11 1343528187760466277000 (.b 12 79812333278178380000 13 79812333278178380000 14 3192493331127135200 15 1608399447533170500 (.a 16 458014109999138 (.a 17 145419479924726315 (.a 18 419829328785669676390 .z))))))))⟩,⟨[_qRa,_qRl,_qRb,_qRc,_qRd,_qRe,_qRf,_qRg,_qRh,_qRi,_qRp,_qRq,_qRn,_qRj,((.le (.s (.a (.m 404 _qv15) (.m 316 (.a (.m 2 _qv14) _qv16))) (.m 632 _qv14)) (.a (.s (.a (.s (.a (.m 157 (.d _qv4 2)) (.m 159 (.s (.a _qv9 _qv10) _qv8))) (.m 2 (.s _qv10 (.m 2 _qv8)))) (.m 69 (.s (.a (.k 524288) (.d (.s _qv6 _qv8) 2)) _qv0))) (.m 298 (.a (.k 524288) (.d (.s _qv6 _qv8) 2)))) (.m 88 (.a _qv1 _qv7)))),2)],(.fls (.b 0 134971200 1 41670466 2 23257818 3 22869562 (.b 4 24564086 5 23257818 6 31204432 7 24564086 (.b 8 847262 9 109200 10 55146000 11 43134000 (.a 12 8156 (.a 13 2855 (.a 14 68250 .z)))))))⟩]
private theorem _qH0:checkChunk 94 21 _qL0=true:=by decide +kernel
private theorem _qc {sh:Nat} {cs:List QItem} (h:checkChunk sh 21 cs=true) (e:List ℚ) (i:Nat) (hi:i<cs.length) (he:e.length=21) (hb:AllQR e (getItem cs i).base):goalProp e (getItem cs i).goal:=proveChunk e sh 21 cs h i hi he hb
end ProximityPrize.SubmissionBinaryLower.QCert
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl ube BetaKernel.Table
theorem uCdz {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 
 (r0:721*0+373*0 ≤ 443*(x 10/2)+294*uDegree x-115*yDegree x-128*(qDegree x-x 14)-311*qDegree x+ 900*(x 4+x 5)-328*x 5-891*x 6)
 (r1:0 ≤ 1729*(x 10/2)+1271*uDegree x-1226*yDegree x-813*(qDegree x-x 14)-887*qDegree x+ 6000*(x 4+x 5)-2073*x 5-6000*x 6)
 (r2:0 ≤ 1828*(x 10/2)+1172*uDegree x-455*yDegree x-514*(qDegree x-x 14)-1272*qDegree x+ 6000*(x 4+x 5)-2179*x 5-6000*x 6)
 (r3:8700*0+4850*0 ≤ 3002*(x 10/2)+1925*uDegree x-751*yDegree x-847*(qDegree x-x 14)-2088*qDegree x+6000*(x 4+x 5)-956*x 5-5999*x 6)
 (r4:0 ≤ 2125*(x 10/2)+2119*uDegree x-2114*yDegree x-1311*(qDegree x-x 14)-1064*qDegree x+3474*(x 4+x 5)-25*x 5-1509*x 6)
 (r5:0 ≤ 4*(x 10/2)+uDegree x-yDegree x-(qDegree x-x 14)-2*qDegree x+ 12*(x 4+x 5)-4*x 5-8*x 6+2*x 23)
 (r6:106*0+62*0-49*0 ≤ 38*(x 10/2)+24*uDegree x-10*yDegree x-6*(qDegree x-x 14)-32*qDegree x+75*(x 4+x 5)-75*x 6) : FitsBare69 x z := by
 simp only[qDegree,uDegree,yDegree] at r0 r1 r2 r3 r4 r5 r6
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
 exfalso;exact False.elim (QCert._qc QCert._qH0 [x 14,x 4,x 6,x 1,x 10,x 8,x 18,x 5,x 19,x 17,x 15,x 12,x 9,0,0,0,0,0,0,0,0] 0 (by decide) rfl ⟨n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,s,gate.short41b,r6,trivial⟩)
theorem uCd0 {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 
 (r0:721*0+373*0 ≤ 443*(x 10/2)+294*uDegree x-115*yDegree x-128*(qDegree x-x 14)-311*qDegree x+ 900*(x 4+x 5)-328*x 5-891*x 6)
 (r1:0 ≤ 1729*(x 10/2)+1271*uDegree x-1226*yDegree x-813*(qDegree x-x 14)-887*qDegree x+ 6000*(x 4+x 5)-2073*x 5-6000*x 6)
 (r2:0 ≤ 1828*(x 10/2)+1172*uDegree x-455*yDegree x-514*(qDegree x-x 14)-1272*qDegree x+ 6000*(x 4+x 5)-2179*x 5-6000*x 6)
 (r3:8700*0+4850*0 ≤ 3002*(x 10/2)+1925*uDegree x-751*yDegree x-847*(qDegree x-x 14)-2088*qDegree x+6000*(x 4+x 5)-956*x 5-5999*x 6)
 (r4:0 ≤ 2125*(x 10/2)+2119*uDegree x-2114*yDegree x-1311*(qDegree x-x 14)-1064*qDegree x+3474*(x 4+x 5)-25*x 5-1509*x 6)
 (r5:0 ≤ 4*(x 10/2)+uDegree x-yDegree x-(qDegree x-x 14)-2*qDegree x+ 12*(x 4+x 5)-4*x 5-8*x 6+2*x 23)
 (r7:908*0+481*0+41*0 ≤ 359*(x 10/2)+122*uDegree x-43*yDegree x-68*(qDegree x-x 14)-219*qDegree x+662*(x 4+x 5)-160*x 5-578*x 6)
 (r8:0 ≤ 24*(x 10/2)+18*uDegree x-8*yDegree x-3*(qDegree x-x 14)-23*qDegree x+72*(x 4+x 5)-36*x 6) : FitsBare69 x z := by
 simp only[qDegree,uDegree,yDegree] at r0 r1 r2 r3 r4 r5 r7 r8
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
 exfalso;exact False.elim (QCert._qc QCert._qH0 [x 14,x 4,x 6,x 1,x 10,x 8,x 18,x 5,x 19,x 17,x 15,x 12,x 9,0,0,0,0,0,0,0,0] 1 (by decide) rfl ⟨r0,r1,r2,r8,n0,p8,p9,p10,p11,p14,p15,p17,gate.short41b,trivial⟩)
theorem uCd1 {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 
 (r0:721*0+373*0 ≤ 443*(x 10/2)+294*uDegree x-115*yDegree x-128*(qDegree x-x 14)-311*qDegree x+ 900*(x 4+x 5)-328*x 5-891*x 6)
 (r1:0 ≤ 1729*(x 10/2)+1271*uDegree x-1226*yDegree x-813*(qDegree x-x 14)-887*qDegree x+ 6000*(x 4+x 5)-2073*x 5-6000*x 6)
 (r2:0 ≤ 1828*(x 10/2)+1172*uDegree x-455*yDegree x-514*(qDegree x-x 14)-1272*qDegree x+ 6000*(x 4+x 5)-2179*x 5-6000*x 6)
 (r3:8700*0+4850*0 ≤ 3002*(x 10/2)+1925*uDegree x-751*yDegree x-847*(qDegree x-x 14)-2088*qDegree x+6000*(x 4+x 5)-956*x 5-5999*x 6)
 (r4:0 ≤ 2125*(x 10/2)+2119*uDegree x-2114*yDegree x-1311*(qDegree x-x 14)-1064*qDegree x+3474*(x 4+x 5)-25*x 5-1509*x 6)
 (r5:0 ≤ 4*(x 10/2)+uDegree x-yDegree x-(qDegree x-x 14)-2*qDegree x+ 12*(x 4+x 5)-4*x 5-8*x 6+2*x 23)
 (r7:908*0+481*0+41*0 ≤ 359*(x 10/2)+122*uDegree x-43*yDegree x-68*(qDegree x-x 14)-219*qDegree x+662*(x 4+x 5)-160*x 5-578*x 6)
 (r9:27*0+16*0-32*0≤9*(x 10/2)+7*uDegree x-2*yDegree x-2*(qDegree x-x 14)-9*qDegree x+17*(x 4+x 5)-22*x 6+2*x 9)
 (rlog:0≤7*(x 10/2)+7*uDegree x-6*yDegree x-3*(qDegree x-x 14)-7*qDegree x+48*(x 4+x 5)-8*x 5-20*x 6+3*x 9+35*((x 18-x 19)/2)) : FitsBare69 x z := by
 simp only[qDegree,uDegree,yDegree] at r0 r1 r2 r3 r4 r5 r7 r9 rlog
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
 exfalso;exact False.elim (QCert._qc QCert._qH0 [x 14,x 4,x 6,x 1,x 10,x 8,x 18,x 5,x 19,x 17,x 15,x 12,x 9,0,0,0,0,0,0,0,0] 2 (by decide) rfl ⟨r9,n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.short41b,rlog,trivial⟩)

theorem uCd2 {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 
 (r0:721*0+373*0 ≤ 443*(x 10/2)+294*uDegree x-115*yDegree x-128*(qDegree x-x 14)-311*qDegree x+ 900*(x 4+x 5)-328*x 5-891*x 6)
 (r1:0 ≤ 1729*(x 10/2)+1271*uDegree x-1226*yDegree x-813*(qDegree x-x 14)-887*qDegree x+ 6000*(x 4+x 5)-2073*x 5-6000*x 6)
 (r2:0 ≤ 1828*(x 10/2)+1172*uDegree x-455*yDegree x-514*(qDegree x-x 14)-1272*qDegree x+ 6000*(x 4+x 5)-2179*x 5-6000*x 6)
 (r3:8700*0+4850*0 ≤ 3002*(x 10/2)+1925*uDegree x-751*yDegree x-847*(qDegree x-x 14)-2088*qDegree x+6000*(x 4+x 5)-956*x 5-5999*x 6)
 (r4:0 ≤ 2125*(x 10/2)+2119*uDegree x-2114*yDegree x-1311*(qDegree x-x 14)-1064*qDegree x+3474*(x 4+x 5)-25*x 5-1509*x 6)
 (r5:0 ≤ 4*(x 10/2)+uDegree x-yDegree x-(qDegree x-x 14)-2*qDegree x+ 12*(x 4+x 5)-4*x 5-8*x 6+2*x 23)
 (r7:908*0+481*0+41*0 ≤ 359*(x 10/2)+122*uDegree x-43*yDegree x-68*(qDegree x-x 14)-219*qDegree x+662*(x 4+x 5)-160*x 5-578*x 6)
 (r10:1676*0+985*0-24*0≤522*(x 10/2)+463*uDegree x-140*yDegree x-169*(qDegree x-x 14)-422*qDegree x+1219*(x 4+x 5)-1198*x 6+ 264*(x 16-(x 17-x 19)/2-1)+2229*(8+yDegree x/128+(x 18-x 19)/32)) (new280:0≤7*(x 10/2)+14*uDegree x-7*yDegree x-16*(qDegree x-x 14)-6*qDegree x+32*(x 4+x 5)+22*x 5-32*x 6+5*(x 16-(x 17-x 19)/2-1)+196*(8+yDegree x/128+(x 18-x 19)/32)+13*((x 18-x 19)/2)+13*(2*uDegree x-x 9))
 (r11:0≤201*(x 10/2)+86*uDegree x-85*yDegree x-68*(qDegree x-x 14)-101*qDegree x+(0)+389*(x 4+x 5)-13*x 5-573*x 6+78*(x 16-(x 17-x 19)/2-1)+(2229*(8+yDegree x/128+(x 18-x 19)/32))+88*x 23)
 (r12:0≤341*(x 10/2)+661*uDegree x-520*yDegree x-325*(qDegree x-x 14)-241*qDegree x+141*(0)+948*(x 4+x 5)-1211*x 6+141*(x 16-(x 17-x 19)/2-1)+(2229*(8+yDegree x/128+(x 18-x 19)/32))-129*((x 18-x 19)/2)) (new121:0≤54*(x 10/2)+19*uDegree x-19*yDegree x-16*(qDegree x-x 14)-27*qDegree x+108*(x 4+x 5)-38*x 5-108*x 6+19*(x 16-(x 17-x 19)/2-1)+174*(8+yDegree x/128+(x 18-x 19)/32)+19*x 23-12*((x 18-x 19)/2)) : FitsBare69 x z := by
 simp only[qDegree,uDegree,yDegree] at r0 r1 r2 r3 r4 r5 r7 r10 new280 r11 r12 new121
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
 rcases uAAX base.row with cc|⟨cc,pp,bb⟩
 ·have mx0:=le_max_left (0:ℚ) (max (x 6) (x 23))
  have mx1:=(le_max_left (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
  have mx2:=(le_max_right (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  ·exact QCert._qc QCert._qH0 [x 14,x 4,x 6,x 1,x 10,x 8,x 18,x 5,x 19,x 17,x 15,x 12,x 9,0,0,0,0,0,0,0,0] 3 (by decide) rfl ⟨n0,p8,p9,p10,p11,p14,p15,p17,odd,s,gate.short41b,r0,trivial⟩
  ·exact QCert._qc QCert._qH0 [x 14,x 4,x 6,x 1,x 10,x 8,x 18,x 5,x 19,x 17,x 15,x 12,x 9,z,0,0,0,0,0,0,0] 4 (by decide) rfl ⟨base.hz,n0,p8,p9,p10,p11,p14,p15,p17,s,gate.wr72,gate.crossPlus73,r2,trivial⟩
  ·exact QCert._qc QCert._qH0 [x 14,x 4,x 6,x 1,x 10,x 8,x 18,x 5,x 19,x 17,x 15,x 12,x 9,z,0,0,0,0,0,0,0] 5 (by decide) rfl ⟨n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.cross13,r0,trivial⟩
  ·exact QCert._qc QCert._qH0 [x 14,x 4,x 6,x 1,x 10,x 8,x 18,x 5,x 19,x 17,x 15,x 12,x 9,0,0,0,0,0,0,0,0] 6 (by decide) rfl ⟨n0,p8,p9,p10,p11,p14,p15,p17,gate.short41b,r0,r1,r2,trivial⟩
  ·exact QCert._qc QCert._qH0 [x 14,x 4,x 6,x 1,x 10,x 8,x 18,x 5,x 19,x 17,x 15,x 12,x 9,z,0,0,0,0,0,0,0] 7 (by decide) rfl ⟨n0,n1,p8,p9,p10,p11,p14,p15,p17,op3,r0,r1,r2,trivial⟩
  ·exact QCert._qc QCert._qH0 [x 14,x 4,x 6,x 1,x 10,x 8,x 18,x 5,x 19,x 17,x 15,x 12,x 9,z,0,0,0,0,0,0,0] 8 (by decide) rfl ⟨n0,n1,p8,p9,p10,p11,p14,p15,p17,odd,s,gate.cross13,r0,trivial⟩
  ·linarith only[base.hz,n0,n3,p8,p9,p10,p11,p12,p13,p14,p15,p17,s,gate.crossFour73,r10,base.short39,base.tight42,n1,p16,odd,op1,op2,op3,r0,r1,r2,r3,r4,r5,r7,r11,r12,new121,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossEven73,gate.crossPlus73,cc]
  ·exact QCert._qc QCert._qH0 [x 14,x 4,x 6,x 1,x 10,x 8,x 18,x 5,x 19,x 17,x 15,x 12,x 9,0,0,0,0,0,0,0,0] 9 (by decide) rfl ⟨n0,p8,p9,p10,p11,p14,p15,p17,gate.short41b,r0,r1,r2,trivial⟩
  ·linarith only[r0,r1,r4,r7,n0,p9,p10,p11,p13,p15,p16,p17,cc,gate.cross3,gate.crossFour73]
  ·linarith only[r0,r1,r10,new280,r12,n0,p8,p9,p10,p12,p13,p15,p16,p17,cc,gate.short41b]
  ·linarith only[r1,new280,r12,new121,n0,n1,p8,p9,p10,p12,p13,p15,p16,p17,cc,gate.short41b,mx2.trans (le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)))]
  ·by_contra! hd; obtain ⟨d0,d1⟩:=hd; linarith only[n0,n1,n3,p9,p10,p14,p15,p17,gate.short41b,gate.crossFour68,r1,r7,d0,base.hz,base.short39,base.tight42,p8,p11,p12,p13,p16,odd,s,op1,op2,op3,r0,r2,r3,r4,r5,r10,r11,r12,new121,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,cc,d1]
 ·unfold terminalSmall.umR at cc;unfold terminalSmall.utU at pp
  have mx0:=le_max_left (0:ℚ) (max (x 6) (x 23))
  have mx1:=(le_max_left (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
  have mx2:=(le_max_right (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  ·exact QCert._qc QCert._qH0 [x 14,x 4,x 6,x 1,x 10,x 8,x 18,x 5,x 19,x 17,x 15,x 12,x 9,0,0,0,0,0,0,0,0] 10 (by decide) rfl ⟨n0,p8,p9,p10,p11,p14,p15,p17,odd,s,gate.short41b,r0,trivial⟩
  ·exact QCert._qc QCert._qH0 [x 14,x 4,x 6,x 1,x 10,x 8,x 18,x 5,x 19,x 17,x 15,x 12,x 9,z,0,0,0,0,0,0,0] 11 (by decide) rfl ⟨base.hz,n0,p8,p9,p10,p11,p14,p15,p17,s,gate.wr72,gate.crossPlus73,r2,trivial⟩
  ·exact QCert._qc QCert._qH0 [x 14,x 4,x 6,x 1,x 10,x 8,x 18,x 5,x 19,x 17,x 15,x 12,x 9,z,0,0,0,0,0,0,0] 12 (by decide) rfl ⟨n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.cross13,r0,trivial⟩
  ·exact QCert._qc QCert._qH0 [x 14,x 4,x 6,x 1,x 10,x 8,x 18,x 5,x 19,x 17,x 15,x 12,x 9,0,0,0,0,0,0,0,0] 13 (by decide) rfl ⟨n0,p8,p9,p10,p11,p14,p15,p17,s,gate.wr72,r0,r2,trivial⟩
  ·exact QCert._qc QCert._qH0 [x 14,x 4,x 6,x 1,x 10,x 8,x 18,x 5,x 19,x 17,x 15,x 12,x 9,z,0,0,0,0,0,0,0] 14 (by decide) rfl ⟨n0,n1,p8,p9,p10,p11,p14,p15,p17,s,gate.crossPlus73,r0,r2,trivial⟩
  ·linarith only[base.hz,n0,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,op3,r10,pp]
  ·linarith only[r0,r2,r10,new280,n0,p9,p10,p11,p13,p15,p16,p17,cc,pp,bb,gate.crossEven73]
  ·exact QCert._qc QCert._qH0 [x 14,x 4,x 6,x 1,x 10,x 8,x 18,x 5,x 19,x 17,x 15,x 12,x 9,0,0,0,0,0,0,0,0] 15 (by decide) rfl ⟨n0,p8,p9,p10,p11,p14,p15,p17,s,gate.wr72,r0,r2,trivial⟩
  ·linarith only[r0,r1,r7,r10,n0,p9,p11,p14,p16,p17,cc,pp,bb,gate.short41b,gate.crossFour68]
  ·linarith only[r2,r7,r10,n0,n1,p9,p11,p13,p16,p17,cc,pp,bb,gate.short41b]
  ·linarith only[n0,n1,n3,p9,p10,p14,p15,p16,p17,gate.wr72,r2,r10,pp,mx0,base.hz,base.short39,base.tight42,p8,p11,p12,p13,odd,s,op1,op2,op3,r0,r1,r3,r4,r5,r7,r11,r12,new121,gate.short41b,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,cc,bb,mx1,mx2,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)),le_max_right (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
  ·by_contra! hd; obtain ⟨d0,d1⟩:=hd; linarith only[base.hz,n0,p8,p9,p10,p11,p12,p13,p14,p15,p16,op1,gate.highPeak72,r10,cc,pp,d0,base.short39,base.tight42,n1,n3,p17,odd,s,op2,op3,r0,r1,r2,r3,r4,r5,r7,r11,r12,new121,gate.short41b,gate.wr72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,bb,d1]
theorem uCd3 {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 
 (r0:721*0+373*0 ≤ 443*(x 10/2)+294*uDegree x-115*yDegree x-128*(qDegree x-x 14)-311*qDegree x+ 900*(x 4+x 5)-328*x 5-891*x 6)
 (r1:0 ≤ 1729*(x 10/2)+1271*uDegree x-1226*yDegree x-813*(qDegree x-x 14)-887*qDegree x+ 6000*(x 4+x 5)-2073*x 5-6000*x 6)
 (r2:0 ≤ 1828*(x 10/2)+1172*uDegree x-455*yDegree x-514*(qDegree x-x 14)-1272*qDegree x+ 6000*(x 4+x 5)-2179*x 5-6000*x 6)
 (r3:8700*0+4850*0 ≤ 3002*(x 10/2)+1925*uDegree x-751*yDegree x-847*(qDegree x-x 14)-2088*qDegree x+6000*(x 4+x 5)-956*x 5-5999*x 6)
 (r4:0 ≤ 2125*(x 10/2)+2119*uDegree x-2114*yDegree x-1311*(qDegree x-x 14)-1064*qDegree x+3474*(x 4+x 5)-25*x 5-1509*x 6)
 (r5:0 ≤ 4*(x 10/2)+uDegree x-yDegree x-(qDegree x-x 14)-2*qDegree x+ 12*(x 4+x 5)-4*x 5-8*x 6+2*x 23)
 (r7:908*0+481*0+41*0 ≤ 359*(x 10/2)+122*uDegree x-43*yDegree x-68*(qDegree x-x 14)-219*qDegree x+662*(x 4+x 5)-160*x 5-578*x 6)
 (r13:404*0+316*0-632*0≤157*(x 10/2)+159*uDegree x-2*yDegree x+69*(qDegree x-x 14)-298*qDegree x+88*(x 4+x 5)) : FitsBare69 x z := by
 simp only[qDegree,uDegree,yDegree] at r0 r1 r2 r3 r4 r5 r7 r13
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
 exfalso;exact False.elim (QCert._qc QCert._qH0 [x 14,x 4,x 6,x 1,x 10,x 8,x 18,x 5,x 19,x 17,x 15,x 12,x 9,0,0,0,0,0,0,0,0] 16 (by decide) rfl ⟨n0,n1,p8,p9,p10,p11,p14,p15,p17,odd,gate.short41b,r1,r13,trivial⟩)
theorem uCeT {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 
 (r0:721*db+373*(2*dt+du) ≤ 443*(x 10/2)+294*uDegree x-115*yDegree x-128*(qDegree x-x 14)-311*qDegree x+ 900*(x 4+x 5)-328*x 5-891*x 6)
 (r1:0 ≤ 1729*(x 10/2)+1271*uDegree x-1226*yDegree x-813*(qDegree x-x 14)-887*qDegree x+ 6000*(x 4+x 5)-2073*x 5-6000*x 6)
 (r2:0 ≤ 1828*(x 10/2)+1172*uDegree x-455*yDegree x-514*(qDegree x-x 14)-1272*qDegree x+ 6000*(x 4+x 5)-2179*x 5-6000*x 6)
 (r3:8700*db+4850*(2*dt+du) ≤ 3002*(x 10/2)+1925*uDegree x-751*yDegree x-847*(qDegree x-x 14)-2088*qDegree x+6000*(x 4+x 5)-956*x 5-5999*x 6)
 (r4:0 ≤ 2125*(x 10/2)+2119*uDegree x-2114*yDegree x-1311*(qDegree x-x 14)-1064*qDegree x+3474*(x 4+x 5)-25*x 5-1509*x 6)
 (r5:0 ≤ 4*(x 10/2)+uDegree x-yDegree x-(qDegree x-x 14)-2*qDegree x+ 12*(x 4+x 5)-4*x 5-8*x 6+2*x 23)
 (r6:106*db+62*(2*dt+du)-49*dt ≤ 38*(x 10/2)+24*uDegree x-10*yDegree x-6*(qDegree x-x 14)-32*qDegree x+75*(x 4+x 5)-75*x 6) : Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at r0 r1 r2 r3 r4 r5 r6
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
 exfalso;exact False.elim (QCert._qc QCert._qH0 [x 14,x 4,x 6,x 1,x 10,x 8,x 18,x 5,x 19,x 17,x 15,x 12,x 9,0,dt,db,du,0,0,0,0] 17 (by decide) rfl ⟨n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,s,gate.short41b,mv.dn,mv.tn,mv.un,r6,trivial⟩)
theorem uCeU {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 
 (r0:721*db+373*(2*dt+du) ≤ 443*(x 10/2)+294*uDegree x-115*yDegree x-128*(qDegree x-x 14)-311*qDegree x+ 900*(x 4+x 5)-328*x 5-891*x 6)
 (r1:0 ≤ 1729*(x 10/2)+1271*uDegree x-1226*yDegree x-813*(qDegree x-x 14)-887*qDegree x+ 6000*(x 4+x 5)-2073*x 5-6000*x 6)
 (r2:0 ≤ 1828*(x 10/2)+1172*uDegree x-455*yDegree x-514*(qDegree x-x 14)-1272*qDegree x+ 6000*(x 4+x 5)-2179*x 5-6000*x 6)
 (r3:8700*db+4850*(2*dt+du) ≤ 3002*(x 10/2)+1925*uDegree x-751*yDegree x-847*(qDegree x-x 14)-2088*qDegree x+6000*(x 4+x 5)-956*x 5-5999*x 6)
 (r4:0 ≤ 2125*(x 10/2)+2119*uDegree x-2114*yDegree x-1311*(qDegree x-x 14)-1064*qDegree x+3474*(x 4+x 5)-25*x 5-1509*x 6)
 (r5:0 ≤ 4*(x 10/2)+uDegree x-yDegree x-(qDegree x-x 14)-2*qDegree x+ 12*(x 4+x 5)-4*x 5-8*x 6+2*x 23)
 (r7:908*db+481*(2*dt+du)+41*dt ≤ 359*(x 10/2)+122*uDegree x-43*yDegree x-68*(qDegree x-x 14)-219*qDegree x+662*(x 4+x 5)-160*x 5-578*x 6)
 (r8:0 ≤ 24*(x 10/2)+18*uDegree x-8*yDegree x-3*(qDegree x-x 14)-23*qDegree x+72*(x 4+x 5)-36*x 6) : Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at r0 r1 r2 r3 r4 r5 r7 r8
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
 exfalso;exact False.elim (QCert._qc QCert._qH0 [x 14,x 4,x 6,x 1,x 10,x 8,x 18,x 5,x 19,x 17,x 15,x 12,x 9,0,dt,db,du,0,0,0,0] 18 (by decide) rfl ⟨n0,p8,p9,p10,p11,p14,p15,p17,gate.short41b,mv.dn,mv.tn,mv.un,r0,r1,r2,r8,trivial⟩)
theorem uCeV {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 
 (r0:721*db+373*(2*dt+du) ≤ 443*(x 10/2)+294*uDegree x-115*yDegree x-128*(qDegree x-x 14)-311*qDegree x+ 900*(x 4+x 5)-328*x 5-891*x 6)
 (r1:0 ≤ 1729*(x 10/2)+1271*uDegree x-1226*yDegree x-813*(qDegree x-x 14)-887*qDegree x+ 6000*(x 4+x 5)-2073*x 5-6000*x 6)
 (r2:0 ≤ 1828*(x 10/2)+1172*uDegree x-455*yDegree x-514*(qDegree x-x 14)-1272*qDegree x+ 6000*(x 4+x 5)-2179*x 5-6000*x 6)
 (r3:8700*db+4850*(2*dt+du) ≤ 3002*(x 10/2)+1925*uDegree x-751*yDegree x-847*(qDegree x-x 14)-2088*qDegree x+6000*(x 4+x 5)-956*x 5-5999*x 6)
 (r4:0 ≤ 2125*(x 10/2)+2119*uDegree x-2114*yDegree x-1311*(qDegree x-x 14)-1064*qDegree x+3474*(x 4+x 5)-25*x 5-1509*x 6)
 (r5:0 ≤ 4*(x 10/2)+uDegree x-yDegree x-(qDegree x-x 14)-2*qDegree x+ 12*(x 4+x 5)-4*x 5-8*x 6+2*x 23)
 (r7:908*db+481*(2*dt+du)+41*dt ≤ 359*(x 10/2)+122*uDegree x-43*yDegree x-68*(qDegree x-x 14)-219*qDegree x+662*(x 4+x 5)-160*x 5-578*x 6)
 (r9:27*db+16*(2*dt+du)-32*dt≤9*(x 10/2)+7*uDegree x-2*yDegree x-2*(qDegree x-x 14)-9*qDegree x+17*(x 4+x 5)-22*x 6+2*x 9)
 (rlog:0≤7*(x 10/2)+7*uDegree x-6*yDegree x-3*(qDegree x-x 14)-7*qDegree x+48*(x 4+x 5)-8*x 5-20*x 6+3*x 9+35*((x 18-x 19)/2)) : Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at r0 r1 r2 r3 r4 r5 r7 r9 rlog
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
 exfalso;exact False.elim (QCert._qc QCert._qH0 [x 14,x 4,x 6,x 1,x 10,x 8,x 18,x 5,x 19,x 17,x 15,x 12,x 9,0,dt,db,du,0,0,0,0] 19 (by decide) rfl ⟨r9,n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.short41b,mv.dn,mv.un,rlog,trivial⟩)

theorem uCeW {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 
 (r0:721*db+373*(2*dt+du) ≤ 443*(x 10/2)+294*uDegree x-115*yDegree x-128*(qDegree x-x 14)-311*qDegree x+ 900*(x 4+x 5)-328*x 5-891*x 6)
 (r1:0 ≤ 1729*(x 10/2)+1271*uDegree x-1226*yDegree x-813*(qDegree x-x 14)-887*qDegree x+ 6000*(x 4+x 5)-2073*x 5-6000*x 6)
 (r2:0 ≤ 1828*(x 10/2)+1172*uDegree x-455*yDegree x-514*(qDegree x-x 14)-1272*qDegree x+ 6000*(x 4+x 5)-2179*x 5-6000*x 6)
 (r3:8700*db+4850*(2*dt+du) ≤ 3002*(x 10/2)+1925*uDegree x-751*yDegree x-847*(qDegree x-x 14)-2088*qDegree x+6000*(x 4+x 5)-956*x 5-5999*x 6)
 (r4:0 ≤ 2125*(x 10/2)+2119*uDegree x-2114*yDegree x-1311*(qDegree x-x 14)-1064*qDegree x+3474*(x 4+x 5)-25*x 5-1509*x 6)
 (r5:0 ≤ 4*(x 10/2)+uDegree x-yDegree x-(qDegree x-x 14)-2*qDegree x+ 12*(x 4+x 5)-4*x 5-8*x 6+2*x 23)
 (r7:908*db+481*(2*dt+du)+41*dt ≤ 359*(x 10/2)+122*uDegree x-43*yDegree x-68*(qDegree x-x 14)-219*qDegree x+662*(x 4+x 5)-160*x 5-578*x 6)
 (r10:1676*db+985*(2*dt+du)-24*dt≤522*(x 10/2)+463*uDegree x-140*yDegree x-169*(qDegree x-x 14)-422*qDegree x+1219*(x 4+x 5)-1198*x 6+ 264*(x 16-(x 17-x 19)/2-1)+2229*(8+yDegree x/128+(x 18-x 19)/32)) (new280:0≤7*(x 10/2)+14*uDegree x-7*yDegree x-16*(qDegree x-x 14)-6*qDegree x+32*(x 4+x 5)+22*x 5-32*x 6+5*(x 16-(x 17-x 19)/2-1)+196*(8+yDegree x/128+(x 18-x 19)/32)+13*((x 18-x 19)/2)+6*db-4*(2*dt+du)-10*dt+13*(2*uDegree x-x 9))
 (r11:0≤201*(x 10/2)+86*uDegree x-85*yDegree x-68*(qDegree x-x 14)-101*qDegree x+(0)+389*(x 4+x 5)-13*x 5-573*x 6+78*(x 16-(x 17-x 19)/2-1)+(2229*(8+yDegree x/128+(x 18-x 19)/32))+88*x 23)
 (r12:0≤341*(x 10/2)+661*uDegree x-520*yDegree x-325*(qDegree x-x 14)-241*qDegree x+141*(0)+948*(x 4+x 5)-1211*x 6+141*(x 16-(x 17-x 19)/2-1)+(2229*(8+yDegree x/128+(x 18-x 19)/32))-129*((x 18-x 19)/2)) (new121:0≤54*(x 10/2)+19*uDegree x-19*yDegree x-16*(qDegree x-x 14)-27*qDegree x+108*(x 4+x 5)-38*x 5-108*x 6+19*(x 16-(x 17-x 19)/2-1)+174*(8+yDegree x/128+(x 18-x 19)/32)+19*x 23-12*((x 18-x 19)/2)) : Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at r0 r1 r2 r3 r4 r5 r7 r10 new280 r11 r12 new121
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
 ·linarith only[base.hz,n0,p8,p10,p11,p12,p13,p14,p15,p17,gate.crossEven73,fit.high,fit.den,fit.volume,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,r10]
 ·linarith only[base.hz,p8,p9,p10,p11,p12,p13,p14,p15,p17,gate.crossEven73,fit.high,fit.den,fit.volume,mv.dn,mv.tn,mv.un,r10]
 ·intro dn tn un inz; apply or_iff_not_imp_left.mpr; intro d0; push Not at d0; refine ⟨?_,?_,?_⟩
  ·exact QCert._qc QCert._qH0 [x 14,x 4,x 6,x 1,x 10,x 8,x 18,x 5,x 19,x 17,x 15,x 12,x 9,0,dt,db,du,0,0,0,0] 20 (by decide) rfl ⟨n0,p8,p9,p10,p11,p14,p15,p17,gate.short41b,fit.volume,mv.dn,mv.tn,mv.un,r0,r2,trivial⟩
  ·have unit_nonneg : 0 ≤ unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
   linarith only[unit_nonneg,n0,n1,p8,p9,p10,p11,p12,p13,p14,p15,p17,s,fit.high,mv.dn,mv.tn,mv.un,mv.bn,r10,d0]
  ·have unit_nonneg : 0 ≤ unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
   linarith only[unit_nonneg,n0,n1,p8,p9,p10,p11,p14,p15,p17,odd,mv.dn,mv.tn,mv.un,mv.bn,r0,r1,d0,base.hz,base.short39,base.tight42,n3,p12,p13,p16,s,op1,op2,op3,r2,r3,r4,r5,r7,r10,r11,r12,new121,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,fit.low,fit.high,fit.den,fit.area,fit.size,fit.gap,fit.width,fit.range,fit.spread,fit.volume,mv.sn,mv.si,mv.ht,mv.ha,mv.hb,mv.hm,mv.floor71,bound,mv.roof.ldeg,dn,tn,un,inz]
 ·intro j l g jn jt jm ln lm gn gm target
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   have work_nonneg : 0 ≤ work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j := le_max_left _ _
   linarith only[work_nonneg,r2,r7,new280,n0,p8,p9,p12,p13,p14,p15,p17,jn,lm,gn,target,d0,d5,gate.short41b,mv.tn,mv.bn,fit.volume,mv.roof.lbs,mv.roof.lq]
  ·exact QCert._qc QCert._qH0 [x 14,x 4,x 6,x 1,x 10,x 8,x 18,x 5,x 19,x 17,x 15,x 12,x 9,0,dt,db,du,back,ix,sl,j] 21 (by decide) rfl ⟨n0,p8,p9,p10,p11,p14,p15,p17,gate.short41b,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.floor71,r0,r1,r2,jn,trivial⟩
theorem uCeX {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 
 (r0:721*db+373*(2*dt+du) ≤ 443*(x 10/2)+294*uDegree x-115*yDegree x-128*(qDegree x-x 14)-311*qDegree x+ 900*(x 4+x 5)-328*x 5-891*x 6)
 (r1:0 ≤ 1729*(x 10/2)+1271*uDegree x-1226*yDegree x-813*(qDegree x-x 14)-887*qDegree x+ 6000*(x 4+x 5)-2073*x 5-6000*x 6)
 (r2:0 ≤ 1828*(x 10/2)+1172*uDegree x-455*yDegree x-514*(qDegree x-x 14)-1272*qDegree x+ 6000*(x 4+x 5)-2179*x 5-6000*x 6)
 (r3:8700*db+4850*(2*dt+du) ≤ 3002*(x 10/2)+1925*uDegree x-751*yDegree x-847*(qDegree x-x 14)-2088*qDegree x+6000*(x 4+x 5)-956*x 5-5999*x 6)
 (r4:0 ≤ 2125*(x 10/2)+2119*uDegree x-2114*yDegree x-1311*(qDegree x-x 14)-1064*qDegree x+3474*(x 4+x 5)-25*x 5-1509*x 6)
 (r5:0 ≤ 4*(x 10/2)+uDegree x-yDegree x-(qDegree x-x 14)-2*qDegree x+ 12*(x 4+x 5)-4*x 5-8*x 6+2*x 23)
 (r7:908*db+481*(2*dt+du)+41*dt ≤ 359*(x 10/2)+122*uDegree x-43*yDegree x-68*(qDegree x-x 14)-219*qDegree x+662*(x 4+x 5)-160*x 5-578*x 6)
 (r13:404*db+316*(2*dt+du)-632*dt≤157*(x 10/2)+159*uDegree x-2*yDegree x+69*(qDegree x-x 14)-298*qDegree x+88*(x 4+x 5)) : Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at r0 r1 r2 r3 r4 r5 r7 r13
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
 exfalso;exact False.elim (QCert._qc QCert._qH0 [x 14,x 4,x 6,x 1,x 10,x 8,x 18,x 5,x 19,x 17,x 15,x 12,x 9,0,dt,db,du,0,0,0,0] 22 (by decide) rfl ⟨n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.short41b,mv.dn,mv.un,r1,r2,r13,trivial⟩)
theorem uBSb {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 (pay:uARB x z 0 0 0) : FitsBare69 x z := by
 rcases pay with ⟨r0,r1,r2,r3,r4,r5,r6|⟨r7,r8|⟨r9,rlog⟩|⟨⟨r10,new280⟩,⟨r11,r12,new121⟩⟩|r13⟩⟩
 ·exact uCdz base gate r0 r1 r2 r3 r4 r5 r6
 ·exact uCd0 base gate r0 r1 r2 r3 r4 r5 r7 r8
 ·exact uCd1 base gate r0 r1 r2 r3 r4 r5 r7 r9 rlog
 ·exact uCd2 base gate r0 r1 r2 r3 r4 r5 r7 r10 (by simpa using new280) r11 r12 new121
 ·exact uCd3 base gate r0 r1 r2 r3 r4 r5 r7 r13
theorem uBSc {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 (pay:uARB x z db (2*dt+du) dt) :
 Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 rcases pay with ⟨r0,r1,r2,r3,r4,r5,r6|⟨r7,r8|⟨r9,rlog⟩|⟨⟨r10,new280⟩,⟨r11,r12,new121⟩⟩|r13⟩⟩
 ·exact uCeT gate fit mv bound r0 r1 r2 r3 r4 r5 r6
 ·exact uCeU gate fit mv bound r0 r1 r2 r3 r4 r5 r7 r8
 ·exact uCeV gate fit mv bound r0 r1 r2 r3 r4 r5 r7 r9 rlog
 ·exact uCeW gate fit mv bound r0 r1 r2 r3 r4 r5 r7 r10 new280 r11 r12 new121
 ·exact uCeX gate fit mv bound r0 r1 r2 r3 r4 r5 r7 r13
end ProximityPrize.SubmissionBinaryLower.T60
