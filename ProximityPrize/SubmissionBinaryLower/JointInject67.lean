import ProximityPrize.SubmissionBinaryLower.GroupOfTerminalJetRank9144
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.B6444Field
private def part7_0:List BF64:=[elt 0x8e987a0d3c4aa087,elt 0xaf7d848924655358,elt 0x4df345bcd459dc11,elt 0x393cddb239b3343b,elt 0x3eccaf5d29796257,elt 0xcc39f7dd62b4c883,elt 0xa2bc1b00c8156114,elt 0xf4ab3c47ecb6809d,elt 0x7e2030111e843ae2,elt 0xc08c5d6fe93ce314,elt 0xaef4b15d445e6377,elt 0x81bdb287cd5bb6d3]
private theorem certpart7_0:combine 4 (elt 12399655958283915419) (elt 1) high7 low7=part7_0 ++ List.replicate 1 0:=by decide +kernel
private def part7_1:List BF64:=[elt 0x7f49899b1eccbca9,elt 0xc27e3cb2ec79ee22,elt 0xf91b0f5039901981,elt 0x5a23537ab8aa7779,elt 0x2b6b41df9d602f2e,elt 0xf3c386f6e81f18ac,elt 0xf407fe8f15e1991,elt 0x5f2382f862898a6f,elt 0x9756747645c13ab9,elt 0x9f5df6ae30c05bd6,elt 0x9639f2faf666c007]
private theorem certpart7_1:combine 3 (elt 6907510793186970840) (elt 9348824697826686675) part7_0 low7=part7_1 ++ List.replicate 1 0:=by decide +kernel
private def part7_2:List BF64:=[elt 0x5e0622dd803b0d7a,elt 0x896c19b4f9f997bb,elt 0x6196fa4a3ba33c32,elt 0xc14fcf10d51f2d73,elt 0x358795e88d1b1c8,elt 0x14d6e0946f03737e,elt 0xc9ed71f65d5a2285,elt 0xd6f1fb9c0c15f304,elt 0xe8fda99b7f772ca5,elt 0x95578b948e013135]
private theorem certpart7_2:combine 2 (elt 16851890254278694235) (elt 10824950339051372551) part7_1 low7=part7_2 ++ List.replicate 1 0:=by decide +kernel
private def part7_3:List BF64:=[elt 0xd55205a8e65272b0,elt 0x819182e72063bbfd,elt 0x6cda4f690a6df423,elt 0x95740c7affd055a7,elt 0xac538f7d122b12dc,elt 0x5adf5bdbe2dcce4c,elt 0xe171a67903cf0445,elt 0xc90b2601b9347c86,elt 0xdd6945e1568b7690]
private theorem certpart7_3:combine 1 (elt 6465835359994121592) (elt 10761223304778953013) part7_2 low7=part7_3 ++ List.replicate 1 0:=by decide +kernel
private def part7_4:List BF64:=[elt 0xe9786d413095856e,elt 0x11845912dd926005,elt 0x3ba0f34cf564c253,elt 0x8633c89fb2b3a414,elt 0xd8344d68b86e2cf5,elt 0x6ea40517f5f8eb16,elt 0x9d089049a233c3d9,elt 0x70111c0d81c7127f]
private theorem certpart7_4:combine 0 (elt 16505615542411941983) (elt 15954359989058631312) part7_3 low7=part7_4 ++ List.replicate 1 0:=by decide +kernel
private def part7_5:List BF64:=[elt 0x7326507b451fef67,elt 0x96524b53b35dbe50,elt 0x76288c99e130cd71,elt 0x8d45c82bcabed4fa,elt 0x9bd3af2b9e0b3d6,elt 0x113924ad31610a79,elt 0x2d6e3a1932dfeb34,elt 0x5540560ab102f1af]
private theorem certpart7_5:combine 1 (elt 9728139194092753445) (elt 16505615542411941983) low7 part7_4=part7_5 ++ List.replicate 1 0:=by decide +kernel
private def part7_6:List BF64:=[elt 0xc49acd0c290d1726,elt 0x70aebdabd7d4e279,elt 0x23706301dd047840,elt 0xd77c73d07cd3f412,elt 0xd0f74859be9e13c6,elt 0x531effa87a96e121,elt 0xaa0a0a7c695bd77d]
private theorem certpart7_6:combine 0 (elt 8075266451189469823) (elt 6143004495652778415) part7_5 part7_4=part7_6 ++ List.replicate 1 0:=by decide +kernel
private def part7_7:List BF64:=[elt 0xae0b587e438a14bb,elt 0xb08940ad83847caf,elt 0x50aedcf85334b523,elt 0x8d45885b791dd91,elt 0xcec0f278bb4e1c5,elt 0xa342732746137845,elt 0xa840eeb13e54c533]
private theorem certpart7_7:combine 1 (elt 13757678727653283195) (elt 8075266451189469823) part7_4 part7_6=part7_7 ++ List.replicate 1 0:=by decide +kernel
private def part7_8:List BF64:=[elt 0x481d40e16b2e6c9d,elt 0x2deed4e5ac450f69,elt 0x9abc6c2548d550a5,elt 0x5483bb20929bf25,elt 0xc9cb53ad0e9fab3e,elt 0xa493a9d493cc3f4e]
private theorem certpart7_8:combine 0 (elt 12252617265674704765) (elt 12123952641903740211) part7_7 part7_6=part7_8 ++ List.replicate 1 0:=by decide +kernel
private def part7_9:List BF64:=[elt 0x1f7a295e3f964151,elt 0x814f7b383e28311b,elt 0xbdfb7436b8a61c4e,elt 0x653edfb6a82b91b9,elt 0x608cc1762d1853ed,elt 0x99d1d974cfef7ced]
private theorem certpart7_9:combine 1 (elt 17056129190577404606) (elt 12252617265674704765) part7_6 part7_8=part7_9 ++ List.replicate 1 0:=by decide +kernel
private def part7_10:List BF64:=[elt 0xa3d09e91dd856432,elt 0x121f25a27438394e,elt 0x4326813155ff8479,elt 0x4f9ea26d3fa1b409,elt 0xc75d519a13d26612]
private theorem certpart7_10:combine 0 (elt 11859008974274445134) (elt 11083879253663513837) part7_9 part7_8=part7_10 ++ List.replicate 1 0:=by decide +kernel
private def part7_11:List BF64:=[elt 0xf857c8c74fa894cd,elt 0x9cafbd5fc3d8dee6,elt 0xf9d7f582aa905fba,elt 0xb5a1f4ba9bb27b63,elt 0x4b270c2cdd53e755]
private theorem certpart7_11:combine 1 (elt 8125616804799831273) (elt 11859008974274445134) part7_8 part7_10=part7_11 ++ List.replicate 1 0:=by decide +kernel
private def part7_12:List BF64:=[elt 0xe3f7b1c56e0d65e4,elt 0xf824987266604871,elt 0x7ae261ae447db40,elt 0x84e3ba444ad614e1]
private theorem certpart7_12:combine 0 (elt 14365728108581119506) (elt 5415310463767668565) part7_11 part7_10=part7_12 ++ List.replicate 1 0:=by decide +kernel
private def part7_13:List BF64:=[elt 0x9d2b529cdf713d47,elt 0xebef2e263d690836,elt 0x6ba9b5f04de4b439,elt 0xd4cab4459c5913d1]
private theorem certpart7_13:combine 1 (elt 15128520672419898859) (elt 14365728108581119506) part7_10 part7_12=part7_13 ++ List.replicate 1 0:=by decide +kernel
private def part7_14:List BF64:=[elt 0x27823d1bca925af3,elt 0x8612938d2af7a19b,elt 0x45e6cdec931440b3]
private theorem certpart7_14:combine 0 (elt 9575702035195892961) (elt 15333266092405101521) part7_13 part7_12=part7_14 ++ List.replicate 1 0:=by decide +kernel
private def part7_15:List BF64:=[elt 0xeea0d19a5b5010d9,elt 0x47369e1b9457b244,elt 0x34829d9a3cb0bee3]
private theorem certpart7_15:combine 1 (elt 17341423500105899630) (elt 9575702035195892961) part7_12 part7_14=part7_15 ++ List.replicate 1 0:=by decide +kernel
private def part7_16:List BF64:=[elt 0xca31423785c4704c,elt 0xf8fc2faf7a963b01]
private theorem certpart7_16:combine 0 (elt 5036939649224032435) (elt 3783759922713378531) part7_15 part7_14=part7_16 ++ List.replicate 1 0:=by decide +kernel
private def part7_17:List BF64:=[elt 0xea0dfca43c0f13e6,elt 0x869e19d7f6604e8e]
private theorem certpart7_17:combine 1 (elt 1478097002310183751) (elt 5036939649224032435) part7_14 part7_16=part7_17 ++ List.replicate 1 0:=by decide +kernel
private def part7_18:List BF64:=[elt 0xc374004e848d2006]
private theorem certpart7_18:combine 0 (elt 17941267446259661569) (elt 9700219062744796814) part7_17 part7_16=part7_18 ++ List.replicate 1 0:=by decide +kernel
theorem inject7 {E:Type*} [Field E] [CharP E 2] (ι:BF64 →+* E)
  (x:E) (xlow7:leval ι low7 x=0) (xhigh7:leval ι high7 x=0):x=0:=by
 have xpart7_0:=lcombine ι 4 1 (elt 12399655958283915419) (elt 1) part7_0 certpart7_0 xhigh7 xlow7
 have xpart7_1:=lcombine ι 3 1 (elt 6907510793186970840) (elt 9348824697826686675) part7_1 certpart7_1 xpart7_0 xlow7
 have xpart7_2:=lcombine ι 2 1 (elt 16851890254278694235) (elt 10824950339051372551) part7_2 certpart7_2 xpart7_1 xlow7
 have xpart7_3:=lcombine ι 1 1 (elt 6465835359994121592) (elt 10761223304778953013) part7_3 certpart7_3 xpart7_2 xlow7
 have xpart7_4:=lcombine ι 0 1 (elt 16505615542411941983) (elt 15954359989058631312) part7_4 certpart7_4 xpart7_3 xlow7
 have xpart7_5:=lcombine ι 1 1 (elt 9728139194092753445) (elt 16505615542411941983) part7_5 certpart7_5 xlow7 xpart7_4
 have xpart7_6:=lcombine ι 0 1 (elt 8075266451189469823) (elt 6143004495652778415) part7_6 certpart7_6 xpart7_5 xpart7_4
 have xpart7_7:=lcombine ι 1 1 (elt 13757678727653283195) (elt 8075266451189469823) part7_7 certpart7_7 xpart7_4 xpart7_6
 have xpart7_8:=lcombine ι 0 1 (elt 12252617265674704765) (elt 12123952641903740211) part7_8 certpart7_8 xpart7_7 xpart7_6
 have xpart7_9:=lcombine ι 1 1 (elt 17056129190577404606) (elt 12252617265674704765) part7_9 certpart7_9 xpart7_6 xpart7_8
 have xpart7_10:=lcombine ι 0 1 (elt 11859008974274445134) (elt 11083879253663513837) part7_10 certpart7_10 xpart7_9 xpart7_8
 have xpart7_11:=lcombine ι 1 1 (elt 8125616804799831273) (elt 11859008974274445134) part7_11 certpart7_11 xpart7_8 xpart7_10
 have xpart7_12:=lcombine ι 0 1 (elt 14365728108581119506) (elt 5415310463767668565) part7_12 certpart7_12 xpart7_11 xpart7_10
 have xpart7_13:=lcombine ι 1 1 (elt 15128520672419898859) (elt 14365728108581119506) part7_13 certpart7_13 xpart7_10 xpart7_12
 have xpart7_14:=lcombine ι 0 1 (elt 9575702035195892961) (elt 15333266092405101521) part7_14 certpart7_14 xpart7_13 xpart7_12
 have xpart7_15:=lcombine ι 1 1 (elt 17341423500105899630) (elt 9575702035195892961) part7_15 certpart7_15 xpart7_12 xpart7_14
 have xpart7_16:=lcombine ι 0 1 (elt 5036939649224032435) (elt 3783759922713378531) part7_16 certpart7_16 xpart7_15 xpart7_14
 have xpart7_17:=lcombine ι 1 1 (elt 1478097002310183751) (elt 5036939649224032435) part7_17 certpart7_17 xpart7_14 xpart7_16
 have xpart7_18:=lcombine ι 0 1 (elt 17941267446259661569) (elt 9700219062744796814) part7_18 certpart7_18 xpart7_17 xpart7_16
 have nz:ι (elt 14083882271925673990)≠0:=(_root_.map_ne_zero ι).mpr (by decide +kernel)
 change ι (elt 14083882271925673990)*x+0=0 at xpart7_18
 exact (mul_eq_zero.mp (by simpa using xpart7_18:ι (elt 14083882271925673990)*x=0)).resolve_left nz
end ProximityPrize.SubmissionBinaryLower.B6444Field
