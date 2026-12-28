import ProximityPrize.SubmissionBinaryLower.GroupOfTerminalJetRank9144
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.ucw
private def al:List BF64:=[elt 0x8e987a0d3c4aa087,elt 0xaf7d848924655358,elt 0x4df345bcd459dc11,elt 0x393cddb239b3343b,elt 0x3eccaf5d29796257,elt 0xcc39f7dd62b4c883,elt 0xa2bc1b00c8156114,elt 0xf4ab3c47ecb6809d,elt 0x7e2030111e843ae2,elt 0xc08c5d6fe93ce314,elt 0xaef4b15d445e6377,elt 0x81bdb287cd5bb6d3]
private theorem aG:combine 4 (elt 0xac146d65da91909b) (elt 1) high7 low7=al ++ List.replicate 1 0:=by decide +kernel
private def am:List BF64:=[elt 0x7f49899b1eccbca9,elt 0xc27e3cb2ec79ee22,elt 0xf91b0f5039901981,elt 0x5a23537ab8aa7779,elt 0x2b6b41df9d602f2e,elt 0xf3c386f6e81f18ac,elt 0xf407fe8f15e1991,elt 0x5f2382f862898a6f,elt 0x9756747645c13ab9,elt 0x9f5df6ae30c05bd6,elt 0x9639f2faf666c007]
private theorem aH:combine 3 (elt 0x5fdc687806160cd8) (elt 0x81bdb287cd5bb6d3) al low7=am ++ List.replicate 1 0:=by decide +kernel
private def ao:List BF64:=[elt 0x5e0622dd803b0d7a,elt 0x896c19b4f9f997bb,elt 0x6196fa4a3ba33c32,elt 0xc14fcf10d51f2d73,elt 0x358795e88d1b1c8,elt 0x14d6e0946f03737e,elt 0xc9ed71f65d5a2285,elt 0xd6f1fb9c0c15f304,elt 0xe8fda99b7f772ca5,elt 0x95578b948e013135]
private theorem aI:combine 2 (elt 0xe9ddf0e6b026155b) (elt 0x9639f2faf666c007) am low7=ao ++ List.replicate 1 0:=by decide +kernel
private def ap:List BF64:=[elt 0xd55205a8e65272b0,elt 0x819182e72063bbfd,elt 0x6cda4f690a6df423,elt 0x95740c7affd055a7,elt 0xac538f7d122b12dc,elt 0x5adf5bdbe2dcce4c,elt 0xe171a67903cf0445,elt 0xc90b2601b9347c86,elt 0xdd6945e1568b7690]
private theorem aJ:combine 1 (elt 0x59bb4300a09c0d78) (elt 0x95578b948e013135) ao low7=ap ++ List.replicate 1 0:=by decide +kernel
private def a7:List BF64:=[elt 0xe9786d413095856e,elt 0x11845912dd926005,elt 0x3ba0f34cf564c253,elt 0x8633c89fb2b3a414,elt 0xd8344d68b86e2cf5,elt 0x6ea40517f5f8eb16,elt 0x9d089049a233c3d9,elt 0x70111c0d81c7127f]
private theorem aK:combine 0 (elt 0xe50fb9e2a4a1585f) (elt 0xdd6945e1568b7690) ap low7=a7 ++ List.replicate 1 0:=by decide +kernel
private def aq:List BF64:=[elt 0x7326507b451fef67,elt 0x96524b53b35dbe50,elt 0x76288c99e130cd71,elt 0x8d45c82bcabed4fa,elt 0x9bd3af2b9e0b3d6,elt 0x113924ad31610a79,elt 0x2d6e3a1932dfeb34,elt 0x5540560ab102f1af]
private theorem aL:combine 1 (elt 0x87014b0e1d741225) (elt 0xe50fb9e2a4a1585f) low7 a7=aq ++ List.replicate 1 0:=by decide +kernel
private def a8:List BF64:=[elt 0xc49acd0c290d1726,elt 0x70aebdabd7d4e279,elt 0x23706301dd047840,elt 0xd77c73d07cd3f412,elt 0xd0f74859be9e13c6,elt 0x531effa87a96e121,elt 0xaa0a0a7c695bd77d]
private theorem aM:combine 0 (elt 0x70111c0d81c7127f) (elt 0x5540560ab102f1af) aq a7=a8 ++ List.replicate 1 0:=by decide +kernel
private def av:List BF64:=[elt 0xae0b587e438a14bb,elt 0xb08940ad83847caf,elt 0x50aedcf85334b523,elt 0x8d45885b791dd91,elt 0xcec0f278bb4e1c5,elt 0xa342732746137845,elt 0xa840eeb13e54c533]
private theorem aN:combine 1 (elt 0xbeed17e957b8d57b) (elt 0x70111c0d81c7127f) a7 a8=av ++ List.replicate 1 0:=by decide +kernel
private def a9:List BF64:=[elt 0x481d40e16b2e6c9d,elt 0x2deed4e5ac450f69,elt 0x9abc6c2548d550a5,elt 0x5483bb20929bf25,elt 0xc9cb53ad0e9fab3e,elt 0xa493a9d493cc3f4e]
private theorem aO:combine 0 (elt 0xaa0a0a7c695bd77d) (elt 0xa840eeb13e54c533) av a8=a9 ++ List.replicate 1 0:=by decide +kernel
private def aw:List BF64:=[elt 0x1f7a295e3f964151,elt 0x814f7b383e28311b,elt 0xbdfb7436b8a61c4e,elt 0x653edfb6a82b91b9,elt 0x608cc1762d1853ed,elt 0x99d1d974cfef7ced]
private theorem aP:combine 1 (elt 0xecb38b21af897abe) (elt 0xaa0a0a7c695bd77d) a8 a9=aw ++ List.replicate 1 0:=by decide +kernel
private def ab:List BF64:=[elt 0xa3d09e91dd856432,elt 0x121f25a27438394e,elt 0x4326813155ff8479,elt 0x4f9ea26d3fa1b409,elt 0xc75d519a13d26612]
private theorem aQ:combine 0 (elt 0xa493a9d493cc3f4e) (elt 0x99d1d974cfef7ced) aw a9=ab ++ List.replicate 1 0:=by decide +kernel
private def aA:List BF64:=[elt 0xf857c8c74fa894cd,elt 0x9cafbd5fc3d8dee6,elt 0xf9d7f582aa905fba,elt 0xb5a1f4ba9bb27b63,elt 0x4b270c2cdd53e755]
private theorem aR:combine 1 (elt 0x70c3fd6ebf09dce9) (elt 0xa493a9d493cc3f4e) a9 ab=aA ++ List.replicate 1 0:=by decide +kernel
private def ai:List BF64:=[elt 0xe3f7b1c56e0d65e4,elt 0xf824987266604871,elt 0x7ae261ae447db40,elt 0x84e3ba444ad614e1]
private theorem aS:combine 0 (elt 0xc75d519a13d26612) (elt 0x4b270c2cdd53e755) aA ab=ai ++ List.replicate 1 0:=by decide +kernel
private def aB:List BF64:=[elt 0x9d2b529cdf713d47,elt 0xebef2e263d690836,elt 0x6ba9b5f04de4b439,elt 0xd4cab4459c5913d1]
private theorem aT:combine 1 (elt 0xd1f34d65b0bde5eb) (elt 0xc75d519a13d26612) ab ai=aB ++ List.replicate 1 0:=by decide +kernel
private def aj:List BF64:=[elt 0x27823d1bca925af3,elt 0x8612938d2af7a19b,elt 0x45e6cdec931440b3]
private theorem aU:combine 0 (elt 0x84e3ba444ad614e1) (elt 0xd4cab4459c5913d1) aB ai=aj ++ List.replicate 1 0:=by decide +kernel
private def aC:List BF64:=[elt 0xeea0d19a5b5010d9,elt 0x47369e1b9457b244,elt 0x34829d9a3cb0bee3]
private theorem aV:combine 1 (elt 0xf0a91ccb676c5e6e) (elt 0x84e3ba444ad614e1) ai aj=aC ++ List.replicate 1 0:=by decide +kernel
private def ak:List BF64:=[elt 0xca31423785c4704c,elt 0xf8fc2faf7a963b01]
private theorem aW:combine 0 (elt 0x45e6cdec931440b3) (elt 0x34829d9a3cb0bee3) aC aj=ak ++ List.replicate 1 0:=by decide +kernel
private def aD:List BF64:=[elt 0xea0dfca43c0f13e6,elt 0x869e19d7f6604e8e]
private theorem aX:combine 1 (elt 0x148341646e44ab47) (elt 0x45e6cdec931440b3) aj ak=aD ++ List.replicate 1 0:=by decide +kernel
private def aF:List BF64:=[elt 0xc374004e848d2006]
private theorem aY:combine 0 (elt 0xf8fc2faf7a963b01) (elt 0x869e19d7f6604e8e) aD ak=aF ++ List.replicate 1 0:=by decide +kernel
theorem Ke4 {E:Type*} [Field E] [CharP E 2] (ι:BF64 →+* E)
  (x:E) (b9:leval ι low7 x=0) (bF:leval ι high7 x=0):x=0:=by
 have bA:=lcombine ι 4 1 (elt 0xac146d65da91909b) (elt 1) al aG bF b9
 have bB:=lcombine ι 3 1 (elt 0x5fdc687806160cd8) (elt 0x81bdb287cd5bb6d3) am aH bA b9
 have bE:=lcombine ι 2 1 (elt 0xe9ddf0e6b026155b) (elt 0x9639f2faf666c007) ao aI bB b9
 have bx:=lcombine ι 1 1 (elt 0x59bb4300a09c0d78) (elt 0x95578b948e013135) ap aJ bE b9
 have ba:=lcombine ι 0 1 (elt 0xe50fb9e2a4a1585f) (elt 0xdd6945e1568b7690) a7 aK bx b9
 have bD:=lcombine ι 1 1 (elt 0x87014b0e1d741225) (elt 0xe50fb9e2a4a1585f) aq aL b9 ba
 have be:=lcombine ι 0 1 (elt 0x70111c0d81c7127f) (elt 0x5540560ab102f1af) a8 aM bD ba
 have bu:=lcombine ι 1 1 (elt 0xbeed17e957b8d57b) (elt 0x70111c0d81c7127f) av aN ba be
 have bf:=lcombine ι 0 1 (elt 0xaa0a0a7c695bd77d) (elt 0xa840eeb13e54c533) a9 aO bu be
 have bC:=lcombine ι 1 1 (elt 0xecb38b21af897abe) (elt 0xaa0a0a7c695bd77d) aw aP be bf
 have aZ:=lcombine ι 0 1 (elt 0xa493a9d493cc3f4e) (elt 0x99d1d974cfef7ced) ab aQ bC bf
 have bm:=lcombine ι 1 1 (elt 0x70c3fd6ebf09dce9) (elt 0xa493a9d493cc3f4e) aA aR bf aZ
 have a_:=lcombine ι 0 1 (elt 0xc75d519a13d26612) (elt 0x4b270c2cdd53e755) ai aS bm aZ
 have bo:=lcombine ι 1 1 (elt 0xd1f34d65b0bde5eb) (elt 0xc75d519a13d26612) aB aT aZ a_
 have b7:=lcombine ι 0 1 (elt 0x84e3ba444ad614e1) (elt 0xd4cab4459c5913d1) aj aU bo a_
 have bq:=lcombine ι 1 1 (elt 0xf0a91ccb676c5e6e) (elt 0x84e3ba444ad614e1) aC aV a_ b7
 have bl:=lcombine ι 0 1 (elt 0x45e6cdec931440b3) (elt 0x34829d9a3cb0bee3) ak aW bq b7
 have bt:=lcombine ι 1 1 (elt 0x148341646e44ab47) (elt 0x45e6cdec931440b3) aD aX b7 bl
 have bj:=lcombine ι 0 1 (elt 0xf8fc2faf7a963b01) (elt 0x869e19d7f6604e8e) aF aY bt bl
 have nz:ι (elt 0xc374004e848d2006)≠0:=(_root_.map_ne_zero ι).mpr (by decide +kernel)
 change ι (elt 0xc374004e848d2006)*x+0=0 at bj
 exact (mul_eq_zero.mp (by simpa using bj:ι (elt 0xc374004e848d2006)*x=0)).resolve_left nz
end ProximityPrize.SubmissionBinaryLower.ucw
