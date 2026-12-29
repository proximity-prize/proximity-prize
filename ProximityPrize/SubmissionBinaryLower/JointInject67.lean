import ProximityPrize.SubmissionBinaryLower.GroupOfTerminalJetRank9144
set_option Elab.async false
set_option linter.all false
noncomputable section
section
namespace ProximityPrize.SubmissionBinaryLower.ucw
def low6:List BF64:=[elt 0xd1a5130963a5418d,elt 0xe4eb500ca8e7e954,elt 0x60b3545d0fa0453e,elt 0x5b97c47763182a81,elt 0x57ae11b595aedc48,elt 0x89ac285eb45d26d2,elt 0xabe6d8e0784ce5e9,elt 0x2475e42db56f0e73]
theorem ujt : low6.length <= 7+1 /\ atIndex low6 7 ≠ 0 := by decide +kernel
def high6:List BF64:=[elt 90132330843689587,elt 0x8fa597a3dc8b4b43,elt 0x58f0a3a702d50ccd,elt 0x1359beb49b70c253,elt 0x2b240e1b9c128cca,elt 0x388789c4198c7add,elt 0x5bbcc9bdb68444c8,elt 0x67547a6d39570ecb,elt 0x63245d7bd1e71cf2,elt 0x45429eed535102ec,elt 0x997df94ea5cdf4fa,elt 0x1b1165c97b8257ff,elt 0xba9010faa2cdd07,1]
theorem unA : high6.length <= 13+1 /\ atIndex high6 13 ≠ 0 := by decide +kernel
end ProximityPrize.SubmissionBinaryLower.ucw
namespace ProximityPrize.SubmissionBinaryLower.ucG.uk4
open Polynomial
open scoped Classical BigOperators
variable {F : Type} [Field F]
theorem layers {u v:F[X]} (vn:v≠0) (cop:IsCoprime v u)
  (n:ℕ) (w:Fin (n+1)->F[X]) (pass:∀i,v∣w i->w i=0)
  (z:(∑ i:Fin (n+1),w i*u^i.val*v^(n-i.val))=0): ∀i,w i=0:=by
 induction n with
 | zero=>
  intro i
  simpa [Fin.eq_zero i] using z
 | succ n ih=>
  let w' (i:Fin (n+1)):=w i.castSucc
  let W:=∑i:Fin (n+1),w' i*u^i.val*v^(n-i.val)
  have step:W*v+w (Fin.last (n+1))*u^(n+1)=0:=by
   rw[Fin.sum_univ_castSucc] at z
   simp only[Fin.val_last,Nat.sub_self,pow_zero,mul_one] at z
   refine Eq.trans (congrArg (·+w (Fin.last (n+1))*u^(n+1)) ?_) z
   unfold W
   rw[Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro i _
   rw[Fin.val_castSucc,show n+1-i.val=n-i.val+1 by omega,pow_succ,mul_assoc]
  have wl:w (Fin.last (n+1))=0:=by
   apply pass
   apply cop.pow_right.dvd_of_dvd_mul_right (z:=u^(n+1))
   rw[eq_neg_of_add_eq_zero_right step]
   exact dvd_neg.mpr (dvd_mul_left _ _)
  rw[wl,zero_mul,add_zero] at step
  have ht:=ih w' (fun i=>pass i.castSucc) ((mul_eq_zero.mp step).resolve_right vn)
  intro i
  exact Fin.lastCases (motive:=fun i=>w i=0) wl (fun j=>ht j) i
end ProximityPrize.SubmissionBinaryLower.ucG.uk4
end
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.ucw
private def uAja:List BF64:=[elt 0x8e987a0d3c4aa087,elt 0xaf7d848924655358,elt 0x4df345bcd459dc11,elt 0x393cddb239b3343b,elt 0x3eccaf5d29796257,elt 0xcc39f7dd62b4c883,elt 0xa2bc1b00c8156114,elt 0xf4ab3c47ecb6809d,elt 0x7e2030111e843ae2,elt 0xc08c5d6fe93ce314,elt 0xaef4b15d445e6377,elt 0x81bdb287cd5bb6d3]
private theorem uBaC:combine 4 (elt 0xac146d65da91909b) (elt 1) high7 low7=uAja ++ List.replicate 1 0:=by decide +kernel
private def uAjb:List BF64:=[elt 0x7f49899b1eccbca9,elt 0xc27e3cb2ec79ee22,elt 0xf91b0f5039901981,elt 0x5a23537ab8aa7779,elt 0x2b6b41df9d602f2e,elt 0xf3c386f6e81f18ac,elt 0xf407fe8f15e1991,elt 0x5f2382f862898a6f,elt 0x9756747645c13ab9,elt 0x9f5df6ae30c05bd6,elt 0x9639f2faf666c007]
private theorem uBaD:combine 3 (elt 0x5fdc687806160cd8) (elt 0x81bdb287cd5bb6d3) uAja low7=uAjb ++ List.replicate 1 0:=by decide +kernel
private def uAjg:List BF64:=[elt 0x5e0622dd803b0d7a,elt 0x896c19b4f9f997bb,elt 0x6196fa4a3ba33c32,elt 0xc14fcf10d51f2d73,elt 0x358795e88d1b1c8,elt 0x14d6e0946f03737e,elt 0xc9ed71f65d5a2285,elt 0xd6f1fb9c0c15f304,elt 0xe8fda99b7f772ca5,elt 0x95578b948e013135]
private theorem uBaN:combine 2 (elt 0xe9ddf0e6b026155b) (elt 0x9639f2faf666c007) uAjb low7=uAjg ++ List.replicate 1 0:=by decide +kernel
private def uAjh:List BF64:=[elt 0xd55205a8e65272b0,elt 0x819182e72063bbfd,elt 0x6cda4f690a6df423,elt 0x95740c7affd055a7,elt 0xac538f7d122b12dc,elt 0x5adf5bdbe2dcce4c,elt 0xe171a67903cf0445,elt 0xc90b2601b9347c86,elt 0xdd6945e1568b7690]
private theorem uBaO:combine 1 (elt 0x59bb4300a09c0d78) (elt 0x95578b948e013135) uAjg low7=uAjh ++ List.replicate 1 0:=by decide +kernel
private def uAG4:List BF64:=[elt 0xe9786d413095856e,elt 0x11845912dd926005,elt 0x3ba0f34cf564c253,elt 0x8633c89fb2b3a414,elt 0xd8344d68b86e2cf5,elt 0x6ea40517f5f8eb16,elt 0x9d089049a233c3d9,elt 0x70111c0d81c7127f]
private theorem uBaP:combine 0 (elt 0xe50fb9e2a4a1585f) (elt 0xdd6945e1568b7690) uAjh low7=uAG4 ++ List.replicate 1 0:=by decide +kernel
private def uAji:List BF64:=[elt 0x7326507b451fef67,elt 0x96524b53b35dbe50,elt 0x76288c99e130cd71,elt 0x8d45c82bcabed4fa,elt 0x9bd3af2b9e0b3d6,elt 0x113924ad31610a79,elt 0x2d6e3a1932dfeb34,elt 0x5540560ab102f1af]
private theorem uBaQ:combine 1 (elt 0x87014b0e1d741225) (elt 0xe50fb9e2a4a1585f) low7 uAG4=uAji ++ List.replicate 1 0:=by decide +kernel
private def uAG5:List BF64:=[elt 0xc49acd0c290d1726,elt 0x70aebdabd7d4e279,elt 0x23706301dd047840,elt 0xd77c73d07cd3f412,elt 0xd0f74859be9e13c6,elt 0x531effa87a96e121,elt 0xaa0a0a7c695bd77d]
private theorem uBaR:combine 0 (elt 0x70111c0d81c7127f) (elt 0x5540560ab102f1af) uAji uAG4=uAG5 ++ List.replicate 1 0:=by decide +kernel
private def uAjj:List BF64:=[elt 0xae0b587e438a14bb,elt 0xb08940ad83847caf,elt 0x50aedcf85334b523,elt 0x8d45885b791dd91,elt 0xcec0f278bb4e1c5,elt 0xa342732746137845,elt 0xa840eeb13e54c533]
private theorem uBaS:combine 1 (elt 0xbeed17e957b8d57b) (elt 0x70111c0d81c7127f) uAG4 uAG5=uAjj ++ List.replicate 1 0:=by decide +kernel
private def uAG6:List BF64:=[elt 0x481d40e16b2e6c9d,elt 0x2deed4e5ac450f69,elt 0x9abc6c2548d550a5,elt 0x5483bb20929bf25,elt 0xc9cb53ad0e9fab3e,elt 0xa493a9d493cc3f4e]
private theorem uBaT:combine 0 (elt 0xaa0a0a7c695bd77d) (elt 0xa840eeb13e54c533) uAjj uAG5=uAG6 ++ List.replicate 1 0:=by decide +kernel
private def uAjk:List BF64:=[elt 0x1f7a295e3f964151,elt 0x814f7b383e28311b,elt 0xbdfb7436b8a61c4e,elt 0x653edfb6a82b91b9,elt 0x608cc1762d1853ed,elt 0x99d1d974cfef7ced]
private theorem uBaU:combine 1 (elt 0xecb38b21af897abe) (elt 0xaa0a0a7c695bd77d) uAG5 uAG6=uAjk ++ List.replicate 1 0:=by decide +kernel
private def uAG1:List BF64:=[elt 0xa3d09e91dd856432,elt 0x121f25a27438394e,elt 0x4326813155ff8479,elt 0x4f9ea26d3fa1b409,elt 0xc75d519a13d26612]
private theorem uBaE:combine 0 (elt 0xa493a9d493cc3f4e) (elt 0x99d1d974cfef7ced) uAjk uAG6=uAG1 ++ List.replicate 1 0:=by decide +kernel
private def uAjc:List BF64:=[elt 0xf857c8c74fa894cd,elt 0x9cafbd5fc3d8dee6,elt 0xf9d7f582aa905fba,elt 0xb5a1f4ba9bb27b63,elt 0x4b270c2cdd53e755]
private theorem uBaF:combine 1 (elt 0x70c3fd6ebf09dce9) (elt 0xa493a9d493cc3f4e) uAG6 uAG1=uAjc ++ List.replicate 1 0:=by decide +kernel
private def uAG2:List BF64:=[elt 0xe3f7b1c56e0d65e4,elt 0xf824987266604871,elt 0x7ae261ae447db40,elt 0x84e3ba444ad614e1]
private theorem uBaG:combine 0 (elt 0xc75d519a13d26612) (elt 0x4b270c2cdd53e755) uAjc uAG1=uAG2 ++ List.replicate 1 0:=by decide +kernel
private def uAjd:List BF64:=[elt 0x9d2b529cdf713d47,elt 0xebef2e263d690836,elt 0x6ba9b5f04de4b439,elt 0xd4cab4459c5913d1]
private theorem uBaH:combine 1 (elt 0xd1f34d65b0bde5eb) (elt 0xc75d519a13d26612) uAG1 uAG2=uAjd ++ List.replicate 1 0:=by decide +kernel
private def uAG3:List BF64:=[elt 0x27823d1bca925af3,elt 0x8612938d2af7a19b,elt 0x45e6cdec931440b3]
private theorem uBaI:combine 0 (elt 0x84e3ba444ad614e1) (elt 0xd4cab4459c5913d1) uAjd uAG2=uAG3 ++ List.replicate 1 0:=by decide +kernel
private def uAje:List BF64:=[elt 0xeea0d19a5b5010d9,elt 0x47369e1b9457b244,elt 0x34829d9a3cb0bee3]
private theorem uBaJ:combine 1 (elt 0xf0a91ccb676c5e6e) (elt 0x84e3ba444ad614e1) uAG2 uAG3=uAje ++ List.replicate 1 0:=by decide +kernel
private def uAV4:List BF64:=[elt 0xca31423785c4704c,elt 0xf8fc2faf7a963b01]
private theorem uBaK:combine 0 (elt 0x45e6cdec931440b3) (elt 0x34829d9a3cb0bee3) uAje uAG3=uAV4 ++ List.replicate 1 0:=by decide +kernel
private def uAjf:List BF64:=[elt 0xea0dfca43c0f13e6,elt 0x869e19d7f6604e8e]
private theorem uBaL:combine 1 (elt 0x148341646e44ab47) (elt 0x45e6cdec931440b3) uAG3 uAV4=uAjf ++ List.replicate 1 0:=by decide +kernel
private def uBAt:List BF64:=[elt 0xc374004e848d2006]
private theorem uBaM:combine 0 (elt 0xf8fc2faf7a963b01) (elt 0x869e19d7f6604e8e) uAjf uAV4=uBAt ++ List.replicate 1 0:=by decide +kernel
theorem uCOU {E:Type*} [Field E] [CharP E 2] (ι:BF64 →+* E)
  (x:E) (xlow7:leval ι low7 x=0) (xhigh7:leval ι high7 x=0):x=0:=by
 have xpart7_0:=lcombine ι 4 1 (elt 0xac146d65da91909b) (elt 1) uAja uBaC xhigh7 xlow7
 have xpart7_1:=lcombine ι 3 1 (elt 0x5fdc687806160cd8) (elt 0x81bdb287cd5bb6d3) uAjb uBaD xpart7_0 xlow7
 have xpart7_2:=lcombine ι 2 1 (elt 0xe9ddf0e6b026155b) (elt 0x9639f2faf666c007) uAjg uBaN xpart7_1 xlow7
 have xpart7_3:=lcombine ι 1 1 (elt 0x59bb4300a09c0d78) (elt 0x95578b948e013135) uAjh uBaO xpart7_2 xlow7
 have xpart7_4:=lcombine ι 0 1 (elt 0xe50fb9e2a4a1585f) (elt 0xdd6945e1568b7690) uAG4 uBaP xpart7_3 xlow7
 have xpart7_5:=lcombine ι 1 1 (elt 0x87014b0e1d741225) (elt 0xe50fb9e2a4a1585f) uAji uBaQ xlow7 xpart7_4
 have xpart7_6:=lcombine ι 0 1 (elt 0x70111c0d81c7127f) (elt 0x5540560ab102f1af) uAG5 uBaR xpart7_5 xpart7_4
 have xpart7_7:=lcombine ι 1 1 (elt 0xbeed17e957b8d57b) (elt 0x70111c0d81c7127f) uAjj uBaS xpart7_4 xpart7_6
 have xpart7_8:=lcombine ι 0 1 (elt 0xaa0a0a7c695bd77d) (elt 0xa840eeb13e54c533) uAG6 uBaT xpart7_7 xpart7_6
 have xpart7_9:=lcombine ι 1 1 (elt 0xecb38b21af897abe) (elt 0xaa0a0a7c695bd77d) uAjk uBaU xpart7_6 xpart7_8
 have xpart7_10:=lcombine ι 0 1 (elt 0xa493a9d493cc3f4e) (elt 0x99d1d974cfef7ced) uAG1 uBaE xpart7_9 xpart7_8
 have xpart7_11:=lcombine ι 1 1 (elt 0x70c3fd6ebf09dce9) (elt 0xa493a9d493cc3f4e) uAjc uBaF xpart7_8 xpart7_10
 have xpart7_12:=lcombine ι 0 1 (elt 0xc75d519a13d26612) (elt 0x4b270c2cdd53e755) uAG2 uBaG xpart7_11 xpart7_10
 have xpart7_13:=lcombine ι 1 1 (elt 0xd1f34d65b0bde5eb) (elt 0xc75d519a13d26612) uAjd uBaH xpart7_10 xpart7_12
 have xpart7_14:=lcombine ι 0 1 (elt 0x84e3ba444ad614e1) (elt 0xd4cab4459c5913d1) uAG3 uBaI xpart7_13 xpart7_12
 have xpart7_15:=lcombine ι 1 1 (elt 0xf0a91ccb676c5e6e) (elt 0x84e3ba444ad614e1) uAje uBaJ xpart7_12 xpart7_14
 have xpart7_16:=lcombine ι 0 1 (elt 0x45e6cdec931440b3) (elt 0x34829d9a3cb0bee3) uAV4 uBaK xpart7_15 xpart7_14
 have xpart7_17:=lcombine ι 1 1 (elt 0x148341646e44ab47) (elt 0x45e6cdec931440b3) uAjf uBaL xpart7_14 xpart7_16
 have xpart7_18:=lcombine ι 0 1 (elt 0xf8fc2faf7a963b01) (elt 0x869e19d7f6604e8e) uBAt uBaM xpart7_17 xpart7_16
 have nz:ι (elt 0xc374004e848d2006)≠0:=(_root_.map_ne_zero ι).mpr (by decide +kernel)
 change ι (elt 0xc374004e848d2006)*x+0=0 at xpart7_18
 exact (mul_eq_zero.mp (by simpa using xpart7_18:ι (elt 0xc374004e848d2006)*x=0)).resolve_left nz
end ProximityPrize.SubmissionBinaryLower.ucw
end
