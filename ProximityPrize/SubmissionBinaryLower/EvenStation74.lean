import ProximityPrize.SubmissionBinaryLower.PriceRate74x40
import ProximityPrize.SubmissionBinaryLower.Rates85JoinRow71x781h32
import ProximityPrize.SubmissionBinaryLower.Rates85StationaryP64Fit65
import ProximityPrize.SubmissionBinaryLower.EvenTotal74
import ProximityPrize.SubmissionBinaryLower.BranchP64Cert0x66
import ProximityPrize.SubmissionBinaryLower.BranchE32Cert0x66
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl ube ube.MY
set_option maxHeartbeats 38000000
set_option maxRecDepth 6400
theorem Syu {x:ℕ->ℚ} {z back:ℚ} (b:BAw x z)
 (gate:AMn x z) (dr:DD2 x)
 (w:FXB 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (QY x) (LV x)
   (x 4+x 5) (x 5) (x 6) (x 8-z) z (x 15) (x 16) (x 17) (x 19)):
 195350<=z/\ x 1+(x 4+x 5)<=108829+z/\ 2*x 1+4*(x 4+x 5)<3*z+32500:=by
 simp only[QY,LV] at w
 obtain ⟨j,c,LN,⟨flat,AAO⟩,Mh⟩:=w.1 rfl
 have pg0:=Mh ⟨224498208,107239096,-115101627,56126839,36880999,-64544320,-54025440,1456666,15043643,75076288,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,Sdj⟩⟩
 have pg1:=Mh ⟨164165031,107239096,-132001973,56126839,36880999,-64544320,-54025440,1456666,15043643,75076288,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,M8R⟩⟩
 have K7:=Mh ⟨242476704,121227999,-119017821,63818651,42353644,-74781788,-61741178,1846465,17310661,91115891,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,Sdi⟩⟩
 have ps:=Mh ⟨49418186956,29640489420,-29692604089,15451326300,9270795820,-4918366499,-14215220104,0,3708318289,0,0,50000000000,100,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,Slu⟩⟩
 have K2:=Mh ⟨184007914,121227999,-153895556,63818651,42353644,-74781788,-61741178,1846465,17310661,91115891,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,M8P⟩⟩
 have K6:=Mh ⟨242476704,121227999,-153895556,63818651,42353644,-74781788,-61741178,1846465,17310661,91115891,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,M8Q⟩⟩
 have K3:=Mh ⟨100000000,27366316,-100000000,50924470,33427182,100000000,-49053344,1965190,13766129,-17981386,0,100000000,22185,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,JtR⟩⟩
 have K5:=Mh ⟨33329659264,10980515155,-21632463749,6114180757,4702073118,-6131975375,-6149775033,-298143942,1483303212,6102309341,0,676682936,8000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,M8C⟩⟩
 have K4:=Mh ⟨500000450,391308685,-499999900,193693297,154320520,-348013218,-195069341,20374585,36911204,50,0,5000000000,3476224,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,M8S⟩⟩
 norm_num[Ka.total,Ka.offset] at pg0 pg1 K7 ps K2 K6 K3 K5 K4
 have MG:=(LN.CLy rfl).1
 cases flat
 .have w0:=AAO ⟨-41852423,-73778485,30609576,18914689,-9897803,-22842762,6800069,0,-10492696,10590105,10590105,-13776892⟩ (by unfold A8M.eligible;rw[if_neg (by decide)];exact ⟨by decide,Or.inl rfl⟩)
  have w1:=AAO ⟨-54475607,-88502303,32246323,18460210,6443582,-19576194,6786479,0,-18236899,18306049,18306049,-24351248⟩ (by unfold A8M.eligible;rw[if_neg (by decide)];exact ⟨by decide,Or.inr (Or.inl rfl)⟩)
  have w2:=AAO ⟨-56564734,100000000,44693814,26816288,-24520084,-34081441,7161387,-1245188,-10197310,10404842,10404842,-20809684⟩ (by unfold A8M.eligible;rw[if_neg (by decide)];exact ⟨by decide,Or.inr (Or.inr (Or.inl rfl))⟩)
  have wa6:=AAO ⟨-69018393,-44923180,12344199,10117405,-20912516,-8568324,6701436,20912519,-8519910,8519916,8519918,-10068987⟩ (by unfold A8M.eligible;rw[if_neg (by decide)];exact ⟨by decide,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))⟩)
  have wa7:=AAO ⟨-88854999,-25572708,7840745,5078427,-12579181,-4738443,5035925,19793090,-5439642,5439648,5439650,-5779622⟩ (by unfold A8M.eligible;rw[if_neg (by decide)];exact ⟨by decide,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))⟩)
  have wa8:=AAO ⟨0,0,0,0,0,0,0,0,0,100000000,0,0⟩ (by unfold A8M.eligible;rw[if_neg (by decide)];exact ⟨by decide,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))⟩)
  norm_num[A8M.total] at w1 w2 wa6 wa7 wa8
  refine ⟨?_,?_,?_⟩
  .rcases LN.EV5 rfl with hprice32x730|hprice32x731|⟨hprice32x732a0,hprice32x732a10|hprice32x732a11⟩
   .rcases LN.Dth rfl with huAA30|huAA31|⟨huAA32a0,huAA32a1⟩|huAA33
    .linarith only[b.n1,b.n3,b.Nh,b.Tb,b.PE,b.OY,b.NI,b.Ox,b.Oa,b.r0,b.r1,K2,w1,huAA30,wa6,LN.Kw,LN.cc,gate.AY1,wa8]
    .linarith only[hprice32x730,huAA31]
    .linarith only[b.n1,b.n3,b.Nh,b.Tb,b.PE,b.OY,b.NI,b.Ox,b.Oa,b.r0,b.r1,K2,w1,huAA32a0,wa6,LN.Kw,LN.cc,gate.AY1,wa8]
    .linarith only[b.n1,b.n3,b.p8,b.Nh,b.Tb,b.PE,b.OY,b.NI,b.Ox,b.Oa,b.r0,K2,w1,hprice32x730,huAA33,wa6,LN.cc,gate.AY1,wa8]
   .linarith only[b.n0,b.n1,b.n3,b.p9,b.Ns,b.PE,b.Ox,b.Oa,b.r0,b.r3,gate.AEZ,LN.cc,LN.Kw,MG,K4,hprice32x731]
   .linarith only[b.n1,b.n3,b.p9,b.Nh,b.Ns,b.Tb,b.PE,b.OY,b.NI,b.Ox,b.Oa,b.r0,K2,w1,hprice32x732a0,wa6,LN.cc,gate.AY1,wa8]
   .linarith only[b.n1,b.n3,b.p8,b.p9,b.Nh,b.Tb,b.PE,b.OY,b.NI,b.Ox,b.Oa,b.r0,K2,w1,hprice32x732a11,wa6,LN.cc,gate.AY1,wa8]
  .rcases LN.EV5 rfl with hprice32x730|hprice32x731|⟨hprice32x732a0,hprice32x732a10|hprice32x732a11⟩
   .rcases LN.Dth rfl with huAA30|huAA31|⟨huAA32a0,huAA32a1⟩|huAA33
    .rcases gate.BTg with hcrossEven750|hcrossEven751
     .linarith only[b.n0,b.n1,b.Nh,b.Ns,b.Tb,b.PE,b.OY,b.NI,b.Ox,b.Oa,b.r0,gate.ATI,LN.cc,LN.Kw,w1,K2,hcrossEven750,huAA30]
     .linarith only[b.n1,b.n3,b.Nh,b.Tb,b.PE,b.OY,b.NI,b.Ox,b.Oa,b.r0,b.r1,K2,w1,huAA30,wa6,LN.Kw,LN.cc,gate.AY1,wa8]
    .linarith only[hprice32x730,huAA31]
    .rcases gate.BTg with hcrossEven750|hcrossEven751
     .linarith only[b.n0,b.Nh,b.Ns,b.Tb,b.PE,b.OY,b.NI,b.Ox,b.Oa,b.r0,gate.ATI,LN.cc,LN.Kw,w1,K6,K5,hcrossEven750,huAA32a0]
     .linarith only[b.n1,b.n3,b.Nh,b.Tb,b.PE,b.OY,b.NI,b.Ox,b.Oa,b.r0,b.r1,K2,w1,huAA32a0,wa6,LN.Kw,LN.cc,gate.AY1,wa8]
    .rcases gate.BTg with hcrossEven750|hcrossEven751
     .linarith only[b.n0,b.p9,b.Nh,b.Ns,b.Tb,b.PE,b.OY,b.NI,b.Ox,b.Oa,b.r0,gate.ATI,LN.cc,w1,K2,hcrossEven750,hprice32x730,huAA33]
     .linarith only[b.n1,b.n3,b.Nh,b.Tb,b.PE,b.OY,b.NI,b.Ox,b.Oa,b.r0,b.r1,K2,K3,w1,huAA33,wa6,LN.cc,gate.AY1,wa8]
   .linarith only[b.n0,b.n1,b.n3,b.p9,b.Ns,b.PE,b.Ox,b.Oa,b.r0,b.r3,gate.AEZ,LN.cc,LN.Kw,MG,K4,hprice32x731]
   .rcases gate.BTg with hcrossEven750|hcrossEven751
    .linarith only[b.n0,b.p9,b.Nh,b.Ns,b.Tb,b.PE,b.OY,b.NI,b.Ox,b.Oa,b.r0,gate.APS,gate.ATI,LN.cc,w1,K2,hcrossEven750,hprice32x732a0]
    .linarith only[b.n1,b.n3,b.p8,b.Nh,b.Tb,b.PE,b.OY,b.NI,b.Ox,b.Oa,b.r0,b.r1,K2,w1,hprice32x732a0,wa6,LN.cc,gate.AY1,wa8]
   .rcases gate.BTg with hcrossEven750|hcrossEven751
    .linarith only[b.n0,b.p9,b.Nh,b.Ns,b.Tb,b.PE,b.OY,b.NI,b.Ox,b.Oa,b.r0,gate.APS,gate.ATI,LN.cc,w1,K2,hcrossEven750,hprice32x732a11]
    .linarith only[b.n1,b.n3,b.Nh,b.Tb,b.PE,b.OY,b.NI,b.Ox,b.Oa,b.r0,b.r1,K2,w1,hprice32x732a0,hprice32x732a11,wa6,LN.cc,gate.AY1,wa8]
  .rcases LN.EV5 rfl with hprice32x730|hprice32x731|⟨hprice32x732a0,hprice32x732a10|hprice32x732a11⟩
   .rcases LN.Dth rfl with huAA30|huAA31|⟨huAA32a0,huAA32a1⟩|huAA33
    .linarith only[b.n0,b.n3,b.Nh,b.Ns,b.Tb,b.PE,b.OY,b.NI,b.Ox,b.Oa,b.r0,gate.ATI,LN.cc,LN.Kw,w1,K2,K3,huAA30]
    .linarith only[hprice32x730,huAA31]
    .linarith only[b.n0,b.n3,b.Nh,b.Ns,b.Tb,b.PE,b.OY,b.NI,b.Ox,b.Oa,b.r0,gate.ATI,LN.cc,LN.Kw,w1,K6,K3,huAA32a0]
    .linarith! [b.n0,b.n3,b.Nh,b.Ns,b.Tb,b.PE,b.OY,b.NI,b.Ox,b.Oa,b.r0,LN.cc,gate.AAk,gate.AM3,gate.Azd,gate.AP7,gate.APS,gate.A5c,gate.AZF,gate.BSB,gate.AMo,gate.AMw,gate.Asj,gate.AEZ,gate.ATI,gate.AY1,gate.AhO,gate.AOL,gate.AfW]
   .linarith only[b.n0,b.n1,b.n3,b.p9,b.Ns,b.PE,b.Ox,b.Oa,b.r0,b.r2,gate.AEZ,LN.cc,LN.Kw,MG,K4,hprice32x731]
   .rcases LN.HTI rfl with lo|⟨hi,_⟩
    .linarith! [b.n0,b.n1,b.n3,b.p9,b.Nh,b.Ns,b.Tb,b.PE,b.OY,b.NI,b.Ox,b.Oa,b.r0,LN.cc,gate.AAk,gate.AM3,gate.Azd,gate.AP7,gate.APS,gate.A5c,gate.AZF,gate.BSB,gate.AMo,gate.AMw,gate.Asj,gate.AEZ,gate.ATI,gate.AY1,gate.AhO,gate.AOL,gate.AfW]
    .linarith only[b.n3,b.p9,b.Nh,b.Ns,b.Tb,b.PE,b.OY,b.NI,b.Ox,b.Oa,b.r0,K2,w1,hi,wa7,LN.cc,gate.APS,gate.AY1,wa8]
   .linarith only[b.n3,b.p9,b.Nh,b.Ns,b.Tb,b.PE,b.OY,b.NI,b.Ox,b.Oa,b.r0,K2,w1,hprice32x732a11,wa7,LN.cc,gate.APS,gate.AY1,wa8]
 have wn:=AAO ⟨-96000000,0,22000000,26000000,0,-26000000,4000000,0,0,0,-48000000,0⟩ (by unfold A8M.eligible;rw[if_pos rfl])
 norm_num[A8M.total] at wn
 exfalso
 linarith only[b.n0,b.n1,b.p9,b.Ns,b.PE,b.OY,b.Ox,b.Oa,b.r0,b.r3,gate.ATI,LN.Kw,MG,ps,K3,K5,wn]
end ProximityPrize.SubmissionBinaryLower.T60
