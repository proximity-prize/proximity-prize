import ProximityPrize.SubmissionBinaryLower.TerminalCompanion6407
import ProximityPrize.SubmissionBinaryLower.BetaLocal0Step63
set_option Elab.async false
set_option linter.all false
noncomputable section
open ProximityPrize.SubmissionBinaryLower.CutSumF
section ProofsBetaTapeOne70
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 12500000
private noncomputable abbrev _root_.Jq1:=(_n 0)
private noncomputable abbrev _root_.JqL:=(_L (_le Jq1 (_v 0)))
private noncomputable abbrev _root_.Jq9:=(_n 1)
private noncomputable abbrev _root_.Jqp:=(_L (_le Jq1 (_s Jq9 (_v 0))))
private noncomputable abbrev _root_.Jqw:=(_L (_le Jq1 (_s (_v 1) (_v 0))))
private noncomputable abbrev _root_.JqZ:=(_L (_le Jq1 (_v 1)))
private noncomputable abbrev _root_.Jq1Z:=(_L (_le Jq1 (_v 3)))
private noncomputable abbrev _root_.Jq1P:=(_L (_le Jq1 (_a (_v 4) Jq9)))
private noncomputable abbrev _root_.Jq15:=(_s (_a (_m 8 (_v 1)) (_m 20 (_v 5))) (_m 8 (_v 6)))
private noncomputable abbrev _root_.Jq10:=(_L (_le Jq1 (_v 7)))
private noncomputable abbrev _root_.Jq1i:=(_L (_le Jq1 (_v 8)))
private noncomputable abbrev _root_.Jqh:=(_le Jq1 (_g (_v 6)))
private noncomputable abbrev _root_.Jqo:=(_le Jq1 (_s (_v 6) Jq9))
private noncomputable abbrev _root_.Jq1T:=(_L (_al (_bo Jqh (_le Jq1 (_g (_v 8)))) (_bo Jqo (_le Jq1 (_s (_v 8) Jq9)))))
private noncomputable abbrev _root_.Jqx:=(_m 4 (_v 1))
private noncomputable abbrev _root_.Jq1y:=(_m 4 (_v 4))
private noncomputable abbrev _root_.Jq2a:=(_g Jq9)
private noncomputable abbrev _root_.JqC:=(_m 1003588 (_v 0))
private noncomputable abbrev _root_.Jqb:=(_L _0)
private theorem uDJb {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:wdd j a ρ τ y t φ) (lev:True):
 0  <=  315536*((8*a+20*ρ-8*τ))+1475712*(H)-190726*(y)-1473322*(τ)+2761709*((ucQ 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))+6291243:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol⟩:=s.z rfl
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have f0:0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ/\0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1:0 <= (a+y+ρ-2*τ)-a-y-ρ+2*τ/\0 <= -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f4:0 <= (a%2)/\0 <= 1-(a%2):=by omega
 have f5:0 <= a-(a%2):=by clear*-ha;omega
 have f7:0 <= a:=by clear*-ha;omega
 have f9:0 <= i:=by clear*-hn;omega
 have f10:0 <= m:=by clear*-mn;omega
 have f11:0 <= (τ)-2*(τ/2)/\0 <= 1-(τ)+2*(τ/2):=by omega
 have f12:0 <= (ρ)-2*(ρ/2)/\0 <= 1-(ρ)+2*(ρ/2):=by omega
 have f13:0 <= H+1:=by clear*-mh;omega
 have f14:0 <= (8*a+20*ρ-8*τ)+12:=by clear*-d;omega
 have f15:0 <= (ucQ 1 τ):=by unfold ucQ;split_ifs<;>omega
 have f16:0 <= (ucQ 1 τ)-τ+1:=by unfold ucQ;split_ifs<;>omega
 have f18:0 <= y/\0 <= 1-y:=by clear*-hy;split_ifs at hy<;>omega
 have f19:0 <= -τ/\0 <= -y\/0 <= τ-1/\0 <= y-1:=by clear*-hy;split_ifs at hy<;>omega
 have f20:0 <= -τ\/0 <= (8*a+20*ρ-8*τ)+4*H-4*a+16\/0 <= (8*a+20*ρ-8*τ)-a-16*τ-3*H+13\/0 <= (8*a+20*ρ-8*τ)-3*a-32*τ+20:=by clear*-hp;omega
 have f21:0 <= τ-1\/0 <= (8*a+20*ρ-8*τ)-a+13:=by clear*-pol;omega
 have f22:0 <= -τ\/0 <= (8*a+20*ρ-8*τ)-a\/0 <= (8*a+20*ρ-8*τ)-4*a+4*H+(16):=by clear*-pol;omega
 have f98:0 <= (ucQ 1 τ):=by have hh:=s.ht;clear*-hh;unfold ucQ;split_ifs<;>omega
 have f111:0 <= 2*t-a-H-y/\0 <= a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have f112:0 <= τ:=by exact s.ht
 have f102:0 <= 1-τ\/0 <= τ-3\/0 <= (ucQ 1 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold ucQ;split_ifs<;>omega
 by_contra! bad64
 have bad:0 <= -1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)-190726*(y)-1473322*(τ)+2761709*((ucQ 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))+6291243):=by clear*-bad64;omega
 exact _go 120 (_B 4 (_B 2 (_B 1 (_L (a%2)) (_L (a))) (_B 3 (_L (i)) (_L (m)))) (_B 6 (_B 5 (_L (H)) (_L (ρ))) (_B 7 (_L (τ)) (_B 8 (_L (((ucQ 1 τ)))) (_L (y)))))) (_B 8 (_B 4 (_B 2 (_B 1 JqL Jqp) (_B 3 Jqw JqZ)) (_B 6 (_B 5 (_L (_le Jq1 (_v 2))) Jq1Z) (_B 7 Jq1P (_L (_le Jq1 (_a Jq15 (_n 12))))))) (_B 12 (_B 10 (_B 9 Jq10 (_L (_le Jq1 (_a (_s (_v 7) (_v 6)) Jq9)))) (_B 11 Jq1i (_L (_le Jq1 (_s Jq9 (_v 8)))))) (_B 14 (_B 13 Jq1T (_L (_al Jqh (_al (_le Jq1 (_s Jq15 (_v 1))) (_le Jq1 (_a (_a (_s Jq15 Jqx) Jq1y) (_n 16))))))) (_B 15 (_L (_le Jq1 (_s Jq2a (_a (_s (_a (_a (_a (_s (_s (_a (_m 315536 Jq15) (_m 1475712 (_v 4))) (_m 190726 (_v 8))) (_m 1473322 (_v 6))) (_m 2761709 (_v 7))) (_m 56791 (_v 2))) (_m 224671 (_v 3))) JqC) (_n 6291243))))) (_B 16 Jqb Jqb))))) (_J 12 (_V 9 0xddd70a103d411038102e9060e3c59eca838c2a23ed0e201342403871684800e180db67c385010e) (_E (_v 5) (-1) (_J 13 (_Z 12 13) (_J 13 (_V 10 0x1812d003900610e10e11acc7703812684800e34517ca838b76d9a60e26c087543889d9f800e185ffd64385070e) (_V 10 0xe12d00390ddd70a103d411038105a1200e34255828c02e9060e2ca88fb43880200000e1c0db67c385010e))) (_V 10 0x624bcf049006eeb80e108b0fe03837a82200e085d20c038b01511f6812244b6ef4387b424000e186db3e0385080e))) 15 ⟨⟨⟨⟨f4.1,f4.2⟩,⟨f5,f7⟩⟩,⟨⟨f9,f10⟩,⟨f13,f14⟩⟩⟩,⟨⟨⟨f15,f16⟩,⟨f18.1,f18.2⟩⟩,⟨⟨f19,f22⟩,⟨bad,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private noncomputable abbrev _root_.Jqk:=(_a (_s (_v 0) (_v 1)) (_m 2 (_v 2)))
private noncomputable abbrev _root_.Jq1G:=(_B 1 (_L (_le Jq1 Jqk)) (_L (_le Jq1 (_g Jqk))))
private noncomputable abbrev _root_.Jqj:=(_s (_s (_s (_m 2 (_v 3)) (_v 1)) (_v 4)) (_v 5))
private noncomputable abbrev _root_.Jq1S:=(_B 5 Jqw (_L (_le Jq1 Jqj)))
private noncomputable abbrev _root_.Jq7:=(_B 4 (_B 2 Jq1G (_B 3 JqL Jqp)) (_B 6 Jq1S (_B 7 (_L (_le Jq1 (_g Jqj))) JqZ)))
private noncomputable abbrev _root_.JqQ:=(_L (_le Jq1 (_v 6)))
private noncomputable abbrev _root_.Jqd:=(_a (_m 8 (_v 1)) (_m 20 (_v 9)))
private noncomputable abbrev _root_.Jq1c:=(_s Jqd (_m 8 (_v 6)))
private noncomputable abbrev _root_.Jq2l:=(_L (_le Jq1 (_v 10)))
private noncomputable abbrev _root_.Jq2t:=(_le Jq1 (_s (_v 6) (_n 3)))
private noncomputable abbrev _root_.JqF:=(_L (_le Jq1 (_v 5)))
private noncomputable abbrev _root_.JqO:=(_L (_le Jq1 (_s Jq9 (_v 5))))
private noncomputable abbrev _root_.Jq1I:=(_le Jq1 (_g (_v 5)))
private noncomputable abbrev _root_.JqB:=(_L (_al (_bo Jqh Jq1I) (_bo Jqo (_le Jq1 (_s (_v 5) Jq9)))))
private noncomputable abbrev _root_.Jq1H:=(_bo (_le Jq1 (_s (_s (_v 4) (_v 1)) Jq9)) Jqo)
private noncomputable abbrev _root_.Jq17:=(_al Jqo (_al (_le Jq1 (_s Jq2a (_v 6))) (_al (_le Jq1 (_s (_v 1) (_n 8))) (_al (_le Jq1 (_s (_n 6) (_v 1))) (_le Jq1 (_s (_v 4) (_n 5)))))))
private noncomputable abbrev _root_.Jq23:=(_m 56791 (_v 7))
private noncomputable abbrev _root_.Jq1X:=(_m 224671 (_v 8))
private noncomputable abbrev _root_.JqN:=(_s (_a (_m 2 (_v 1)) (_m 5 (_v 9))) (_m 2 (_v 6)))
private noncomputable abbrev _root_.Jq1k:=(_a (_v 1) (_v 5))
private theorem uDJc {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:wdd j a ρ τ y t φ) (lev:True):
 0  <=  315536*((8*a+20*ρ-8*τ))+1475712*(H)-190726*(y)-1473322*(τ)+2761709*((ucQ 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))+3002490:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have f0:0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ/\0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1:0 <= (a+y+ρ-2*τ)-a-y-ρ+2*τ/\0 <= -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f2:0 <= (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)/\0 <= -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have f3:0 <= (a%2)-a+2*(a/2)/\0 <= -((a%2)-a+2*(a/2)):=by omega
 have f4:0 <= (a%2)/\0 <= 1-(a%2):=by omega
 have f5:0 <= a-(a%2):=by clear*-ha;omega
 have f6:0 <= 2*t-a-H-y/\0 <= -(2*t-a-H-y):=by clear*-tt0;omega
 have f7:0 <= a:=by clear*-ha;omega
 have f8:0 <= τ:=by clear*-ht;omega
 have f9:0 <= i:=by clear*-hn;omega
 have f10:0 <= m:=by clear*-mn;omega
 have f11:0 <= (τ)-2*(τ/2)/\0 <= 1-(τ)+2*(τ/2):=by omega
 have f13:0 <= H+1:=by clear*-mh;omega
 have f14:0 <= (8*a+20*ρ-8*τ)+8:=by clear*-d;omega
 have f15:0 <= (ucQ 1 τ):=by unfold ucQ;split_ifs<;>omega
 have f16:0 <= (ucQ 1 τ)-τ+1:=by unfold ucQ;split_ifs<;>omega
 have f17:0 <= 1-τ\/0 <= τ-3\/0 <= (ucQ 1 τ)-τ:=by unfold ucQ;split_ifs<;>omega
 have f18:0 <= y/\0 <= 1-y:=by clear*-hy;split_ifs at hy<;>omega
 have f19:0 <= -τ/\0 <= -y\/0 <= τ-1/\0 <= y-1:=by clear*-hy;split_ifs at hy<;>omega
 have f20:0 <= -τ\/0 <= (8*a+20*ρ-8*τ)+4*H-4*a+12\/0 <= (8*a+20*ρ-8*τ)-a-16*τ-3*H+11\/0 <= (8*a+20*ρ-8*τ)-3*a-32*τ+15:=by clear*-hp;omega
 have f21:0 <= τ-1\/0 <= (8*a+20*ρ-8*τ)-a+11:=by clear*-pol;omega
 have f22:0 <= -τ\/0 <= (8*a+20*ρ-8*τ)-a\/0 <= (8*a+20*ρ-8*τ)-4*a+4*H+(12):=by clear*-pol;omega
 have f25:0 <= (8*a+20*ρ-8*τ)+7\/0 <= H-a-1/\0 <= τ-1:=by clear*-d pos;omega
 have f26:0 <= (8*a+20*ρ-8*τ)-(-3)\/0 <= (-5)-(8*a+20*ρ-8*τ)\/0 <= τ-(1)\/0 <= (-1)-τ\/0 <= a-(8)\/0 <= (6)-a\/0 <= H-5:=by clear*-first;omega
 have f98:0 <= (ucQ 1 τ):=by have hh:=s.ht;clear*-hh;unfold ucQ;split_ifs<;>omega
 have f111:0 <= 2*t-a-H-y/\0 <= a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have f112:0 <= τ:=by exact s.ht
 have f102:0 <= 1-τ\/0 <= τ-3\/0 <= (ucQ 1 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold ucQ;split_ifs<;>omega
 by_contra! bad64
 have bad:0 <= -1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)-190726*(y)-1473322*(τ)+2761709*((ucQ 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))+3002490):=by clear*-bad64;omega
 exact _go 120 (_B 5 (_B 2 (_B 1 (_L (a%2)) (_L (a))) (_B 3 (_L (a/2)) (_B 4 (_L (t)) (_L (H))))) (_B 8 (_B 6 (_L (y)) (_B 7 (_L (τ)) (_L (i)))) (_B 9 (_L (m)) (_B 10 (_L (ρ)) (_L (((ucQ 1 τ)))))))) (_B 17 (_B 8 Jq7 (_B 12 (_B 10 (_B 9 JqQ Jq10) (_B 11 Jq1i Jq1P)) (_B 14 (_B 13 (_L (_le Jq1 (_a Jq1c (_n 8)))) Jq2l) (_B 15 (_L (_le Jq1 (_a (_s (_v 10) (_v 6)) Jq9))) (_B 16 (_L (_al (_le Jq1 (_s Jq9 (_v 6))) (_al Jq2t (_le Jq1 (_s (_v 10) (_v 6)))))) JqF))))) (_B 25 (_B 21 (_B 19 (_B 18 JqO JqB) (_B 20 (_L (_al Jqo (_le Jq1 (_a (_s Jq1c (_v 1)) (_n 11))))) (_L (_al Jqh (_al (_le Jq1 (_s Jq1c (_v 1))) (_le Jq1 (_a (_a (_s Jq1c Jqx) Jq1y) (_n 12)))))))) (_B 23 (_B 22 (_L (_al (_le Jq1 (_a Jq1c (_n 7))) Jq1H)) (_L (_al (_le Jq1 (_s Jq1c (_g (_n 3)))) (_al (_le Jq1 (_s (_g (_n 5)) Jq1c)) Jq17)))) (_B 24 (_L (_le Jq1 (_s Jq2a (_a (_s (_a (_a (_a (_s (_s (_a (_m 315536 Jq1c) (_m 1475712 (_v 4))) (_m 190726 (_v 5))) (_m 1473322 (_v 6))) (_m 2761709 (_v 10))) Jq23) Jq1X) JqC) (_n 3002490))))) Jqb))) (_B 29 (_B 27 (_B 26 Jqb Jqb) (_B 28 Jqb Jqb)) (_B 31 (_B 30 Jqb Jqb) (_B 32 Jqb (_B 33 Jqb Jqb)))))) (_J 18 (_J 21 (_E (_v 4) (-1) (_E (_v 3) (-1) (_V 5 0x21a010701050110010b) (_E (_v 2) 0 (_E (_v 9) (-1) (_V 6 0x141c101b0808080308000115) (_V 10 0x1812d0039cddd70a249a12003870f50440e0c0ba4183983cffaa0e48a88fb438d1684800e2c0db67c38a0117)) (_E (_v 3) 0 (_V 7 0x21c021b0105010201010110010b) (_E (_v 2) 1 (_E JqN (-1) (_E (_v 9) (-2) (_V 6 0x141f101d0808080308000115) (_V 11 0x604b400e7d34240039bddd70a245cd0f03822684800e040ba4183983cffaa0e48a88fb438d1684800e2c0db67c38a0117)) (_V 9 0x1342400e7b775c2890f50440e0c0ba418398167b2a0e48a88fb438d1684800e2c0db67c38a0117)) (_E (_v 3) 1 (_V 7 0x21e021d0105010201010110010b) (_E (_v 2) 2 (_E JqN (-1) (_E (_v 9) (-3) (_V 6 0x101f14210808080308000115) (_V 12 0xb9a1e039e1ea0880e76bef0299604b400e87775c28917343c0e183d41103811a1d420e60f3fea83922a23ed0e340db67c38a0117)) (_V 9 0x1342400e83775c2890f50440e0c0ba418398167b2a0e48a88fb438d1684800e2c0db67c38a0117)) (_E (_v 3) 2 (_V 7 0x220021f0105010201010110010b) (_J 19 (_Z 18 19) (_E JqN (-1) (_J 22 (_V 2 0x4210116) (_J 22 (_V 6 0x22001190106011601130118) (_J 22 (_Z 18 22) (_J 22 (_Z 22 8) (_J 22 (_V 3 0x42101160113) (_J 22 (_V 5 0x2200119010601160118) (_Z 22 25))))))) (_V 9 0x1342400e87775c2890f50440e0c0ba418398167b2a0e48a88fb438d1684800e2c0db67c38a0117)))))))))) (_E (_v 3) 0 (_V 11 0x1ea0880e68975310399ddd70a243d41103850f50440e10134240395167b2a0e48319cf83902a23ed0e340db67c38a0117) (_E (_v 2) 0 (_V 12 0xb4240039b2d09000e6b775c2891684800e189753103831684800e00134240395196d860e6059eca83922a23ed0e340db67c38a0117) (_E (_v 9) (-2) (_J 19 (_Z 18 19) (_E (_v 2) 1 (_V 6 0x101d141c0808080308000115) (_V 11 0x9a1200e745a1200399ddd70a2429fed038304d0900e0413424039302e9060e6059eca83922a23ed0e340db67c38a0117))) (_V 11 0x604b400e7134240039b1684800e67775c28917343c0e089a120038102e9060e60f3fea83922a23ed0e340db67c38a0117))))) (_Z 18 25)) (_J 21 (_E (_v 3) 0 (_E JqN (-2) (_V 2 0x41a0115) (_E (_v 9) 0 (_V 7 0x141b10190805011508180812080b) (_V 10 0x624bcf049b06eeb80e248b0fe03877a82200e104b6ef43951748300e4405447da048eb424000e2c6db3e038a0817))) (_E JqN (-2) (_V 2 0x41a0115) (_E (_s (_a Jq1k (_v 9)) (_m 2 (_v 6))) (-1) (_J 15 (_V 11 0xbd27d40e6d7e6e1039a871b000e640a6614389438d800e18b7c33038470df420e6005c85e7848f7e6bc70e3429237438a0317) (_J 15 (_V 9 0x1342400e6b775c2890f50440e0c0ba41839113a8c30e3ca88fb438e1684800e2c0db67c38a0117) (_V 9 0x1342400e6b775c2890f50440e0c4ea30c39202e9060e44a88fb438f1684800e2c0db67c38a0117))) (_E (_v 9) (-1) (_J 20 (_Z 18 20) (_J 20 (_V 10 0x1812d0039c0610e10e25acc7703832684800e50517ca839176d9a60e3ac0875438d9d9f800e2c5ffd6438a0717) (_V 10 0xe12d0039c0800000e6b775c2890f50440e0c16848039409560a480ba4183912a23ed0e340db67c38a0117))) (_V 11 0xadbac30e704b6ef439b5a12000e6406eeb83892d09000e1834910c384117c450e0d16db243915447da0e381b6cf838a0217))))) (_V 10 0x3775c28907343c0e1c3d41103841684800e540ba418391167b2a0e384ea30c38d04d0900e300db67c38a0117))) 24 ⟨⟨⟨⟨⟨f3.1,f3.2⟩,⟨f4.1,f4.2⟩⟩,⟨⟨f5,f6.1⟩,⟨f6.2,f7⟩⟩⟩,⟨⟨⟨f8,f9⟩,⟨f10,f13⟩⟩,⟨⟨f14,f15⟩,⟨f16,⟨f17,f18.1⟩⟩⟩⟩⟩,⟨⟨⟨⟨f18.2,f19⟩,⟨f21,f22⟩⟩,⟨⟨f25,f26⟩,⟨bad,_r0⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private noncomputable abbrev _root_.Jq1l:=(_B 1 (_L (_le Jq1 Jqk)) (_B 2 (_L (_le Jq1 (_g Jqk))) JqL))
private noncomputable abbrev _root_.Jq11:=(_L (_le Jq1 (_v 4)))
private noncomputable abbrev _root_.Jqq:=(_s (_a (_m 8 (_v 1)) (_m 20 (_v 6))) (_m 8 (_v 7)))
private noncomputable abbrev _root_.JqR:=(_le Jq1 (_g (_v 7)))
private noncomputable abbrev _root_.Jq1F:=(_m 3 (_v 1))
private noncomputable abbrev _root_.Jq20:=(_le Jq1 (_g (_v 1)))
private noncomputable abbrev _root_.Jq21:=(_le Jq1 (_s (_v 10) Jq9))
private noncomputable abbrev _root_.Jq1b:=(_m 2 (_v 11))
private noncomputable abbrev _root_.Jq1q:=(_V 11 0x1892f3c12741bbae03867a82200e0c8a5e003929d46180e445d20c038d01511f68122c4b6ef4389b424000e206db3e03870816)
private noncomputable abbrev _root_.Jq1D:=(_V 10 0x5a120039addd70a183d41103830452f00e480ba41838d167b2a0e2c4ea30c38a04d0900e240db67c3870116)
private theorem uDJd {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:wdd j a ρ τ y t φ) (lev:True):
 0  <=  315536*((8*a+20*ρ-8*τ))+1475712*(H)-190726*(y)-1473322*(τ)+2761709*((ucQ 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))-283376*(if (1:ℤ) <= a then (1:ℤ) else 0)+0:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl
 have hp:=s.umi
 have f0:0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ/\0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f2:0 <= (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)/\0 <= -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have f3:0 <= (a%2)-a+2*(a/2)/\0 <= -((a%2)-a+2*(a/2)):=by omega
 have f4:0 <= (a%2)/\0 <= 1-(a%2):=by omega
 have f5:0 <= a-(a%2):=by clear*-ha;omega
 have f7:0 <= a:=by clear*-ha;omega
 have f9:0 <= i:=by clear*-hn;omega
 have f10:0 <= m:=by clear*-mn;omega
 have f13:0 <= H:=by clear*-mh;omega
 have f14:0 <= (8*a+20*ρ-8*τ):=by clear*-d;omega
 have f15:0 <= (ucQ 1 τ):=by unfold ucQ;split_ifs<;>omega
 have f16:0 <= (ucQ 1 τ)-τ+1:=by unfold ucQ;split_ifs<;>omega
 have f18:0 <= y/\0 <= 1-y:=by clear*-hy;split_ifs at hy<;>omega
 have f19:0 <= -τ/\0 <= -y\/0 <= τ-1/\0 <= y-1:=by clear*-hy;split_ifs at hy<;>omega
 have f20:0 <= -τ\/0 <= (8*a+20*ρ-8*τ)+4*H-4*a+(-4)\/0 <= (8*a+20*ρ-8*τ)-a-16*τ-3*H+3\/0 <= (8*a+20*ρ-8*τ)-3*a-32*τ+5:=by clear*-hp;omega
 have f23:0 <= (8*a+20*ρ-8*τ)-a+0\/0 <= (8*a+20*ρ-8*τ)-4*a+4*H+(-4):=by clear*-pol;omega
 have f25:0 <= -a/\0 <= -(if (1:ℤ) <= a then (1:ℤ) else 0)\/0 <= a-1/\0 <= (if (1:ℤ) <= a then (1:ℤ) else 0)-1/\0 <= 1-(if (1:ℤ) <= a then (1:ℤ) else 0):=by split_ifs<;>omega
 have f26:0 <= 1-(if (1:ℤ) <= a then (1:ℤ) else 0):=by split_ifs<;>omega
 have f98:0 <= (ucQ 1 τ):=by have hh:=s.ht;clear*-hh;unfold ucQ;split_ifs<;>omega
 have f111:0 <= 2*t-a-H-y/\0 <= a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have f112:0 <= τ:=by exact s.ht
 have f102:0 <= 1-τ\/0 <= τ-3\/0 <= (ucQ 1 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold ucQ;split_ifs<;>omega
 by_contra! bad64
 have bad:0 <= -1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)-190726*(y)-1473322*(τ)+2761709*((ucQ 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))-283376*(if (1:ℤ) <= a then (1:ℤ) else 0)+0):=by clear*-bad64;omega
 exact _go 120 (_B 6 (_B 3 (_B 1 (_L (a%2)) (_B 2 (_L (a)) (_L (a/2)))) (_B 4 (_L (i)) (_B 5 (_L (m)) (_L (H))))) (_B 9 (_B 7 (_L (ρ)) (_B 8 (_L (τ)) (_L (((ucQ 1 τ)))))) (_B 10 (_L (y)) (_B 11 (_L (((if (1:ℤ) <= a then (1:ℤ) else 0)))) (_L (t)))))) (_B 15 (_B 7 (_B 3 Jq1l (_B 5 (_B 4 Jqp Jqw) (_B 6 JqZ Jq1Z))) (_B 11 (_B 9 (_B 8 Jq11 JqF) (_B 10 (_L (_le Jq1 Jqq)) Jq1i)) (_B 13 (_B 12 (_L (_le Jq1 (_a (_s (_v 8) (_v 7)) Jq9))) (_L (_le Jq1 (_v 9)))) (_B 14 (_L (_le Jq1 (_s Jq9 (_v 9)))) (_L (_al (_bo JqR (_le Jq1 (_g (_v 9)))) (_bo (_le Jq1 (_s (_v 7) Jq9)) (_le Jq1 (_s (_v 9) Jq9))))))))) (_B 22 (_B 18 (_B 16 (_L (_al JqR (_al (_le Jq1 (_a (_s (_a Jqq (_m 4 (_v 5))) Jqx) (_g (_n 4)))) (_al (_le Jq1 (_a (_s (_s (_s Jqq (_v 1)) (_m 16 (_v 7))) (_m 3 (_v 5))) (_n 3))) (_le Jq1 (_a (_s (_s Jqq Jq1F) (_m 32 (_v 7))) (_n 5))))))) (_B 17 (_L (_al (_le Jq1 (_a (_s Jqq (_v 1)) Jq1)) (_le Jq1 (_a (_a (_s Jqq Jqx) (_m 4 (_v 5))) (_g (_n 4)))))) (_L (_al (_bo Jq20 (_le Jq1 (_g (_v 10)))) (_bo (_le Jq1 (_s (_v 1) Jq9)) (_bo Jq21 (_le Jq1 (_s Jq9 (_v 10))))))))) (_B 20 (_B 19 (_L (_le Jq1 (_s Jq9 (_v 10)))) (_L (_le Jq1 (_s (_s (_s Jq1b (_v 1)) (_v 5)) (_v 9))))) (_B 21 (_L (_le Jq1 (_s (_a Jq1k (_v 9)) Jq1b))) Jq10))) (_B 26 (_B 24 (_B 23 (_L (_le Jq1 (_s Jq2a (_a (_s (_s (_a (_a (_a (_s (_s (_a (_m 315536 Jqq) (_m 1475712 (_v 5))) (_m 190726 (_v 9))) (_m 1473322 (_v 7))) (_m 2761709 (_v 8))) (_m 56791 (_v 3))) (_m 224671 (_v 4))) JqC) (_m 283376 (_v 10))) Jq1)))) Jqb) (_B 25 Jqb Jqb)) (_B 28 (_B 27 Jqb Jqb) (_B 29 Jqb Jqb))))) (_J 17 (_J 14 (_V 11 0xddd70a183d41103840452f00e5c3d411039102e9060e6059eca838e2a23ed0e281342403891684800e200db67c3870116) (_J 15 (_Z 14 15) (_J 15 (_E (_v 6) 0 (_V 4 0x14190811080e0109) (_V 11 0x1892f3c12641bbae038622c3f80e15ea08803842297800e5c5d20c038d01511f68122c4b6ef4389b424000e206db3e03870816)) (_J 15 (_V 11 0xddd70a181342403850f50440e0c114bc039704d0900e3cda375838e02e9060e34a88fb438a24f6300e200db67c3870116) (_V 11 0xddd70a1839c6c03850f50440e0c114bc039704d0900e3e0e5b5838e02e9060e34a88fb438a1684800e200db67c3870116))))) (_J 14 (_J 16 (_E (_v 11) 0 (_V 5 0x21a0111010c01080113) (_E (_v 6) (-1) (_E (_v 11) 1 (_V 7 0x101c141b080c0109080808150813) (_E (_v 2) 1 (_V 13 0x2d09000e74b4240039cddd70a189753103831684800e00114bc0392196d860e6459eca838e2a23ed0e281342403891684800e500db67c3870116) (_V 12 0x26848039dddd70a1829fed038304d0900e04114bc039204d0900e400ba418399167b2a0e38a88fb438a1684800e200db67c3870116))) (_V 11 0x604b400e6f775c2860f50440e0c114bc03922684800e440ba4183993cffaa0e38a88fb438a1684800e200db67c3870116))) (_V 11 0xddd70a183d41103830452f00e484d090039104d0900e400ba418399167b2a0e38a88fb438a0342400e200db67c3870116)) (_J 16 (_J 15 (_Z 14 15) (_J 15 (_E (_v 5) 1 (_E (_v 11) 1 (_E (_v 0) 0 (_V 11 0xf50440e73775c2860452f00e604d090039104d0900e3c0ba41838d167b2a0e2c4ea30c38a0342400e200db67c3870116) (_E (_v 6) 0 (_V 7 0x141d0e1b01100719080e07080713) Jq1q)) (_V 12 0x9a120039b1000000e6b775c2860f50440e0c114bc039204d0900e3c58ad1838d167b2a0e2c4ea30c38a1342400e500db67c3870116)) Jq1D) (_J 15 (_V 11 0xddd70a183d41103830452f00e6013424039104d0900e3cda375838e02e9060e34a88fb438a24f6300e200db67c3870116) (_V 11 0xddd70a183d41103830452f00e6039c6c039104d0900e3e0e5b5838e02e9060e34a88fb438a1684800e200db67c3870116)))) (_E (_v 5) 1 (_E (_v 11) 1 (_E (_v 0) 0 (_V 11 0xf50440e73775c2860452f00e604d090039104d0900e400ba41838d167b2a0e2c4ea30c38a0342400e200db67c3870116) (_E (_v 6) 0 (_V 11 0x604b400e7440000039addd70a183d41103830452f00e482684803901009560e380ba41838d2a23ed0e280db67c3870116) Jq1q)) (_V 12 0x9a120039b1000000e6b775c2860f50440e0c114bc039204d0900e4058ad1838d167b2a0e2c4ea30c38a1342400e500db67c3870116)) Jq1D)))) 23 ⟨⟨⟨⟨f3.1,⟨f3.2,f4.1⟩⟩,⟨⟨f4.2,f5⟩,⟨f7,f9⟩⟩⟩,⟨⟨⟨f10,f13⟩,⟨f14,f15⟩⟩,⟨⟨f16,f18.1⟩,⟨f18.2,f19⟩⟩⟩⟩,⟨⟨⟨f20,⟨f23,f25⟩⟩,⟨⟨f26,f111.1⟩,⟨f111.2,f112⟩⟩⟩,⟨⟨⟨bad,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private noncomputable abbrev _root_.Jq2u:=(_s (_a (_m 8 (_v 4)) (_m 20 (_v 5))) (_m 8 (_v 6)))
private noncomputable abbrev _root_.Jq29:=(_m 2 (_v 9))
private theorem uDJe {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:wdd j a ρ τ y t φ) (lev:True):
 0  <=  315536*((8*a+20*ρ-8*τ))+1475712*(H)-190726*(y)-1473322*(τ)+2761709*((ucQ 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))-3936928:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have f0:0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ/\0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f4:0 <= (a%2)/\0 <= 1-(a%2):=by omega
 have f5:0 <= a-(a%2):=by clear*-ha;omega
 have f9:0 <= i:=by clear*-hn;omega
 have f10:0 <= m:=by clear*-mn;omega
 have f13:0 <= H:=by clear*-mh;omega
 have f14:0 <= (8*a+20*ρ-8*τ)-16:=by clear*-d;omega
 have f15:0 <= (ucQ 1 τ):=by unfold ucQ;split_ifs<;>omega
 have f16:0 <= (ucQ 1 τ)-τ+1:=by unfold ucQ;split_ifs<;>omega
 have f17:0 <= 1-τ\/0 <= τ-3\/0 <= (ucQ 1 τ)-τ:=by unfold ucQ;split_ifs<;>omega
 have f18:0 <= y/\0 <= 1-y:=by clear*-hy;split_ifs at hy<;>omega
 have f19:0 <= -τ/\0 <= -y\/0 <= τ-1/\0 <= y-1:=by clear*-hy;split_ifs at hy<;>omega
 have f21:0 <= a-1/\0 <= -(a-1):=by clear*-sim;omega
 have f98:0 <= (ucQ 1 τ):=by have hh:=s.ht;clear*-hh;unfold ucQ;split_ifs<;>omega
 have f111:0 <= 2*t-a-H-y/\0 <= a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have f112:0 <= τ:=by exact s.ht
 have f117:0 <= -τ\/0 <= τ-2\/0 <= -ρ\/0 <= ρ-2\/0 <= H-1:=by
  obtain ⟨θ,γ,u,B⟩:=s.node63 (by decide)
  have wr:=B.middle_wronskian_contact
  norm_num [ubQ.uhx] at wr
  have eq:=B.wronskian_order
  have odd:=B.middle_high_odd_contact (by decide)
  by_contra! q
  have sy:y=1:=hy.trans (if_pos (by omega))
  have hu:u<0:=by omega
  have ct:=(B.unique_minimum_contact (a+3+y+4*ρ-8*τ)
    (Or.inr (Or.inr ⟨rfl,by omega,by omega⟩))).1
  norm_num [ubQ.ufX] at ct
  omega
 have f102:0 <= 1-τ\/0 <= τ-3\/0 <= (ucQ 1 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold ucQ;split_ifs<;>omega
 by_contra! bad64
 have bad:0 <= -1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)-190726*(y)-1473322*(τ)+2761709*((ucQ 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))-3936928):=by clear*-bad64;omega
 exact _go 120 (_B 5 (_B 2 (_B 1 (_L (a%2)) (_L (i))) (_B 3 (_L (m)) (_B 4 (_L (H)) (_L (a))))) (_B 7 (_B 6 (_L (ρ)) (_L (τ))) (_B 8 (_L (((ucQ 1 τ)))) (_B 9 (_L (y)) (_L (t)))))) (_B 10 (_B 5 (_B 2 (_B 1 JqL Jqp) (_B 3 JqZ (_B 4 (_L (_le Jq1 (_v 2))) Jq1Z))) (_B 7 (_B 6 (_L (_le Jq1 (_s Jq2u (_n 16)))) Jq10) (_B 8 (_L (_le Jq1 (_a (_s (_v 7) (_v 6)) Jq9))) (_B 9 (_L (_al (_le Jq1 (_s Jq9 (_v 6))) (_al Jq2t (_le Jq1 (_s (_v 7) (_v 6)))))) Jq1i)))) (_B 15 (_B 12 (_B 11 (_L (_le Jq1 (_s Jq9 (_v 8)))) Jq1T) (_B 13 (_L (_le Jq1 (_s (_v 4) Jq9))) (_B 14 (_L (_le Jq1 (_g (_s (_v 4) Jq9)))) (_L (_le Jq1 (_s (_s (_s Jq29 (_v 4)) (_v 3)) (_v 8))))))) (_B 17 (_B 16 (_L (_le Jq1 (_s (_a (_a (_v 4) (_v 3)) (_v 8)) Jq29))) (_L (_al Jqh (_al (_le Jq1 (_s (_v 6) (_n 2))) (_al Jq1I (_al (_le Jq1 (_s (_v 5) (_n 2))) (_le Jq1 (_s (_v 3) Jq9)))))))) (_B 18 (_L (_le Jq1 (_s Jq2a (_s (_s (_a (_a (_a (_s (_s (_a (_m 315536 Jq2u) (_m 1475712 (_v 3))) (_m 190726 (_v 8))) (_m 1473322 (_v 6))) (_m 2761709 (_v 7))) (_m 56791 (_v 1))) (_m 224671 (_v 2))) JqC) (_n 3936928))))) (_B 19 Jqb Jqb))))) (_J 11 (_V 9 0xddd70a083d411038102e9060e4859eca838b2a23ed0e181342403851684800e100db67c3830111) (_J 16 (_Z 16 11) (_J 16 (_J 8 (_Z 16 8) (_J 8 (_V 9 0xddd70a083d411038102e9060e284ea30c3882a23ed0e1c1342403851684800e100db67c3830111) (_V 9 0xddd70a083d411038102e9060e28a88fb438804d0900e145a120038413a8c30e400db67c3830111))) (_J 16 (_V 4 0x80d080b01051410) (_J 16 (_V 10 0x1bbae03827a82200e0675186038c1748300e2805447da048712dbbd0e16d0900038401892f3c12406db3e03830811) (_E (_v 9) 1 (_V 5 0x213010c01120110010e) (_V 11 0x2d09000e4f775c2820f50440e045a120038d196d860e2859eca838713a8c30e181342403851684800e3c0db67c3830111))))))) 18 ⟨⟨⟨⟨f4.1,f4.2⟩,⟨f9,⟨f10,f13⟩⟩⟩,⟨⟨f14,f15⟩,⟨f16,⟨f17,f18.1⟩⟩⟩⟩,⟨⟨⟨f18.2,f19⟩,⟨f21.1,⟨f21.2,f111.1⟩⟩⟩,⟨⟨f111.2,f117⟩,⟨bad,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private noncomputable abbrev _root_.Jqg:=(_s (_a (_m 8 (_v 1)) (_m 20 (_v 8))) (_m 8 (_v 10)))
private noncomputable abbrev _root_.Jq1W:=(_L (_le Jq1 (_v 11)))
private noncomputable abbrev _root_.Jq2m:=(_m 3 (_v 4))
private noncomputable abbrev _root_.Jq2v:=(_a Jq1k (_v 8))
private noncomputable abbrev _root_.Jq2b:=(_m 2 (_v 10))
private noncomputable abbrev _root_.Jq1s:=(_V 10 0x5ef9cf049de0cfa40e70043d801049b0ddd700e23d4110038441cb6b0e500a88fb4048e016848001230db67c0389101a)
private theorem uDJf {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:wdd j a ρ τ y t φ) (lev:True):
 0  <=  315536*((8*a+20*ρ-8*τ))+1475712*(H)-190726*(y)-1473322*(τ)+2761709*((ucQ 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))+0:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have ext0:=s.uuO
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have f0:0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ/\0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1:0 <= (a+y+ρ-2*τ)-a-y-ρ+2*τ/\0 <= -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f2:0 <= (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)/\0 <= -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have f3:0 <= (a%2)-a+2*(a/2)/\0 <= -((a%2)-a+2*(a/2)):=by omega
 have f4:0 <= (a%2)/\0 <= 1-(a%2):=by omega
 have f5:0 <= a-(a%2):=by clear*-ha;omega
 have f6:0 <= 2*t-a-H-y/\0 <= -(2*t-a-H-y):=by clear*-tt0;omega
 have f7:0 <= a:=by clear*-ha;omega
 have f9:0 <= i:=by clear*-hn;omega
 have f10:0 <= m:=by clear*-mn;omega
 have f11:0 <= (τ)-2*(τ/2)/\0 <= 1-(τ)+2*(τ/2):=by omega
 have f12:0 <= (ρ)-2*(ρ/2)/\0 <= 1-(ρ)+2*(ρ/2):=by omega
 have f13:0 <= H:=by clear*-mh;omega
 have f14:0 <= (8*a+20*ρ-8*τ):=by clear*-d;omega
 have f15:0 <= (ucQ 1 τ):=by unfold ucQ;split_ifs<;>omega
 have f16:0 <= (ucQ 1 τ)-τ+1:=by unfold ucQ;split_ifs<;>omega
 have f17:0 <= 1-τ\/0 <= τ-3\/0 <= (ucQ 1 τ)-τ:=by unfold ucQ;split_ifs<;>omega
 have f18:0 <= y/\0 <= 1-y:=by clear*-yl yh;omega
 have f19:0 <= -τ\/0 <= -y:=by clear*-yu;omega
 have f20:0 <= τ-1\/0 <= -(a%2)\/0 <= (8*a+20*ρ-8*τ)-1:=by have hn70:=s.ht;clear*-do0 hn70;omega
 have f21:0 <= (8*a+20*ρ-8*τ)-a+3*y\/0 <= (8*a+20*ρ-8*τ)-4*a+4*H:=by clear*-pol;omega
 have f23:0 <= -τ\/0 <= (8*a+20*ρ-8*τ)-1\/0 <= -(a%2)\/0 <= -ρ-2/\0 <= 3*a-8*τ:=by clear*-pos d;omega
 have f29:0 <= (8*a+20*ρ-8*τ)-1\/0 <= τ-1\/0 <= -a:=by have hn70:=s.ht;clear*-d e0 hn70;omega
 have f30:0 <= (8*a+20*ρ-8*τ)+4*H-4*a-4*y\/0 <= (8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H\/0 <= (8*a+20*ρ-8*τ)+5*y-3*a-32*τ:=by clear*-ext0;omega
 have f98:0 <= (ucQ 1 τ):=by have hh:=s.ht;clear*-hh;unfold ucQ;split_ifs<;>omega
 have f111:0 <= 2*t-a-H-y/\0 <= a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have f112:0 <= τ:=by exact s.ht
 have f102:0 <= 1-τ\/0 <= τ-3\/0 <= (ucQ 1 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold ucQ;split_ifs<;>omega
 by_contra! bad64
 have bad:0 <= -1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)-190726*(y)-1473322*(τ)+2761709*((ucQ 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))+0):=by clear*-bad64;omega
 exact _go 120 (_B 6 (_B 3 (_B 1 (_L (a%2)) (_B 2 (_L (a)) (_L (a/2)))) (_B 4 (_L (t)) (_B 5 (_L (H)) (_L (y))))) (_B 9 (_B 7 (_L (i)) (_B 8 (_L (m)) (_L (ρ)))) (_B 10 (_L (ρ/2)) (_B 11 (_L (τ)) (_L (((ucQ 1 τ)))))))) (_B 17 (_B 8 Jq7 (_B 12 (_B 10 (_B 9 JqQ Jq10) (_B 11 (_L (_le Jq1 (_s (_v 8) Jq29))) (_L (_le Jq1 (_a (_s Jq9 (_v 8)) Jq29))))) (_B 14 (_B 13 Jq11 (_L (_le Jq1 Jqg))) (_B 15 Jq1W (_B 16 (_L (_le Jq1 (_a (_s (_v 11) (_v 10)) Jq9))) (_L (_al (_le Jq1 (_s Jq9 (_v 10))) (_al (_le Jq1 (_s (_v 10) (_n 3))) (_le Jq1 (_s (_v 11) (_v 10))))))))))) (_B 26 (_B 21 (_B 19 (_B 18 JqF JqO) (_B 20 (_L (_al (_le Jq1 (_g (_v 10))) Jq1I)) (_L (_al Jq21 (_al (_le Jq1 (_g (_v 0))) (_le Jq1 (_s Jqg Jq9))))))) (_B 23 (_B 22 (_L (_al (_le Jq1 (_a (_s Jqg (_v 1)) (_m 3 (_v 5)))) (_le Jq1 (_a (_s Jqg Jqx) Jq1y)))) (_L (_al (_le Jq1 (_g (_v 10))) (_al (_le Jq1 (_s Jqg Jq9)) (_al (_le Jq1 (_g (_v 0))) (_bo (_le Jq1 (_s (_g (_v 8)) (_n 2))) (_le Jq1 (_s Jq1F (_m 8 (_v 10)))))))))) (_B 24 (_L (_al (_le Jq1 (_s Jqg Jq9)) (_al Jq21 Jq20))) (_B 25 (_L (_al (_le Jq1 (_s (_s (_a Jqg Jq1y) Jqx) (_m 4 (_v 5)))) (_al (_le Jq1 (_s (_s (_s (_a Jqg (_m 3 (_v 5))) (_v 1)) (_m 16 (_v 10))) Jq2m)) (_le Jq1 (_s (_s (_a Jqg (_m 5 (_v 5))) Jq1F) (_m 32 (_v 10))))))) Jq2l)))) (_B 30 (_B 28 (_B 27 (_L (_le Jq1 (_s Jq2a (_a (_s (_a (_a (_a (_s (_s (_a (_m 315536 Jqg) (_m 1475712 (_v 4))) (_m 190726 (_v 5))) (_m 1473322 (_v 10))) (_m 2761709 (_v 11))) (_m 56791 (_v 6))) (_m 224671 (_v 7))) JqC) Jq1)))) Jqb) (_B 29 Jqb Jqb)) (_B 32 (_B 31 Jqb Jqb) (_B 33 Jqb (_B 34 Jqb Jqb)))))) (_E (_v 5) 0 (_E (_s Jq2v Jq2b) (-1) (_E (_v 10) 0 (_V 10 0x2f7ce7839d4c91540e700a66143882df0cc0e110f59083917e6bc70e3849170438d438d800e30292374389031a) (_E (_v 8) 0 (_J 21 (_J 16 (_V 5 0xd1e071c011504110610) (_J 16 (_V 9 0x2e9060e6f775c2880f50440e0c4ea30c3902a23ed0e3c13424038d1684800e300db67c389011a) (_V 9 0x13a8c30e740ba41839bddd70a203d41103832a23ed0e4013424038d1684800e300db67c389011a))) (_J 22 (_Z 22 29) (_J 22 (_J 16 (_V 5 0xc1e081c011608110810) (_J 16 (_V 9 0x2e9060e6f775c2880f50440e0c13424039613a8c30e40a88fb438f1684800e300db67c389011a) (_V 9 0x13a8c30e740ba41839bddd70a203d411038304d0900e58a88fb43901684800e300db67c389011a))) (_J 22 (_V 10 0xe12d0039e09560a740ba41839bddd70a203d411039605a1200e54a88fb438e0200000e340db67c389011a) (_V 4 0x141c041f1411010d))))) (_V 10 0x624bcf049e1748300e6c1bbae038822c3f80e1dea088038401511f68123c4b6ef438db424000e306db3e0389081a))) (_J 21 (_J 20 (_J 24 (_V 10 0x604b4039c0c8a260e6f775c2880f50440e0c0e71b03981009560e50a88fb438e0812d00e300db67c389011a) (_J 24 (_V 10 0x1da10039c17a6860e6f775c2880f50440e0c11c7003983c7ad60e50a88fb438e23d9c00e300db67c389011a) (_V 10 0x1812d0039ccf239e0e6c1154cc3884c91540e0c4d09003980291f22e12534ace8438e7096800e3044906c389051a))) (_J 20 (_J 23 (_J 24 (_V 10 0x3833e9039c887d080e6c3775c038821b8bf0e60804ab0397f504400e500a88fb4048ee165040e30db67c0389101a) (_J 24 (_V 10 0x3833e9039c03bb6b38126d84384038886e2fc0e60062479bc49706b31dc0125049bedec048e0b6ea0f4123005ffd640489701a) (_V 10 0x3833e9039c02aa7128126d154cc03882cf6540e600523e45c49704c91540125034ace84048e070968001230044906c0489501a))) (_J 23 (_J 24 (_V 10 0x604b4039c0c8a260e6f775c288039c6c0e604025583970f50440e50a88fb438e0812d00e300db67c389011a) (_J 24 (_V 10 0x1da10039c17a6860e6f775c2880471c00e60f1eb583970f50440e50a88fb438e23d9c00e300db67c389011a) (_V 10 0x1812d0039ccf239e0e6c1154cc3881342400e600a47c8b84974c91540e534ace8438e7096800e3044906c389051a))) (_V 10 0x3833e9039c010f6004126c3775c038886e2fc0e5fd4110039402a23ed01239072dac38d016848001230db67c0389101a))) (_E (_v 1) 0 Jq1s (_E (_v 3) 0 (_V 5 0x21e011d01050111010c) (_E (_v 10) 0 (_J 24 (_V 11 0x9d5e260e7eb67e0039e545f2a0e6c18438438856cfc00e19acc77038311b3f00e604000003950126fb7b12385ffd64389071a) (_J 24 (_E (_v 2) 0 (_V 12 0xb424003a0167b2a0e7cb4240039e196d860e6f775c2881684800e189753103831684800e001342403942a23ed0e380db67c389011a) (_E (_v 9) (-1) (_E (_v 3) 1 (_V 8 0x28211022080501140811080c140b0819) (_V 11 0x167b2a0e7c2684803a2162b460e6f775c28804d0900e183d411038304d0900e54a88fb438e11b3f00e300db67c389011a)) (_V 12 0x3025a003a14d09000e80f3fea839f02e9060e6f775c28817343c0e089a12003812a23ed0e385a120038c604b400e280db67c389011a))) (_V 11 0x1ce3600e78a5b61839bddd70a2039c6c03860f50440e0c1342403982a23ed0e38204b4038c8396d60e640db67c389011a))) (_J 24 (_V 10 0x40255839f1812d00e7032289839bddd70a203d4110383039c6c0e60a88fb438e0812d00e300db67c389011a) (_J 24 (_V 10 0xf1eb5839f0768400e705e9a1839bddd70a203d41103830471c00e60a88fb438e23d9c00e300db67c389011a) (_V 10 0xa47c8b849f604b400e733c8e7839b0455330e213245503831342400e634ace8438e7096800e3044906c389051a)))))))) (_J 20 (_V 10 0x604b4039c1afbd60e6f775c2880f50440e0c0e71b03951009560e50a88fb438e0812d00e300db67c389011a) (_J 20 (_V 10 0x3833e9039c010f6004126c3775c038821b8bf0e57d4110039402a23ed01238804ab038de165040e30db67c0389101a) (_E (_v 1) 0 Jq1s (_E (_v 3) 0 (_V 5 0x21e011d01050111010c) (_E (_v 10) 0 (_V 11 0x167b2a0e7c5a120039e0e2b460e6f775c2880b42400e183d411038302d0900e540800003942a23ed0e380db67c389011a) (_V 10 0x40255839f1812d00e706bef5839bddd70a203d4110383039c6c0e54a88fb438e0812d00e300db67c389011a)))))))) (_E (_v 3) 0 (_V 5 0x21c011b01070105010c) (_J 19 (_J 20 (_Z 19 20) (_J 20 (_J 23 (_V 9 0xddd70a201342403970f50440e5059eca839302e9060e48a88fb438e1684800e300db67c389011a) (_J 23 (_Z 19 23) (_V 11 0x2d09000e73775c2881684800e185a12003970f50440e5059eca8393196d860e48a88fb438e04d0900e340db67c389011a))) (_E (_s Jq2v Jq2b) 1 (_V 11 0xbd27d40e761c6c0039c70df420e6c0a6614388438d800e18b7c33038417e6e10e5005c85e784937e6bc70e38292374389031a) (_E (_v 8) (-1) (_E (_v 9) (-1) (_E (_v 1) 2 (_V 4 0x820141e01140819) (_E (_s (_a (_m 2 (_v 1)) (_m 5 (_v 8))) Jq2b) 0 (_V 2 0x4210114) (_V 9 0x1342400e87775c2880f50440e0c59eca839302e9060e48a88fb438e1684800e300db67c389011a))) (_V 3 0x21f011e010a)) (_V 11 0x604b400e78b4240039cddd70a204000003871684800e183d41103833cffaa0e4c65b6183922a23ed0e380db67c389011a))))) (_Z 19 27)))) 27 ⟨⟨⟨⟨⟨f3.1,f3.2⟩,⟨f4.1,f4.2⟩⟩,⟨⟨f5,f6.1⟩,⟨f6.2,f7⟩⟩⟩,⟨⟨⟨f9,f10⟩,⟨f12.1,f12.2⟩⟩,⟨⟨f13,f14⟩,⟨f15,⟨f16,f17⟩⟩⟩⟩⟩,⟨⟨⟨⟨f18.1,f18.2⟩,⟨f19,f20⟩⟩,⟨⟨f21,f23⟩,⟨f29,⟨f30,f112⟩⟩⟩⟩,⟨⟨⟨bad,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uBYh {j:ℕ} (lev:True):
 FnA ⟨315536,1475712,0,-190726,-1473322,2761709,0⟩ ulU 1 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have cap:=s.kind
 interval_cases k
 ·have v:=uDJb s div info lev
  norm_num [ulU,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=uDJc s div info lev
  norm_num [ulU,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=uDJd s div info lev
  by_cases ap:(1:ℤ) <= a<;>norm_num [ulU,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢<;>linarith only[v]
 ·have v:=uDJe s div info lev
  norm_num [ulU,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=uDJf s div info lev
  norm_num [ulU,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
end ProximityPrize.SubmissionBinaryLower.ufn.J60
end ProofsBetaTapeOne70
section ProofsBetaTapeLater70
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 12500000
private noncomputable abbrev _root_.Jq19:=(_s (_s (_s (_m 2 (_v 2)) (_v 1)) (_v 3)) (_v 4))
private noncomputable abbrev _root_.Jq13:=(_s (_v 7) (_m 2 (_v 8)))
private noncomputable abbrev _root_.Jq2c:=(_L (_le Jq1 (_g Jq13)))
private noncomputable abbrev _root_.JqH:=(_s Jqd (_m 8 (_v 7)))
private noncomputable abbrev _root_.Jq1v:=(_L (_al (_le Jq1 (_s (_n 3) (_v 7))) (_al (_le Jq1 (_s (_v 7) (_n 5))) (_le Jq1 (_s (_v 11) (_v 7))))))
private noncomputable abbrev _root_.Jq1Q:=(_L (_le Jq1 (_s Jq9 (_v 4))))
private noncomputable abbrev _root_.Jqm:=(_L (_al (_bo JqR (_le Jq1 (_g (_v 4)))) (_bo (_le Jq1 (_s (_v 7) Jq9)) (_le Jq1 (_s (_v 4) Jq9)))))
private noncomputable abbrev _root_.Jq1z:=(_L (_al JqR (_al (_le Jq1 (_s JqH (_v 1))) (_le Jq1 (_a (_a (_s JqH Jqx) (_m 4 (_v 3))) (_n 16))))))
private noncomputable abbrev _root_.Jq8:=(_s (_a (_a (_v 1) (_v 4)) (_v 9)) (_m 2 (_v 7)))
private noncomputable abbrev _root_.JqX:=(_m 2 (_v 12))
private noncomputable abbrev _root_.JqM:=(_m 2 (_v 13))
private noncomputable abbrev _root_.Jq2q:=(_le Jq1 (_s (_g (_v 2)) Jq9))
private noncomputable abbrev _root_.Jq1r:=(_le Jq1 (_s (_s (_s Jq9 (_v 1)) (_v 9)) (_m 6 (_v 7))))
private noncomputable abbrev _root_.Jq18:=(_le Jq1 (_s (_g (_a (_a (_a Jqx Jq2m) (_m 4 (_v 9))) Jq9)) Jq9))
private noncomputable abbrev _root_.JqT:=(_s (_a (_v 2) (_m 4 (_v 7))) (_v 4))
private noncomputable abbrev _root_.Jq24:=(_le Jq1 (_s (_g (_a JqT Jq8)) Jq9))
private noncomputable abbrev _root_.JqY:=(_m 2 (_v 14))
private noncomputable abbrev _root_.Jq1p:=(_m 2 (_v 15))
private theorem uDJV {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:wdd j a ρ τ y t φ) (lev:2 <= j):
 0  <=  217832*((8*a+20*ρ-8*τ))+2257344*(H)-255000*(y)-2255169*(τ)+2904316*((ucQ 2 τ))+56791*(i)+224671*(m)-1003588*((a%2))+6291243:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol⟩:=s.z rfl
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have f0:0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ/\0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1:0 <= (a+y+ρ-2*τ)-a-y-ρ+2*τ/\0 <= -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f4:0 <= (a%2)/\0 <= 1-(a%2):=by omega
 have f5:0 <= a-(a%2):=by clear*-ha;omega
 have f6:0 <= 2*t-a-H-y/\0 <= -(2*t-a-H-y):=by clear*-tt0;omega
 have f7:0 <= a:=by clear*-ha;omega
 have f9:0 <= i:=by clear*-hn;omega
 have f10:0 <= m:=by clear*-mn;omega
 have f11:0 <= τ-2*(τ/2)/\0 <= -(τ-2*(τ/2)):=by clear*-dv;omega
 have f12:0 <= (ρ)-2*(ρ/2)/\0 <= 1-(ρ)+2*(ρ/2):=by omega
 have f13:0 <= H+1:=by clear*-mh;omega
 have f14:0 <= (8*a+20*ρ-8*τ)+12:=by clear*-d;omega
 have f15:0 <= (ucQ 2 τ):=by unfold ucQ;split_ifs<;>omega
 have f16:0 <= (ucQ 2 τ)-τ+2:=by unfold ucQ;split_ifs<;>omega
 have f17:0 <= 3-τ\/0 <= τ-5\/0 <= (ucQ 2 τ)-τ:=by unfold ucQ;split_ifs<;>omega
 have f19:0 <= y/\0 <= 1-y:=by clear*-hy;split_ifs at hy<;>omega
 have f20:0 <= -τ/\0 <= -y\/0 <= τ-1/\0 <= y-1:=by clear*-hy;split_ifs at hy<;>omega
 have f21:0 <= -τ\/0 <= (8*a+20*ρ-8*τ)+4*H-4*a+16\/0 <= (8*a+20*ρ-8*τ)-a-16*τ-3*H+13\/0 <= (8*a+20*ρ-8*τ)-3*a-32*τ+20:=by clear*-hp;omega
 have f22:0 <= τ-1\/0 <= (8*a+20*ρ-8*τ)-a+13:=by clear*-pol;omega
 have f23:0 <= -τ\/0 <= (8*a+20*ρ-8*τ)-a\/0 <= (8*a+20*ρ-8*τ)-4*a+4*H+(16):=by clear*-pol;omega
 have f27:0 <= ((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\0 <= 1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by omega
 have f28:0 <= ((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)/\0 <= -(((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)):=by omega
 have f29:0 <= (((a+y+ρ-2*τ+t)/2))-2*((a+y+ρ-2*τ+t)/4)/\0 <= 1-(((a+y+ρ-2*τ+t)/2))+2*((a+y+ρ-2*τ+t)/4):=by omega
 have f32:0 <= (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)/\0 <= -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)):=by omega
 have f33:0 <= (t+4*τ-y)-(t+4*τ-y)/\0 <= -((t+4*τ-y)-(t+4*τ-y)):=by omega
 have f34:0 <= (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))/\0 <= -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=by omega
 have f36:0 <= -τ\/0 <= -t-1\/0 <= 1-a-ρ-6*τ\/0 <= -(4*a+3*y+4*ρ+1)-1\/0 <= -(t+4*τ-y)-1\/0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0 <= (a+y+ρ-2*τ)+t\/0 <= 2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t:=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.2
   simp only[zz,wd1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f37:0 <= -τ\/0 <= -t-1\/0 <= 1-a-ρ-6*τ\/0 <= -(4*a+3*y+4*ρ+1)-1\/0 <= -(t+4*τ-y)-1\/0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0 <= ((a+y+ρ-2*τ+t)/2)\/0 <= 2*((a+y+ρ-2*τ+t)/4)-((a+y+ρ-2*τ+t)/2):=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).shifted lev |>.1
   simp only[zz,wd1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f97:0 <= 1-τ\/0 <= τ-3\/0 <= 1-t\/0 <= t-3\/0 <= 3-a-y\/0 <= a+y-5\/0 <= ρ-1\/0 <= -ρ-1\/0 <= -y-1\/0 <= y-2:=by have q0:=info.zfI lev;clear*-q0;by_contra! bad;apply q0<;>omega
 have f98:0 <= (ucQ 2 τ):=by have hh:=s.ht;clear*-hh;unfold ucQ;split_ifs<;>omega
 have f110:0 <= τ-2*(τ/2)/\0 <= 2*(τ/2)-τ:=by clear*-dv;omega
 have f111:0 <= 2*t-a-H-y/\0 <= a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have f112:0 <= τ:=by exact s.ht
 have f113:0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear*-xx;omega
 have f114:0 <= t-2*(t/2)/\0 <= 2*(t/2)-t:=by have xx:=info.floor.secondEven lev;clear*-xx;omega
 have f104:0 <= 3-τ\/0 <= τ-5\/0 <= (ucQ 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold ucQ;split_ifs<;>omega
 have f108:0 <= 7-τ\/0 <= τ-9\/0 <= (ucQ 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold ucQ;split_ifs<;>omega
 by_contra! bad64
 have bad:0 <= -1-(217832*((8*a+20*ρ-8*τ))+2257344*(H)-255000*(y)-2255169*(τ)+2904316*((ucQ 2 τ))+56791*(i)+224671*(m)-1003588*((a%2))+6291243):=by clear*-bad64;omega
 exact _go 120 (_B 8 (_B 4 (_B 2 (_B 1 (_L (a%2)) (_L (a))) (_B 3 (_L (t)) (_L (H)))) (_B 6 (_B 5 (_L (y)) (_L (i))) (_B 7 (_L (m)) (_L (τ))))) (_B 12 (_B 10 (_B 9 (_L (τ/2)) (_L (ρ))) (_B 11 (_L (ρ/2)) (_L (((ucQ 2 τ)))))) (_B 14 (_B 13 (_L ((a+y+ρ-2*τ+t)/2)) (_L ((a+y+ρ-2*τ+t)/4))) (_B 15 (_L ((a+y+ρ-2*τ)/2)) (_L (t/2)))))) (_B 21 (_B 10 (_B 5 (_B 2 (_B 1 JqL Jqp) (_B 3 Jqw (_B 4 (_L (_le Jq1 Jq19)) (_L (_le Jq1 (_g Jq19)))))) (_B 7 (_B 6 JqZ JqF) (_B 8 JqQ (_B 9 (_L (_le Jq1 Jq13)) Jq2c)))) (_B 15 (_B 12 (_B 11 (_L (_le Jq1 (_s (_v 9) Jq2b))) (_L (_le Jq1 (_a (_s Jq9 (_v 9)) Jq2b)))) (_B 13 (_L (_le Jq1 (_a (_v 3) Jq9))) (_B 14 (_L (_le Jq1 (_a JqH (_n 12)))) Jq1W))) (_B 18 (_B 16 (_L (_le Jq1 (_a (_s (_v 11) (_v 7)) (_n 2)))) (_B 17 Jq1v Jq11)) (_B 19 Jq1Q (_B 20 Jqm (_L (_al JqR (_al (_le Jq1 (_a (_s (_a JqH (_m 4 (_v 3))) Jqx) (_n 16))) (_al (_le Jq1 (_a (_s (_s (_s JqH (_v 1)) (_m 16 (_v 7))) (_m 3 (_v 3))) (_n 13))) (_le Jq1 (_a (_s (_s JqH Jq1F) (_m 32 (_v 7))) (_n 20)))))))))))) (_B 31 (_B 26 (_B 23 (_B 22 Jq1z (_L (_le Jq1 (_s (_a Jq8 (_v 2)) JqX)))) (_B 24 (_L (_le Jq1 (_a (_s Jq9 (_a Jq8 (_v 2))) JqX))) (_B 25 (_L (_le Jq1 (_s (_v 12) JqM))) (_L (_le Jq1 (_a (_s Jq9 (_v 12)) JqM)))))) (_B 28 (_B 27 (_L (_al JqR (_al Jq2q (_al Jq1r (_al Jq18 (_al (_le Jq1 (_s (_g JqT) Jq9)) (_al Jq24 (_al (_le Jq1 (_a Jq8 (_v 2))) (_le Jq1 (_s (_s JqX Jq8) (_v 2))))))))))) (_L (_le Jq1 (_s Jq8 JqY)))) (_B 29 (_L (_le Jq1 (_s JqY Jq8))) (_B 30 (_L (_le Jq1 (_s (_v 2) Jq1p))) (_L (_le Jq1 (_s Jq1p (_v 2)))))))) (_B 36 (_B 33 (_B 32 (_L (_le Jq1 (_s Jq2a (_a (_s (_a (_a (_a (_s (_s (_a (_m 217832 JqH) (_m 2257344 (_v 3))) (_m 255000 (_v 4))) (_m 2255169 (_v 7))) (_m 2904316 (_v 11))) (_m 56791 (_v 5))) (_m 224671 (_v 6))) JqC) (_n 6291243))))) Jqb) (_B 34 Jqb (_B 35 Jqb Jqb))) (_B 39 (_B 37 Jqb (_B 38 Jqb Jqb)) (_B 40 Jqb (_B 41 Jqb Jqb)))))) (_J 19 (_V 9 0xddd70a183d411038103e4180e8089a5043932c50fc0e380d4ba038d2271c00e300db67c387011f) (_E (_v 8) 0 (_V 3 0x22101130109) (_E (_v 14) (-2) (_E (_v 9) 0 (_J 16 (_V 6 0xc23102208200810010d081c) (_J 16 (_J 21 (_Z 19 21) (_J 21 (_V 10 0x109e8803a30610e10e19acc7703811a97400e546cf2a03925fed5d0e4004d8db9048ff11c400e305ffd64387071f) (_V 10 0x109e8803a3ddd70a183d411038106a5d00e540f9060392247efb0e40b143f038f07da800e300db67c387011f))) (_V 10 0x4f3dd83a1ddd70a183d411038103e4180e48b143f03900352e80e3489c70038c09e7bb0e200db67c387011f))) (_E (_v 8) 1 (_V 11 0x7a01020e9109e8803a3ddd70a182d1bf03850f50440e080f90603922c50fc0e3889c70038c3d00810e240db67c387011f) (_J 16 (_V 3 0x22401100108) (_J 16 (_E (_v 8) 2 (_V 3 0x22501100109) (_E (_v 10) 0 (_J 21 (_Z 19 21) (_J 21 (_V 12 0x213d1003a6bfdaba0e941843843866b31dc0e046a5d003951b3ca80e4804d8db9048ff11c400e3109e88038b5fed5d0e205ffd64387071f) (_V 12 0x213d1003a648fdf60e97775c2860f50440e041a974039503e4180e48b143f038f07da800e3109e88038b247efb0e200db67c387011f))) (_E (_v 14) (-5) (_E (_v 7) 6 (_V 11 0x10af850ea213d1003a6ddd70a182d1bf03850f50440e080f90603922c50fc0e3c89c70038c427a200e280db67c387011f) (_E (_v 8) 3 (_V 3 0x12802290109) (_J 21 (_Z 19 21) (_J 21 (_V 11 0x13cf760ea7775c2860352e80e082ff5703810352e80e540f90603922c50fc0e3c89c70038c09e7bb0e200db67c387011f) (_V 11 0x13cf760ea7775c2860d4ba00e080812903810352e80e540f90603922c50fc0e3c54988038c09e7bb0e200db67c387011f))))) (_V 12 0x857c283a7e889760e9806eeb838605de730e147a82203821877b50e496287e038f44e3800e31d112ec38a10af850e6c1b6cf8387021f)))) (_V 10 0x3186a703a306eeb80e193cf7603822b44480e047c8300392016287e0124042be1438d01138e0012306db3e0387081f))))) (_E (_v 13) (-1) (_J 26 (_Z 19 26) (_J 26 (_V 5 0x1050103021a0120010c) (_J 26 (_V 6 0x2221021011a0112011b0808) (_J 26 (_V 6 0x8221021011a0112041b0808) (_J 26 (_V 13 0x84f4400e88100c66f84a1ddd70a18dccc903830f50440e09b9992039a7d915c0e48b143f038e59a4e40e3109e88039b02018cdf12200db67c387011f) (_J 26 (_V 13 0x161c0d01288100c66f84a1ddd70a18dccc903830f50440e09b9992039a7d915c0e48b143f038e59a4e40e32c381a039b02018cdf12200db67c387011f) (_J 26 (_V 4 0x423011a02190117) (_V 15 0x1b99920128c058703404a28fe77e0e87775c2863733240e0c3d41103826e66480e6b7332403990f2b140e48b143f038e59a4e40e32c381a039b47f3bf0e200db67c387011f)))))))) (_E (_v 9) (-1) (_J 21 (_Z 19 21) (_J 21 (_J 20 (_Z 19 20) (_J 20 (_V 10 0x109e8803a4ddd70a183d411038106a5d00e500f906039207d2010e3c91fbec38e07da800e300db67c387011f) (_J 20 (_V 11 0x427a200e90069953c84a10610e10e19acc7703811a97400e506cf2a0392013636e412380503880048cd32a790e205ffd64387071f) (_V 11 0xc76e600e9017b4fbd84a10455330e193245503811a97400e504dd1e0392dd94ec0e3ab0e30038c02f69f7b122044906c387051f)))) (_V 10 0x109e8803a4ddd70a183d411038106a5d00e540f906039207d2010e3c91fbec38e07da800e300db67c387011f))) (_E (_v 1) 1 (_V 14 0x1247fc03a50109e880128e3f9df83a1ddd70a1884f4403840f50440e0613d100398427a200e599e6d203922c50fc0e3804d2c038c47f3bf0e200db67c387011f) (_E (_v 15) 0 (_V 6 0x426012501030120010c021e) (_V 14 0x1c273883a67444bb0e910af8503a301bbae0e1891fbec3841ea0880e04857c2839810af850e58f3dac039258a1f80e3c81921438c384e710e741b6cf8387021f)))))))) 32 ⟨⟨⟨⟨⟨f4.1,f4.2⟩,⟨f5,⟨f6.1,f6.2⟩⟩⟩,⟨⟨f7,f9⟩,⟨f10,⟨f11.1,f11.2⟩⟩⟩⟩,⟨⟨⟨f12.1,f12.2⟩,⟨f13,⟨f14,f15⟩⟩⟩,⟨⟨f16,⟨f17,f19.1⟩⟩,⟨f19.2,⟨f20,f21⟩⟩⟩⟩⟩,⟨⟨⟨⟨f23,f27.1⟩,⟨f27.2,⟨f29.1,f29.2⟩⟩⟩,⟨⟨f36,f113.1⟩,⟨f113.2,⟨f114.1,f114.2⟩⟩⟩⟩,⟨⟨⟨bad,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private noncomputable abbrev _root_.Jq1M:=(_B 7 (_L (_le Jq1 (_g Jqj))) (_B 8 JqZ JqQ))
private noncomputable abbrev _root_.Jq14:=(_s (_v 6) Jq29)
private noncomputable abbrev _root_.Jq2d:=(_L (_le Jq1 (_g Jq14)))
private noncomputable abbrev _root_.Jqc:=(_B 6 (_B 3 Jq1l (_B 4 Jqp Jq1S)) (_B 9 Jq1M (_B 11 (_B 10 Jq10 Jq1i) (_B 12 (_L (_le Jq1 Jq14)) Jq2d))))
private noncomputable abbrev _root_.Jq2:=(_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6)))
private noncomputable abbrev _root_.Jq1w:=(_L (_al (_le Jq1 (_s (_n 3) (_v 6))) (_al (_le Jq1 (_s (_v 6) (_n 5))) (_le Jq1 (_s (_v 11) (_v 6))))))
private noncomputable abbrev _root_.Jq22:=(_s Jq2 (_v 1))
private noncomputable abbrev _root_.JqE:=(_L (_al Jqh (_al (_le Jq1 (_a (_s (_a Jq2 Jq1y) Jqx) (_n 12))) (_al (_le Jq1 (_a (_s (_s Jq22 (_m 16 (_v 6))) Jq2m) (_n 11))) (_le Jq1 (_a (_s (_s Jq2 Jq1F) (_m 32 (_v 6))) (_n 15)))))))
private noncomputable abbrev _root_.Jq0:=(_s (_a Jq1k (_v 10)) (_m 2 (_v 6)))
private noncomputable abbrev _root_.Jq1R:=(_a Jq0 (_v 3))
private noncomputable abbrev _root_.JqP:=(_le Jq1 (_s (_g (_v 3)) Jq9))
private noncomputable abbrev _root_.Jqi:=(_le Jq1 (_s (_s (_s Jq9 (_v 1)) (_v 10)) (_m 6 (_v 6))))
private noncomputable abbrev _root_.Jq1C:=(_a (_a (_a Jqx (_m 3 (_v 5))) (_m 4 (_v 10))) Jq9)
private noncomputable abbrev _root_.Jq6:=(_le Jq1 (_s (_g Jq1C) Jq9))
private noncomputable abbrev _root_.Jq4:=(_s (_a (_v 3) (_m 4 (_v 6))) (_v 5))
private noncomputable abbrev _root_.JqV:=(_le Jq1 (_s (_g Jq4) Jq9))
private noncomputable abbrev _root_.Jqy:=(_le Jq1 (_s (_g (_a Jq4 Jq0)) Jq9))
private noncomputable abbrev _root_.Jql:=(_L (_al (_le Jq1 (_s Jq9 (_v 6))) (_al Jq2t (_al (_le Jq1 (_s Jq9 (_v 3))) (_al (_le Jq1 (_s (_v 3) (_n 3))) (_al (_le Jq1 (_s (_s (_n 3) (_v 1)) (_v 5))) (_al (_le Jq1 (_s Jq1k (_n 5))) (_al Jq21 (_al (_le Jq1 (_s (_g (_v 10)) Jq9)) (_al (_le Jq1 (_s (_g (_v 5)) Jq9)) (_le Jq1 (_s (_v 5) (_n 2)))))))))))))
private noncomputable abbrev _root_.Jq1J:=(_s (_s (_a (_m 217832 Jq2) (_m 2257344 (_v 4))) (_m 255000 (_v 5))) (_m 2255169 (_v 6)))
private noncomputable abbrev _root_.Jq2n:=(_Z 21 23)
private noncomputable abbrev _root_.Jq5:=(_s (_a (_m 2 (_v 1)) (_m 5 (_v 10))) (_m 2 (_v 6)))
private noncomputable abbrev _root_.Jq1B:=(_V 10 0x109e8803a8ddd70a243d411038306a5d00e580f9060394247efb0e44b143f039007da800e340db67c38a0124)
private noncomputable abbrev _root_.Jq1E:=(_V 10 0x4f3dd83abddd70a243d41103830352e80e600f90603942c50fc0e4889c70038d09e7bb0e2c0db67c38a0124)
private theorem uDJW {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:wdd j a ρ τ y t φ) (lev:2 <= j):
 0  <=  217832*((8*a+20*ρ-8*τ))+2257344*(H)-255000*(y)-2255169*(τ)+2904316*((ucQ 2 τ))+56791*(i)+224671*(m)-1003588*((a%2))+3002490:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have ze:=info.floor.firstEven (by omega)
 unfold zz at ze
 have te:=info.floor.secondEven lev
 have f0:0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ/\0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1:0 <= (a+y+ρ-2*τ)-a-y-ρ+2*τ/\0 <= -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f2:0 <= (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)/\0 <= -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have f3:0 <= (a%2)-a+2*(a/2)/\0 <= -((a%2)-a+2*(a/2)):=by omega
 have f4:0 <= (a%2)/\0 <= 1-(a%2):=by omega
 have f5:0 <= a-(a%2):=by clear*-ha;omega
 have f6:0 <= 2*t-a-H-y/\0 <= -(2*t-a-H-y):=by clear*-tt0;omega
 have f7:0 <= a:=by clear*-ha;omega
 have f8:0 <= τ:=by clear*-ht;omega
 have f9:0 <= i:=by clear*-hn;omega
 have f10:0 <= m:=by clear*-mn;omega
 have f11:0 <= τ-2*(τ/2)/\0 <= -(τ-2*(τ/2)):=by clear*-dv;omega
 have f13:0 <= H+1:=by clear*-mh;omega
 have f14:0 <= (8*a+20*ρ-8*τ)+8:=by clear*-d;omega
 have f15:0 <= (ucQ 2 τ):=by unfold ucQ;split_ifs<;>omega
 have f16:0 <= (ucQ 2 τ)-τ+2:=by unfold ucQ;split_ifs<;>omega
 have f17:0 <= 3-τ\/0 <= τ-5\/0 <= (ucQ 2 τ)-τ:=by unfold ucQ;split_ifs<;>omega
 have f18:0 <= 7-τ\/0 <= τ-9\/0 <= (ucQ 2 τ)-τ:=by unfold ucQ;split_ifs<;>omega
 have f19:0 <= y/\0 <= 1-y:=by clear*-hy;split_ifs at hy<;>omega
 have f20:0 <= -τ/\0 <= -y\/0 <= τ-1/\0 <= y-1:=by clear*-hy;split_ifs at hy<;>omega
 have f21:0 <= -τ\/0 <= (8*a+20*ρ-8*τ)+4*H-4*a+12\/0 <= (8*a+20*ρ-8*τ)-a-16*τ-3*H+11\/0 <= (8*a+20*ρ-8*τ)-3*a-32*τ+15:=by clear*-hp;omega
 have f22:0 <= τ-1\/0 <= (8*a+20*ρ-8*τ)-a+11:=by clear*-pol;omega
 have f26:0 <= (8*a+20*ρ-8*τ)+7\/0 <= H-a-1/\0 <= τ-1:=by clear*-d pos;omega
 have f31:0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 <= -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=by clear*-ze;omega
 have f32:0 <= t-2*(t/2)/\0 <= -(t-2*(t/2)):=by clear*-te;omega
 have f33:0 <= ((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\0 <= 1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by omega
 have f34:0 <= ((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)/\0 <= -(((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)):=by omega
 have f35:0 <= (((a+y+ρ-2*τ+t)/2))-2*((a+y+ρ-2*τ+t)/4)/\0 <= 1-(((a+y+ρ-2*τ+t)/2))+2*((a+y+ρ-2*τ+t)/4):=by omega
 have f38:0 <= (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)/\0 <= -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)):=by omega
 have f39:0 <= (t+4*τ-y)-(t+4*τ-y)/\0 <= -((t+4*τ-y)-(t+4*τ-y)):=by omega
 have f40:0 <= (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))/\0 <= -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=by omega
 have f42:0 <= -τ\/0 <= -t-1\/0 <= 1-a-ρ-6*τ\/0 <= -(4*a+3*y+4*ρ+1)-1\/0 <= -(t+4*τ-y)-1\/0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0 <= (a+y+ρ-2*τ)+t\/0 <= 2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t:=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.2
   simp only[zz,wd1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f43:0 <= -τ\/0 <= -t-1\/0 <= 1-a-ρ-6*τ\/0 <= -(4*a+3*y+4*ρ+1)-1\/0 <= -(t+4*τ-y)-1\/0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0 <= ((a+y+ρ-2*τ+t)/2)\/0 <= 2*((a+y+ρ-2*τ+t)/4)-((a+y+ρ-2*τ+t)/2):=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).shifted lev |>.1
   simp only[zz,wd1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f97:0 <= 1-τ\/0 <= τ-3\/0 <= 1-t\/0 <= t-3\/0 <= 3-a-y\/0 <= a+y-5\/0 <= ρ-1\/0 <= -ρ-1\/0 <= -y-1\/0 <= y-2:=by have q0:=info.zfI lev;clear*-q0;by_contra! bad;apply q0<;>omega
 have f98:0 <= (ucQ 2 τ):=by have hh:=s.ht;clear*-hh;unfold ucQ;split_ifs<;>omega
 have f110:0 <= τ-2*(τ/2)/\0 <= 2*(τ/2)-τ:=by clear*-dv;omega
 have f111:0 <= 2*t-a-H-y/\0 <= a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have f112:0 <= τ:=by exact s.ht
 have f113:0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear*-xx;omega
 have f114:0 <= t-2*(t/2)/\0 <= 2*(t/2)-t:=by have xx:=info.floor.secondEven lev;clear*-xx;omega
 have f104:0 <= 3-τ\/0 <= τ-5\/0 <= (ucQ 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold ucQ;split_ifs<;>omega
 have f108:0 <= 7-τ\/0 <= τ-9\/0 <= (ucQ 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold ucQ;split_ifs<;>omega
 by_contra! bad64
 have bad:0 <= -1-(217832*((8*a+20*ρ-8*τ))+2257344*(H)-255000*(y)-2255169*(τ)+2904316*((ucQ 2 τ))+56791*(i)+224671*(m)-1003588*((a%2))+3002490):=by clear*-bad64;omega
 exact _go 120 (_B 8 (_B 4 (_B 2 (_B 1 (_L (a%2)) (_L (a))) (_B 3 (_L (a/2)) (_L (t)))) (_B 6 (_B 5 (_L (H)) (_L (y))) (_B 7 (_L (τ)) (_L (i))))) (_B 12 (_B 10 (_B 9 (_L (m)) (_L (τ/2))) (_B 11 (_L (ρ)) (_L (((ucQ 2 τ)))))) (_B 14 (_B 13 (_L ((a+y+ρ-2*τ)/2)) (_L (t/2))) (_B 15 (_L ((a+y+ρ-2*τ+t)/2)) (_L ((a+y+ρ-2*τ+t)/4)))))) (_B 27 (_B 13 Jqc (_B 20 (_B 16 (_B 14 Jq1P (_B 15 (_L (_le Jq1 (_a Jq2 (_n 8)))) Jq1W)) (_B 18 (_B 17 (_L (_le Jq1 (_a (_s (_v 11) (_v 6)) (_n 2)))) Jq1w) (_B 19 (_L (_al (_le Jq1 (_s (_n 7) (_v 6))) (_al (_le Jq1 (_s (_v 6) (_n 9))) (_le Jq1 (_s (_v 11) (_v 6)))))) JqF))) (_B 23 (_B 21 JqO (_B 22 JqB JqE)) (_B 25 (_B 24 (_L (_al Jqo (_le Jq1 (_a Jq22 (_n 11))))) (_L (_al (_le Jq1 (_a Jq2 (_n 7))) Jq1H))) (_B 26 (_L (_le Jq1 (_s Jq0 JqX))) (_L (_le Jq1 (_g (_s Jq0 JqX))))))))) (_B 41 (_B 34 (_B 30 (_B 28 (_L (_le Jq1 (_s (_v 3) JqM))) (_B 29 (_L (_le Jq1 (_g (_s (_v 3) JqM)))) (_L (_le Jq1 (_s Jq1R JqY))))) (_B 32 (_B 31 (_L (_le Jq1 (_a (_s Jq9 Jq1R) JqY))) (_L (_le Jq1 (_s (_v 14) Jq1p)))) (_B 33 (_L (_le Jq1 (_a (_s Jq9 (_v 14)) Jq1p))) (_L (_al Jqh (_al JqP (_al Jqi (_al Jq6 (_al JqV (_al Jqy (_al (_le Jq1 Jq1R) (_le Jq1 (_s (_s JqY Jq0) (_v 3)))))))))))))) (_B 37 (_B 35 (_L (_al Jqh (_al JqP (_al Jqi (_al Jq6 (_al JqV (_al Jqy (_al (_le Jq1 (_v 14)) (_le Jq1 (_s Jq1p (_v 14))))))))))) (_B 36 Jql (_L (_le Jq1 (_s Jq2a (_a (_s (_a (_a (_a Jq1J (_m 2904316 (_v 11))) Jq23) Jq1X) JqC) (_n 3002490))))))) (_B 39 (_B 38 Jqb Jqb) (_B 40 Jqb Jqb)))) (_B 48 (_B 44 (_B 42 Jqb (_B 43 Jqb Jqb)) (_B 46 (_B 45 Jqb Jqb) (_B 47 Jqb Jqb))) (_B 51 (_B 49 Jqb (_B 50 Jqb Jqb)) (_B 53 (_B 52 Jqb Jqb) (_B 54 Jqb Jqb)))))) (_E (_v 3) (-1) (_V 5 0x225010701050113010d) (_J 21 (_J 24 (_E (_v 10) (-1) (_E (_v 1) 1 (_V 4 0x828142708080118) (_E (_v 3) 0 (_V 5 0x229012801050113010d) (_E (_v 13) 0 (_V 3 0x22a0129011c) (_J 23 Jq2n (_E (_v 14) 1 (_V 13 0x72d0800eaff25e003aaddd70a2489c7003860f50440e0ce5a10039e7e4bc00e6c18c6e03987e43410e544c49a03932c50fc0e3c0db67c38a0124) (_E (_v 15) 0 (_V 3 0x22c012b0120) (_E (_v 2) 1 (_V 13 0x89c7000ea9138e003adddd70a2489c70038631c2040e0d138e0039b2271c00e000d4ba03982655d80e9889a5043952c50fc0e3c0db67c38a0124) (_E (_v 1) 4 (_V 13 0x89c7000ea8c708103ae1ea0880eb7775c2892271c00e19138e0039b0f50440e040d4ba03982655d80e9889a5043952c50fc0e3c0db67c38a0124) (_E (_v 12) 1 (_V 6 0x282f0c2e141a011820151413) (_E (_v 10) (-3) (_E (_v 2) 3 (_E (_v 13) 1 (_V 8 0x4320130022f02080105021c0119010d) (_V 14 0x2271c003b294a9400ec613d1003afddd70a251fcefc3882271c00e1966939038344e3800e6d09e8803994a54a00e01a33fe03a62c50fc0e3c0db67c38a0124)) (_E (_v 3) 3 (_V 7 0x23202310105010201010113010d) (_E (_v 15) 1 (_V 14 0xf8ca1404b301c7749412c96f86603b10299850e259d550038601f194281283e3285039e2df0cc0e0459a4e439801f54be3125617223039384f2f40e3c29237438a0324) (_E Jq5 (-1) (_V 12 0x2e6f1c03b444e3800ec87a82203b1ddd70a2489c7003860f50440e04c708103972655d80e9889a5043952c50fc0e3c0db67c38a0124) (_E (_v 13) 2 (_E (_v 10) (-4) (_V 8 0x1436203508080805101c01180813080d) (_V 11 0x427a200ed8d4ba003b1ddd70a242d1bf03821a97400e040f90603a63d00810e54b143f038f2271c00e340db67c38a0124)) (_V 12 0x352e803b5ddd70a240d4ba03860f50440e0c1a974039b0352e80e5c1cdc003a62269410e54b143f038f1f1ed80e340db67c38a0124)))))) (_V 11 0x27e2e00ec0d4ba003afddd70a243d41103831a97400e6479ed603a607d2010e54b143f038f2271c00e340db67c38a0124))))))))))) (_V 10 0x109e8803a7ddd70a242d1bf03870f50440e100f90603a63d00810e54b143f038f2271c00e340db67c38a0124)) (_Z 21 39)) (_J 24 (_E (_v 9) 0 (_V 3 0x2270115010c) (_E (_v 10) 0 (_J 22 (_Z 21 22) (_J 22 (_E (_v 13) 0 (_V 9 0x2029142810270805101c01180826080d080b) (_E Jq5 (-2) (_V 2 0x42a0118) (_E (_v 1) 1 (_V 5 0x82b142810270118080b) (_E (_v 2) 0 (_V 4 0x22c012b01030100) (_E Jq5 (-1) (_E (_v 12) (-1) (_E (_v 6) 2 (_V 6 0xc2b202f282e141a01181426) (_E (_v 9) 1 (_V 3 0x230012f010c) (_V 12 0x18790803a848fdf60ec03ed4003aeddd70a243d411038307da800e682271c039603f6680e98b143f0390247efb0e2c0db67c38a0124))) (_V 12 0x1cb85f83a772d0800eb88285803adddd70a243d41103833968400e642271c03963d4c580e50b143f038f3970bf0e2c0db67c38a0124)) (_J 35 (_V 3 0x2270123010b) (_J 35 (_E (_v 9) 1 (_V 3 0x22e0123010c) (_J 17 (_V 3 0x22e0111010b) (_J 17 Jq1B (_V 10 0x4f3dd83aeddd70a243d41103830352e80e600f90603942c50fc0e4489c70038d09e7bb0e2c0db67c38a0124)))) (_J 35 (_V 3 0x2290123011b) (_J 35 (_E (_v 13) 1 (_V 3 0x22e0123011c) (_V 12 0xd4ba003aeddd70a24352e803860f50440e0c6a5d0039b0352e80e5844bee03942269410e40279eec38f07da800e340db67c38a0124)) (_J 35 (_V 13 0x1ea0880eb2271c003a90d4ba00eb4c708103a3ddd70a2489c70038644e3800e6c3d41103810b6c2c0e9889a50439009e7bb0e3c0db67c38a0124) (_J 35 (_E (_v 2) 1 (_V 5 0x22e0123010301000114) (_E (_v 12) 0 (_E Jq4 10 (_V 9 0x830282f282e04051402141a140101161026) (_E (_v 4) 0 (_E (_v 3) 2 (_E (_v 6) 2 (_V 9 0x20330431282f202e1002141a100101161426) (_E (_v 9) 1 (_V 3 0x2340133010c) (_V 7 0x142810340832040501160426080b))) (_E (_v 10) (-1) (_V 6 0x10330431082f041a01160426) (_J 17 (_V 11 0x427a200eccd4ba003b2ddd70a246a5d003860f50440e0c79ed6039410af850e44b143f039007da800e340db67c38a0124) (_J 17 Jq1B (_V 11 0xc61a9c0ece79eec03ae06eeb80e24ad11203834f3dd80e0442be143981f20c00e50058a1f8049101138e0012346db3e038a0824))))) (_V 11 0x1526200ec46a5d003aeddd70a240812903830d4ba00e040d4ba039603e4180e5089a50439009e7bb0e3c0db67c38a0124))) (_E (_v 3) 2 (_V 13 0x8fe77e0e9d3f17003b084f4400ebf775c28927e2e00e143d4110383427a200e6479ed603942c50fc0e3d29528038d47f3bf0e2c0db67c38a0124) (_E (_v 13) 1 (_V 3 0x2310130011c) (_V 12 0xd4ba003b1ddd70a24352e803860f50440e0c6a5d0039b0352e80e5844bee03942269410e40279eec38f07da800e340db67c38a0124))))) (_J 35 (_Z 35 40) (_J 35 (_E (_v 3) 3 (_V 7 0x1027082e1423040501160426080b) (_V 11 0x1a97400ebb775c2890d4ba00e183d41103830352e80e5844bee03942269410e40279eec38f07da800e340db67c38a0124)) (_J 35 (_Z 19 35) (_Z 20 35))))))))))))))) (_J 22 (_E (_v 3) 2 (_V 8 0xe29142830270705011607260a0d180b) (_V 12 0x1a97403a9258a7e0e9f775c2890352e80e183d41103830352e80e581cdc003942c50fc0e3ca45e4038d12c53f0e2c0db67c38a0124)) (_V 11 0xc76e600ea017b4fbd84a70455330e253245503831a97400e584dd1e0394dd94ec0e3eb0e30038d02f69f7b122c44906c38a0524)))) (_E (_v 15) (-1) (_J 34 (_Z 21 34) (_J 34 (_Z 34 37) (_J 34 (_V 5 0x1280c2701070122060b) (_J 34 (_V 4 0x428040701220326) (_J 34 (_V 5 0x827012501220114040b) (_J 34 (_V 6 0x1280427012501070122020b) (_J 34 (_V 3 0x22901220120) (_J 33 (_Z 21 33) (_J 33 (_Z 33 37) (_J 33 (_V 4 0x128010701210615) (_J 33 (_V 4 0x428040701210326) (_J 33 (_V 8 0x42901280225010702220121011e0215) (_J 33 (_V 5 0x1280125010701210215) (_J 33 (_V 4 0x42902220121011e) (_E (_v 9) 1 (_V 9 0x42a0429012801250107022201210126020c) (_J 17 (_V 3 0x22a0111010b) (_J 17 (_E (_v 9) 2 (_V 3 0x22b0111010c) (_E (_v 12) (-5) (_E (_v 15) (-3) (_J 18 (_V 8 0x502d14250c0728221421011814262012) (_J 18 (_E (_v 9) 4 (_V 3 0x22e0112010c) (_E (_v 10) 3 (_J 22 (_Z 21 22) (_J 22 (_V 11 0x427a200ebd23f7d83aeddd70a243d411038306a5d00e580f90603942c50fc0e401f6a0038d247efb0e2c0db67c38a0124) (_J 22 (_V 11 0x427a200ebc104b0ae84ae0610e10e25acc7703831a97400e586cf2a0394013636e412400503880048d0209615d122c5ffd6438a0724) (_V 11 0xc76e600ebc1ea1a3384ae0455330e253245503831a97400e584dd1e0394dd94ec0e42b0e30038d03d43467122c44906c38a0524)))) (_J 22 (_Z 21 22) (_J 22 (_V 10 0x3186a703af06eeb80e25ea088038405de730e602b44483961f20c00e50058a1f80490e849b80e346db3e038a0824) (_J 22 (_V 10 0x4fa9be704af75da380e24208a908048499dafd0e60ad112039602112cc012505e2c178049012ce3ad812340748f1e048a8824) (_V 10 0x289af9d412bfca8ca038910bfca60121005bea71c4982b44480e581105e900494307893a0124096b1a80048d03bfe5e8122804602a4)))))) Jq1E)) (_J 18 (_V 14 0x44e38004adfc97800eb3775c2892271c00e183d411038389c7000e7d138e0039d7e4bc00e6818c6e03981312680e9947c9143922c50fc0e400db67c38a0124) (_J 18 (_J 22 (_Z 21 22) (_J 22 (_V 13 0x213d10012b42d0fac389427a200e1b1c4dd03830109e880127e13d10039d248ff80e5be80e6039401557e7f124809007330490eb0cc00e34b2444c38a0d24) (_J 22 (_V 10 0x3775c2890352e80e1c3d41103830352e80e580f90603943f163b0e48b143f03902c6a780e340db67c38a0124) (_V 13 0x31db98012b456a7fc38963b7300e1805fb5a90483018edcc0127f1db98039d491ff00e580631afa04940b5ab6431248114fa27049002f96490123556d21c38a1924)))) Jq1E))) (_E (_v 3) 0 (_V 13 0x4fc5c00eb613d1003ace889760eaf775c28927e2e00e143d4110383427a200e6479ed603942c50fc0e4129528038d7444bb0e2c0db67c38a0124) (_E (_v 13) 0 (_V 3 0x22e012d011c) (_J 22 (_Z 21 22) (_J 22 (_E (_v 12) (-4) (_V 13 0x18c353812bc247efb004ae1bbae00e24091fbec048601ea0880120c123f7d8049bc61a9c0e69d112ec39601fe5814125016287e004903535640e35b6cf8038a2024) (_E (_v 2) 1 (_V 13 0x4fc5c00ec213d1003afe889760eaf775c2893733240e0d09e88039927e2e00e011978e03942c50fc0e4089c70038d7444bb0e2c0db67c38a0124) (_V 12 0x285cd03a81ea0880ec02ef3983abddd70a243d411038102d1bf0e580f90603942c50fc0e405cab1038d05de730e2c0db67c38a0124))) (_J 22 (_V 13 0xd4ba00eb9f8b1d83abddd70a240d4ba03860f50440e0c1a974039b0352e80e581cdc003942c50fc0e40a45e4038d3f163b0e2c0db67c38a0124) (_V 13 0x27e2e00ebba225d83abddd70a2427e2e03860f50440e0c4fc5c039b0352e80e583773403942c50fc0e4061e42038d7444bb0e2c0db67c38a0124)))))))) (_V 10 0x3186a703a806eeb80e253cf7603842b44480e0c42be143981f20c00e50058a1f8049101138e0012346db3e038a0824)))))))))))))))))) (_E (_v 3) 0 (_V 14 0x248ff803aa0109e88012a63f9df83a7ddd70a249f8b803850f50440e0e13d10039f427a200e7479ed603942c50fc0e3d29528038d47f3bf0e2c0db67c38a0124) (_E (_v 13) 0 (_V 3 0x22b012a011c) (_V 14 0x1c273883ab42be140ea5d112ec3a801bbae0e2491fbec3861ea0880e0c857c2839f10af850e74e139c439b3cf6b00e516287e03902064850e341b6cf838a0224)))))) (_E (_v 13) 0 (_V 6 0x42802070105021c01180126) (_V 12 0x1138e003a8ddd70a2444e3803860f50440e0c89c70039b1138e00e605473e03942269410e40279eec38f0352e80e380db67c38a0124))))) 37 ⟨⟨⟨⟨⟨f3.1,⟨f3.2,f4.1⟩⟩,⟨f4.2,⟨f5,f6.1⟩⟩⟩,⟨⟨f6.2,⟨f7,f8⟩⟩,⟨⟨f9,f10⟩,⟨f11.1,f11.2⟩⟩⟩⟩,⟨⟨⟨f13,⟨f14,f15⟩⟩,⟨⟨f16,f17⟩,⟨f18,f19.1⟩⟩⟩,⟨⟨f19.2,⟨f20,f21⟩⟩,⟨⟨f22,f26⟩,⟨f31.1,f31.2⟩⟩⟩⟩⟩,⟨⟨⟨⟨f32.1,⟨f32.2,f33.1⟩⟩,⟨⟨f33.2,f35.1⟩,⟨f35.2,f42⟩⟩⟩,⟨⟨f43,⟨f97,bad⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private noncomputable abbrev _root_.Jqv:=(_s (_a (_m 8 (_v 1)) (_m 20 (_v 8))) (_m 8 (_v 9)))
private theorem uDJX {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:wdd j a ρ τ y t φ) (lev:2 <= j):
 0  <=  217832*((8*a+20*ρ-8*τ))+2257344*(H)-255000*(y)-2255169*(τ)+2904316*((ucQ 2 τ))+56791*(i)+224671*(m)-1003588*((a%2))-283376*(if (1:ℤ) <= a then (1:ℤ) else 0)+0:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl
 have hp:=s.umi
 have te:=info.floor.secondEven lev
 have f0:0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ/\0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f2:0 <= (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)/\0 <= -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have f3:0 <= (a%2)-a+2*(a/2)/\0 <= -((a%2)-a+2*(a/2)):=by omega
 have f4:0 <= (a%2)/\0 <= 1-(a%2):=by omega
 have f5:0 <= a-(a%2):=by clear*-ha;omega
 have f6:0 <= 2*t-a-H-y/\0 <= -(2*t-a-H-y):=by clear*-tt0;omega
 have f7:0 <= a:=by clear*-ha;omega
 have f9:0 <= i:=by clear*-hn;omega
 have f10:0 <= m:=by clear*-mn;omega
 have f13:0 <= H:=by clear*-mh;omega
 have f14:0 <= (8*a+20*ρ-8*τ):=by clear*-d;omega
 have f15:0 <= (ucQ 2 τ):=by unfold ucQ;split_ifs<;>omega
 have f16:0 <= (ucQ 2 τ)-τ+2:=by unfold ucQ;split_ifs<;>omega
 have f17:0 <= 3-τ\/0 <= τ-5\/0 <= (ucQ 2 τ)-τ:=by unfold ucQ;split_ifs<;>omega
 have f19:0 <= y/\0 <= 1-y:=by clear*-hy;split_ifs at hy<;>omega
 have f20:0 <= -τ/\0 <= -y\/0 <= τ-1/\0 <= y-1:=by clear*-hy;split_ifs at hy<;>omega
 have f21:0 <= -τ\/0 <= (8*a+20*ρ-8*τ)+4*H-4*a+(-4)\/0 <= (8*a+20*ρ-8*τ)-a-16*τ-3*H+3\/0 <= (8*a+20*ρ-8*τ)-3*a-32*τ+5:=by clear*-hp;omega
 have f22:0 <= τ-1\/0 <= (8*a+20*ρ-8*τ)-a+0:=by clear*-pol;omega
 have f26:0 <= -a/\0 <= -(if (1:ℤ) <= a then (1:ℤ) else 0)\/0 <= a-1/\0 <= (if (1:ℤ) <= a then (1:ℤ) else 0)-1/\0 <= 1-(if (1:ℤ) <= a then (1:ℤ) else 0):=by split_ifs<;>omega
 have f27:0 <= 1-(if (1:ℤ) <= a then (1:ℤ) else 0):=by split_ifs<;>omega
 have f36:0 <= t-2*(t/2)/\0 <= -(t-2*(t/2)):=by clear*-te;omega
 have f97:0 <= 1-τ\/0 <= τ-3\/0 <= 1-t\/0 <= t-3\/0 <= 3-a-y\/0 <= a+y-5\/0 <= ρ-1\/0 <= -ρ-1\/0 <= -y-1\/0 <= y-2:=by have q0:=info.zfI lev;clear*-q0;by_contra! bad;apply q0<;>omega
 have f98:0 <= (ucQ 2 τ):=by have hh:=s.ht;clear*-hh;unfold ucQ;split_ifs<;>omega
 have f110:0 <= τ-2*(τ/2)/\0 <= 2*(τ/2)-τ:=by clear*-dv;omega
 have f111:0 <= 2*t-a-H-y/\0 <= a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have f112:0 <= τ:=by exact s.ht
 have f113:0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear*-xx;omega
 have f114:0 <= t-2*(t/2)/\0 <= 2*(t/2)-t:=by have xx:=info.floor.secondEven lev;clear*-xx;omega
 have f104:0 <= 3-τ\/0 <= τ-5\/0 <= (ucQ 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold ucQ;split_ifs<;>omega
 have f108:0 <= 7-τ\/0 <= τ-9\/0 <= (ucQ 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold ucQ;split_ifs<;>omega
 by_contra! bad64
 have bad:0 <= -1-(217832*((8*a+20*ρ-8*τ))+2257344*(H)-255000*(y)-2255169*(τ)+2904316*((ucQ 2 τ))+56791*(i)+224671*(m)-1003588*((a%2))-283376*(if (1:ℤ) <= a then (1:ℤ) else 0)+0):=by clear*-bad64;omega
 exact _go 120 (_B 7 (_B 3 (_B 1 (_L (a%2)) (_B 2 (_L (a)) (_L (a/2)))) (_B 5 (_B 4 (_L (t)) (_L (H))) (_B 6 (_L (y)) (_L (i))))) (_B 11 (_B 9 (_B 8 (_L (m)) (_L (ρ))) (_B 10 (_L (τ)) (_L (((ucQ 2 τ)))))) (_B 13 (_B 12 (_L (((if (1:ℤ) <= a then (1:ℤ) else 0)))) (_L (t/2))) (_B 14 (_L (τ/2)) (_L ((a+y+ρ-2*τ)/2)))))) (_B 19 (_B 9 (_B 4 (_B 2 Jq1G (_B 3 JqL Jqp)) (_B 6 Jq1S Jq1M)) (_B 14 (_B 11 (_B 10 Jq10 Jq11) (_B 12 (_L (_le Jq1 Jqv)) (_B 13 Jq2l (_L (_le Jq1 (_a (_s (_v 10) (_v 9)) (_n 2))))))) (_B 16 (_B 15 (_L (_al (_le Jq1 (_s (_n 3) (_v 9))) (_al (_le Jq1 (_s (_v 9) (_n 5))) (_le Jq1 (_s (_v 10) (_v 9)))))) JqF) (_B 17 JqO (_B 18 (_L (_al (_bo (_le Jq1 (_g (_v 9))) Jq1I) (_bo (_le Jq1 (_s (_v 9) Jq9)) (_le Jq1 (_s (_v 5) Jq9))))) (_L (_al (_le Jq1 (_g (_v 9))) (_al (_le Jq1 (_a (_s (_a Jqv Jq1y) Jqx) (_g (_n 4)))) (_al (_le Jq1 (_a (_s (_s (_s Jqv (_v 1)) (_m 16 (_v 9))) Jq2m) (_n 3))) (_le Jq1 (_a (_s (_s Jqv Jq1F) (_m 32 (_v 9))) (_n 5)))))))))))) (_B 28 (_B 23 (_B 21 (_B 20 (_L (_al (_le Jq1 (_s (_v 9) Jq9)) (_le Jq1 (_a (_s Jqv (_v 1)) Jq1)))) (_L (_al (_bo Jq20 (_le Jq1 (_g (_v 11)))) (_bo (_le Jq1 (_s (_v 1) Jq9)) (_bo (_le Jq1 (_s (_v 11) Jq9)) (_le Jq1 (_s Jq9 (_v 11)))))))) (_B 22 (_L (_le Jq1 (_s Jq9 (_v 11)))) (_L (_le Jq1 (_s (_v 3) JqX))))) (_B 25 (_B 24 (_L (_le Jq1 (_g (_s (_v 3) JqX)))) (_L (_le Jq1 (_s (_v 9) JqM)))) (_B 26 (_L (_le Jq1 (_s JqM (_v 9)))) (_B 27 (_L (_le Jq1 (_s (_s Jq2v Jq29) JqY))) (_L (_le Jq1 (_s JqY (_s Jq2v Jq29)))))))) (_B 33 (_B 30 (_B 29 (_L (_le Jq1 (_s Jq2a (_a (_s (_s (_a (_a (_a (_s (_s (_a (_m 217832 Jqv) (_m 2257344 (_v 4))) (_m 255000 (_v 5))) (_m 2255169 (_v 9))) (_m 2904316 (_v 10))) (_m 56791 (_v 6))) (_m 224671 (_v 7))) JqC) (_m 283376 (_v 11))) Jq1)))) Jqb) (_B 31 Jqb (_B 32 Jqb Jqb))) (_B 35 (_B 34 Jqb Jqb) (_B 36 Jqb (_B 37 Jqb Jqb)))))) (_J 20 (_J 17 (_V 11 0xddd70a203d41103840452f00e743d411039403e4180e7889a5043912c50fc0e300d4ba038b2271c00e280db67c389011c) (_J 18 (_Z 17 18) (_J 18 (_E (_v 13) 0 (_V 3 0x21f01110119) (_E (_v 12) 0 (_V 6 0x420010701050217011e010a) (_V 13 0x89c7000e83775c2882271c00e183d411038444e3800e58114bc039d31c2040e509957603902269410e34279eec38c0352e80e2c0db67c389011c))) (_J 18 (_V 11 0xddd70a203d41103840452f00e742ff5703940352e80e484b14fc39103e4180e40b143f038c2c6a780e280db67c389011c) (_V 11 0xddd70a2027e2e03870f50440e0c114bc039d0352e80e491fcefc39103e4180e40b143f038c2271c00e280db67c389011c))))) (_J 17 (_E (_v 3) 0 (_V 5 0x22001050114010f010a) (_J 19 (_Z 17 19) (_E (_v 12) 0 (_V 3 0x22101200117) (_E (_s Jq2v Jq29) 2 (_V 13 0x26e68e012881bfc6c004a10b43eb0e2006ff1b00486c713740e0c0dfe36004963836300e5529528039305a3334d1245f033a038f02401ccc1230b2444c3890d1c) (_E (_v 14) 1 (_V 14 0x1cb42003a389c7000e87775c2882271c00e183d411038344e3800e58114bc03957e43410e444c49a038f2c50fc0e3018c6e038b3968400e6c0db67c389011c) (_V 12 0x213d1003a30b43eb0e231c4dd03833836300e549f8b80393750f580e7c0553ed3449102401ccc123006ff1b0048a427a200e68b2444c3890d1c)))))) (_J 18 (_Z 17 18) (_J 18 (_E (_v 13) 0 (_V 3 0x22001110119) (_E (_v 2) 0 (_E (_v 12) 0 (_V 6 0x422010502170114011f010a) (_E (_v 8) 0 (_V 14 0xac0e4504a3044e380012881136c0404a106eeb80e20044e380048602a15a28120c089c70004960226d80812008a5e003950132aec01240058a1f8048c3d00810e2c6db3e0389081c) (_E (_v 13) 1 (_V 14 0x857c283a4427a200e8da974003a2ddd70a206a5d003860f50440e0cd4ba003960452f00e5479ed603902c50fc0e341f6a0038a10af850e640db67c389011c) (_J 14 (_V 3 0x224010e0118) (_J 14 (_V 14 0x2271c003a244e3800e87775c2882271c00e18c7081038344e3800e5889c7003800452f00e5499576039009e7bb0e38b143f038d0352e80e2c0db67c389011c) (_V 11 0xc61a9c0e8c1bbae03887a82200e0c8a5e0039e4f3dd80e507c8300390016287e0123842be1438b01138e0012286db3e0389081c)))))) (_E (_v 3) 2 (_E (_v 3) 1 (_V 7 0x2230221010501020101011f010a) (_E (_v 8) 0 (_V 7 0x14240822102004050112041f0818) (_J 14 (_E (_v 13) 1 (_V 14 0x857c283a5427a200e905a37e03a31ea0880e87775c2880b46fc0e183d41103810452f00e543cac503902c50fc0e345cab1038a10af850e640db67c389011c) (_V 3 0x225010e0118)) (_J 14 (_E (_v 13) 2 (_V 3 0x225010e0119) (_V 14 0x4f3dd83a50409480e887a82203a1ddd70a200812903850f50440e04114bc03950352e80e48077dd03902c50fc0e345cab1038a09e7bb0e600db67c389011c)) (_V 13 0xc61a9c0e915a22403a2f504400e841bbae03882b44480e15ea08803812297800e54308e2039f016287e0123842be1438b013ed24812286db3e0389081c))))) (_E (_v 12) 1 (_V 3 0x22301220117) (_V 13 0x352e800e8f775c2880d4ba00e183d41103831a97400e58114bc03950352e80e4844bee03902269410e34279eec38c07da800e280db67c389011c))))) (_J 18 (_E (_v 13) 0 (_V 3 0x22001110119) (_V 12 0x9629f83a0ddd70a203d41103830452f00e540d4ba03940352e80e480f90603902c50fc0e30b1a9e038a12c53f0e600db67c389011c)) (_V 11 0xddd70a203d41103830452f00e7827e2e03940352e80e491fcefc39103e4180e40b143f038c2271c00e280db67c389011c)))))) 29 ⟨⟨⟨⟨⟨f3.1,f3.2⟩,⟨f4.1,f4.2⟩⟩,⟨⟨f5,f6.1⟩,⟨f6.2,⟨f7,f9⟩⟩⟩⟩,⟨⟨⟨f10,f13⟩,⟨f14,⟨f15,f16⟩⟩⟩,⟨⟨f17,f19.1⟩,⟨f19.2,⟨f20,f21⟩⟩⟩⟩⟩,⟨⟨⟨⟨f22,f26⟩,⟨f27,f36.1⟩⟩,⟨⟨f36.2,f110.1⟩,⟨f110.2,⟨f113.1,f113.2⟩⟩⟩⟩,⟨⟨⟨bad,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private noncomputable abbrev _root_.Jq1a:=(_s (_s (_s (_m 2 (_v 1)) (_v 2)) (_v 3)) (_v 4))
private noncomputable abbrev _root_.Jq16:=(_s (_a (_m 8 (_v 2)) (_m 20 (_v 9))) (_m 8 (_v 7)))
private noncomputable abbrev _root_.Jq1V:=(_B 11 Jq2l (_L (_le Jq1 (_a (_s (_v 10) (_v 7)) (_n 2)))))
private noncomputable abbrev _root_.Jq1N:=(_B 15 Jqm (_B 16 (_L (_le Jq1 (_s (_v 2) Jq9))) (_L (_le Jq1 (_g (_s (_v 2) Jq9))))))
private noncomputable abbrev _root_.Jqa:=(_s (_a (_a (_v 2) (_v 4)) (_v 9)) (_m 2 (_v 7)))
private noncomputable abbrev _root_.Jq1x:=(_L (_al (_le Jq1 (_s (_n 3) (_v 7))) (_al (_le Jq1 (_s (_v 7) (_n 5))) (_le Jq1 (_s (_v 10) (_v 7))))))
private theorem uDJY {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:wdd j a ρ τ y t φ) (lev:2 <= j):
 0  <=  217832*((8*a+20*ρ-8*τ))+2257344*(H)-255000*(y)-2255169*(τ)+2904316*((ucQ 2 τ))+56791*(i)+224671*(m)-1003588*((a%2))-3936928:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have te:=info.floor.secondEven lev
 have f0:0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ/\0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f4:0 <= (a%2)/\0 <= 1-(a%2):=by omega
 have f5:0 <= a-(a%2):=by clear*-ha;omega
 have f6:0 <= 2*t-a-H-y/\0 <= -(2*t-a-H-y):=by clear*-tt0;omega
 have f8:0 <= τ:=by clear*-ht;omega
 have f9:0 <= i:=by clear*-hn;omega
 have f10:0 <= m:=by clear*-mn;omega
 have f11:0 <= τ-2*(τ/2)/\0 <= -(τ-2*(τ/2)):=by clear*-dv;omega
 have f13:0 <= H:=by clear*-mh;omega
 have f14:0 <= (8*a+20*ρ-8*τ)-16:=by clear*-d;omega
 have f15:0 <= (ucQ 2 τ):=by unfold ucQ;split_ifs<;>omega
 have f16:0 <= (ucQ 2 τ)-τ+2:=by unfold ucQ;split_ifs<;>omega
 have f19:0 <= y/\0 <= 1-y:=by clear*-hy;split_ifs at hy<;>omega
 have f20:0 <= -τ/\0 <= -y\/0 <= τ-1/\0 <= y-1:=by clear*-hy;split_ifs at hy<;>omega
 have f22:0 <= a-1/\0 <= -(a-1):=by clear*-sim;omega
 have f25:0 <= t-2*(t/2)/\0 <= -(t-2*(t/2)):=by clear*-te;omega
 have f97:0 <= 1-τ\/0 <= τ-3\/0 <= 1-t\/0 <= t-3\/0 <= 3-a-y\/0 <= a+y-5\/0 <= ρ-1\/0 <= -ρ-1\/0 <= -y-1\/0 <= y-2:=by have q0:=info.zfI lev;clear*-q0;by_contra! bad;apply q0<;>omega
 have f98:0 <= (ucQ 2 τ):=by have hh:=s.ht;clear*-hh;unfold ucQ;split_ifs<;>omega
 have f110:0 <= τ-2*(τ/2)/\0 <= 2*(τ/2)-τ:=by clear*-dv;omega
 have f111:0 <= 2*t-a-H-y/\0 <= a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have f112:0 <= τ:=by exact s.ht
 have f113:0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear*-xx;omega
 have f114:0 <= t-2*(t/2)/\0 <= 2*(t/2)-t:=by have xx:=info.floor.secondEven lev;clear*-xx;omega
 have f104:0 <= 3-τ\/0 <= τ-5\/0 <= (ucQ 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold ucQ;split_ifs<;>omega
 have f108:0 <= 7-τ\/0 <= τ-9\/0 <= (ucQ 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold ucQ;split_ifs<;>omega
 by_contra! bad64
 have bad:0 <= -1-(217832*((8*a+20*ρ-8*τ))+2257344*(H)-255000*(y)-2255169*(τ)+2904316*((ucQ 2 τ))+56791*(i)+224671*(m)-1003588*((a%2))-3936928):=by clear*-bad64;omega
 exact _go 120 (_B 6 (_B 3 (_B 1 (_L (a%2)) (_B 2 (_L (t)) (_L (a)))) (_B 4 (_L (H)) (_B 5 (_L (y)) (_L (i))))) (_B 9 (_B 7 (_L (m)) (_B 8 (_L (τ)) (_L (τ/2)))) (_B 11 (_B 10 (_L (ρ)) (_L (((ucQ 2 τ))))) (_B 12 (_L (t/2)) (_L ((a+y+ρ-2*τ)/2)))))) (_B 14 (_B 7 (_B 3 (_B 1 JqL (_B 2 Jqp (_L (_le Jq1 Jq1a)))) (_B 5 (_B 4 (_L (_le Jq1 (_g Jq1a))) JqF) (_B 6 JqQ (_L (_le Jq1 Jq13))))) (_B 10 (_B 8 Jq2c (_B 9 Jq1Z (_L (_le Jq1 (_s Jq16 (_n 16)))))) (_B 12 Jq1V (_B 13 Jq11 Jq1Q)))) (_B 21 (_B 17 Jq1N (_B 19 (_B 18 (_L (_le Jq1 (_s (_v 1) Jq1b))) (_L (_le Jq1 (_g (_s (_v 1) Jq1b))))) (_B 20 (_L (_le Jq1 (_s Jqa JqX))) (_L (_le Jq1 (_s JqX Jqa)))))) (_B 25 (_B 23 (_B 22 Jq1x (_L (_le Jq1 (_s Jq2a (_s (_s (_a (_a (_a (_s (_s (_a (_m 217832 Jq16) (_m 2257344 (_v 3))) (_m 255000 (_v 4))) (_m 2255169 (_v 7))) (_m 2904316 (_v 10))) (_m 56791 (_v 5))) (_m 224671 (_v 6))) JqC) (_n 3936928)))))) (_B 24 Jqb Jqb)) (_B 27 (_B 26 Jqb Jqb) (_B 28 Jqb Jqb))))) (_E (_v 1) 0 (_V 5 0x2170102010f010c0108) (_J 14 (_V 11 0x44e3800e5f775c2842271c00e0c3d41103812271c00e409957603982269410e38b143f038a0352e80e240db67c3850116) (_E (_v 8) 0 (_V 3 0x219010e0107) (_E (_v 11) 0 (_V 3 0x21a01170112) (_E (_v 12) (-1) (_E (_v 9) 1 (_V 5 0x141c1019081001090806) (_J 21 (_V 12 0x109e88039c89c7000e6b775c2842271c00e0c3d411038144e3800e441f6a003902655d80e34b143f038b10af850e540db67c3850116) (_J 21 (_V 12 0x2271c0039addd70a1089c7003830f50440e05138e003912271c00e4099576038d2c50fc0e2c0d4ba038909e7bb0e540db67c3850116) (_V 10 0x3186a7039c06eeb80e11ea08803814f3dd80e3c7c830038d10af850e24044e3800488016287e012546db3e03850816)))) (_V 14 0x213d10039b89c7000e6a3f9df8399ddd70a1089c7003830f50440e05138e003914a54a00e41a33fe038d2c50fc0e2909e88039347f3bf0e180db67c3850116)))))) 23 ⟨⟨⟨⟨f4.1,⟨f4.2,f6.1⟩⟩,⟨⟨f6.2,f9⟩,⟨f10,f11.1⟩⟩⟩,⟨⟨f11.2,⟨f13,f14⟩⟩,⟨⟨f15,f16⟩,⟨f19.1,f19.2⟩⟩⟩⟩,⟨⟨⟨f20,⟨f22.1,f22.2⟩⟩,⟨⟨f25.1,f25.2⟩,⟨f113.1,f113.2⟩⟩⟩,⟨⟨⟨f104,bad⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private noncomputable abbrev _root_.Jq2f:=(_L (_le Jq1 (_s (_v 10) Jq1b)))
private noncomputable abbrev _root_.Jq1U:=(_L (_le Jq1 (_a (_s Jq9 (_v 10)) Jq1b)))
private noncomputable abbrev _root_.Jq1K:=(_L (_le Jq1 (_a (_s (_v 12) (_v 6)) (_n 2))))
private noncomputable abbrev _root_.JqJ:=(_L (_al (_le Jq1 (_s (_n 3) (_v 6))) (_al (_le Jq1 (_s (_v 6) (_n 5))) (_le Jq1 (_s (_v 12) (_v 6))))))
private noncomputable abbrev _root_.JqK:=(_L (_al (_le Jq1 (_s (_n 7) (_v 6))) (_al (_le Jq1 (_s (_v 6) (_n 9))) (_le Jq1 (_s (_v 12) (_v 6))))))
private noncomputable abbrev _root_.Jq1L:=(_L (_al (_le Jq1 (_a Jq22 (_m 3 (_v 5)))) (_le Jq1 (_a (_s Jq2 Jqx) Jq1y))))
private noncomputable abbrev _root_.Jqz:=(_L (_al (_le Jq1 (_s (_s (_a Jq2 Jq1y) Jqx) (_m 4 (_v 5)))) (_al (_le Jq1 (_s (_s (_s (_a Jq2 (_m 3 (_v 5))) (_v 1)) (_m 16 (_v 6))) Jq2m)) (_le Jq1 (_s (_s (_a Jq2 (_m 5 (_v 5))) Jq1F) (_m 32 (_v 6)))))))
private noncomputable abbrev _root_.Jq1Y:=(_L (_le Jq1 (_s Jq0 JqM)))
private noncomputable abbrev _root_.Jq2e:=(_B 42 (_B 40 Jqb (_B 41 Jqb Jqb)) (_B 43 Jqb (_B 44 Jqb Jqb)))
private noncomputable abbrev _root_.Jq3:=(_E Jq4 0 (_V 11 0x44d2820e9d60637c3a6418a010e941bbae03892269410e15ea0880384016287e012446a5d003900135f741123c6db3e038a0824) (_E Jq0 (-1) (_E (_v 13) (-1) (_E (_v 10) 0 (_V 10 0xac0e4504aa018dcc2812987c83003a506eeb80e25ea0880384016287e01244f4020439001138e00123c6db3e038a0824) (_E (_v 6) 1 (_V 10 0xf402043ab427a200ea80f90603a5ddd70a242d1bf03870f50440e10b143f03912271c00e3c0db67c38a0124) (_E (_v 13) (-2) (_E (_v 6) 2 (_V 6 0x22d022c012a0107011c0115) (_E (_v 9) 1 (_V 3 0x12d022e010c) (_J 19 (_V 3 0x22e0113010b) (_J 19 (_E (_v 9) 2 (_V 3 0x22f0113010c) (_E (_v 10) 2 (_V 5 0x8261430102f0110080b) (_E Jq4 26 (_V 11 0x215f0a0ec4084f44004b02fd0450e941bbae03896ae7650e1c42be143857a82200e10058a1f8049201243d85123c6db3e038a0824) (_E Jq5 1 (_E (_v 9) 3 (_V 11 0x215f0a0ecd09e8803b003e4180e97775c2890b46fc0e1c3d41103842c50fc0e4889c70038f10af850e300db67c38a0124) (_J 20 (_V 3 0x2330114010b) (_J 20 (_V 10 0x3d41103a603e4180e97775c2890f50440e10279eec3942c50fc0e480d4ba03902271c00e3c0db67c38a0124) (_V 10 0x4f3dd83b303e4180e97775c2890f50440e0cb143f03940352e80e4089c70038f09e7bb0e2c0db67c38a0124)))) (_V 11 0x8469db0e99a974003b213cf760ec454e4143a506eeb80e24279eec3867a82200e10058a1f804920109a645123c6db3e038a0824))))) (_V 10 0x4f3dd83ae03e4180e97775c2890f50440e0cb143f03930352e80e4089c70038f09e7bb0e2c0db67c38a0124))))) (_V 11 0x84f4400eb11fcefc3ab3733240e991978e03a5ddd70a243d4110384427a200e6cb143f03912271c00e3c0db67c38a0124)))) (_V 11 0x560722812a40e1bde304a6032cbc1412946eeb8038901ea088012100ac0e45049b058a1f8012451fcefc390044e3800123db6cf8038a2024)) (_V 11 0x213d10012a23f9df83a702018cdf129807abf8044a506eeb80e251fcefc3867a82200e10058a1f80491cb9a410e3c6db3e038a0824)))
private noncomputable abbrev _root_.Jq1m:=(_V 12 0xd4ba003aa03e4180e97775c2890d4ba00e183d41103831a97400e740d4ba039a2269410e48279eec39107da800e3c0db67c38a0124)
private noncomputable abbrev _root_.Jq1e:=(_V 13 0x709ce20ea1d112ec3b0215f0a0eb8f3dac03a501bbae0e2491fbec3861ea0880e0c42be1439f384e710e756287e03922064850e3c1b6cf838a0224)
private noncomputable abbrev _root_.Jq2s:=(_J 35 (_Z 21 35) (_Z 22 35))
private theorem uDJZ {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:wdd j a ρ τ y t φ) (lev:2 <= j):
 0  <=  217832*((8*a+20*ρ-8*τ))+2257344*(H)-255000*(y)-2255169*(τ)+2904316*((ucQ 2 τ))+56791*(i)+224671*(m)-1003588*((a%2))+0:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have ext0:=s.uuO
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have ze:=info.floor.firstEven (by omega)
 unfold zz at ze
 have te:=info.floor.secondEven lev
 have f0:0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ/\0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1:0 <= (a+y+ρ-2*τ)-a-y-ρ+2*τ/\0 <= -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f2:0 <= (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)/\0 <= -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have f3:0 <= (a%2)-a+2*(a/2)/\0 <= -((a%2)-a+2*(a/2)):=by omega
 have f4:0 <= (a%2)/\0 <= 1-(a%2):=by omega
 have f5:0 <= a-(a%2):=by clear*-ha;omega
 have f6:0 <= 2*t-a-H-y/\0 <= -(2*t-a-H-y):=by clear*-tt0;omega
 have f7:0 <= a:=by clear*-ha;omega
 have f8:0 <= τ:=by clear*-ht;omega
 have f9:0 <= i:=by clear*-hn;omega
 have f10:0 <= m:=by clear*-mn;omega
 have f11:0 <= τ-2*(τ/2)/\0 <= -(τ-2*(τ/2)):=by clear*-dv;omega
 have f12:0 <= (ρ)-2*(ρ/2)/\0 <= 1-(ρ)+2*(ρ/2):=by omega
 have f13:0 <= H:=by clear*-mh;omega
 have f14:0 <= (8*a+20*ρ-8*τ):=by clear*-d;omega
 have f15:0 <= (ucQ 2 τ):=by unfold ucQ;split_ifs<;>omega
 have f16:0 <= (ucQ 2 τ)-τ+2:=by unfold ucQ;split_ifs<;>omega
 have f17:0 <= 3-τ\/0 <= τ-5\/0 <= (ucQ 2 τ)-τ:=by unfold ucQ;split_ifs<;>omega
 have f18:0 <= 7-τ\/0 <= τ-9\/0 <= (ucQ 2 τ)-τ:=by unfold ucQ;split_ifs<;>omega
 have f19:0 <= y/\0 <= 1-y:=by clear*-yl yh;omega
 have f20:0 <= -τ\/0 <= -y:=by clear*-yu;omega
 have f22:0 <= (8*a+20*ρ-8*τ)-a+3*y\/0 <= (8*a+20*ρ-8*τ)-4*a+4*H:=by clear*-pol;omega
 have f24:0 <= -τ\/0 <= (8*a+20*ρ-8*τ)-1\/0 <= -(a%2)\/0 <= -ρ-2/\0 <= 3*a-8*τ:=by clear*-pos d;omega
 have f31:0 <= (8*a+20*ρ-8*τ)+4*H-4*a-4*y\/0 <= (8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H\/0 <= (8*a+20*ρ-8*τ)+5*y-3*a-32*τ:=by clear*-ext0;omega
 have f33:0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 <= -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=by clear*-ze;omega
 have f34:0 <= t-2*(t/2)/\0 <= -(t-2*(t/2)):=by clear*-te;omega
 have f35:0 <= ((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\0 <= 1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by omega
 have f36:0 <= ((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)/\0 <= -(((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)):=by omega
 have f37:0 <= (((a+y+ρ-2*τ+t)/2))-2*((a+y+ρ-2*τ+t)/4)/\0 <= 1-(((a+y+ρ-2*τ+t)/2))+2*((a+y+ρ-2*τ+t)/4):=by omega
 have f40:0 <= (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)/\0 <= -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)):=by omega
 have f41:0 <= (t+4*τ-y)-(t+4*τ-y)/\0 <= -((t+4*τ-y)-(t+4*τ-y)):=by omega
 have f42:0 <= (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))/\0 <= -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=by omega
 have f44:0 <= -τ\/0 <= -t-1\/0 <= 1-a-ρ-6*τ\/0 <= -(4*a+3*y+4*ρ+1)-1\/0 <= -(t+4*τ-y)-1\/0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0 <= (a+y+ρ-2*τ)+t\/0 <= 2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t:=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.2
   simp only[zz,wd1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f45:0 <= -τ\/0 <= -t-1\/0 <= 1-a-ρ-6*τ\/0 <= -(4*a+3*y+4*ρ+1)-1\/0 <= -(t+4*τ-y)-1\/0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0 <= ((a+y+ρ-2*τ+t)/2)\/0 <= 2*((a+y+ρ-2*τ+t)/4)-((a+y+ρ-2*τ+t)/2):=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).shifted lev |>.1
   simp only[zz,wd1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f97:0 <= 1-τ\/0 <= τ-3\/0 <= 1-t\/0 <= t-3\/0 <= 3-a-y\/0 <= a+y-5\/0 <= ρ-1\/0 <= -ρ-1\/0 <= -y-1\/0 <= y-2:=by have q0:=info.zfI lev;clear*-q0;by_contra! bad;apply q0<;>omega
 have f98:0 <= (ucQ 2 τ):=by have hh:=s.ht;clear*-hh;unfold ucQ;split_ifs<;>omega
 have f110:0 <= τ-2*(τ/2)/\0 <= 2*(τ/2)-τ:=by clear*-dv;omega
 have f111:0 <= 2*t-a-H-y/\0 <= a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have f112:0 <= τ:=by exact s.ht
 have f113:0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear*-xx;omega
 have f114:0 <= t-2*(t/2)/\0 <= 2*(t/2)-t:=by have xx:=info.floor.secondEven lev;clear*-xx;omega
 have f104:0 <= 3-τ\/0 <= τ-5\/0 <= (ucQ 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold ucQ;split_ifs<;>omega
 have f108:0 <= 7-τ\/0 <= τ-9\/0 <= (ucQ 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold ucQ;split_ifs<;>omega
 by_contra! bad64
 have bad:0 <= -1-(217832*((8*a+20*ρ-8*τ))+2257344*(H)-255000*(y)-2255169*(τ)+2904316*((ucQ 2 τ))+56791*(i)+224671*(m)-1003588*((a%2))+0):=by clear*-bad64;omega
 exact _go 120 (_B 8 (_B 4 (_B 2 (_B 1 (_L (a%2)) (_L (a))) (_B 3 (_L (a/2)) (_L (t)))) (_B 6 (_B 5 (_L (H)) (_L (y))) (_B 7 (_L (τ)) (_L (i))))) (_B 12 (_B 10 (_B 9 (_L (m)) (_L (τ/2))) (_B 11 (_L (ρ)) (_L (ρ/2)))) (_B 14 (_B 13 (_L (((ucQ 2 τ)))) (_L ((a+y+ρ-2*τ)/2))) (_B 15 (_L (t/2)) (_B 16 (_L ((a+y+ρ-2*τ+t)/2)) (_L ((a+y+ρ-2*τ+t)/4))))))) (_B 26 (_B 13 Jqc (_B 19 (_B 16 (_B 14 Jq2f (_B 15 Jq1U Jq11)) (_B 17 (_L (_le Jq1 Jq2)) (_B 18 (_L (_le Jq1 (_v 12))) Jq1K))) (_B 22 (_B 20 JqJ (_B 21 JqK JqF)) (_B 24 (_B 23 JqO (_L (_al Jqh Jq1I))) (_B 25 Jq1L (_L (_al Jqh (_al (_le Jq1 (_s Jq2 Jq9)) (_al (_le Jq1 (_g (_v 0))) (_bo (_le Jq1 (_s (_g (_v 10)) (_n 2))) (_le Jq1 (_s Jq1F (_m 8 (_v 6)))))))))))))) (_B 39 (_B 32 (_B 29 (_B 27 Jqz (_B 28 Jq1Y (_L (_le Jq1 (_g (_s Jq0 JqM)))))) (_B 30 (_L (_le Jq1 (_s (_v 3) JqY))) (_B 31 (_L (_le Jq1 (_g (_s (_v 3) JqY)))) (_L (_le Jq1 (_s Jq1R Jq1p)))))) (_B 35 (_B 33 (_L (_le Jq1 (_a (_s Jq9 Jq1R) Jq1p))) (_B 34 (_L (_le Jq1 (_s (_v 15) (_m 2 (_v 16))))) (_L (_le Jq1 (_a (_s Jq9 (_v 15)) (_m 2 (_v 16))))))) (_B 37 (_B 36 Jql (_L (_le Jq1 (_s Jq2a (_a (_s (_a (_a (_a Jq1J (_m 2904316 (_v 12))) Jq23) Jq1X) JqC) Jq1))))) (_B 38 Jqb Jqb)))) (_B 45 Jq2e (_B 48 (_B 46 Jqb (_B 47 Jqb Jqb)) (_B 50 (_B 49 Jqb Jqb) (_B 51 Jqb Jqb)))))) (_E (_v 5) 0 (_J 24 (_E (_v 1) 0 Jq3 (_E (_v 3) 0 (_V 5 0x227012601050115010f) (_E (_v 14) 0 (_V 3 0x2280127011e) (_E Jq5 0 (_V 12 0x1f1ed803a989c7000ea236ac603a5ddd70a2489c7003860f50440e0d138e0039d2271c00e6089a50439209e7bb0e440db67c38a0124) (_J 26 (_J 35 (_V 12 0xd4ba003a803e4180e9489a5043a3ddd70a24352e803860f50440e0c6a5d0039d0352e80e68b143f039107da800e3c0db67c38a0124) (_J 35 (_E (_v 9) 1 (_V 3 0x22a0123010c) (_J 19 (_V 3 0x22a0113010b) (_J 19 (_E (_v 9) 2 (_V 3 0x22b0113010c) (_V 13 0x352e800ea04f3dd83ab03e4180e97775c2890d4ba00e183d41103831a97400e740d4ba039a2c50fc0e481f6a0038f09e7bb0e2c0db67c38a0124)) (_V 10 0x4f3dd83aa03e4180e97775c2890f50440e0cb143f03930352e80e4089c70038f09e7bb0e2c0db67c38a0124)))) (_J 35 (_V 3 0x2280123011d) (_J 35 (_E (_v 14) 1 (_V 3 0x22a0123011e) Jq1m) (_J 35 (_E (_v 3) 2 (_E (_v 2) 0 (_V 13 0x44e3800eae271c003a82655d80e97775c2892271c00e18c7081038344e3800e7489c7003802269410e48279eec3910352e80e400db67c38a0124) (_E Jq0 (-2) (_E (_v 1) 2 (_V 13 0x1ea0880eae271c003a831c2040eb49957603a5ddd70a2489c70038644e3800e743d41103812269410e48279eec3910352e80e400db67c38a0124) (_E (_v 15) (-1) (_J 19 (_V 8 0x2828282e0d2d1420141d011811152013) (_J 19 (_V 12 0x15262003a803e4180e941f6a003a3ddd70a245498803860f50440e0ca9310039d0352e80e68279eec3932c50fc0e480db67c38a0124) (_V 13 0x367a84812a00630d4e04ae2d45280e946eeb8038976dcc40e1807a82200483c61a9c0e8006cf509049d058a1f80124dd112ec39003d75b3c123db6cf8038a2024))) (_E Jq4 12 (_V 6 0x82f142d142c0405011a1415) (_E (_v 10) 0 (_V 7 0x82a1030042d042c0405011a0c15) Jq1e)))) (_E (_v 13) (-1) (_V 3 0x22d012c011c) (_E (_v 15) 0 (_V 6 0x228022e022d0120011d011b) (_E Jq4 7 (_V 12 0x65cd2084a82269410ebcc7e6843a51f6a000e8c0ddd703895498800e18f50440383cb9a410e74352e8039ab143f00e4436d9f038a0424) (_V 13 0x197348212a11fcefc3af0213d10012b4c7e6843a501295280128c0ddd7038989c7000e18f50440383cb9a410e740427a20049bb143f00e4436d9f038a0424)))))) (_V 11 0x2a4c400ea80f90603a507da800e8f775c2891526200e183d41103830352e80e6889a50439209e7bb0e440db67c38a0124)) (_J 35 (_E (_v 14) 1 (_V 5 0x42a01230105021e010f) Jq1m) (_J 35 (_J 19 (_V 12 0x1a974003a81e7b580e9509e8803a3ddd70a246a5d003860f50440e0cd4ba0039d10af850e4cb143f039207da800e3c0db67c38a0124) (_J 19 (_E (_v 9) 2 (_V 3 0x22a0113010c) (_V 13 0x13cf760ea8d4ba003a803e4180e97775c2890d4ba00e183d41103831a97400e740d4ba039a2c50fc0e481f6a0038f09e7bb0e2c0db67c38a0124)) (_V 11 0x9e7bb00e9db97a603a5c61a9c0e8c1bbae03894f3dd80e19ea0880383016287e0124c42be14390c450280e3c6db3e038a0824))) (_J 35 (_V 10 0x109e8803a3ddd70a243d411038306a5d00e685acca039507d2010e4891fbec39107da800e3c0db67c38a0124) Jq2s)))))))) (_J 26 (_E (_v 2) 1 (_V 13 0x522f200eaac6a7803a83a47480e97775c28912c53f0e20b1a9e03863867d40e0d6353c039d0352e80e68a45e403802c50fc0e440db67c38a0124) (_V 11 0x6a5d000eab7734003a50ddd700e26ff57003832269410e68d4ba0038112c53f0e600b143f00491028e57c3123cdb67c038a1024)) (_V 12 0x9f8b803a81e7b580e97775c28947f3bf0e2027e2e03860f50440e0c4fc5c039d0352e80e68b143f03911879080e3c0db67c38a0124))))))) (_E (_v 1) 0 Jq3 (_E (_v 3) 0 (_V 5 0x227012601050115010f) (_J 25 (_V 11 0x1a97400e9c44bee03a5ddd70a24352e803860f50440e0c89a5043990352e80e60b143f039107da800e3c0db67c38a0124) (_J 25 (_E (_v 14) 0 (_V 3 0x2280127011e) (_E (_v 1) 1 (_V 12 0x89c7003a989c7000ea09957603a5ddd70a2489c7003860f50440e0d138e0039d0352e80e6489a50439209e7bb0e440db67c38a0124) (_E (_v 2) 0 (_V 4 0x22a012901030100) (_E Jq5 0 (_V 2 0x42b0119) (_J 35 (_V 12 0xd4ba003a8112fb80e9489a5043a3ddd70a24352e803860f50440e0c6a5d0039d0352e80e60b143f039107da800e3c0db67c38a0124) (_J 35 (_E (_v 9) 1 (_V 3 0x22c0123010c) (_J 19 (_V 3 0x22c0113010b) (_J 19 (_E (_v 9) 2 (_V 3 0x22d0113010c) (_V 13 0x352e800ea04f3dd83ad112fb80e97775c2890d4ba00e183d41103831a97400e740d4ba03982c50fc0e481f6a0038f09e7bb0e2c0db67c38a0124)) (_V 10 0x4f3dd83ac03e4180e97775c2890f50440e0c0d4ba03992c50fc0e4c89c70038f09e7bb0e2c0db67c38a0124)))) (_J 35 (_V 3 0x2280123011d) (_J 35 (_E (_v 2) 2 (_V 12 0x3ed4003ac190a380e94a931003a3ddd70a24549880386172ac40e0c1f6a003800352e80e6089a50439209e7bb0e440db67c38a0124) (_V 11 0x1a97400eb00f90603a5ddd70a240812903830d4ba00e040d4ba03982269410e48279eec3911526200e3c0db67c38a0124)) (_J 35 (_E Jq0 (-2) (_E (_v 1) 2 (_V 13 0x1ea0880eaa271c003a831c2040eb49957603a5ddd70a2489c70038644e3800e743d41103810352e80e6489a50439209e7bb0e440db67c38a0124) (_E (_v 15) (-1) (_J 19 (_V 8 0x2828282e0c2d1420141d011914152013) (_J 19 (_V 12 0x15262003a8112fb80e941f6a003a3ddd70a245498803860f50440e0ca9310039d0352e80e60279eec3932c50fc0e480db67c38a0124) (_V 13 0x367a84812a00630d4e04ae2d45280e946eeb8038976dcc40e1807a82200483c61a9c0e8006cf509049d7444bb0e6416287e0049303d75b3c123db6cf8038a2024))) (_E Jq4 12 (_V 6 0x82f142d142c040501181015) (_E (_v 10) 0 (_V 10 0x27d25143b0247efb0eb4d0cfec3ac01bbae0e247a82203831138e00e60b1af2c39558a1f80e481b6cf838a0224) Jq1e)))) (_E (_v 2) 1 (_E (_v 13) (-1) (_V 3 0x22e012c011c) (_E (_v 15) 0 (_V 6 0x228022f022e0120011d011b) (_E Jq4 7 (_V 13 0x197348212a089a5043b03ed4000eb61a48843a503775c0e255262003865cab100e0f2e690439d1f6a000e00352e80398b143f00e4436d9f038a0424) (_V 14 0x65cd2084a847f3bf0ec0084f44004ae0252a50012b4056d30844a503775c0e26271c0038601669390120f2e690439d0109e880126c04a54a00480b143f00e4436d9f038a0424)))) (_V 5 0x22d0123010201010115))) (_J 35 (_E (_v 3) 2 (_V 4 0x22c01230105010f) (_E (_v 14) 1 (_V 3 0x22d012c011e) (_V 12 0xd4ba003ad112fb80e97775c2890d4ba00e183d41103831a97400e740d4ba03982269410e48279eec39107da800e3c0db67c38a0124))) (_J 35 (_J 19 (_V 13 0x1ea0880ea8b46fc03a80f2b140e9509e8803a3ddd70a242d1bf0386168df80e743d411038110af850e4cb143f0392172ac40e3c0db67c38a0124) (_J 19 (_E (_v 9) 2 (_V 3 0x22c0113010c) (_V 13 0x352e800ea04f3dd83ac112fb80e97775c2890d4ba00e183d41103831a97400e740d4ba03982c50fc0e481f6a0038f09e7bb0e2c0db67c38a0124)) (_V 11 0x9e7bb00ea87c83003a5c61a9c0e8c1bbae03892b44480e0d3cf76038110af850e64058a1f8049301138e00123c6db3e038a0824))) (_J 35 (_V 10 0xf90603a5427a200e8f775c2890f50440e0c1a974039807d2010e4891fbec39107da800e3c0db67c38a0124) Jq2s)))))))))))) (_J 25 (_E (_v 2) 0 (_V 4 0x228012601000119) (_E (_v 14) 0 (_V 3 0x2290127011e) (_J 35 (_V 12 0xd4ba003a9112fb80e9489a5043a3ddd70a24352e803861a97400e743d41103990352e80e60b143f039107da800e3c0db67c38a0124) (_J 35 (_E (_v 9) 1 (_V 3 0x22a0123010c) (_V 13 0x13cf760ea8d4ba003a9112fb80e97775c2890d4ba00e186a5d0039d0f50440e640d4ba03982c50fc0e481f6a0038f09e7bb0e2c0db67c38a0124)) (_J 35 (_V 3 0x2290123011d) (_J 35 (_V 11 0x112fb80e946a5d003a3ddd70a24352e803860f50440e640d4ba03982269410e48279eec39107da800e3c0db67c38a0124) (_J 35 (_E Jq5 0 (_V 12 0xfb5003aa44e3800ea45473e03a5ddd70a2444e3803862271c00e743d4110399044e380e6089a50439209e7bb0e440db67c38a0124) (_E (_v 1) 2 (_V 12 0x89c7003ab89c7000ea49957603a5ddd70a2489c70038644e3800e743d41103992269410e48279eec3910352e80e400db67c38a0124) (_E (_v 2) 1 (_V 4 0x12b022c01000119) (_V 5 0x22c0123010201010115)))) (_J 35 (_E (_v 2) 2 (_V 5 0x22a0125012301000119) (_V 11 0x1a97400ea80f90603a5ddd70a24352e803810204a40e640d4ba03982269410e48279eec3911526200e3c0db67c38a0124)) (_J 35 (_V 12 0x91fbec04a9b11cac0e97186a703a306eeb80e2647efb03860123f7d81275ea088039910af850e60058a1f804923ed4000e3c6db3e038a0824) (_J 35 (_V 10 0xf90603a5427a200e8f775c2890f50440e641a974039807d2010e4891fbec39107da800e3c0db67c38a0124) Jq2s)))))))))) (_V 10 0x7c83003a506eeb80e25ea08803831f48040ea0fa63103991db87d0e60058a1f804919cac0c0e3c6db3e038a0824))))))) (_E (_v 3) 0 (_V 5 0x226012501070105010f) (_J 23 (_E (_v 14) 0 (_V 3 0x2270126011e) (_J 26 (_V 12 0xd4ba003a7ddd70a24352e803860f50440e0c6a5d0039d0352e80e6889a50439703e4180e58b143f039107da800e3c0db67c38a0124) (_J 26 (_E (_v 2) 1 (_E (_v 16) 0 (_V 14 0x39684003a9fc97800e9c4c49a03a5ddd70a2489c7003860f50440e0dcb42003a23968400e81f92f0039d7e43410e5cb143f03910631b80e400db67c38a0124) (_E (_v 11) (-1) (_E (_v 1) 2 (_V 5 0x82b282a08080110140e) (_E (_v 13) 1 (_V 6 0x282c0c2b1425141c20170110) (_V 12 0x213d1003ac4fc5c00ea3775c28947f3bf0e20dccc90383427a200e6c9f8b80380465e380e58b143f03912271c00e3c0db67c38a0124))) (_V 12 0x213d1003aa168df80e9b775c2890b46fc0e183d41103843d00810e5c3cac503962c50fc0e445cab1038f427a200e340db67c38a0124))) (_E (_v 3) 2 (_V 7 0x22902280125010501020101010f) (_E (_v 14) 1 (_V 3 0x22a0129011e) (_E (_v 10) (-3) (_E (_v 11) (-2) (_E (_v 2) 3 (_V 6 0x142b102d0808080308000110) (_V 11 0x6a5d00eb7775c28912c53f0e202ff5703830352e80e680d4ba03810ddcd00e58b143f03912c6a780e3c0db67c38a0124)) (_V 3 0x22c012b010d)) (_V 13 0x427a200eacb46fc03aa1ea0880ea3775c2890b46fc0e185a37e039d0f50440e04f402043970f2b140e58b143f0391172ac40e3c0db67c38a0124))))) (_E (_v 11) (-1) (_E (_v 13) 1 (_V 7 0x102918280825081c081701100c0e) (_V 11 0x84f4400ea41154cc3890167c2bb1221324550383427a200e6c352e8039a9868b80e5b7653b0391ac38c00e3c44906c38a0524)) (_V 12 0x213d1003a8168df80e9b775c2890b46fc0e183d41103843d00810e5c3cac503962c50fc0e445cab1038f427a200e340db67c38a0124))))) (_Z 23 37)))) 37 ⟨⟨⟨⟨⟨f3.1,⟨f3.2,f4.1⟩⟩,⟨f4.2,⟨f5,f6.1⟩⟩⟩,⟨⟨f6.2,⟨f7,f8⟩⟩,⟨⟨f9,f10⟩,⟨f11.1,f11.2⟩⟩⟩⟩,⟨⟨⟨f12.1,⟨f12.2,f13⟩⟩,⟨f14,⟨f15,f16⟩⟩⟩,⟨⟨f17,⟨f18,f19.1⟩⟩,⟨⟨f19.2,f20⟩,⟨f22,f24⟩⟩⟩⟩⟩,⟨⟨⟨⟨f31,⟨f33.1,f33.2⟩⟩,⟨f34.1,⟨f34.2,f35.1⟩⟩⟩,⟨⟨f35.2,⟨f37.1,f37.2⟩⟩,⟨⟨f97,bad⟩,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uBYg {j:ℕ} (lev:2<=j):
 FnA ⟨217832,2257344,0,-255000,-2255169,2904316,0⟩ ulU 2 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have cap:=s.kind
 interval_cases k
 ·have v:=uDJV s div info lev
  norm_num [ulU,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=uDJW s div info lev
  norm_num [ulU,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=uDJX s div info lev
  by_cases ap:(1:ℤ) <= a<;>norm_num [ulU,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢<;>linarith only[v]
 ·have v:=uDJY s div info lev
  norm_num [ulU,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=uDJZ s div info lev
  norm_num [ulU,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
end ProximityPrize.SubmissionBinaryLower.ufn.J60
end ProofsBetaTapeLater70
section ProofsBetaTapeFirst70
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 12500000
private theorem uDJK {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:wdd j a ρ τ y t φ) (lev:j=0):
 0  <=  319600*((8*a+20*ρ-8*τ))+1443200*(H)+139497*(y)-1440824*(τ)+1440824*((ucQ 2 τ))+414000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+6291243:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol⟩:=s.z rfl
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have floor0:=info.floor.first lev
 unfold zz at floor0
 have f0:0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ/\0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1:0 <= (a+y+ρ-2*τ)-a-y-ρ+2*τ/\0 <= -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f4:0 <= (a%2)/\0 <= 1-(a%2):=by omega
 have f5:0 <= a-(a%2):=by clear*-ha;omega
 have f6:0 <= 2*t-a-H-y/\0 <= -(2*t-a-H-y):=by clear*-tt0;omega
 have f7:0 <= a:=by clear*-ha;omega
 have f8:0 <= τ:=by clear*-ht;omega
 have f9:0 <= i:=by clear*-hn;omega
 have f10:0 <= m:=by clear*-mn;omega
 have f11:0 <= τ-2*(τ/2)/\0 <= -(τ-2*(τ/2)):=by clear*-dv;omega
 have f12:0 <= (ρ)-2*(ρ/2)/\0 <= 1-(ρ)+2*(ρ/2):=by omega
 have f13:0 <= H+1:=by clear*-mh;omega
 have f14:0 <= (8*a+20*ρ-8*τ)+12:=by clear*-d;omega
 have f15:0 <= (ucQ 2 τ):=by unfold ucQ;split_ifs<;>omega
 have f16:0 <= (ucQ 2 τ)-τ+2:=by unfold ucQ;split_ifs<;>omega
 have f19:0 <= y/\0 <= 1-y:=by clear*-hy;split_ifs at hy<;>omega
 have f20:0 <= -τ/\0 <= -y\/0 <= τ-1/\0 <= y-1:=by clear*-hy;split_ifs at hy<;>omega
 have f21:0 <= -τ\/0 <= (8*a+20*ρ-8*τ)+4*H-4*a+16\/0 <= (8*a+20*ρ-8*τ)-a-16*τ-3*H+13\/0 <= (8*a+20*ρ-8*τ)-3*a-32*τ+20:=by clear*-hp;omega
 have f22:0 <= τ-1\/0 <= (8*a+20*ρ-8*τ)-a+13:=by clear*-pol;omega
 have f23:0 <= -τ\/0 <= (8*a+20*ρ-8*τ)-a\/0 <= (8*a+20*ρ-8*τ)-4*a+4*H+(16):=by clear*-pol;omega
 have f25:0 <= ((a+y+ρ-2*τ))-2*((a+y+ρ-2*τ)/2)/\0 <= 1-((a+y+ρ-2*τ))+2*((a+y+ρ-2*τ)/2):=by omega
 have f27:0 <= φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2):=by clear*-floor0;omega
 have f28:0 <= φ+1:=by clear*-floor0;omega
 have f34:0 <= (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)/\0 <= -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)):=by omega
 have f35:0 <= (t+4*τ-y)-(t+4*τ-y)/\0 <= -((t+4*τ-y)-(t+4*τ-y)):=by omega
 have f36:0 <= (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))/\0 <= -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=by omega
 have f37:0 <= -τ\/0 <= -t-1\/0 <= 1-a-ρ-6*τ\/0 <= -(4*a+3*y+4*ρ+1)-1\/0 <= -(t+4*τ-y)-1\/0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0 <= (a+y+ρ-2*τ)\/0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.1
   simp only[zz,wd1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f40:0 <= -τ\/0 <= -t-1\/0 <= 1-a-ρ-6*τ\/0 <= -(4*a+3*y+4*ρ+1)-1\/0 <= -(t+4*τ-y)-1\/0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0 <= (a+y+ρ-2*τ)\/0 <= φ+(a+y+ρ-2*τ)+1\/0 <= 2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,wd1,wfi,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98:0 <= (ucQ 2 τ):=by have hh:=s.ht;clear*-hh;unfold ucQ;split_ifs<;>omega
 have f110:0 <= τ-2*(τ/2)/\0 <= 2*(τ/2)-τ:=by clear*-dv;omega
 have f111:0 <= 2*t-a-H-y/\0 <= a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have f112:0 <= τ:=by exact s.ht
 have f104:0 <= 3-τ\/0 <= τ-5\/0 <= (ucQ 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold ucQ;split_ifs<;>omega
 have f108:0 <= 7-τ\/0 <= τ-9\/0 <= (ucQ 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold ucQ;split_ifs<;>omega
 by_contra! bad64
 have bad:0 <= -1-(319600*((8*a+20*ρ-8*τ))+1443200*(H)+139497*(y)-1440824*(τ)+1440824*((ucQ 2 τ))+414000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+6291243):=by clear*-bad64;omega
 exact _go 120 (_B 7 (_B 3 (_B 1 (_L (a%2)) (_B 2 (_L (a)) (_L (t)))) (_B 5 (_B 4 (_L (H)) (_L (y))) (_B 6 (_L (i)) (_L (m))))) (_B 10 (_B 8 (_L (τ)) (_B 9 (_L (τ/2)) (_L (ρ)))) (_B 12 (_B 11 (_L (ρ/2)) (_L (((ucQ 2 τ))))) (_B 13 (_L ((a+y+ρ-2*τ)/2)) (_L (φ)))))) (_B 19 (_B 9 (_B 4 (_B 2 (_B 1 JqL Jqp) (_B 3 Jqw (_L (_le Jq1 Jq19)))) (_B 6 (_B 5 (_L (_le Jq1 (_g Jq19))) JqZ) (_B 7 JqF (_B 8 JqQ (_L (_le Jq1 Jq13)))))) (_B 14 (_B 11 (_B 10 Jq2c (_L (_le Jq1 (_s (_v 9) Jq2b)))) (_B 12 (_L (_le Jq1 (_a (_s Jq9 (_v 9)) Jq2b))) (_B 13 (_L (_le Jq1 (_a (_v 3) Jq9))) (_L (_le Jq1 (_a JqH (_n 12))))))) (_B 16 (_B 15 Jq1W (_L (_le Jq1 (_a (_s (_v 11) (_v 7)) (_n 2))))) (_B 17 Jq11 (_B 18 Jq1Q Jqm))))) (_B 29 (_B 24 (_B 21 (_B 20 (_L (_al (_le Jq1 (_s (_v 7) Jq9)) (_le Jq1 (_a (_s JqH (_v 1)) (_n 13))))) Jq1z) (_B 22 (_L (_le Jq1 (_s Jq8 JqX))) (_B 23 (_L (_le Jq1 (_a (_s Jq9 Jq8) JqX))) (_L (_le Jq1 (_s (_a (_v 13) Jq8) JqX)))))) (_B 26 (_B 25 (_L (_le Jq1 (_a (_v 13) Jq9))) (_L (_al JqR (_al Jq2q (_al Jq1r (_al Jq18 (_al (_le Jq1 (_s (_g JqT) Jq9)) (_al Jq24 (_al (_le Jq1 Jq8) (_le Jq1 (_s JqX Jq8))))))))))) (_B 27 (_L (_al JqR (_al Jq2q (_al Jq1r (_al Jq18 (_al (_le Jq1 (_s (_g JqT) Jq9)) (_al Jq24 (_al (_le Jq1 Jq8) (_al (_le Jq1 (_a (_a (_v 13) Jq8) Jq9)) (_le Jq1 (_s (_a (_a JqM Jq8) (_n 2)) (_v 2)))))))))))) (_B 28 Jq1v (_L (_le Jq1 (_s Jq2a (_a (_s (_a (_a (_a (_a (_s (_a (_a (_m 319600 JqH) (_m 1443200 (_v 3))) (_m 139497 (_v 4))) (_m 1440824 (_v 7))) (_m 1440824 (_v 11))) (_m 414000 (_v 13))) (_m 56791 (_v 5))) (_m 224671 (_v 6))) JqC) (_n 6291243))))))))) (_B 34 (_B 31 (_B 30 Jqb Jqb) (_B 32 Jqb (_B 33 Jqb Jqb))) (_B 36 (_B 35 Jqb Jqb) (_B 37 Jqb (_B 38 Jqb Jqb)))))) (_E (_v 10) (-1) (_E (_v 12) (-1) (_J 18 (_V 6 0x281e0c05141620121410010d) (_J 20 (_Z 18 20) (_J 20 (_V 13 0x2703800e7a70380039d0299850e18b7c33038112f3900e604e07003961381c00e506791ec39f41f4a80e3d08420038c4e07000e2c292374387031c) (_V 13 0x12900a79b8dd6039dddd70a183d41103810651300e6025202960581600e5008a8c439f15fc380e380883a438d371bac0e2c0db67c387011c)))) (_J 18 (_J 19 (_Z 18 19) (_V 12 0x32898039eddd70a183d41103810651300e5c0f29403930430470e7c2f82e039215fc380e3b151028d1605800e300db67c387011c)) (_J 20 (_Z 18 20) (_J 20 (_V 12 0x30c460039d0610e10e19acc7703812c38500e609c0e003940ee65f0e7dcb882038f2703800e3a689a0038c6188c00e2c5ffd64387071c) (_V 13 0xca2600e796c9fc039dddd70a183d41103810651300e5c160580394065a780e4810c11c39115fc380e3805566838d2d93f80e2c0db67c387011c))))) (_J 18 (_V 12 0x30c460039dddd70a185eccf03850f50440e081944c03983cffb80e480883a439015fc380e3858160038c6188c00e280db67c387011c) (_J 25 (_Z 18 25) (_J 25 (_V 5 0x10501030219011e010c) (_J 25 (_V 5 0x21d010501190612010a) (_J 25 (_V 5 0x81d04050119031e040a) (_J 25 (_V 13 0xc311800e77775c2861f53330e141e7fdc3830f50440e083cffb83990651300e6015fc3839115fc380e387695dc38c6188c00e280db67c387011c) (_J 25 (_V 8 0x41d030501030219011e0412010c020a) (_J 25 (_V 12 0x218472039dddd70a18220e9038206cca00e0479ff703990651300e60717bcc39115fc380e3858160038c4308e40e280db67c387011c) (_E Jq8 (-2) (_E (_v 7) 1 (_V 12 0xf3fee03a0c311800e77775c28617b33c0e143d41103820651300e600883a439e15fc380e3858160038c6188c00e280db67c387011c) (_J 26 (_Z 18 26) (_J 26 (_V 5 0x1050103021a011e010c) (_J 26 (_V 4 0x80200c05141a010d) (_J 26 (_V 5 0x8200c05051a0f1e010d) (_J 26 (_V 6 0x82001050103021a0111010c) (_J 26 (_V 7 0x302016050a03141a0a1e010d0a0c) (_J 26 (_Z 26 31) (_J 26 (_E (_v 12) (-2) (_E (_v 9) 0 (_J 20 (_Z 18 20) (_J 20 (_V 12 0x1381c003a24ceaa00e840a661438612f3900e68b7c3303812675500e644e070039419e47b0e7907d2a038f4210800e30292374387031c) (_V 12 0x16058003a238ad600e87775c2860651300e683d41103811c56b00e641605803941826690e7857f0e038f04e0700e340db67c387011c))) (_J 20 (_Z 18 20) (_J 20 (_V 11 0x1944c00e8b775c286099d540e081944c039a05b2f00e040d30903940430470e4457f0e038f1605800e300db67c387011c) (_V 11 0x1944c00e8b775c2860f50440e081944c039a023fc50e5010c11c39115fc380e3c04317c38d0d066c0e300db67c387011c)))) (_E (_v 3) (-1) (_E (_v 2) 0 (_V 13 0x93ab080e8f0c46003a18611c80e83775c28649d5840e0c3d41103820651300e618623003951592530e4457f0e038e5fdb040e300db67c387011c) (_V 14 0x9c0e003a31a61200e8670380039dddd70a184e07003840651300e683d41103810d30900e54938a5c39115fc380e3c0a0f0038c4e07000e280db67c387011c)) (_V 13 0x1605800e890592803a11107480e81d42a0039dddd70a181944c039a0f50440e0482c94039524e2970e4457f0e038e3a85400e280db67c387011c))) (_E (_v 13) 0 (_V 13 0x95bcd00e857c39203a02703800e77775c2862703800e0d381c0039a0f50440e04938a5c39115fc380e38f4240038c1381c00e280db67c387011c) (_E (_v 12) (-2) (_E (_v 9) 0 (_J 20 (_Z 18 20) (_J 20 (_V 13 0x674bc00e8d1a65c03a20299850e1812f3903830979c80e68b7c330381234cb80e6454583039424f28f0e7907d2a038f46cd640e30292374387031c) (_V 13 0x64b8600e8ce2b5803a2ddd70a180651303830328980e683d41103811c56b00e641799cc3941ce34d0e7857f0e038f0545830e340db67c387011c))) (_J 27 (_V 11 0x6188c00e8c1944c03a1ddd70a185eccf03850f50440e080883a439e15fc380e3c58160038c2703800e6c0db67c387011c) (_J 27 (_E (_v 8) 2 (_V 3 0x2240109011b) (_E (_v 10) 0 (_J 20 (_Z 18 20) (_J 20 (_V 14 0x2c077c03a58d32e00e901843843860b0e140e0c5870a039a6b31dc0e0495bcd039403d84b0e7a67962038fa534940e31603be038b4699700e205ffd64387071c) (_V 14 0x1d1b2c03a538ad600e93775c28601944c0e0c0ca26039a0f50440e041799cc3948c9d0a7857f0e038f01baad0e34e8d96038b1c56b00e200db67c387011c))) (_E (_v 7) 6 (_V 13 0x20b2500e9af301403a5ddd70a18587bc038501944c0e0c3d41103820328980e6a327429e15fc380e3c5e673038c5e60280e280db67c387011c) (_J 20 (_Z 18 20) (_J 20 (_V 12 0x3775c28601944c0e0c119c983820328980e682ba47838104b8020e52327429e050dc00e4857f0e038f1799cc0e300db67c387011c) (_V 12 0x1437003a6ddd70a180651303830f50440e080ca26039a03e8480e52327429e15fc380e3f3ee828d07f8ac0e300db67c387011c)))))) (_V 9 0x651300e87775c2860f50440e040883a439e04e0700e3458160038c15fc380e6c0db67c387011c)))) (_E (_v 2) 0 (_V 13 0x93ab080e8f0c46003a20651300e861847203a0ddd70a192756103830f50440e098623003951592530e4457f0e038e5fdb040e300db67c387011c) (_V 14 0x9c0e003a32703800e881944c03a19c0e000e77775c2861381c00e103d41103811381c00e54938a5c39115fc380e3c0a0f0038c4e07000e280db67c387011c))))))))))))) (_V 13 0x1e7fdc0e7e18472039dddd70a18220e9038206cca00e041944c03990651300e5c717bcc39115fc380e3858160038c4308e40e280db67c387011c))))))))))) 29 ⟨⟨⟨⟨⟨f4.1,f4.2⟩,⟨f5,f6.1⟩⟩,⟨⟨f6.2,f7⟩,⟨f9,⟨f10,f11.1⟩⟩⟩⟩,⟨⟨⟨f11.2,f12.1⟩,⟨f12.2,⟨f13,f14⟩⟩⟩,⟨⟨f15,f16⟩,⟨f19.1,⟨f19.2,f20⟩⟩⟩⟩⟩,⟨⟨⟨⟨f22,f23⟩,⟨f25.1,⟨f25.2,f27⟩⟩⟩,⟨⟨f28,f37⟩,⟨f40,⟨f104,bad⟩⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private noncomputable abbrev _root_.Jq25:=(_L (_le Jq1 (_a (_s Jq9 Jq0) JqM)))
private noncomputable abbrev _root_.Jqe:=(_L (_al Jqh (_al JqP (_al Jqi (_al Jq6 (_al JqV (_al Jqy (_al (_le Jq1 Jq0) (_le Jq1 (_s JqM Jq0))))))))))
private noncomputable abbrev _root_.Jq2g:=(_a (_a Jq1p (_m 2 Jq0)) (_n 2))
private noncomputable abbrev _root_.JqS:=(_s (_a (_a (_m 319600 Jq2) (_m 1443200 (_v 4))) (_m 139497 (_v 5))) (_m 1440824 (_v 6)))
private noncomputable abbrev _root_.Jq2o:=(_Z 22 24)
private noncomputable abbrev _root_.Jq1g:=(_V 5 0x10701050226012d010f)
private noncomputable abbrev _root_.Jq1f:=(_V 13 0x3cffb80ec4441d203b04308e40eb3775c28906cca00e0c1944c03a0182eac0e70220e903811c5ef30e5457f0e03911605800e3c0db67c38a012b)
private noncomputable abbrev _root_.Jq1O:=(_V 9 0x651300edf775c2890f50440e0c1381c039a0220e90eb458160038f15fc380ea80db67c38a012b)
private theorem uDJL {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:wdd j a ρ τ y t φ) (lev:j=0):
 0  <=  319600*((8*a+20*ρ-8*τ))+1443200*(H)+139497*(y)-1440824*(τ)+1440824*((ucQ 2 τ))+414000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+3002490:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have floor0:=info.floor.first lev
 unfold zz at floor0
 have f0:0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ/\0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1:0 <= (a+y+ρ-2*τ)-a-y-ρ+2*τ/\0 <= -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f2:0 <= (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)/\0 <= -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have f3:0 <= (a%2)-a+2*(a/2)/\0 <= -((a%2)-a+2*(a/2)):=by omega
 have f4:0 <= (a%2)/\0 <= 1-(a%2):=by omega
 have f5:0 <= a-(a%2):=by clear*-ha;omega
 have f6:0 <= 2*t-a-H-y/\0 <= -(2*t-a-H-y):=by clear*-tt0;omega
 have f7:0 <= a:=by clear*-ha;omega
 have f8:0 <= τ:=by clear*-ht;omega
 have f9:0 <= i:=by clear*-hn;omega
 have f10:0 <= m:=by clear*-mn;omega
 have f11:0 <= τ-2*(τ/2)/\0 <= -(τ-2*(τ/2)):=by clear*-dv;omega
 have f12:0 <= (ρ)-2*(ρ/2)/\0 <= 1-(ρ)+2*(ρ/2):=by omega
 have f13:0 <= H+1:=by clear*-mh;omega
 have f14:0 <= (8*a+20*ρ-8*τ)+8:=by clear*-d;omega
 have f15:0 <= (ucQ 2 τ):=by unfold ucQ;split_ifs<;>omega
 have f16:0 <= (ucQ 2 τ)-τ+2:=by unfold ucQ;split_ifs<;>omega
 have f17:0 <= 3-τ\/0 <= τ-5\/0 <= (ucQ 2 τ)-τ:=by unfold ucQ;split_ifs<;>omega
 have f19:0 <= y/\0 <= 1-y:=by clear*-hy;split_ifs at hy<;>omega
 have f20:0 <= -τ/\0 <= -y\/0 <= τ-1/\0 <= y-1:=by clear*-hy;split_ifs at hy<;>omega
 have f21:0 <= -τ\/0 <= (8*a+20*ρ-8*τ)+4*H-4*a+12\/0 <= (8*a+20*ρ-8*τ)-a-16*τ-3*H+11\/0 <= (8*a+20*ρ-8*τ)-3*a-32*τ+15:=by clear*-hp;omega
 have f23:0 <= -τ\/0 <= (8*a+20*ρ-8*τ)-a\/0 <= (8*a+20*ρ-8*τ)-4*a+4*H+(12):=by clear*-pol;omega
 have f24:0 <= (8*a+20*ρ-8*τ)-a+11\/0 <= (8*a+20*ρ-8*τ)-4*a+4*H+(12):=by clear*-pol;omega
 have f26:0 <= (8*a+20*ρ-8*τ)+7\/0 <= H-a-1/\0 <= τ-1:=by clear*-d pos;omega
 have f27:0 <= (8*a+20*ρ-8*τ)-(-3)\/0 <= (-5)-(8*a+20*ρ-8*τ)\/0 <= τ-(1)\/0 <= (-1)-τ\/0 <= a-(8)\/0 <= (6)-a\/0 <= H-5:=by clear*-first;omega
 have f31:0 <= ((a+y+ρ-2*τ))-2*((a+y+ρ-2*τ)/2)/\0 <= 1-((a+y+ρ-2*τ))+2*((a+y+ρ-2*τ)/2):=by omega
 have f32:0 <= (t)-2*(t/2)/\0 <= 1-(t)+2*(t/2):=by omega
 have f33:0 <= φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2):=by clear*-floor0;omega
 have f34:0 <= φ+1:=by clear*-floor0;omega
 have f35:0 <= ((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\0 <= 1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by omega
 have f36:0 <= ((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)/\0 <= -(((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)):=by omega
 have f38:0 <= (((a+y+ρ-2*τ+t)/2)+t)-2*(((a+y+ρ-2*τ+t)/2+t)/2)/\0 <= 1-(((a+y+ρ-2*τ+t)/2)+t)+2*(((a+y+ρ-2*τ+t)/2+t)/2):=by omega
 have f39:0 <= (3*a+1)-(3*a+1)/\0 <= -((3*a+1)-(3*a+1)):=by omega
 have f40:0 <= (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)/\0 <= -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)):=by omega
 have f41:0 <= (t+4*τ-y)-(t+4*τ-y)/\0 <= -((t+4*τ-y)-(t+4*τ-y)):=by omega
 have f42:0 <= (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))/\0 <= -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=by omega
 have f43:0 <= -τ\/0 <= -t-1\/0 <= 1-a-ρ-6*τ\/0 <= -(4*a+3*y+4*ρ+1)-1\/0 <= -(t+4*τ-y)-1\/0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0 <= (a+y+ρ-2*τ)\/0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.1
   simp only[zz,wd1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f44:0 <= -τ\/0 <= -t-1\/0 <= 1-a-ρ-6*τ\/0 <= -(4*a+3*y+4*ρ+1)-1\/0 <= -(t+4*τ-y)-1\/0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0 <= (a+y+ρ-2*τ)+t\/0 <= 2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t:=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.2
   simp only[zz,wd1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f45:0 <= -τ\/0 <= -t-1\/0 <= 1-a-ρ-6*τ\/0 <= -(4*a+3*y+4*ρ+1)-1\/0 <= -(t+4*τ-y)-1\/0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0 <= φ+(a+y+ρ-2*τ)\/0 <= 4*φ+4*(a+y+ρ-2*τ)+4-(3*a+1)+1\/0 <= 4*φ+4*(a+y+ρ-2*τ)+4-(4*a+3*y+4*ρ+1)+1\/0 <= 2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y)\/0 <= 2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y+(a+y+ρ-2*τ))\/0 <= 2*φ+2*(a+y+ρ-2*τ)+2-t\/0 <= 2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,wd1,wfi,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f46:0 <= -τ\/0 <= -t-1\/0 <= 1-a-ρ-6*τ\/0 <= -(4*a+3*y+4*ρ+1)-1\/0 <= -(t+4*τ-y)-1\/0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0 <= (a+y+ρ-2*τ)\/0 <= φ+(a+y+ρ-2*τ)+1\/0 <= 2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,wd1,wfi,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98:0 <= (ucQ 2 τ):=by have hh:=s.ht;clear*-hh;unfold ucQ;split_ifs<;>omega
 have f110:0 <= τ-2*(τ/2)/\0 <= 2*(τ/2)-τ:=by clear*-dv;omega
 have f111:0 <= 2*t-a-H-y/\0 <= a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have f112:0 <= τ:=by exact s.ht
 have f104:0 <= 3-τ\/0 <= τ-5\/0 <= (ucQ 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold ucQ;split_ifs<;>omega
 have f108:0 <= 7-τ\/0 <= τ-9\/0 <= (ucQ 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold ucQ;split_ifs<;>omega
 by_contra! bad64
 have bad:0 <= -1-(319600*((8*a+20*ρ-8*τ))+1443200*(H)+139497*(y)-1440824*(τ)+1440824*((ucQ 2 τ))+414000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+3002490):=by clear*-bad64;omega
 exact _go 120 (_B 9 (_B 4 (_B 2 (_B 1 (_L (a%2)) (_L (a))) (_B 3 (_L (a/2)) (_L (t)))) (_B 6 (_B 5 (_L (H)) (_L (y))) (_B 7 (_L (τ)) (_B 8 (_L (i)) (_L (m)))))) (_B 13 (_B 11 (_B 10 (_L (τ/2)) (_L (ρ))) (_B 12 (_L (ρ/2)) (_L (((ucQ 2 τ)))))) (_B 15 (_B 14 (_L ((a+y+ρ-2*τ)/2)) (_L (t/2))) (_B 16 (_L (φ)) (_B 17 (_L ((a+y+ρ-2*τ+t)/2)) (_L (((a+y+ρ-2*τ+t)/2+t)/2))))))) (_B 33 (_B 16 (_B 8 Jq7 (_B 12 (_B 10 (_B 9 JqQ Jq10) (_B 11 Jq1i (_L (_le Jq1 Jq14)))) (_B 14 (_B 13 Jq2d Jq2f) (_B 15 Jq1U Jq1P)))) (_B 24 (_B 20 (_B 18 (_B 17 (_L (_le Jq1 (_a Jq2 (_n 8)))) (_L (_le Jq1 (_v 12)))) (_B 19 Jq1K JqJ)) (_B 22 (_B 21 JqF JqO) (_B 23 JqB JqE))) (_B 28 (_B 26 (_B 25 (_L (_al Jqh (_al (_le Jq1 Jq22) (_le Jq1 (_a (_a (_s Jq2 Jqx) Jq1y) (_n 12)))))) (_L (_al (_le Jq1 (_a Jq22 (_n 11))) (_le Jq1 (_a (_a (_s Jq2 Jqx) Jq1y) (_n 12)))))) (_B 27 (_L (_al (_le Jq1 (_a Jq2 (_n 7))) Jq1H)) (_L (_al (_le Jq1 (_s Jq2 (_g (_n 3)))) (_al (_le Jq1 (_s (_g (_n 5)) Jq2)) Jq17))))) (_B 30 (_B 29 Jq1Y Jq25) (_B 31 (_L (_le Jq1 (_s (_v 3) JqY))) (_B 32 (_L (_le Jq1 (_a (_s Jq9 (_v 3)) JqY))) (_L (_le Jq1 (_s (_a (_v 15) Jq0) JqM))))))))) (_B 49 (_B 41 (_B 37 (_B 35 (_B 34 (_L (_le Jq1 (_a (_v 15) Jq9))) (_L (_le Jq1 (_s Jq1R (_m 2 (_v 16)))))) (_B 36 (_L (_le Jq1 (_a (_s Jq9 Jq1R) (_m 2 (_v 16))))) (_L (_le Jq1 (_s (_a (_v 16) (_v 3)) (_m 2 (_v 17))))))) (_B 39 (_B 38 (_L (_le Jq1 (_a (_s Jq9 (_a (_v 16) (_v 3))) (_m 2 (_v 17))))) Jqe) (_B 40 (_L (_al Jqh (_al JqP (_al Jqi (_al Jq6 (_al JqV (_al Jqy (_al (_le Jq1 Jq1R) (_le Jq1 (_s (_s (_m 2 (_v 16)) Jq0) (_v 3))))))))))) (_L (_al Jqh (_al JqP (_al Jqi (_al Jq6 (_al JqV (_al Jqy (_al (_le Jq1 (_a (_v 15) Jq0)) (_al (_le Jq1 (_a (_s (_a (_a (_m 4 (_v 15)) (_m 4 Jq0)) (_n 4)) (_a Jq1F Jq9)) Jq9)) (_al (_le Jq1 (_a (_s (_a (_a (_m 4 (_v 15)) (_m 4 Jq0)) (_n 4)) Jq1C) Jq9)) (_al (_le Jq1 (_s Jq2g Jq4)) (_al (_le Jq1 (_s Jq2g (_a Jq4 Jq0))) (_al (_le Jq1 (_s Jq2g (_v 3))) (_le Jq1 (_s (_a (_a Jq1p Jq0) (_n 2)) (_v 3))))))))))))))))))) (_B 45 (_B 43 (_B 42 (_L (_al Jqh (_al JqP (_al Jqi (_al Jq6 (_al JqV (_al Jqy (_al (_le Jq1 Jq0) (_al (_le Jq1 (_a (_a (_v 15) Jq0) Jq9)) (_le Jq1 (_s (_a (_a Jq1p Jq0) (_n 2)) (_v 3)))))))))))) JqK) (_B 44 (_L (_le Jq1 (_s Jq2a (_a (_s (_a (_a (_a (_a JqS (_m 1440824 (_v 12))) (_m 414000 (_v 15))) Jq23) Jq1X) JqC) (_n 3002490))))) Jqb)) (_B 47 (_B 46 Jqb Jqb) (_B 48 Jqb Jqb)))) (_B 57 (_B 53 (_B 51 (_B 50 Jqb Jqb) (_B 52 Jqb Jqb)) (_B 55 (_B 54 Jqb Jqb) (_B 56 Jqb Jqb))) (_B 61 (_B 59 (_B 58 Jqb Jqb) (_B 60 Jqb Jqb)) (_B 63 (_B 62 Jqb Jqb) (_B 64 Jqb (_B 65 Jqb Jqb))))))) (_E (_v 10) (-1) (_J 26 (_E (_v 11) (-1) (_E (_v 1) 1 (_V 4 0x82e142c0808011a) (_E (_v 3) 0 (_V 5 0x22f012e01050114010f) (_J 22 (_E (_v 2) 0 (_V 4 0x231012e01030100) (_E (_v 16) 0 (_V 14 0x1f1cce03b21ea0880ec5a912703afddd70a245816003863e399c0e8c1944c03a10f50440e041ff3ac39a798b980e58a9541439415fc380e440db67c38a012b) (_E (_v 17) 0 (_V 4 0x2330132012f0125) (_E (_v 1) 2 (_V 13 0x2555c40ed07a82203b12c0b000ebf775c2891605800e181944c03a10f50440e041381c039a13e4970ec057f0e039615fc380e440db67c38a012b) (_E (_v 13) 0 (_V 6 0xc342835141d011a20161414) (_E (_v 14) 0 (_V 14 0x3a854003b6c311800ed7775c2898611c80e20ea15003850f50440e0c1944c03a1750a800e7d86230039c24e2970ec057f0e0391508ac00e3c0db67c38a012b) (_E (_v 17) 1 (_V 16 0x810f1004b7040e9c6012d8979c803b50299850e250842003862df0cc0e0c040878804a5810f100e8c4bce403a002074e301278508ac039af220a80e58c9b6ec39441f4a80e4429237438a032b) (_E Jq5 (-1) (_E (_v 15) 1 (_E (_v 10) (-3) (_J 25 (_J 27 (_V 2 0x438011b) (_J 27 (_V 4 0x143a0808071b0819) (_J 27 (_Z 22 27) (_J 27 (_Z 27 8) (_J 27 (_V 3 0x438011b0119) (_J 27 (_V 4 0x143a0808081b011a) (_V 10 0x3775c2890f50440e0c1944c03a11605800e6c1381c039a15fc380e580883a439415fc380e440db67c38a012b))))))) (_V 11 0x370dc00eeb775c28909480a203d41103830651300e84087f0039a0581600e640883a439415fc380e440db67c38a012b)) (_E (_v 1) 4 (_E (_v 2) 1 (_V 13 0x750a800ef30c46003b5ddd70a2618472038849d5840e0c1944c03a16188c00e70ea15003805f67d70ec057f0e03911605800e3c0db67c38a012b) (_V 14 0x87f0003bc6188c00ee96058003b6ddd70a2458160038601adbc0e081944c03a12c0b000e7843f80038113e4970ec0f3fee039615fc380e440db67c38a012b)) (_V 11 0x2703800eed8623003baddd70a243d41103830651300e84f3fee03960220e90e5057f0e03911605800e3c0db67c38a012b))) (_E (_v 13) 1 (_E (_v 10) (-3) (_V 6 0xc3b103a081d011a08160814) (_V 13 0x370dc00eec1944c03b95816000edb775c2891605800e183d41103832c0b000e78087f0039a13e4970ec0b006e039615fc380e440db67c38a012b)) (_J 25 (_V 12 0x30c46003ba521f700ee42d0fac389c713740e0d86230039c3a85400e651773ac3b081c0d80e5804773b60491011e4780123cb2444c38a0d2b) (_V 12 0xc311803ba0651300ee7775c2891107480e203d41103831862300e700ea1503991641470ec057f0e03910764300e3c0db67c38a012b)))) (_V 10 0x4e07003b8ddd70a243d41103830651300e8457f0e03960220e90e5057f0e03911605800e3c0db67c38a012b))))))))) (_J 24 Jq2o (_J 24 (_J 23 (_Z 22 23) (_J 23 (_V 11 0x1abdb4012b01843843896b31dc0e0cb0e1403a110fe000e609a26803970ee65f0ec044fbe039699e5880e445ffd6438a072b) (_J 23 (_V 11 0x6188c00eb01843843896b31dc0e0cb0e1403a12703800e5c3b997c3b001fd55f8125a679620391010f3100123c5ffd6438a072b) (_V 11 0x3a85400eb3775c2890f50440e0c1944c03a107cd800e5c0883a43b0fb1c480e5857f0e03911605800e3c0db67c38a012b)))) (_V 11 0x370dc00eb3775c2890f50440e0c1944c03a1021fc00e681605803980220e90ec0252029615fc380e440db67c38a012b)))))) (_V 3 0x22d012c010d)) (_V 11 0x370dc00eb3775c2890f50440e0c1944c03a109480ab458160039a0220e90e5057f0e039107a1200e400db67c38a012b)) (_J 22 (_V 11 0x6188c00eb3775c2892703800e1c3d41103830651300e84f3fee03960220e90e5057f0e03911605800e3c0db67c38a012b) (_J 26 (_E (_v 9) 0 (_V 3 0x22e0116010c) (_J 41 (_Z 22 41) (_J 41 (_V 5 0x10701050229012d010f) (_J 41 (_V 5 0x4002ae0c071429011a800b) (_J 41 (_V 6 0x102e0c070529011a0f2d080b) (_J 41 (_V 7 0x102e0107010502290115010f080b) (_J 41 (_V 8 0x602e16070a051429011a0a2d0a0f300b) (_J 41 (_J 40 (_Z 22 40) (_J 40 (_V 5 0x10701050228012d010f) (_J 40 (_V 5 0x102e012901280115080b) (_J 40 (_V 5 0x102e042901280115080b) (_J 40 (_V 13 0x4b4779012bb775c2893a85400e158623003a9750a800ea03d41103830651300e8667b45c39515fc380e45422b0038f025a3bc8122c0db67c38a012b) (_J 40 (_V 13 0x4b4779012bb775c2893a85400e175a4d003a9750a800ea03d41103830651300e8667b45c39515fc380e45422b0038f025a3bc8122c0db67c38a012b) (_J 40 (_V 12 0x883a403ae3a85400eb3775c28920b2500ea41944c03a80f50440e0c938a5c39515fc380e4458160038f1107480e2c0db67c38a012b) (_J 40 (_V 12 0xd408803ae35c85c0eb3775c289256f340ea40651303a80f50440e0ca67dec39515fc380e4458160038f1a81100e2c0db67c38a012b) (_J 40 (_V 12 0xed4d403ae3a85400eb3775c2892703800ea40651303a80f50440e0c99db8c39515fc380e4458160038f1da9a80e2c0db67c38a012b) (_J 40 (_V 13 0x41a4800eb8e3c3d03acddd70a2406513038522469c0ea40ca2603a80f50440e0ca02cbc39515fc380e445e673038f20d2400e2c0db67c38a012b) (_J 40 (_V 13 0x41a4800eb8e3c3d03acddd70a24065130385256f340ea40ca2603a80f50440e0ca02cbc39515fc380e445e673038f20d2400e2c0db67c38a012b) (_J 40 (_V 13 0x285fc00eb8e3c3d03acddd70a2406513038522469c0ea40ca2603a80f50440e0c938a5c39515fc380e445e673038f142fe00e2c0db67c38a012b) (_V 13 0x285fc00eb8e3c3d03acddd70a24065130385256f340ea40ca2603a80f50440e0c938a5c39515fc380e445e673038f142fe00e2c0db67c38a012b))))))))))))) (_J 41 (_E (_v 10) 0 (_J 24 Jq2o (_J 24 (_J 38 (_Z 22 38) (_J 38 Jq1g (_J 38 (_V 5 0xd2f642e07260118320b) (_J 38 (_V 6 0x342f402e07260418152d200b) (_J 38 (_V 8 0x142f802e07050e2601180715070f400b) (_J 38 (_V 8 0x2e2f682e07050e260318072d070f340b) (_J 38 (_J 40 (_Z 22 40) (_J 40 (_V 5 0x10701050228012d010f) (_J 40 (_V 5 0x102e012801260115080b) (_J 40 (_V 5 0x102e012804260115080b) (_J 40 (_V 8 0x12f142e0105022801260215010f0a0b) (_J 40 (_V 8 0x12f142e0105022803260215010f0a0b) (_J 40 (_V 12 0x883a403ae3a85400eb3775c2890651300ea082c9403a60f50440e0c938a5c39515fc380e4458160038f1107480e2c0db67c38a012b) (_J 40 (_V 12 0xd408803ae35c85c0eb3775c28901944c0ea095bcd03a60f50440e0ca67dec39515fc380e4458160038f1a81100e2c0db67c38a012b) (_J 40 (_V 12 0xed4d403ae3a85400eb3775c28901944c0ea09c0e003a60f50440e0c99db8c39515fc380e4458160038f1da9a80e2c0db67c38a012b) (_J 40 (_V 13 0x41a4800eb8e3c3d03acddd70a240651303850328980ea0891a703a60f50440e0ca02cbc39515fc380e445e673038f20d2400e2c0db67c38a012b) (_J 40 (_V 13 0x41a4800eb8e3c3d03acddd70a240651303850328980ea095bcd03a60f50440e0ca02cbc39515fc380e445e673038f20d2400e2c0db67c38a012b) (_J 40 (_V 13 0x285fc00eb8e3c3d03acddd70a240651303850328980ea0891a703a60f50440e0c938a5c39515fc380e445e673038f142fe00e2c0db67c38a012b) (_V 13 0x285fc00eb8e3c3d03acddd70a240651303850328980ea095bcd03a60f50440e0c938a5c39515fc380e445e673038f142fe00e2c0db67c38a012b))))))))))))) (_E Jq5 0 (_V 5 0x730052f042e0218020b) (_E (_v 1) 2 (_V 5 0x731142f102e0118080b) (_E (_v 3) 1 (_V 5 0x13102320105012d010f) (_J 19 (_V 12 0x1559a03b02c0b000ec9021e203acddd70a245816003860651300ea43d41103831a35c70e543ed14039315fc380e480db67c38a012b) (_J 19 (_V 11 0xf69500ebc1843843892c38500ea5acc77038320b2500e607547c43954ceaa00e4e6796203929a26800e3c5ffd6438a072b) (_V 12 0x3289803b21944c00eb3775c2890651300e181944c03a90f50440e0c0d309039a0a81770e5457f0e03930fb4500e3c0db67c38a012b))))))))))))) (_E (_v 2) 0 (_V 7 0x1030142f102e08030800011a080b) (_E (_v 13) (-1) (_J 38 (_Z 22 38) (_J 38 (_V 7 0x2300105022601020101012d010f) (_J 38 (_V 7 0x2300c2e012c012601020101060b) (_J 38 (_V 6 0x830042c012604020401032d) (_J 38 (_V 9 0x230102e01050226010201010115010f080b) (_J 38 (_V 10 0x630082e022c0105022603020301012d010f040b) (_J 38 (_V 3 0x2310126011d) (_E (_v 6) 2 (_V 8 0x23102300232012c012601020101012d) (_E (_v 9) 1 (_V 3 0x2330132010c) (_V 12 0xb64fe03af38ad600ecf775c2890651300ea43d411038301559a0e681605803980430470e5457f0e03921c56b00e2c0db67c38a012b)))))))))) Jq1f)))) (_E (_v 15) 1 (_V 11 0x182eac0ec10c23903afddd70a24220e903841e7fdc0ea41b32803831c5ef30e5457f0e03911605800e3c0db67c38a012b) (_E Jq4 8 (_V 12 0x2703803b10651300ec18623003afddd70a24724eb038704e0700e143d411038402bf870e5457f0e03921ae5f00e3c0db67c38a012b) (_E (_v 6) 2 (_V 11 0x3cffb80ec81944c03b06188c00ebf775c28917b33c0e1c3d41103840220e90eb457f0e03911605800e3c0db67c38a012b) (_E (_v 9) 1 (_V 3 0x2330132010c) (_J 19 (_V 3 0x2330113010b) (_J 19 (_E (_v 9) 2 (_V 3 0x2340113010c) (_E (_v 11) 0 (_J 24 Jq2o (_J 24 (_V 13 0x1ed2a00ed66755003b40610e10e24b0e1403a96b31dc0e0c82c9403981d51f10e566796203929a26800e3c3da54038e4ceaa00e2c5ffd6438a072b) (_V 13 0x5b27f00ed4e2b5803b4ddd70a241944c03a90f50440e0c05566839a0581600e6010c11c39515fc380e48b64fe038e1c56b00e2c0db67c38a012b))) (_E (_v 13) (-5) (_J 38 (_Z 22 38) (_J 38 Jq1g (_J 38 (_V 4 0xc071426011a8016) (_J 38 (_V 5 0xc070526011a0f2d0816) (_J 38 (_Z 38 49) (_J 38 (_V 8 0x18361007040508260c1d011a102d040f) (_J 38 (_V 3 0x2360126011d) (_J 24 Jq2o (_J 24 (_V 12 0x3289803b6ddd70a241381c03840651300ea41944c03a60a6fd40e0c1381c03980220e90eb457f0e03921605800e3c0db67c38a012b) (_V 12 0x3289803b6ddd70a243d41103840651300ea41944c03a6010c5f0e680f50443980220e90eb457f0e039206b53c0e3c0db67c38a012b)))))))))) (_V 14 0x10592803b6750a800ed5381c003b4ddd70a241944c03a90f50440e0c82c94039c24e2970e5457f0e03921605800e3cea150038d2703800e2c0db67c38a012b)))) (_V 11 0x1944c00ebf775c2890651300e101944c03a908ff140e0c0d309039a0430470e5457f0e03931605800e3c0db67c38a012b)))))))) (_E (_v 10) 0 (_J 24 Jq2o (_J 24 (_J 38 (_Z 22 38) (_J 38 Jq1g (_J 38 (_V 5 0xd2f642e07260118320b) (_J 38 (_V 6 0x342f402e07260418152d200b) (_J 38 (_V 8 0x142f802e07050e2601180715070f400b) (_J 38 (_V 8 0x2e2f682e07050e260318072d070f340b) (_J 38 (_V 13 0x285fc00eb8e3c3d03acddd70a240651303850328980ea495bcd03a60f50440e0c938a5c39515fc380e445e673038f142fe00e2c0db67c38a012b) (_E Jq5 0 (_V 5 0x730052f042e0218020b) (_E (_v 1) 2 (_V 5 0x731142f102e0118080b) (_E (_v 3) 1 (_V 5 0x13102320105012d010f) (_J 19 (_V 12 0x529a4a04b2017ff4f812b01843843899a26800e185870a03a96b31dc0e0c3755a0398a15c490e55d8d3c039399e5880e485ffd6438a072b) (_J 19 (_V 12 0x1603be03af0610e10e242c3850385161c280ea5acc770383256f340e600f612c3ad4699700e4e679620392a534940e3c5ffd6438a072b) (_V 12 0x4699703b20ca2600eb3775c289073ee20e180ca2603a90f50440e0c1059283980846910e5457f0e03930ec69e0e3c0db67c38a012b))))))))))))) (_E (_v 2) 0 (_V 7 0x1030142f102e08030800011a080b) (_E (_v 13) (-1) (_J 38 (_Z 22 38) (_J 38 (_V 7 0x2300105022601020101012d010f) (_J 38 (_V 7 0x2300c2e012c012601020101060b) (_J 38 (_V 6 0x830042c012604020401032d) (_J 38 (_V 9 0x230102e01050226010201010115010f080b) (_J 38 (_V 10 0x630082e022c0105022603020301012d010f040b) (_J 38 (_V 13 0x142fe00ec10c23903acddd70a240651303850328980ea46d5d103a60538540e0c285fc03811acaa70e5457f0e03911799cc0e3c0db67c38a012b) (_E (_v 6) 2 (_V 8 0x23102300232012c012601020101012d) (_E (_v 9) 1 (_V 3 0x2330132010c) (_V 13 0x3a36580ebce2b5803b3ddd70a240651303850328980ea43d411038301baad0e681799cc3988c9d0ab457f0e03921c56b00e2c0db67c38a012b)))))))))) Jq1f)))) (_E (_v 17) (-1) (_E Jq4 7 (_V 12 0x20b2503b15e60280ebf775c2891a353a0e1c16aa583850f50440e100ca2603a90389ad0e5457f0e03921bb0160e3c0db67c38a012b) (_E Jq5 0 (_E (_v 6) 2 (_V 12 0xdaba203b35e60280ebf775c289161ef00e1c0651303850f50440e100ca2603a98c9d0ab457f0e03911799cc0e3c0db67c38a012b) (_E (_v 9) 1 (_V 3 0x1330234010c) (_J 19 (_V 3 0x2340113010b) (_J 19 (_E (_v 9) 2 (_V 3 0x2350113010c) (_E (_v 11) 0 (_J 24 Jq2o (_J 24 (_V 14 0x2c077c03b68d32e00ed41843843890b0e140e145870a03a96b31dc0e0c95bcd039803d84b0eb6679620392a534940e3d603be038e4699700e2c5ffd6438a072b) (_V 14 0x1d1b2c03b638ad600ed7775c28901944c0e140ca2603a90f50440e0c06eab439a05e6730e6232742ad15fc380e48e8d96038e1c56b00e2c0db67c38a012b))) (_E (_v 15) 3 (_V 13 0x1381c00ebe56f3403b7ea15000ed7775c2892703800e15381c003a90f50440e0c938a5c39515fc380e48f4240038f750a800e2c0db67c38a012b) (_E (_v 13) (-5) (_J 38 (_Z 22 38) (_J 38 Jq1g (_J 38 (_V 4 0xc071426011a8016) (_J 38 (_V 5 0xc070526011a0f2d0816) (_J 38 (_Z 38 49) (_J 38 (_V 8 0x18381007040508260c1d011a102d040f) (_J 38 (_V 3 0x2380126011d) (_E (_v 17) (-3) (_E Jq4 25 (_V 8 0x83a2838100704051426011a102d040f) (_J 39 (_Z 22 39) (_J 39 (_V 5 0x10701050227012d010f) (_J 39 (_V 4 0xc071427011a8016) (_J 39 (_V 5 0xc070527011a0f2d0816) (_J 39 (_Z 39 49) (_J 39 (_V 7 0xc3a100704051427011a102d040f) (_J 39 (_V 8 0x43901070105012702250123012d010f) (_E (_v 9) 3 (_V 7 0x403b28380c071426011a142d200c) (_J 42 (_V 3 0x23b010b012a) (_J 42 (_E (_v 9) 4 (_V 3 0x23c010c012a) (_E (_v 10) 3 (_J 24 Jq2o (_J 24 (_V 13 0x580ef80ef634cb803bc0610e10e242c3850385161c280ea5acc770383256f340e600f612c3ad99e5880e4a94d25038f4699700e2c5ffd6438a072b) (_V 13 0x3a36580ef4e2b5803bcddd70a240651303850328980ea43d411038301baad0e681799cc3988c9d0ab457f0e03921c56b00e2c0db67c38a012b))) (_E (_v 11) 1 (_V 3 0x23e013d010e) (_E Jq5 (-2) (_V 2 0x43f011a) (_E (_v 15) 7 (_V 12 0x82c9403c04e07000ef7775c2890df25c0e1c2703803850f50440e104e07003a9079ff70e5457f0e03921fc6600e3c0db67c38a012b) (_E (_v 3) 0 (_V 11 0x1ea0880f041944c03c01381c00eff775c2890f50440e143d411038411712d0eb457f0e03922555c40e3c0db67c38a012b) (_V 12 0x25e7203c11059280efc3289803bdddd70a240ca2603860328980ea43d41103830430470e5457f0e039212dce80e3c0db67c38a012b))))))) Jq1O))))))))))) (_E Jq4 26 (_V 15 0x18e3d80ee9807d003b9b2d4080ee3775c2891605800e183d41103840328980ea565a8103a6300fa00e90601f403a207fceb0e6845c4b43ad15fc380e480db67c38a012b) (_E (_v 1) 0 (_V 15 0x70014c0eeec0b0003b95816000ee04bce403b70299850e250842003862df0cc0e10b02c003a65816000e90b02c003a20ea1500e68eeb71439541f4a80e4829237438a032b) (_J 24 Jq2o (_J 24 (_V 15 0x33a5e00ee4b31a003b80299850e243a85403860979c80ea4598d003a62df0cc0e0c674bc03a40ce9780e883a8540398083e950e5507d2a0392336f300e3c29237438a032b) (_J 42 (_V 6 0xc3b28381426011a142d202a) (_J 42 (_V 14 0x3a365803b907cc8f0e25246b603861c6d580ea6274990383746cb00e90e8d9603a208494a0e687d16a83988c96570e571777e03928a9f800ea87b6a5c38a092b) Jq1O)))))))))))))) (_E (_v 3) 0 (_V 14 0x1d42a003b9c311800ee01944c03b701381c0012d7775c2893a85400e143d41103836188c00e70938a5c39515fc380e49422b0038f9c0e000e2c0db67c38a012b) (_V 14 0x9c0e003b92703800ee01944c03b79c0e000edb775c2891381c00e183d41103831381c00e70938a5c39515fc380e480a0f0038f4e07000e340db67c38a012b)))))) (_E Jq0 (-6) (_J 24 Jq2o (_J 24 (_V 12 0x3289803afddd70a2406513038508d32e0e100ca2603a9067d160e0c1059283988c9d0ab457f0e03931799cc0e3c0db67c38a012b) (_V 12 0xca2603b5ddd70a240651303850f50440e100ca2603a90171720e680dbbf839803b5350eb457f0e039309ddd40e3c0db67c38a012b))) (_V 13 0x4841380ebc587bc03b51717200ed3775c28901944c0e143d41103840328980ea456494c39515fc380e4c5e673038f0b8b900e2c0db67c38a012b)))))) (_E Jq0 (-3) (_E (_v 13) (-2) (_J 38 (_Z 22 38) (_J 38 Jq1g (_J 38 (_V 12 0x12104e03b20299850e2412f3903852df0cc0e1025e7203a94e25a00e9806975c3ad02034d40125907d2a039246cd640e3c29237438a032b) (_J 38 (_V 12 0x12104e03b20299850e2412f3903852df0cc0e1025e7203a91389680e98f1083c3ad2e6b800e5907d2a039246cd640e3c29237438a032b) (_J 38 (_Z 38 49) (_J 38 (_V 13 0x16f0be0ec86bac903b4ddd70a24140d283850f50440e100ca2603a906ddfc0e9835d64839d11712d0eb457f0e03921b08ca0e3c0db67c38a012b) (_J 38 (_Z 38 51) (_J 19 (_V 6 0x1320a3403070526052d0813) (_J 19 (_V 12 0x4ade683b2ca260abf775c28901944c0e140ca2603a90f50440e0e32742ad04bce40e4c57f0e03921799cc0e3c0db67c38a012b) (_V 12 0x4164a03b20ca2600ebf775c28901944c0e1412f3903840328980ea42a4d803838c9d0ab457f0e03931799cc0e3c0db67c38a012b)))))))))) (_V 12 0x1381c003af2703800ed3775c28904317c0e1c3d41103840651300e8034c24039c1160d70e5457f0e03921605800e3c0db67c38a012b)) (_V 12 0x1a353a03b30b8b900ec405bc2f804af0455330e24087ed03854c91540e103f2be03a960500f0e55b7b460392703b340e3c44906c38a052b)))) (_J 25 (_J 24 Jq2o (_J 24 (_V 14 0x234cb803b0b31a000ebc0a66143893036300e1825e7203a92df0cc0e0d1a65c03a4234cb80e880dbec03985699f50e5507d2a039211da500e3c29237438a032b) (_V 14 0x2a2c1803b0ce97800ebc0a66143893a85400e1825e7203a92df0cc0e0d5160c03a42a2c180e8806df6039867c8650e5507d2a0392abe00a3c29237438a032b))) (_V 14 0x2a2c1803b0ce97800ebc0a66143893a85400e1825e7203a92df0cc0e0d5160c03a42a2c180e8806df6039967c8650e5507d2a0392abe00a3c29237438a032b))))))))))))) (_J 38 (_Z 22 38) (_J 38 Jq1g (_J 38 (_V 4 0xc071426802e0110) (_J 38 (_V 5 0xc070526082e0f2d0110) (_J 38 (_V 6 0x20701050226082e011a0115) (_J 38 (_V 7 0x20070a051426302e0a1a0a2d0110) (_J 38 (_V 11 0x33d0040eb3775c2890f50440e10b6e2f03a60651300e8479c7003ae1605800e68ae5f4c39515fc380e440db67c38a012b) (_J 41 (_Z 22 41) (_J 41 (_V 5 0x10701050229012d010f) (_J 41 (_V 4 0xc071429802e0110) (_J 41 (_V 5 0xc070529082e0f2d0110) (_J 41 (_V 6 0x20701050229082e011a0115) (_J 41 (_V 7 0x20070a051429302e0a1a0a2d0110) (_J 41 (_V 12 0xcf40103acddd70a243d41103842db8bc0ea41944c03a60651300e8079c7003ae1605800e68ae5f4c39515fc380e440db67c38a012b) (_J 41 (_E (_v 16) (-1) (_J 39 (_Z 22 39) (_J 39 (_V 5 0x10701050227012d010f) (_J 39 (_V 4 0xc071427802e0110) (_J 39 (_V 5 0xc070527082e0f2d0110) (_J 39 (_V 6 0x20701050227082e011a0115) (_J 39 (_V 7 0x20070a051427302e0a1a0a140110) (_J 39 (_V 12 0xddd703890ed8e60e1865a7803841944c00ea476c7303a723d7300e0d24f46839a3d4bce0e555fc38039110c2390e4036d9f038a042b) (_E (_v 10) 0 (_V 7 0x1030082f02050427021a062d0110) (_V 11 0x1944c00ec3775c2890d066c0e1c3d41103840651300ea458160039a0430470e5457f0e0392034c240e400db67c38a012b))))))))) (_V 13 0x1d2d380ebc1bbae0389074b4e0e19ea08803843289800ea43a5a703a2a8e0b20e68dd908839547ae600e49a0cd8039123c1e50e406db3e038a082b)) (_E (_v 6) 1 (_V 11 0x3cffb80ebd8623003acddd70a24b6e2f03870f50440e101944c03a11605800e680883a43ad15fc380e440db67c38a012b) (_E (_v 10) 0 (_V 12 0xe8d9603b0065a780ebf775c28901944c0e140ca2603a90f50440e0c5e673039a8c9d0ab457f0e039107a1200e400db67c38a012b) (_J 19 (_V 12 0x18623003b0ddd70a24b6e2f03870f50440e101944c03a60651300e8058160039a0220e90eb49c0e0039315fc380e480db67c38a012b) (_J 19 (_V 12 0x3775c28907f8ac0e1c0651303850f50440e100ca2603a91799cc0e6a32742ad050dc00e4c57f0e039204b8020e400db67c38a012b) (_V 11 0xddd70a241ad4f03870f50440e101944c03a60651300e8058160039a0220e90eb457f0e039304e0700e400db67c38a012b))))))))))))))))))))))) 44 ⟨⟨⟨⟨⟨⟨f3.1,f3.2⟩,⟨f4.1,f4.2⟩⟩,⟨⟨f5,f6.1⟩,⟨f6.2,f7⟩⟩⟩,⟨⟨⟨f8,f9⟩,⟨f10,f11.1⟩⟩,⟨⟨f11.2,f12.1⟩,⟨f12.2,f13⟩⟩⟩⟩,⟨⟨⟨⟨f14,f15⟩,⟨f16,f17⟩⟩,⟨⟨f19.1,f19.2⟩,⟨f20,f21⟩⟩⟩,⟨⟨⟨f23,f24⟩,⟨f26,f27⟩⟩,⟨⟨f31.1,f31.2⟩,⟨f32.1,⟨f32.2,f33⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f34,f35.1⟩,⟨f35.2,f38.1⟩⟩,⟨⟨f38.2,f43⟩,⟨f44,f45⟩⟩⟩,⟨⟨⟨f46,f108⟩,⟨bad,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private noncomputable abbrev _root_.Jq2p:=(_a (_a JqY (_m 2 Jq0)) (_n 2))
private noncomputable abbrev _root_.Jqt:=(_L (_al Jqh (_al JqP (_al Jqi (_al Jq6 (_al JqV (_al Jqy (_al (_le Jq1 Jq0) (_al (_le Jq1 (_a (_a (_v 14) Jq0) Jq9)) (_le Jq1 (_s (_a (_a JqY Jq0) (_n 2)) (_v 3))))))))))))
private noncomputable abbrev _root_.Jq2w:=(_V 3 0x22a0129010c)
private noncomputable abbrev _root_.Jq26:=(_V 3 0x22b012a010c)
private noncomputable abbrev _root_.Jq27:=(_V 3 0x22b010b011f)
private noncomputable abbrev _root_.Jq2x:=(_V 3 0x22c010c011f)
private noncomputable abbrev _root_.Jq2y:=(_V 3 0x2250113010c)
private noncomputable abbrev _root_.Jq2z:=(_V 3 0x22c012b010c)
private noncomputable abbrev _root_.Jq12:=(_E (_v 2) 0 (_V 4 0x227012601000116) (_V 12 0x9c0e003a7ddd70a2410c5f03820651300e6c4e07003810452f00e5c1381c03940220e90e9057f0e03900283c00e340db67c38a0120))
private noncomputable abbrev _root_.Jq2h:=(_V 6 0x22801270229011c01160124)
private noncomputable abbrev _root_.Jqs:=(_V 14 0x1381c003a83a85400e9c883a403a5ddd70a243d41103830651300e6c9c0e003980452f00e5c938a5c39215fc380e3c58160038d1107480e2c0db67c38a0120)
private theorem uDJM {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:wdd j a ρ τ y t φ) (lev:j=0):
 0  <=  319600*((8*a+20*ρ-8*τ))+1443200*(H)+139497*(y)-1440824*(τ)+1440824*((ucQ 2 τ))+414000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))-283376*(if (1:ℤ) <= a then (1:ℤ) else 0)+0:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl
 have hp:=s.umi
 have floor0:=info.floor.first lev
 unfold zz at floor0
 have f0:0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ/\0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1:0 <= (a+y+ρ-2*τ)-a-y-ρ+2*τ/\0 <= -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f2:0 <= (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)/\0 <= -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have f3:0 <= (a%2)-a+2*(a/2)/\0 <= -((a%2)-a+2*(a/2)):=by omega
 have f4:0 <= (a%2)/\0 <= 1-(a%2):=by omega
 have f5:0 <= a-(a%2):=by clear*-ha;omega
 have f6:0 <= 2*t-a-H-y/\0 <= -(2*t-a-H-y):=by clear*-tt0;omega
 have f7:0 <= a:=by clear*-ha;omega
 have f8:0 <= τ:=by clear*-ht;omega
 have f9:0 <= i:=by clear*-hn;omega
 have f10:0 <= m:=by clear*-mn;omega
 have f11:0 <= τ-2*(τ/2)/\0 <= -(τ-2*(τ/2)):=by clear*-dv;omega
 have f13:0 <= H:=by clear*-mh;omega
 have f14:0 <= (8*a+20*ρ-8*τ):=by clear*-d;omega
 have f15:0 <= (ucQ 2 τ):=by unfold ucQ;split_ifs<;>omega
 have f16:0 <= (ucQ 2 τ)-τ+2:=by unfold ucQ;split_ifs<;>omega
 have f19:0 <= y/\0 <= 1-y:=by clear*-hy;split_ifs at hy<;>omega
 have f20:0 <= -τ/\0 <= -y\/0 <= τ-1/\0 <= y-1:=by clear*-hy;split_ifs at hy<;>omega
 have f21:0 <= -τ\/0 <= (8*a+20*ρ-8*τ)+4*H-4*a+(-4)\/0 <= (8*a+20*ρ-8*τ)-a-16*τ-3*H+3\/0 <= (8*a+20*ρ-8*τ)-3*a-32*τ+5:=by clear*-hp;omega
 have f22:0 <= τ-1\/0 <= (8*a+20*ρ-8*τ)-a+0:=by clear*-pol;omega
 have f26:0 <= -a/\0 <= -(if (1:ℤ) <= a then (1:ℤ) else 0)\/0 <= a-1/\0 <= (if (1:ℤ) <= a then (1:ℤ) else 0)-1/\0 <= 1-(if (1:ℤ) <= a then (1:ℤ) else 0):=by split_ifs<;>omega
 have f27:0 <= 1-(if (1:ℤ) <= a then (1:ℤ) else 0):=by split_ifs<;>omega
 have f35:0 <= ((a+y+ρ-2*τ))-2*((a+y+ρ-2*τ)/2)/\0 <= 1-((a+y+ρ-2*τ))+2*((a+y+ρ-2*τ)/2):=by omega
 have f37:0 <= φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2):=by clear*-floor0;omega
 have f38:0 <= φ+1:=by clear*-floor0;omega
 have f43:0 <= (3*a+1)-(3*a+1)/\0 <= -((3*a+1)-(3*a+1)):=by omega
 have f44:0 <= (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)/\0 <= -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)):=by omega
 have f45:0 <= (t+4*τ-y)-(t+4*τ-y)/\0 <= -((t+4*τ-y)-(t+4*τ-y)):=by omega
 have f46:0 <= (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))/\0 <= -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=by omega
 have f47:0 <= -τ\/0 <= -t-1\/0 <= 1-a-ρ-6*τ\/0 <= -(4*a+3*y+4*ρ+1)-1\/0 <= -(t+4*τ-y)-1\/0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0 <= (a+y+ρ-2*τ)\/0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.1
   simp only[zz,wd1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f49:0 <= -τ\/0 <= -t-1\/0 <= 1-a-ρ-6*τ\/0 <= -(4*a+3*y+4*ρ+1)-1\/0 <= -(t+4*τ-y)-1\/0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0 <= φ+(a+y+ρ-2*τ)\/0 <= 4*φ+4*(a+y+ρ-2*τ)+4-(3*a+1)+1\/0 <= 4*φ+4*(a+y+ρ-2*τ)+4-(4*a+3*y+4*ρ+1)+1\/0 <= 2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y)\/0 <= 2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y+(a+y+ρ-2*τ))\/0 <= 2*φ+2*(a+y+ρ-2*τ)+2-t\/0 <= 2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,wd1,wfi,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f50:0 <= -τ\/0 <= -t-1\/0 <= 1-a-ρ-6*τ\/0 <= -(4*a+3*y+4*ρ+1)-1\/0 <= -(t+4*τ-y)-1\/0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0 <= (a+y+ρ-2*τ)\/0 <= φ+(a+y+ρ-2*τ)+1\/0 <= 2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,wd1,wfi,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98:0 <= (ucQ 2 τ):=by have hh:=s.ht;clear*-hh;unfold ucQ;split_ifs<;>omega
 have f110:0 <= τ-2*(τ/2)/\0 <= 2*(τ/2)-τ:=by clear*-dv;omega
 have f111:0 <= 2*t-a-H-y/\0 <= a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have f112:0 <= τ:=by exact s.ht
 have f104:0 <= 3-τ\/0 <= τ-5\/0 <= (ucQ 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold ucQ;split_ifs<;>omega
 have f108:0 <= 7-τ\/0 <= τ-9\/0 <= (ucQ 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold ucQ;split_ifs<;>omega
 by_contra! bad64
 have bad:0 <= -1-(319600*((8*a+20*ρ-8*τ))+1443200*(H)+139497*(y)-1440824*(τ)+1440824*((ucQ 2 τ))+414000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))-283376*(if (1:ℤ) <= a then (1:ℤ) else 0)+0):=by clear*-bad64;omega
 exact _go 120 (_B 7 (_B 3 (_B 1 (_L (a%2)) (_B 2 (_L (a)) (_L (a/2)))) (_B 5 (_B 4 (_L (t)) (_L (H))) (_B 6 (_L (y)) (_L (τ))))) (_B 11 (_B 9 (_B 8 (_L (i)) (_L (m))) (_B 10 (_L (τ/2)) (_L (ρ)))) (_B 13 (_B 12 (_L (((ucQ 2 τ)))) (_L (((if (1:ℤ) <= a then (1:ℤ) else 0))))) (_B 14 (_L ((a+y+ρ-2*τ)/2)) (_L (φ)))))) (_B 22 (_B 11 (_B 5 (_B 2 Jq1G (_B 3 JqL (_B 4 Jqp Jqw))) (_B 8 (_B 6 (_L (_le Jq1 Jqj)) (_B 7 (_L (_le Jq1 (_g Jqj))) JqZ)) (_B 9 JqQ (_B 10 Jq10 Jq1i)))) (_B 16 (_B 13 (_B 12 (_L (_le Jq1 Jq14)) Jq2d) (_B 14 Jq11 (_B 15 (_L (_le Jq1 Jq2)) Jq1W))) (_B 19 (_B 17 (_L (_le Jq1 (_a (_s (_v 11) (_v 6)) (_n 2)))) (_B 18 JqF JqO)) (_B 20 JqB (_B 21 (_L (_al Jqh (_al (_le Jq1 (_a (_s (_a Jq2 Jq1y) Jqx) (_g (_n 4)))) (_al (_le Jq1 (_a (_s (_s Jq22 (_m 16 (_v 6))) Jq2m) (_n 3))) (_le Jq1 (_a (_s (_s Jq2 Jq1F) (_m 32 (_v 6))) (_n 5))))))) (_L (_al Jqo (_le Jq1 (_a Jq22 Jq1))))))))) (_B 33 (_B 27 (_B 24 (_B 23 (_L (_al (_bo Jq20 (_le Jq1 (_g (_v 12)))) (_bo (_le Jq1 (_s (_v 1) Jq9)) (_bo (_le Jq1 (_s (_v 12) Jq9)) (_le Jq1 (_s Jq9 (_v 12))))))) (_L (_le Jq1 (_s Jq9 (_v 12))))) (_B 25 Jq1Y (_B 26 Jq25 (_L (_le Jq1 (_s (_a (_v 14) Jq0) JqM)))))) (_B 30 (_B 28 (_L (_le Jq1 (_a (_v 14) Jq9))) (_B 29 Jqe (_L (_al Jqh (_al JqP (_al Jqi (_al Jq6 (_al JqV (_al Jqy (_al (_le Jq1 (_a (_v 14) Jq0)) (_al (_le Jq1 (_a (_s (_a (_a (_m 4 (_v 14)) (_m 4 Jq0)) (_n 4)) (_a Jq1F Jq9)) Jq9)) (_al (_le Jq1 (_a (_s (_a (_a (_m 4 (_v 14)) (_m 4 Jq0)) (_n 4)) Jq1C) Jq9)) (_al (_le Jq1 (_s Jq2p Jq4)) (_al (_le Jq1 (_s Jq2p (_a Jq4 Jq0))) (_al (_le Jq1 (_s Jq2p (_v 3))) (_le Jq1 (_s (_a (_a JqY Jq0) (_n 2)) (_v 3)))))))))))))))))) (_B 31 Jqt (_B 32 Jq1w (_L (_le Jq1 (_s Jq2a (_a (_s (_s (_a (_a (_a (_a JqS (_m 1440824 (_v 11))) (_m 414000 (_v 14))) Jq23) Jq1X) JqC) (_m 283376 (_v 12))) Jq1)))))))) (_B 39 (_B 36 (_B 34 Jqb (_B 35 Jqb Jqb)) (_B 37 Jqb (_B 38 Jqb Jqb))) Jq2e))) (_J 22 (_E (_v 14) (-1) (_E (_v 13) (-1) (_J 19 (_V 6 0x28230c07141920131411010e) (_J 20 (_Z 19 20) (_J 20 (_J 28 (_Z 19 28) (_J 28 (_V 5 0x1070105021c0124010d) (_J 28 (_V 4 0xc07141c8013010e) (_J 28 (_V 5 0xc07051c0f240813010e) (_J 28 (_V 7 0x282314070405081c141901141024) (_J 28 (_V 7 0x182314070405081c0c1901141024) (_J 28 (_V 3 0x223011c0119) (_V 3 0x122011c011a)))))))) (_J 20 (_V 13 0x11835e8128c06eeb838964d2650e1c7a82203830ca2600e6e306bd039908a5e00e844308e4394905cc60e90afe1c038f5e51ab0e341b6cf838a0220) (_V 5 0x28230f07141901141424))))) (_J 19 (_V 13 0xc311800e8d6cde403a2ddd70a261847203880f50440e0d86230039a0452f00e84ea15003965f67d70e9057f0e038f1605800e340db67c38a0120) (_V 13 0xc311800e8f775c2890f50440e0c1944c039b6188c00e60114bc03a13a85400e5a1847203935f67d70e4857f0e038f1605800e340db67c38a0120))) (_J 19 (_V 12 0x1944c03a2ddd70a243d41103840452f00e843d411039615fc380e4c0883a439115fc380e3c1381c038e1605800e340db67c38a0120) (_J 20 (_Z 19 20) (_J 20 (_E (_v 9) 0 (_V 3 0x2240113010c) (_J 30 (_Z 19 30) (_J 30 (_V 5 0x1070105021e0123010d) (_J 30 (_V 5 0x4002a40c07141e010e800b) (_J 30 (_V 6 0x10240c07051e0f23010e080b) (_J 30 (_V 7 0x102401070105021e0112010d080b) (_J 30 (_V 8 0x60241a070a05141e01140a23060d300b) (_J 30 (_V 13 0x10c239012901944c03a2ddd70a2586230039e0f50440e0c114bc03a13a85400e597d9f5c39215fc380e3c58160038d8611c80e2c0db67c38a0120) (_J 30 (_E (_v 14) 1 (_E (_v 3) 0 (_V 5 0x226010701050123010d) (_V 14 0xb02c003a65b37900e9404308e404a4ddd70a245816003866188c00e783d41103840452f00e857f6c10396756d570e4857f0e038f8611c80e2c0db67c38a0120)) (_E (_v 10) 0 (_V 5 0x142610240816010e080b) (_E (_v 3) 0 (_V 5 0x227010701050123010d) (_E Jq5 0 (_E (_v 6) 2 (_V 13 0x2c0b000e9d8623003a60651300e94f3fee03a9ddd70a2406b6f03871605800e183d41103840452f00e844f925c39215fc380e3c0db67c38a0120) (_E (_v 9) 1 Jq2w (_V 14 0xb02c003a71437000eab775c2891605800e181944c039e0f50440e10114bc03a12920140e5868d71c39215fc380e40123e5038e0a1b800e2c0db67c38a0120))) (_V 12 0x4e07003a82c0b000e9c1944c03a5ddd70a245816003860f50440e10114bc03a12555c40e584f925c39215fc380e400db67c38a0120))))) (_E (_v 14) 0 (_V 14 0x2f301403a5010c23901293775c28930c4600e1586230039e0f50440e0c114bc03a109c0e00e58ba8ddc39215fc380e3d1b278038d8611c80e2c0db67c38a0120) (_E (_v 10) 0 (_V 5 0x142610240816010e080b) (_E (_v 3) 0 (_V 5 0x227010701050123010d) (_E Jq4 8 (_V 13 0x9c0e00ea0d72f803a76188c00e981944c03a5ddd70a2406b6f03871605800e183d41103840452f00e847695dc39215fc380e400db67c38a0120) (_E Jq0 (-3) (_E (_v 6) 2 (_V 13 0x2c0b000e9d8623003a60651300e94f3fee03aaddd70a2406b6f03871605800e183d41103840452f00e844f925c39215fc380e3c0db67c38a0120) (_E (_v 9) 1 Jq26 (_J 31 Jq27 (_J 31 (_E (_v 9) 2 Jq2x (_V 14 0xbcce603a70a1b800eb3775c2891605800e180ca26039e0f50440e10114bc03a1273aec0e585c34bc39215fc380e4012e00838e050dc00e2c0db67c38a0120)) (_V 12 0xb02c003a70651300e97775c2891605800e183d41103830452f00e8458160039613e4970e481381c038e15fc380e7c0db67c38a0120))))) (_V 13 0x2703800ea0141e003a70651300e958623003a9ddd70a245816003860f50440e10114bc03a15fdb040e5939a75c39215fc380e400db67c38a0120))))))))))))))) (_J 20 (_V 12 0x1944c03a2ddd70a241381c03870f50440e0c114bc03a104e0700e500883a43a3380ac80e4c57f0e038f24a6d00e340db67c38a0120) (_V 12 0x1944c03a2ddd70a243a85403870f50440e0c114bc03a104e0700e500883a43a38611c80e4c57f0e038f1605800e340db67c38a0120)))))) (_E (_v 3) 0 (_V 5 0x223010501160111010d) (_J 19 (_J 21 (_Z 19 21) (_E (_v 10) (-1) (_E (_v 3) 1 (_V 7 0x10261425080808050811010e080d) (_E (_v 4) 0 (_E (_v 2) 1 (_V 7 0x228012702260106010301000124) (_E (_v 3) 2 (_V 14 0x537ea03a91ea0880ea3775c2890a6fd40e141944c039b0f50440e04114bc039704e0700e5457f0e03930c90bd0e4457f0e038f2075540e340db67c38a0120) (_V 13 0x9c0e00ea7775c28904e0700e183d41103830651300e6c114bc039704e0700e540afe1c3a415fc380e4c57f0e038f1125100e340db67c38a0120))) (_V 13 0x1125100e9c2703803a6ddd70a241381c03860f50440e0c1944c039b0452f00e5c1381c039502bf870e9057f0e039315fc380e3c0db67c38a0120))) (_V 12 0x18623003a5ddd70a243d41103830651300e6c114bc03a22703800e58f3fee03930220e90e4457f0e038f1605800e340db67c38a0120))) (_J 20 (_Z 19 20) (_J 20 (_J 29 (_Z 19 29) (_J 29 (_Z 29 35) (_J 29 (_V 12 0x3775c2890c92c00e743d41103830651300e6c114bc03a21d90c00e581605803940220e90e90e9ef2039315fc380e3c0db67c38a0120) (_J 29 (_V 5 0x51d0c160f240813010e) (_J 29 (_V 6 0x105021d011608130112010d) (_J 29 (_V 7 0xa05141d1a1601140a243013060d) (_J 29 (_E (_v 9) 0 Jq2y (_E (_v 0) 0 (_V 12 0x3d41103a6ddd70a241944c039d0452f00e8839d000396048f940e5010c11c3920be0b80e40286e0038f03c7300e340db67c38a0120) (_E (_v 10) 0 (_V 13 0x2d93f80e9c32d3c03a5ddd70a241944c039d0f50440e0c114bc03970581600e5010c11c39215fc380e3c05566838e065a780e2c0db67c38a0120) (_E Jq4 8 (_V 13 0x698480ea16cde403a70698480e8f775c2890651300e743d41103830452f00e8882c9403960ac88f0e4857f0e03901605800e340db67c38a0120) (_E (_v 14) 1 (_V 12 0x60bab03a94308e40e9f775c2891e7fdc0e743d41103830452f00e88220e903961c5ef30e4857f0e038f1605800e340db67c38a0120) (_E Jq0 (-2) (_E (_v 6) 2 (_V 12 0x1944c03a96188c00e9cf3fee03abddd70a243d41103830452f00e5c9c0e003960220e90e9057f0e038f1605800e340db67c38a0120) (_E (_v 9) 1 Jq2z (_V 13 0x1437000eb3775c2890651300e743d41103830452f00e5c39d000396048f940e5010c11c39215fc380e400f1cc038d0a1b800e2c0db67c38a0120))) (_V 13 0x651300ea41f36003a83e6c000e9c8c73003aaddd70a240f9b003860f50440e0c114bc03971d15170e4857f0e0390121ec00e340db67c38a0120))))))) (_J 29 (_E (_v 9) 0 Jq2y (_E (_v 0) 0 Jq12 (_E (_v 10) 0 (_V 13 0x72d8640e9cb175c03a501bbae0e240ca26039d1ea0880e0c2297803970b02c00e502182383922bf8700e3c0f69b438e162eb80e2c1b6cf838a0220) (_E (_v 13) (-1) (_J 28 (_Z 19 28) (_J 28 (_Z 28 35) (_J 28 (_V 12 0x47b5d004a70299850e2412f39039d0d30900e70b7c3303830cf8d00e5df5f8b03960c90d50e4907d2a03904210800e3429237438a0320) (_J 28 (_V 4 0x427011c04160324) (_J 28 (_V 13 0x5b37900e9c1a61203a3ddd70a2406513039d0698480e703d41103830452f00e8895bcd03960ac88f0e4857f0e03901605800e340db67c38a0120) (_J 28 (_V 13 0x6868200e9c34c2403a3ddd70a2406513039d0d30900e703d41103830452f00e88ca7f103960430470e4857f0e03901605800e340db67c38a0120) (_J 28 (_V 12 0x1381c003a7ddd70a2406513039d0d30900e703d41103830452f00e5c60fa903961160d70e4857f0e03901605800e340db67c38a0120) (_E (_v 6) 2 Jq2h (_E (_v 9) 1 Jq2w (_V 13 0x1437000eab775c28901944c0e743d41103830452f00e5c4cc390396048f940e5010c11c39215fc380e400f1cc038d0a1b800e2c0db67c38a0120)))))))))) Jqs)))) (_J 29 (_E (_v 6) 1 (_V 12 0x2567603a5ddd70a2406513039d0f50440e0c114bc03a21381c00e581381c03948c9d0a9057f0e038f0283c00e340db67c38a0120) (_E (_v 13) (-1) (_J 28 (_Z 19 28) (_J 28 (_Z 28 35) (_J 28 (_V 4 0x8025141c0c16010e) (_J 28 (_V 5 0x825051c0c160f24010e) (_J 28 (_V 6 0x8250105021c01160112010d) (_J 28 (_V 7 0x30250a05141c1a1601140a24060d) (_J 28 (_V 3 0x226011c0119) (_V 13 0xfcaf80e9b775c28901944c0e741f95f039c0f50440e0c114bc039719d2f00e5815160c3940872190e9057f0e0390ef740a340db67c38a0120)))))))) (_V 13 0x30c4600e98441d203a5ddd70a243d41103830651300e684844003980452f00e5c0ea1503941641470e4857f0e038f0764300e340db67c38a0120))) (_J 29 (_V 13 0xddd70a240651303850328980e743d41103830452f00e5c402130396048f940e5306a029305c4930e4857f0e038f055b7c0e340db67c38a0120) (_J 29 (_V 13 0xddd70a240651303850328980e743d41103830452f00e5c4a3cb039604b8020e500a6fec392044c180e4046c08038f04b9c40e340db67c38a0120) (_J 29 (_E (_v 9) 0 Jq2y (_E (_v 0) 0 Jq12 (_E (_v 10) 0 (_V 14 0xd5e5d03a71306200e97775c28901944c0e140ca26039d0f50440e0c114bc039705e6730e500a6fec39215fc380e3c05566838e0983100e2c0db67c38a0120) (_E (_v 13) (-1) (_J 28 (_Z 19 28) (_J 28 (_Z 28 35) (_J 28 (_V 13 0x11ed740129c25e7203a30299850e2425e72039d0d30900e70b7c3303830cf8d00e89bd1e003960c90d50e4907d2a03904210800e3429237438a0320) (_J 28 (_V 4 0x427011c04160324) (_J 28 (_V 13 0x5b37900e9c2703803a3ddd70a240ca26039d0698480e703d41103830452f00e8882c9403960ac88f0e4857f0e03901605800e340db67c38a0120) (_J 28 (_V 13 0x6868200e9c4164a03a3ddd70a240ca26039d0d30900e703d41103830452f00e88b78b803960430470e4857f0e03901605800e340db67c38a0120) (_J 28 (_V 13 0x4e07000e9c0ca2603a3ddd70a240ca26039d0d30900e703d41103830452f00e884e07003961160d70e4857f0e03901605800e340db67c38a0120) (_E (_v 6) 2 Jq2h (_E (_v 9) 1 Jq2w (_V 14 0x50dc003aaddd70a240651303850328980e743d41103830452f00e5c402130396048f940e500a6fec39215fc380e40156df038d0a1b800e2c0db67c38a0120)))))))))) Jqs)))) (_E (_v 9) 0 Jq2y (_E (_v 2) 0 (_E (_v 10) 0 (_V 7 0x14271026102508030800010e080b) (_E (_v 13) (-1) (_J 28 (_Z 19 28) (_J 28 (_Z 28 35) (_J 28 (_V 5 0x1270c25011c0116060b) (_J 28 (_V 4 0x427011c04160324) (_J 28 (_V 5 0x8250123011c0112040b) (_J 28 (_V 6 0x12704250123011c0116020b) (_J 28 (_V 14 0xea15003a7220e900e940ca2603a3ddd70a240ca26039d23dae80e703d41103830452f00e5c938a5c39215fc380e3c58160038d1107480e2c0db67c38a0120) (_E (_v 6) 2 Jq2h (_E (_v 9) 1 Jq2w (_J 31 (_V 3 0x22a010b011f) (_J 31 (_E (_v 9) 2 (_V 3 0x22b010c011f) (_E (_v 14) 3 (_V 14 0x4e07003a795bcd00eb3a854003abddd70a249c0e003854e07000e743d41103830452f00e5c938a5c39215fc380e40f4240038d750a800e2c0db67c38a0120) (_V 11 0x651300eb3775c2890f50440e0c114bc03a21381c00e581381c03940220e90e9057f0e03900283c00e340db67c38a0120))) (_V 11 0xddd70a243d41103830651300e6c114bc03a21381c00e581381c03940220e90e900a0f0038d15fc380e7c0db67c38a0120)))))))))))) Jqs)) (_V 12 0x9c0e003a6ddd70a2410c5f03820651300e6c4e07003810452f00e5c1381c03940220e90e9057f0e03900283c00e340db67c38a0120))))))))))))))) (_J 20 (_V 12 0x3775c2890f50440e0c1944c039b0452f00e5c1381c039604e0700e500883a43a4380ac80e4c57f0e038f24a6d00e340db67c38a0120) (_V 12 0x3775c2890f50440e0c1944c039b0452f00e5c3a854039604e0700e500883a43a48611c80e4c57f0e038f1605800e340db67c38a0120))))))) 33 ⟨⟨⟨⟨⟨f3.1,f3.2⟩,⟨f4.1,⟨f4.2,f5⟩⟩⟩,⟨⟨f6.1,⟨f6.2,f7⟩⟩,⟨f8,⟨f9,f10⟩⟩⟩⟩,⟨⟨⟨f11.1,f11.2⟩,⟨f13,⟨f14,f15⟩⟩⟩,⟨⟨f16,⟨f19.1,f19.2⟩⟩,⟨f20,⟨f21,f22⟩⟩⟩⟩⟩,⟨⟨⟨⟨f26,f27⟩,⟨f35.1,⟨f35.2,f37⟩⟩⟩,⟨⟨f38,⟨f47,f49⟩⟩,⟨f50,⟨f104,bad⟩⟩⟩⟩,⟨⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private noncomputable abbrev _root_.Jq2r:=(_le Jq1 (_s (_s (_s Jq9 (_v 2)) (_v 9)) (_m 6 (_v 7))))
private noncomputable abbrev _root_.Jq1n:=(_a (_a (_a (_m 4 (_v 2)) Jq2m) (_m 4 (_v 9))) Jq9)
private noncomputable abbrev _root_.JqU:=(_s (_a (_v 1) (_m 4 (_v 7))) (_v 4))
private noncomputable abbrev _root_.Jq2i:=(_a (_a Jq1b (_m 2 Jqa)) (_n 2))
private noncomputable abbrev _root_.Jq1d:=(_V 5 0x141d101b081001090806)
private noncomputable abbrev _root_.Jq2A:=(_V 3 0x21e01070116)
private noncomputable abbrev _root_.Jqr:=(_V 10 0x3775c2840f50440e041944c03930651300e440883a439a04e0700e2458160038815fc380e580db67c3850118)
private theorem uDJN {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:wdd j a ρ τ y t φ) (lev:j=0):
 0  <=  319600*((8*a+20*ρ-8*τ))+1443200*(H)+139497*(y)-1440824*(τ)+1440824*((ucQ 2 τ))+414000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))-3936928:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have floor0:=info.floor.first lev
 unfold zz at floor0
 have f0:0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ/\0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1:0 <= (a+y+ρ-2*τ)-a-y-ρ+2*τ/\0 <= -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f4:0 <= (a%2)/\0 <= 1-(a%2):=by omega
 have f5:0 <= a-(a%2):=by clear*-ha;omega
 have f6:0 <= 2*t-a-H-y/\0 <= -(2*t-a-H-y):=by clear*-tt0;omega
 have f9:0 <= i:=by clear*-hn;omega
 have f10:0 <= m:=by clear*-mn;omega
 have f11:0 <= τ-2*(τ/2)/\0 <= -(τ-2*(τ/2)):=by clear*-dv;omega
 have f13:0 <= H:=by clear*-mh;omega
 have f14:0 <= (8*a+20*ρ-8*τ)-16:=by clear*-d;omega
 have f15:0 <= (ucQ 2 τ):=by unfold ucQ;split_ifs<;>omega
 have f16:0 <= (ucQ 2 τ)-τ+2:=by unfold ucQ;split_ifs<;>omega
 have f19:0 <= y/\0 <= 1-y:=by clear*-hy;split_ifs at hy<;>omega
 have f20:0 <= -τ/\0 <= -y\/0 <= τ-1/\0 <= y-1:=by clear*-hy;split_ifs at hy<;>omega
 have f22:0 <= a-1/\0 <= -(a-1):=by clear*-sim;omega
 have f25:0 <= (t)-2*(t/2)/\0 <= 1-(t)+2*(t/2):=by omega
 have f26:0 <= φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2):=by clear*-floor0;omega
 have f27:0 <= φ+1:=by clear*-floor0;omega
 have f32:0 <= (3*a+1)-(3*a+1)/\0 <= -((3*a+1)-(3*a+1)):=by omega
 have f33:0 <= (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)/\0 <= -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)):=by omega
 have f34:0 <= (t+4*τ-y)-(t+4*τ-y)/\0 <= -((t+4*τ-y)-(t+4*τ-y)):=by omega
 have f35:0 <= (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))/\0 <= -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=by omega
 have f36:0 <= -τ\/0 <= -t-1\/0 <= 1-a-ρ-6*τ\/0 <= -(4*a+3*y+4*ρ+1)-1\/0 <= -(t+4*τ-y)-1\/0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0 <= (a+y+ρ-2*τ)\/0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.1
   simp only[zz,wd1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f38:0 <= -τ\/0 <= -t-1\/0 <= 1-a-ρ-6*τ\/0 <= -(4*a+3*y+4*ρ+1)-1\/0 <= -(t+4*τ-y)-1\/0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0 <= φ+(a+y+ρ-2*τ)\/0 <= 4*φ+4*(a+y+ρ-2*τ)+4-(3*a+1)+1\/0 <= 4*φ+4*(a+y+ρ-2*τ)+4-(4*a+3*y+4*ρ+1)+1\/0 <= 2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y)\/0 <= 2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y+(a+y+ρ-2*τ))\/0 <= 2*φ+2*(a+y+ρ-2*τ)+2-t\/0 <= 2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,wd1,wfi,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98:0 <= (ucQ 2 τ):=by have hh:=s.ht;clear*-hh;unfold ucQ;split_ifs<;>omega
 have f110:0 <= τ-2*(τ/2)/\0 <= 2*(τ/2)-τ:=by clear*-dv;omega
 have f111:0 <= 2*t-a-H-y/\0 <= a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have f112:0 <= τ:=by exact s.ht
 have f118:0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2):=by omega
 have f115:0 <= -τ\/0 <= -t-1\/0 <= 1-a-ρ-6*τ\/0 <= -(4*a+3*y+4*ρ+1)-1\/0 <= -(t+4*τ-y)-1\/0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0 <= (a+y+ρ-2*τ)\/0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by
  have ha0:=s.ha
  clear*-info ha0
  by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.1
   unfold zz at law;omega
  unfold uiu ufA at eq;omega
 have f104:0 <= 3-τ\/0 <= τ-5\/0 <= (ucQ 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold ucQ;split_ifs<;>omega
 have f108:0 <= 7-τ\/0 <= τ-9\/0 <= (ucQ 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold ucQ;split_ifs<;>omega
 by_contra! bad64
 have bad:0 <= -1-(319600*((8*a+20*ρ-8*τ))+1443200*(H)+139497*(y)-1440824*(τ)+1440824*((ucQ 2 τ))+414000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))-3936928):=by clear*-bad64;omega
 exact _go 120 (_B 6 (_B 3 (_B 1 (_L (a%2)) (_B 2 (_L (t)) (_L (a)))) (_B 4 (_L (H)) (_B 5 (_L (y)) (_L (i))))) (_B 9 (_B 7 (_L (m)) (_B 8 (_L (τ)) (_L (τ/2)))) (_B 11 (_B 10 (_L (ρ)) (_L (((ucQ 2 τ))))) (_B 12 (_L (φ)) (_L ((a+y+ρ-2*τ)/2)))))) (_B 17 (_B 8 (_B 4 (_B 2 (_B 1 JqL Jqp) (_B 3 (_L (_le Jq1 Jq1a)) (_L (_le Jq1 (_g Jq1a))))) (_B 6 (_B 5 JqF JqQ) (_B 7 (_L (_le Jq1 Jq13)) Jq2c))) (_B 12 (_B 10 (_B 9 Jq1Z (_L (_le Jq1 (_s Jq16 (_n 16))))) Jq1V) (_B 14 (_B 13 Jq11 Jq1Q) Jq1N))) (_B 26 (_B 21 (_B 19 (_B 18 (_L (_le Jq1 (_s (_a (_v 11) Jqa) JqX))) (_L (_le Jq1 (_a (_v 11) Jq9)))) (_B 20 (_L (_al JqR (_al (_le Jq1 (_s (_g (_v 1)) Jq9)) (_al Jq2r (_al (_le Jq1 (_s (_g Jq1n) Jq9)) (_al (_le Jq1 (_s (_g JqU) Jq9)) (_al (_le Jq1 (_s (_g (_a JqU Jqa)) Jq9)) (_al (_le Jq1 Jqa) (_le Jq1 (_s JqX Jqa)))))))))) (_L (_al JqR (_al (_le Jq1 (_s (_g (_v 1)) Jq9)) (_al Jq2r (_al (_le Jq1 (_s (_g Jq1n) Jq9)) (_al (_le Jq1 (_s (_g JqU) Jq9)) (_al (_le Jq1 (_s (_g (_a JqU Jqa)) Jq9)) (_al (_le Jq1 (_a (_v 11) Jqa)) (_al (_le Jq1 (_a (_s (_a (_a (_m 4 (_v 11)) (_m 4 Jqa)) (_n 4)) (_a (_m 3 (_v 2)) Jq9)) Jq9)) (_al (_le Jq1 (_a (_s (_a (_a (_m 4 (_v 11)) (_m 4 Jqa)) (_n 4)) Jq1n) Jq9)) (_al (_le Jq1 (_s Jq2i JqU)) (_al (_le Jq1 (_s Jq2i (_a JqU Jqa))) (_al (_le Jq1 (_s Jq2i (_v 1))) (_le Jq1 (_s (_a (_a Jq1b Jqa) (_n 2)) (_v 1)))))))))))))))))) (_B 23 (_B 22 (_L (_le Jq1 (_s Jqa JqX))) Jq1x) (_B 24 (_L (_al (_le Jq1 (_s (_n 7) (_v 7))) (_al (_le Jq1 (_s (_v 7) (_n 9))) (_le Jq1 (_s (_v 10) (_v 7)))))) (_B 25 (_L (_le Jq1 (_s Jq2a (_s (_s (_a (_a (_a (_a (_s (_a (_a (_m 319600 Jq16) (_m 1443200 (_v 3))) (_m 139497 (_v 4))) (_m 1440824 (_v 7))) (_m 1440824 (_v 10))) (_m 414000 (_v 11))) (_m 56791 (_v 5))) (_m 224671 (_v 6))) JqC) (_n 3936928))))) Jqb)))) (_B 30 (_B 28 (_B 27 Jqb Jqb) (_B 29 Jqb Jqb)) (_B 32 (_B 31 Jqb Jqb) (_B 33 Jqb (_B 34 Jqb Jqb)))))) (_E (_v 1) 0 (_V 5 0x2190102010f010c0108) (_J 14 (_V 12 0xb02c00399ddd70a105816003830f50440e041944c03921605800e404f925c39a15fc380e3857f0e038a04e0700e240db67c3850118) (_E (_v 8) 0 (_V 3 0x21b010e0107) (_E (_v 12) (-1) (_J 19 (_Z 14 19) (_J 19 (_Z 19 25) (_J 19 (_V 5 0x40029b14130c0f01098006) (_J 19 (_V 6 0x101b05130c0f0f1a01090806) (_J 19 (_V 5 0x81b01190113010d0406) (_J 19 (_V 6 0x601b141914130c0f01093006) (_J 19 (_V 12 0x4308e4049bddd70a103d41103816188c00e4c1944c03923a85400e417d9f5c38d15fc380e285816003888611c80e180db67c3850118) (_J 20 (_Z 14 20) (_J 20 (_Z 20 25) (_J 20 (_V 4 0x14140c0f800e0109) (_J 20 (_V 5 0x5140c0f0f1a080e0109) (_J 20 (_V 7 0x281c1419141414130c0f300e0109) (_J 20 (_V 5 0x141914140c0f300e0109) (_J 20 (_E (_v 9) 1 Jq1d (_J 22 (_V 11 0x5b37900e77775c2840f50440e041944c039420b2500e3c10c11c38d15fc380e2c5816003881a61200e580db67c3850118) (_J 22 (_E (_v 8) 2 Jq2A (_V 12 0x50dc0039eddd70a103d41103810651300e500f29403900430470e3457f0e038b048f940e245816003880a1b800e180db67c3850118)) Jqr))) (_J 20 (_E (_v 9) 1 Jq1d (_J 22 (_V 11 0x5b37900e77775c2840f50440e04065130394256f340e3c10c11c38d15fc380e2c5816003881a61200e580db67c3850118) (_J 22 (_E (_v 8) 2 Jq2A (_V 12 0x50dc0039eddd70a103d411038101944c0e53ca5028f0430470e3457f0e038b048f940e245816003880a1b800e180db67c3850118)) Jqr))) (_J 20 (_E (_v 9) 1 Jq1d (_V 11 0x1f95f00e77775c2840f50440e040651303940ca2600e3e327429a15fc380e2c0d30903891605800e200db67c3850118)) (_J 20 (_V 13 0x1c6d580e700ca260399ddd70a103d41103810328980e5038dab039304bce40e3c1b773439a15fc380e2c15160c3891605800e200db67c3850118) (_J 20 (_E (_v 9) 1 Jq1d (_V 12 0xb0e14039d0328980e67775c2840f50440e040ca2603940fcaf80e3c10c11c38d15fc380e2c0a07f83891605800e200db67c3850118)) (_J 20 (_E (_v 9) 1 Jq1d (_J 22 (_V 12 0x16cde4039d0328980e67775c2840f50440e040ca26039420b2500e3c10c11c38d15fc380e2c5816003881a61200e580db67c3850118) (_J 22 (_E (_v 8) 2 Jq2A (_V 13 0x1437000e780ca260399ddd70a103d41103810328980e500f29403900430470e3457f0e038b048f940e245816003880a1b800e180db67c3850118)) Jqr))) (_E (_v 9) 1 Jq1d (_J 22 (_V 12 0x17980a039d0328980e67775c2840f50440e040ca26039423dae80e3c041ebc38d15fc380e2c58160038820b2500e580db67c3850118) (_J 22 (_E (_v 8) 2 Jq2A (_E (_v 12) (-4) (_E (_v 7) 6 (_V 6 0x281f202014130c0f141a0109) (_E (_v 8) 3 (_V 3 0x22101200107) (_J 23 (_V 3 0x22101060117) (_J 23 (_E (_v 8) 4 (_V 3 0x22201070117) (_V 13 0xa1b800e880ca260399ddd70a103d41103810328980e500794a03900107af0e3457f0e038b04b8020e24581600388050dc00e180db67c3850118)) (_V 10 0x3775c2840f50440e041944c03930651300e440883a439a04e0700e2458160038815fc380e5c0db67c3850118))))) (_V 13 0xc311800e7c04e0700049eddd70a103d41103810651300e44ea15003905f67d70e3457f0e038b1605800e216cde403959c0e000e180db67c3850118))) Jqr)))))))))))))))))))))) (_V 13 0xc311800e7004308e4049bddd70a103d41103810651300e44ea15003905f67d70e3457f0e038a1605800e216cde403958611c80e180db67c3850118))))) 25 ⟨⟨⟨⟨⟨f4.1,f4.2⟩,⟨f6.1,f6.2⟩⟩,⟨⟨f9,f10⟩,⟨f11.1,f11.2⟩⟩⟩,⟨⟨⟨f13,f14⟩,⟨f15,f16⟩⟩,⟨⟨f19.1,f19.2⟩,⟨f20,⟨f22.1,f22.2⟩⟩⟩⟩⟩,⟨⟨⟨⟨f26,f27⟩,⟨f36,f38⟩⟩,⟨⟨f118,f104⟩,⟨f108,⟨bad,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private noncomputable abbrev _root_.Jq1h:=(_V 5 0x1070105021d0113010f)
private noncomputable abbrev _root_.JqI:=(_V 11 0x6188c00e981944c03a2ddd70a249c0e003873cffb80e783d41103830220e90e4c57f0e03911605800e3c0db67c38a0121)
private noncomputable abbrev _root_.Jq1A:=(_V 5 0x1070105021e0113010f)
private noncomputable abbrev _root_.JqG:=(_V 11 0x1431a1c12984bce403a20299850e259666403872df0cc0e1079ff7039e0662bb0e4d07d2a03914210800e3c29237438a0321)
private noncomputable abbrev _root_.JqA:=(_V 12 0x20022703a60651300e8b775c2894573060e1c3cffb83850f50440e1079ff7039e1160d70e4c57f0e039125456e0e3c0db67c38a0121)
private noncomputable abbrev _root_.Jqf:=(_V 11 0x6188c00e981944c03a2ddd70a249c0e003870f50440e0cf3fee03950220e90e4c57f0e03911605800e3c0db67c38a0121)
private noncomputable abbrev _root_.Jq2j:=(_V 6 0x126022a02290107011d0113)
private noncomputable abbrev _root_.Jqn:=(_V 11 0x651300e9d8623003a6ddd70a249c0e003870f50440e0cf3fee03950220e90e4c57f0e03911605800e3c0db67c38a0121)
private noncomputable abbrev _root_.Jq2k:=(_V 6 0x126022b022a0107011d0113)
private noncomputable abbrev _root_.Jq2B:=(_V 3 0x22c010b011f)
private noncomputable abbrev _root_.JqD:=(_V 12 0x17980a03aeddd70a24587bc038701944c0e143d41103840328980e7a327429315fc380e485e673038f20b2500e800db67c38a0121)
private noncomputable abbrev _root_.Jq28:=(_V 7 0x42a022901070105021e0113010f)
private noncomputable abbrev _root_.Jq1o:=(_V 12 0xb02c003a813e4970e94b02c003a40651300e8b775c2891605800e1895571038304e0700e5c58160038015fc380e7c0db67c38a0121)
private noncomputable abbrev _root_.Jqu:=(_J 24 (_V 12 0xfeaafc04a76624210e958623003a92c38500e881843843896b31dc0e0c9c0e0039899e5880e44043cc40048f01fd55f8122c5ffd6438a0721) (_V 12 0x7d8e2404a724e2970e94ea15003a90651300e8b775c2890f50440e0c1f360039815fc380e4458160038ffb1c480e2c0db67c38a0121))
private noncomputable abbrev _root_.Jq1t:=(_V 11 0x651300e8b775c2890f50440e103d411039715fc380e540883a439315fc380e441381c03901605800e3c0db67c38a0121)
private noncomputable abbrev _root_.Jq1j:=(_V 12 0x18623003a42184720e8c1944c03a2ddd70a244308e43860f50440e116a5ef43974ea59e0e5457f0e03910543470e3c0db67c38a0121)
private noncomputable abbrev _root_.Jq1u:=(_V 11 0x651300e8b775c2890f50440e100f504439615fc380e540883a439315fc380e4404317c39006b53c0e3c0db67c38a0121)
private noncomputable abbrev _root_.JqW:=(_E (_v 2) 0 (_V 8 0x82710260825041d0403040004130110) (_V 12 0x87f0003a70c92c00e981944c03a2ddd70a2406b6f038210fe000e041605803960220e90e4c43d2e03920507800e440db67c38a0121))
private theorem uDJO {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:wdd j a ρ τ y t φ) (lev:j=0):
 0  <=  319600*((8*a+20*ρ-8*τ))+1443200*(H)+139497*(y)-1440824*(τ)+1440824*((ucQ 2 τ))+414000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+0:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have ext0:=s.uuO
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have floor0:=info.floor.first lev
 unfold zz at floor0
 have f0:0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ/\0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1:0 <= (a+y+ρ-2*τ)-a-y-ρ+2*τ/\0 <= -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f2:0 <= (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)/\0 <= -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have f3:0 <= (a%2)-a+2*(a/2)/\0 <= -((a%2)-a+2*(a/2)):=by omega
 have f4:0 <= (a%2)/\0 <= 1-(a%2):=by omega
 have f5:0 <= a-(a%2):=by clear*-ha;omega
 have f6:0 <= 2*t-a-H-y/\0 <= -(2*t-a-H-y):=by clear*-tt0;omega
 have f7:0 <= a:=by clear*-ha;omega
 have f8:0 <= τ:=by clear*-ht;omega
 have f9:0 <= i:=by clear*-hn;omega
 have f10:0 <= m:=by clear*-mn;omega
 have f11:0 <= τ-2*(τ/2)/\0 <= -(τ-2*(τ/2)):=by clear*-dv;omega
 have f12:0 <= (ρ)-2*(ρ/2)/\0 <= 1-(ρ)+2*(ρ/2):=by omega
 have f13:0 <= H:=by clear*-mh;omega
 have f14:0 <= (8*a+20*ρ-8*τ):=by clear*-d;omega
 have f15:0 <= (ucQ 2 τ):=by unfold ucQ;split_ifs<;>omega
 have f16:0 <= (ucQ 2 τ)-τ+2:=by unfold ucQ;split_ifs<;>omega
 have f19:0 <= y/\0 <= 1-y:=by clear*-yl yh;omega
 have f20:0 <= -τ\/0 <= -y:=by clear*-yu;omega
 have f22:0 <= (8*a+20*ρ-8*τ)-a+3*y\/0 <= (8*a+20*ρ-8*τ)-4*a+4*H:=by clear*-pol;omega
 have f30:0 <= (8*a+20*ρ-8*τ)-1\/0 <= τ-1\/0 <= -a:=by have hn70:=s.ht;clear*-d e0 hn70;omega
 have f31:0 <= (8*a+20*ρ-8*τ)+4*H-4*a-4*y\/0 <= (8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H\/0 <= (8*a+20*ρ-8*τ)+5*y-3*a-32*τ:=by clear*-ext0;omega
 have f33:0 <= ((a+y+ρ-2*τ))-2*((a+y+ρ-2*τ)/2)/\0 <= 1-((a+y+ρ-2*τ))+2*((a+y+ρ-2*τ)/2):=by omega
 have f35:0 <= φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2):=by clear*-floor0;omega
 have f36:0 <= φ+1:=by clear*-floor0;omega
 have f42:0 <= (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)/\0 <= -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)):=by omega
 have f43:0 <= (t+4*τ-y)-(t+4*τ-y)/\0 <= -((t+4*τ-y)-(t+4*τ-y)):=by omega
 have f44:0 <= (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))/\0 <= -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=by omega
 have f45:0 <= -τ\/0 <= -t-1\/0 <= 1-a-ρ-6*τ\/0 <= -(4*a+3*y+4*ρ+1)-1\/0 <= -(t+4*τ-y)-1\/0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0 <= (a+y+ρ-2*τ)\/0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.1
   simp only[zz,wd1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f48:0 <= -τ\/0 <= -t-1\/0 <= 1-a-ρ-6*τ\/0 <= -(4*a+3*y+4*ρ+1)-1\/0 <= -(t+4*τ-y)-1\/0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0 <= (a+y+ρ-2*τ)\/0 <= φ+(a+y+ρ-2*τ)+1\/0 <= 2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,wd1,wfi,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98:0 <= (ucQ 2 τ):=by have hh:=s.ht;clear*-hh;unfold ucQ;split_ifs<;>omega
 have f110:0 <= τ-2*(τ/2)/\0 <= 2*(τ/2)-τ:=by clear*-dv;omega
 have f111:0 <= 2*t-a-H-y/\0 <= a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have f112:0 <= τ:=by exact s.ht
 have f104:0 <= 3-τ\/0 <= τ-5\/0 <= (ucQ 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold ucQ;split_ifs<;>omega
 have f108:0 <= 7-τ\/0 <= τ-9\/0 <= (ucQ 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold ucQ;split_ifs<;>omega
 by_contra! bad64
 have bad:0 <= -1-(319600*((8*a+20*ρ-8*τ))+1443200*(H)+139497*(y)-1440824*(τ)+1440824*((ucQ 2 τ))+414000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+0):=by clear*-bad64;omega
 exact _go 120 (_B 7 (_B 3 (_B 1 (_L (a%2)) (_B 2 (_L (a)) (_L (a/2)))) (_B 5 (_B 4 (_L (t)) (_L (H))) (_B 6 (_L (y)) (_L (τ))))) (_B 11 (_B 9 (_B 8 (_L (i)) (_L (m))) (_B 10 (_L (τ/2)) (_L (ρ)))) (_B 13 (_B 12 (_L (ρ/2)) (_L (((ucQ 2 τ))))) (_B 14 (_L ((a+y+ρ-2*τ)/2)) (_L (φ)))))) (_B 25 (_B 12 (_B 6 (_B 3 Jq1l (_B 4 Jqp Jq1S)) (_B 9 Jq1M (_B 10 Jq10 (_B 11 Jq1i (_L (_le Jq1 Jq14)))))) (_B 18 (_B 15 (_B 13 Jq2d (_B 14 Jq2f Jq1U)) (_B 16 Jq11 (_B 17 (_L (_le Jq1 Jq2)) (_L (_le Jq1 (_v 12)))))) (_B 21 (_B 19 Jq1K (_B 20 JqF JqO)) (_B 23 (_B 22 (_L (_al Jqh Jq1I)) Jq1L) (_B 24 (_L (_al (_le Jq1 (_s Jq2 Jq9)) (_al Jqo Jq20))) Jqz))))) (_B 37 (_B 31 (_B 28 (_B 26 Jq1Y (_B 27 Jq25 (_L (_le Jq1 (_s (_a (_v 14) Jq0) JqM))))) (_B 29 (_L (_le Jq1 (_a (_v 14) Jq9))) (_B 30 Jqe Jqt))) (_B 34 (_B 32 JqJ (_B 33 JqK (_L (_le Jq1 (_s Jq2a (_a (_s (_a (_a (_a (_a JqS (_m 1440824 (_v 12))) (_m 414000 (_v 14))) Jq23) Jq1X) JqC) Jq1)))))) (_B 35 Jqb (_B 36 Jqb Jqb)))) (_B 43 (_B 40 (_B 38 Jqb (_B 39 Jqb Jqb)) (_B 41 Jqb (_B 42 Jqb Jqb))) (_B 46 (_B 44 Jqb (_B 45 Jqb Jqb)) (_B 48 (_B 47 Jqb Jqb) (_B 49 Jqb Jqb)))))) (_E (_v 14) (-1) (_E (_v 13) (-1) (_J 29 (_V 6 0x28230c07201d141a14130110) (_J 29 Jq1h (_J 29 (_V 6 0x20230c07041d101a10130110) (_J 29 (_V 6 0x8230c07041d041a10130110) (_J 29 (_V 8 0x282310070405081d141a10130110040f) (_J 29 (_V 8 0x182310070405081d0c1a10130110040f) (_J 29 (_V 3 0x223011d011a) (_V 3 0x122011d011b)))))))) (_E (_v 3) 0 (_V 13 0xbecfae0e930c46003a35b37900e8b775c2898611c80e20938a5c3875f67d70e143d41103836188c00e6c57f0e0391756d570e3c0db67c38a0121) (_J 23 (_E Jq0 1 (_E (_v 5) 0 (_J 22 (_J 24 (_V 12 0x1e7fdc3a630c4600e8c4844003a2ddd70a24441d203880f50440e0c6188c039b03a8540e6057f0e03910764300e3c0db67c38a0121) (_J 24 (_V 12 0x12ac5c3a63f8cc00e957179003a4ddd70a2414cf203882e2f200e183d41103830651300e7020378039815fc380e440db67c38a0121) (_V 12 0x938a5c3a61d42a00e93775c2898611c80e203a85403860f50440e0c1944c039c04e0700e6057f0e03910764300e3c0db67c38a0121))) (_V 12 0x59051c3a630c4600e8c4844003a2ddd70a24441d203880f50440e0c6188c039b03a8540e5857f0e03910764300e3c0db67c38a0121)) (_J 21 (_V 12 0xa954143a63e399c0e94b02c003a4ddd70a245816003860f50440e101944c039c07fceb0e5de62e6039515fc380e440db67c38a0121) (_Z 21 38))) (_E (_v 13) 0 (_V 3 0x2260125011a) (_E (_v 11) (-1) (_E (_v 1) 3 (_V 12 0xea15003a8c311800e996cde403a2ddd70a261847203880f50440e0d86230039b5f67d70e5057f0e03911605800e3c0db67c38a0121) (_E (_v 2) 1 (_V 4 0x229012801030100) (_J 22 (_E Jq0 3 (_J 24 (_V 13 0x44fbe0ea5b7b4603a7ddd70a2434a1943830651300e701605803980227df0e04087a5c39611caa40e4c57f0e039136f68c0e380db67c38a0121) (_J 24 (_V 12 0x6389ba04a9d0bc900ea82d0fac38902318ee81221487dc039c49d5840e631c4dd03810ee7d90e4c04773b6049101fbc80c123cb2444c38a0d21) (_V 12 0x1cb67f804a90120c61812a0115835204aa33fe640e2405ec1d0049c60b9930e600e5b3fc0481fb61570e58149c748049105294a00123f36c51038a3c21))) (_E (_v 13) 1 (_V 3 0x22b012a011a) (_E (_v 1) 6 (_V 13 0x1ea0880ea52756103acc311800ead6cde403a2ddd70a261847203886188c00e6c3d41103815f67d70e5057f0e03911605800e3c0db67c38a0121) (_J 21 (_V 11 0x4e0700eb3775c2890f50440e0c1944c039c04e0700e5857f0e03950c80670e5057f0e03911605800e3c0db67c38a0121) (_J 24 (_V 12 0x1b7b4603ab1db1cc0e880ddd703893d41100e0cdbda3039b0568090e602d68c03963ae1540e555fc3803914275dc0e3c36d9f038a0421) (_J 24 (_V 12 0x6188c004ab1ed2a00e885a1f58389018e26e8120f0c460039b10381b0e6193499439601ead956125408ee76c0491026d3751123d64889838a1a21) (_V 12 0x53580404ab2858480e8845533038901324550120e9ac02039b0568090e614f2c7439601928758125406ded18049101b86e00123d1241b038a1421))))))) (_V 13 0x441d200ea5b7b4603a61db1cc0e880ddd703891b32800e0cdbda3039b220e900e044308e43962e72e80e515fc380391150d1c0e3c36d9f038a0421)))) (_V 13 0x750a800e9d381c003a6ddd70a24441d203880f50440e0c1944c039c2703800e64938a5c39415fc380e4458160038f3a85400e340db67c38a0121)))) (_J 23 (_J 21 Jq2n (_J 24 (_V 12 0xc311803a31211000e8b775c2890f50440e0c6188c039b03a8540e60441d20397079ff70e5457f0e03910764300e3c0db67c38a0121) (_J 24 (_V 12 0x30c46003a30f69500e882d0fac389c713740e0d86230039b3a85400e600c9a4ca0497f56cab0e5404773b6049101cdd740123cb2444c38a0d21) (_V 12 0x9c0e003a30d30900e8b775c2890f50440e0c4e070039b03e6c00e6218472039724e2970e5457f0e03911605800e3c0db67c38a0121)))) (_V 13 0xb02c000e91b7b4603a303775c0e256058003863d41100e1065130039c36f68c0e66d945903978688e80e515fc38039110c2390e4036d9f038a0421))))) (_J 22 (_J 23 (_E (_v 1) 0 (_E Jq0 (-1) (_E (_v 13) (-1) (_J 29 (_V 11 0xf50440e8c1944c03a2ddd70a243d411038415fc380e741381c03970220e90e4c57f0e03911605800e3c0db67c38a0121) (_J 29 Jq1h (_J 29 (_V 6 0x20250c07041d101a01171013) (_J 29 (_V 6 0x8250c07041d041a01171013) (_J 29 (_V 8 0x282510070405081d141a01171013040f) (_J 29 (_V 8 0x182510070405081d0c1a01171013040f) (_J 29 (_Z 29 36) (_E (_v 10) 0 (_V 11 0x36f68c0e989531f03a30651300e8b775c2890f50440e101e7fdc3970220e90e4c57f0e03911605800e3c0db67c38a0121) (_J 30 JqI (_J 30 Jq1A (_J 30 JqG (_J 30 (_V 4 0x4260407011e0313) (_J 30 (_V 12 0x18623003a60651300e8b775c2891f53330e1c1e7fdc3850f50440e103cffb839e057f0e0e5057f0e03911da5770e3c0db67c38a0121) (_J 30 JqA (_J 30 (_Z 30 36) (_J 30 (_E (_v 14) 1 (_J 21 Jqf (_V 11 0x182eac0e9d0c23903a606cca00e8f775c2890f50440e1079ff7039e1c5ef30e5457f0e03911605800e3c0db67c38a0121)) (_E Jq5 1 (_E (_v 13) (-2) (_E (_v 6) 2 Jq2j (_E (_v 9) 1 Jq26 (_J 31 Jq27 (_J 31 (_V 11 0x131a940e8f775c2890f50440e101944c039e048f940e5c10c11c39415fc380e4858160038f0a1b800e7c0db67c38a0121) (_V 9 0x651300e9f775c2890f50440e0c1381c03970220e90e4c58160038f15fc380e7c0db67c38a0121))))) (_J 21 Jqn (_V 12 0x1944c03a74308e40e981b32803a33cffb80ea7775c2890f50440e1079ff703991c5ef30e5457f0e03911605800e3c0db67c38a0121))) (_V 10 0x1944c03a70f50440e8c4e07003a8ddd70a243d41103840220e90e4c57f0e03921605800e3c0db67c38a0121))) (_J 21 Jqf (_E Jq4 6 (_V 12 0x17980a03a60daba20e9f775c2891cf4c10e1c21a8743850f50440e100ca26039e0649340e5457f0e03911e6f9d0e3c0db67c38a0121) (_E Jq5 1 (_E (_v 14) 0 (_V 12 0x10c23903a636ae880ea7775c28908734e0e1c3cffb83850f50440e1079ff7039e0d1f050e5457f0e039125456e0e3c0db67c38a0121) (_E (_v 13) (-2) (_E (_v 6) 2 Jq2k (_E (_v 9) 1 Jq2z (_J 31 Jq2B (_J 31 (_E (_v 9) 2 (_V 3 0x22d010c011f) (_E (_v 10) 2 (_V 5 0x823142e102d0117080b) (_J 32 JqD (_J 32 (_E (_v 9) 4 (_V 3 0x22f010c0120) (_V 13 0xfa1200e8c286e003afddd70a240651303850f50440e100ca26039e04b8020e5e327429315fc380e485e673038f050dc00e2c0db67c38a0121)) (_V 10 0x3d41103a30651300ea7775c2890f50440e101381c03970220e90e4c58160038f15fc380e800db67c38a0121))))) (_V 10 0x3d41103a30651300ea7775c2890f50440e101381c03970220e90e4c58160038f15fc380e7c0db67c38a0121))))) (_V 12 0x10c23903a606cca00e8cf3fee03aa0651300ea7775c2890f50440e1079ff703991c5ef30e5457f0e03911605800e3c0db67c38a0121))) (_E Jq0 (-3) (_E (_v 14) 0 Jq28 (_V 10 0x3d41103a30651300ea84e07003a8ddd70a243d41103840220e90e4c57f0e03921605800e3c0db67c38a0121)) (_V 11 0x4308e40e981b32803a31e7fdc0ea41944c03a2ddd70a243d41103841c5ef30e5457f0e03911605800e3c0db67c38a0121))))))))))))))))))))) (_V 3 0x22501240119)) (_J 21 (_V 11 0xf50440e8c1944c03a2ddd70a243d411038404e0700e5c57f0e03950220e90e4c57f0e03911605800e3c0db67c38a0121) (_V 11 0x36f68c0e9178ed903a31944c00e880ddd703893d41100e104308e43972e72e80e555fc3803915816000e3c36d9f038a0421))) (_E (_v 3) 0 (_V 5 0x224012301050113010f) (_E (_v 5) 0 (_E (_v 6) 0 (_J 24 (_V 12 0x26796203a63511a10e96ac92003a42c38500e881843843895592400e19acc7703831125100e6043f80039699e5880e445ffd6438a0721) (_J 24 (_E (_v 2) 0 (_V 13 0x2c0b000e9c57f0e03a613e4970e94b02c003a40651300e8b775c2891605800e1895571038304e0700e5c58160038015fc380e440db67c38a0121) (_E (_v 11) (-1) (_E (_v 3) 1 (_V 8 0x282810290808080501170813080f140e) (_V 12 0x57f0e03a61160d70e942703803a90651300e8b775c28904e0700e183d411038304e0700e5857f0e03911125100e3c0db67c38a0121)) (_V 13 0xc311800ea1381c003a73cffb80e981944c03a2ddd70a245eccf03822703800e040883a439315fc380e4458160038f6188c00e340db67c38a0121))) (_V 12 0x938a5c3a51d42a00e901944c03a2ddd70a261847203880ea1500e183d411038304e0700e6057f0e03910764300e3c0db67c38a0121))) (_E (_v 9) 0 (_V 3 0x2270126010c) (_J 30 (_Z 30 38) (_J 30 (_Z 30 36) (_J 30 (_V 5 0x4002a70c23141e0117800b) (_J 30 (_V 6 0x10270c23051e01170f13080b) (_J 30 (_V 5 0x82701250124011e040b) (_J 30 (_V 6 0x602714240c23141e0117300b) (_J 30 (_J 24 (_V 12 0x883a403a7079ff70e941944c03a2ddd70a246188c039e0f50440e0c0ea15039815fc380e441d90c038f1107480e2c0db67c38a0121) (_J 24 (_V 12 0x193499404a7f56cab0e95487dc03a20b43eb0e2586230039ec713740e0cea1500398011dced8124407375d0048f03269328122cb2444c38a0d21) (_V 12 0x4308e404a724e2970e941944c03a2ddd70a244e070039e0f50440e0c0f9b0039815fc380e4458160038f8611c80e2c0db67c38a0121))) (_J 30 (_E (_v 2) 0 (_E (_v 10) 0 (_V 7 0x102810271429080301170800080b) (_J 31 (_V 12 0x68d71c3a52c0b000e902ab3403a35b37900ea7775c2891605800e181944c039e0f50440e0c57f0e03921a61200e7c0db67c38a0121) (_J 31 (_V 13 0x339fa00ea068d71c3a52c0b000e93775c2891605800e181944c039e2920140e0c123e5039719cfd00e0057f0e03920a1b800e7c0db67c38a0121) Jq1o))) (_E (_v 10) 0 (_J 24 (_V 12 0x5566803a812e3f00ea7775c2890651300e78128dd03830581600e602ab34038111d5390e4c11496039211a9e00e440db67c38a0121) Jqu) (_J 24 (_V 12 0x9c0e003a81944c00ea7775c2890651300e7810c5f0382034c240e604e07003810900490e4c57f0e039208d4f00e3c0db67c38a0121) (_J 24 (_V 12 0x2580fa03a81675410e973ecf803a90299850e244bce4039e1d11280e080d30903984b01f40e0507d2a03924bf4ec0e3c29237438a0321) (_V 12 0xeb31603a8077c6b0e95381c003a9ddd70a241944c039e0e15e80e0aa3502981d662c0e0457f0e03921605800e3c0db67c38a0121))))) (_E (_v 2) 0 (_E (_v 10) 0 (_V 7 0x102810271429080301170800080b) (_E Jq5 1 (_E (_v 9) 1 (_V 13 0x13e4970e94b02c003a410fe000e8de7fdc03ab6188c00ea41944c03a2ddd70a245816003860f50440e0c57f0e03913cffb80e300db67c38a0121) (_J 31 Jq27 (_J 31 (_E (_v 9) 2 Jq2x (_E (_v 11) 0 (_V 8 0x1028282d102c080301170800140e080b) (_E (_v 13) (-5) (_J 29 (_Z 29 38) (_J 29 (_Z 29 36) (_J 29 (_V 6 0xc23202e041d101a01171013) (_J 29 (_V 6 0xc23082e041d041a01171013) (_J 29 (_V 7 0x8240c23282e081d141a01170c13) (_J 29 (_V 7 0x8240c23182e081d0c1a01170c13) (_J 29 (_V 3 0x22e011d011a) (_E (_v 14) 4 (_V 5 0x124022f022e011e011d) (_E Jq4 27 (_V 7 0x8240c230830282e141d01170c13) (_E (_v 9) 3 (_V 7 0xc234031282e141d01171413200c) (_V 14 0xbf55403a8170d2f0e94bcce603a40a1b800ec7775c2891605800e180ca26039e273aec0e0c12e00839717eaa80e0057f0e0392050dc00e2c0db67c38a0121))))))))))) (_V 15 0xa115800ea1d5b55c3a52c0b000e930c46003ae01381c0012b01944c03a2ddd70a245816003865fdb040e0d862300399508ac00e0057f0e03929c0e000e2c0db67c38a0121)))) Jq1o))) (_V 13 0x25b9d00ea05c34bc3a52f33980e904164a03aa0ca2600ea7775c2891605800e180ca26039e222d2c0e0c4b73a038015fc380e480db67c38a0121))) (_E (_v 10) 0 (_J 24 (_V 13 0x1baad00ea05e83503a9ddd70a240651303850328980e7805eb7038305e6730e603755a03811826690e4c1debc03920e81480e440db67c38a0121) Jqu) (_J 24 (_V 13 0x2703800ea00ca2603a40ca2600ea7775c2890328980e7810c5f038204164a0e604e07003810f51790e4c57f0e039205ac580e3c0db67c38a0121) (_J 24 (_V 13 0x9de9640ea03d67ac3a50979c80e93258ac03a90299850e2425e72039e2103e60e081059283984ef4b20e0507d2a03924e535e0e3c29237438a0321) (_V 13 0x3f893c0ea01477e43a50328980e91381c003a9ddd70a240ca26039e10745a0e0b45082981fc49e0e0457f0e03921605800e3c0db67c38a0121))))))))))))))) (_E (_v 13) 0 (_J 21 (_V 6 0x282614250c23141a01172015) (_Z 21 37)) (_E (_v 1) 1 (_V 12 0xea15003a7c311800e981944c03a2ddd70a261847203880f50440e0d8623003995f67d70e5057f0e03911605800e3c0db67c38a0121) (_E (_v 2) 0 (_V 4 0x228012701030100) (_J 21 (_E Jq0 2 (_V 12 0x16f86603a852f40f0e953245503a912f3900e880a66143891275610e5cb7c330381bc76c80e5507d2a03914210800e3c29237438a0321) (_E (_v 11) (-1) (_E Jq5 0 (_V 2 0x42b0117) (_V 10 0x883a43a51381c00eac1944c03a2ddd70a243d411038315fc380e5457f0e03911605800e3c0db67c38a0121)) (_V 13 0x1ea0880ea05eccf03a70220e90e970c46003aa0651300e8b775c2890f50440e04f3fee039515fc380e4458160038f6188c00e340db67c38a0121))) (_Z 21 37)))))))) (_J 23 (_E (_v 9) 0 (_V 3 0x2230117010c) (_J 30 (_Z 23 30) (_J 30 Jq1A (_J 30 (_V 5 0x4002a30c07141e0110800b) (_J 30 (_V 6 0x10230c07051e0f130110080b) (_J 30 (_V 7 0x102301070105021e0114010f080b) (_J 30 (_V 8 0x602316070a05141e0a1301100a0f300b) (_J 30 (_J 21 Jq2n (_J 24 (_V 12 0x883a403a30651300e8b775c2891862300e783d411038303a8540e601e7fdc39515fc380e441d90c038f1107480e2c0db67c38a0121) (_J 24 (_V 12 0x193499404a3521f700e882d0fac3896188c00e7b1c4dd03833a85400e63d5b2ac395011dced8124407375d0048f03269328122cb2444c38a0d21) (_V 12 0x4308e404a30651300e8b775c2891381c00e783d411038303e6c00e60938a5c39515fc380e4458160038f8611c80e2c0db67c38a0121)))) (_J 30 (_E (_v 13) (-2) (_J 29 (_Z 23 29) (_J 29 Jq1h (_J 29 (_V 5 0x4002a30c07141d0110800b) (_J 29 (_V 6 0x10230c07051d0f130110080b) (_J 29 (_V 7 0x102301070105021d0114010f080b) (_J 29 (_V 8 0x602316070a05141d0a1301100a0f300b) (_J 29 (_V 3 0x224011d011a) (_E (_v 6) 2 (_V 6 0x202528240c07141d14130110) (_E (_v 9) 1 (_V 3 0x2260125010c) (_J 31 (_V 3 0x226010b011f) (_J 31 (_J 21 Jq2n (_J 24 (_E (_v 9) 2 (_V 3 0x227010c011f) (_V 12 0x10c5f003a7044d540e880ddd703893d41100e1053ddb039e1275610e60f586f039357f0e00e483901f038f218be00e2c36d9f038a0421)) (_J 24 (_V 11 0x651300e8b775c28904e0700e1029bf5038304e0700e6032019c39515fc380e48929b4038f4e07000e7c0db67c38a0121) (_V 11 0x651300e8b775c2890ea1500e12bbd028304e0700e6059051c39515fc380e4858160038f9c0e000e7c0db67c38a0121)))) (_V 12 0x50dc003a6ddd70a2715102870651300e783d4110383048f940e58477c0c3941605800e3c286e0038b15fc380e7c0db67c38a0121)))))))))))) (_J 21 Jq2n (_E (_v 3) 0 (_V 14 0x24eac203a5c311800e9004308e404a30651300e8b775c28949d5840e143d41103846188c00e6456494c39515fc380e457f6c1038f8611c80e2c0db67c38a0121) (_J 24 (_E (_v 13) (-1) (_E (_v 1) 1 (_V 14 0xb02c003a5c311800e9004308e404a35fdb040e9c1944c03a2ddd70a245816003860f50440e11862300399756d570e5457f0e03918611c80e2c0db67c38a0121) (_J 29 (_Z 23 29) (_J 29 (_Z 29 37) (_J 29 (_V 5 0x4002a30c27141d0110800b) (_J 29 (_V 6 0x10230c27051d0f130110080b) (_J 29 (_V 5 0x1250823011d0115040b) (_J 29 (_V 6 0x142560230c27141d0110300b) (_J 29 (_V 3 0x226011d011a) (_E (_v 2) 0 (_V 4 0x228012701030100) (_V 13 0xca2600e987a82203a804317c0e9f775c2890651300e781944c039d04e0700e603d411038115a2a90e4c57f0e03920283c00e3c0db67c38a0121)))))))))) (_V 12 0xc311803a60651300e8b775c2890f50440e0c6188c039903a8540e60441d20397079ff70e5457f0e03910764300e3c0db67c38a0121)) (_J 24 (_V 12 0x62a203a5ddd70a2715102860651300e783d4110383048f940e60f4622039712a4470e5457f0e039122eef80e3c0db67c38a0121) (_V 12 0x750a803a50651300e8b775c2890ea1500e183d411038304e0700e6218472039724e2970e5457f0e03910764300e3c0db67c38a0121)))))) (_E (_v 14) 0 (_J 21 Jq2n (_J 24 (_V 13 0x1732f70129007b13ac04a30299850e25862300385c311800e78b7c33038304e0700e611e911439541f4a80e46405e0038ff627580e2c29237438a0321) (_J 24 (_V 13 0xb01df00e9007b13ac04a30299850e24c311803856188c00e78b7c33038309c0e00e611e911439541f4a80e46405e0038ff627580e2c29237438a0321) (_V 13 0x6eb9500e9004308e404a3ddd70a24750a803853a85400e783d411038301f3600e60938a5c39515fc380e44cd208038f8611c80e2c0db67c38a0121)))) (_E (_v 13) (-2) (_J 29 (_Z 23 29) (_J 29 Jq1h (_J 29 (_V 5 0x4002a30c07141d0110800b) (_J 29 (_V 6 0x10230c07051d0f130110080b) (_J 29 (_V 7 0x102301070105021d0114010f080b) (_J 29 (_V 8 0x602316070a05141d0a1301100a0f300b) (_J 29 (_V 3 0x225011d011a) (_E (_v 6) 2 (_V 6 0x202628250c07141d14130110) (_E (_v 9) 1 (_V 3 0x2270126010c) (_J 31 (_V 3 0x227010b011f) (_J 31 (_E (_v 9) 2 (_V 3 0x228010c011f) (_E (_v 10) 2 (_J 21 Jq2n (_J 24 (_E (_v 11) 0 (_V 14 0xdd08f604aa01a8687012a01843843890b0e140e145870a039e6b31dc0e0ca534943980dd5680e59fe329c39399e5880e4806e847b048ed434380e2c5ffd6438a0721) (_E (_v 13) (-5) (_V 13 0xd434380eac060a05404a90299850e2412f3903850979c80e79a8687039d2df0cc0e0c46cd6439815160c0e59cd2ccc39341f4a80e4829237438a0321) (_V 15 0x4ade680eadc787a03aa5458300ea3775c28901944c0e140ca26039e0f50440e0c95bcd039924e2970e5457f0e03921799cc0e3ce3c3d038d2a2c180e2c0db67c38a0121))) (_J 24 (_V 12 0xb0e1403a46188c00ea414b9dc004a80610e10e25acc7703832703800e6198908439599e5880e48043cc40048f02973b80122c5ffd6438a0721) (_V 12 0x1944c03a43a85400ea40888c4004a8ddd70a243d411038307cd800e60938a5c39515fc380e4858160038f01111880122c0db67c38a0121)))) (_J 21 Jq2n (_J 32 (_V 12 0x17980a03a9ddd70a24587bc038701944c0e143d41103840328980e7a327429315fc380e485e673038f20b2500e800db67c38a0121) (_J 32 (_E (_v 9) 4 (_V 3 0x22a010c0120) (_J 24 (_V 13 0xa1b800eab775c28901944c0e143d41103840328980e780e8c283980114f80e582f677439315fc380e4824369038f050dc00e2c0db67c38a0121) (_J 24 (_V 13 0x25c0ca012ab68d9603a90610e10e242c38503856b31dc0e105870a039e161ef00e60fa121439599e5880e4b9e459038f012e0650122c5ffd6438a0721) (_V 13 0x5a2b3e012a875d8203a90455330e241f95f03854c91540e103f2be039e161ef00e61af6e7c3956ded180e49d803f038f02d159f0122c44906c38a0521)))) (_V 12 0x3289803a9ddd70a2406513038508d32e0e100ca26039e067d160e0c1059283960bb6410e545e673038f15fc380e800db67c38a0121)))))) (_J 21 Jq2n (_V 13 0xa1b800e9f775c28901944c0e14119c983840328980e782ba47838304b8020e58366da43951799cc0e3c14370038b15fc380e7c0db67c38a0121))))))))))))) (_J 21 Jq2n (_E (_v 3) 0 (_V 14 0x1d42a003a6c311800e941944c03a4010c2390128f775c2893a85400e143d41103836188c00e64938a5c39515fc380e45422b0038f8611c80e2c0db67c38a0121) (_J 24 (_E (_v 1) 1 (_V 14 0xb02c003a6c311800e941944c03a4010c2390128d7f6c103a7ddd70a245816003860f50440e11862300399756d570e5457f0e03918611c80e2c0db67c38a0121) (_E (_v 2) 0 (_V 4 0x228012701030100) (_V 11 0x651300e907a82203a804317c0e9f775c28904e0700e603d411038115a2a90e4c57f0e03920283c00e3c0db67c38a0121))) (_J 24 (_V 12 0x2703803a60651300e93775c28904e0700e183d411038304e0700e60e02b203971160d70e5457f0e03911fc6600e3c0db67c38a0121) (_V 12 0x750a803a60651300e93775c2890ea1500e183d411038304e0700e6218472039724e2970e5457f0e03910764300e3c0db67c38a0121)))))))))))))))) (_E Jq4 0 (_J 21 Jq1t (_V 12 0x15fc383a30651300e8b775c28902bf870e143d41103840c90bd0e5e7a7829515fc380e441381c039018c5070e3c0db67c38a0121)) (_E Jq0 (-1) (_E (_v 13) (-1) (_J 29 (_V 11 0x651300e8b775c2890f50440e1057f0e039d0f50440e5c0883a439315fc380e441381c03901605800e3c0db67c38a0121) (_J 29 Jq1h (_J 29 (_V 6 0x20250c07041d101a10130110) (_J 29 (_V 6 0x8250c07041d041a10130110) (_J 29 (_Z 29 35) (_J 29 (_V 8 0x182510070405081d0c1a10130110040f) (_J 29 (_Z 29 36) (_E (_v 10) 0 (_V 11 0x36f68c0e981944c03a2ddd70a243d4110384254c7c0e5c0883a439315fc380e441e7fdc3901605800e3c0db67c38a0121) (_J 30 JqI (_J 30 Jq1A (_J 30 JqG (_J 30 (_V 4 0x4260407011e0313) (_J 30 (_Z 30 35) (_J 30 JqA (_J 30 (_Z 30 36) (_J 30 (_E (_v 14) 1 (_J 21 Jqf (_V 11 0x182eac0e9d0c23903a6ddd70a243d41103841e7fdc0e781b32803971c5ef30e5457f0e03911605800e3c0db67c38a0121)) (_E Jq5 1 (_E (_v 13) (-2) (_E (_v 6) 2 Jq2j (_E (_v 9) 1 Jq26 (_J 31 Jq27 (_J 31 (_J 21 (_Z 21 42) (_V 11 0xddd70a243d41103840651300e784c6a503970430470e5457f0e0392048f940e4058160038f0a1b800e7c0db67c38a0121)) (_V 10 0x1944c03a7ddd70a243d41103840f50440e5c0883a439304e0700e4058160038f15fc380e7c0db67c38a0121))))) (_J 21 Jqn (_V 12 0x1944c03a74308e40e98f3fee03a9ddd70a243d41103841e7fdc0e641b32803971c5ef30e5457f0e03911605800e3c0db67c38a0121))) (_V 10 0x1944c03a71381c00ea3775c2890f50440e103d41103970220e90e4c57f0e03921605800e3c0db67c38a0121))) (_J 21 Jqf (_E Jq4 6 (_V 12 0x18623003a60f3fee0e9c1944c03a2ddd70a247d4ccc387079ff70e143d4110384057f0e0e5457f0e03911da5770e3c0db67c38a0121) (_E Jq5 1 (_E (_v 14) 0 (_V 12 0x2f301403a92184720e9f775c2892002270e143d41103846188c00e78a74d743971de13e0e5457f0e03913607a70e3c0db67c38a0121) (_E (_v 13) (-2) (_E (_v 6) 2 Jq2k (_E (_v 9) 1 Jq2z (_J 31 Jq2B (_J 31 (_E (_v 9) 2 (_V 3 0x22d010c011f) (_E (_v 10) 2 (_V 5 0x142e102d08170110080b) (_J 32 JqD (_J 32 (_E (_v 9) 4 (_V 3 0x22f010c0120) (_V 13 0xa1b800ebf775c28901944c0e143d41103840328980e783e84803978c9d0a4c57f0e039204b8020e405e673038f050dc00e2c0db67c38a0121)) (_V 10 0x1944c03a9ddd70a243d41103840f50440e5c0883a439304e0700e4058160038f15fc380e800db67c38a0121))))) (_V 10 0x1944c03a9ddd70a243d41103840f50440e5c0883a439304e0700e4058160038f15fc380e7c0db67c38a0121))))) (_V 12 0x10c23903a63cffb80ea81944c03a9ddd70a243d41103841e7fdc0e641b32803971c5ef30e5457f0e03911605800e3c0db67c38a0121))) (_E Jq0 (-3) (_E (_v 14) 0 Jq28 (_V 10 0x1944c03aa1381c00ea3775c2890f50440e103d41103970220e90e4c57f0e03921605800e3c0db67c38a0121)) (_V 12 0x18623003a92184720e9c1944c03a2ddd70a244308e43860f50440e116a5ef43974ea59e0e5457f0e03910543470e3c0db67c38a0121))))))))))))))))))))) (_V 3 0x22501240119)) (_J 21 Jq1t Jq1j))))) (_E Jq4 0 (_J 21 Jq1u (_V 12 0x57f0e03a31944c00e880ddd703890afe1c0e14f504403840c90bd0e5809e9e039557f0e00e441bc40c39030d1280e3c36d9f038a0421)) (_E Jq0 (-1) (_E (_v 13) (-1) (_J 29 (_V 12 0x2648aa03a512f3900e880a66143892df0cc0e12f1db2039d4c91540e694bd03c39341f4a80e4449d5843904210800e3c29237438a0321) (_J 29 Jq1h (_J 29 (_V 6 0x20250c07041d101a10130110) (_J 29 (_V 6 0x8250c07041d041a10130110) (_J 29 (_Z 29 35) (_J 29 (_V 8 0x182510070405081d0c1a10130110040f) (_J 29 (_Z 29 36) (_E (_v 10) 0 (_J 30 (_V 12 0x2648aa03a512f3900e880a66143892df0cc0e12f1db2039e4c91540e754bd03c39341f4a80e4449d5843904210800e3c29237438a0321) (_J 30 Jq1A (_J 30 (_V 6 0xc260e25011e071d07130110) (_J 30 (_V 6 0xc260825011e041d07130110) (_J 30 (_Z 30 35) (_J 30 (_V 8 0x502640250405081e201d011624130510) (_J 30 (_Z 30 36) (_J 30 JqW JqW)))))))) (_J 30 JqI (_J 30 Jq1A (_J 30 JqG (_J 30 (_V 4 0x4260407011e0313) (_J 30 (_Z 30 35) (_J 30 JqA (_J 30 (_Z 30 36) (_J 30 (_E (_v 14) 1 (_J 21 Jqf (_V 11 0x182eac0e9d0c23903a6ddd70a24220e903841e7fdc0e781b32803831c5ef30e5457f0e03911605800e3c0db67c38a0121)) (_E Jq5 1 (_E (_v 13) (-2) (_E (_v 6) 2 Jq2j (_E (_v 9) 1 Jq26 (_J 31 Jq27 (_J 31 (_J 21 (_Z 21 42) (_E (_v 9) 2 Jq2x (_V 12 0x1135503a610c5f00eb3775c2890f50440e101944c039e0458830e5810c11c39515fc380e48128dd038f0862f80e2c0db67c38a0121))) (_V 10 0x1944c03a7ddd70a243d411038403d4110e580883a4393010c5f0e401ad4f038f15fc380e7c0db67c38a0121))))) (_J 21 Jqn (_V 12 0x1944c03a74308e40e98f3fee03a9ddd70a24220e9038406cca00e0c79ff703991c5ef30e5457f0e03911605800e3c0db67c38a0121))) (_E Jq0 (-3) (_E (_v 6) 2 (_V 5 0x128082a052903070513) (_J 21 (_Z 21 42) (_E (_v 9) 1 Jq26 (_V 12 0x4164a03a80979c80e983289803abddd70a241944c039e0f50440e0c10c11c39515fc380e4858160038f0651300e2c0db67c38a0121)))) (_J 21 Jqn (_V 11 0x651300e9d0c23903a61e7fdc0ea7775c2890883a40e101b32803831c5ef30e5457f0e03911605800e3c0db67c38a0121))))) (_J 21 Jqf (_E Jq4 6 (_V 12 0x3cffb83a76188c00e981944c03a2ddd70a247d4ccc387079ff70e143d4110384057f0e0e5457f0e03911da5770e3c0db67c38a0121) (_E Jq5 1 (_E (_v 14) 0 (_V 12 0x1688d03a737c47c0e9934dd603a9ddd70a244844203850f50440e10a7111039e0ff01f0e5457f0e03912816880e3c0db67c38a0121) (_E (_v 13) (-2) (_E (_v 6) 2 Jq2k (_E (_v 9) 1 Jq2z (_J 31 Jq2B (_J 31 (_E (_v 9) 2 (_V 3 0x22d010c011f) (_E (_v 10) 2 (_E (_v 11) 0 (_V 13 0x6e1b800ebcb02c003ad0651300ea7775c2890f50440e0c1605803960220e90e4c57f0e0392021fc00e40dc370038e1605800e2c0db67c38a0121) (_E (_v 13) (-5) (_V 13 0x38ad600ec192e1803aeddd70a240651303850328980e78715ac039d0f50440e0c1799cc3961ce34d0e4c57f0e03920545830e400db67c38a0121) (_V 15 0x4ade680ec1c787a03af5458300eb7775c28901944c0e140ca26039e0f50440e0c95bcd039924e2970e5457f0e03921799cc0e3ce3c3d038d2a2c180e2c0db67c38a0121))) (_J 32 JqD (_J 32 (_E (_v 9) 4 (_V 3 0x22f010c0120) (_V 13 0xa1b800ebf775c28901944c0e143d41103840328980e780fa1203968c9d0a4c57f0e0392cfba0a401fe2b038f050dc00e2c0db67c38a0121)) (_V 10 0x1944c03a9ddd70a2410c5f03870f50440e101381c03960220e90e4c0a0f0038f15fc380e800db67c38a0121))))) (_V 10 0x1944c03a9ddd70a243d411038403d4110e580883a4393010c5f0e401ad4f038f15fc380e7c0db67c38a0121))))) (_V 12 0x10c23903a63cffb80ea81944c03a9ddd70a24220e9038406cca00e0c79ff703991c5ef30e5457f0e03911605800e3c0db67c38a0121))) (_E Jq0 (-3) (_E (_v 14) 0 Jq28 (_E (_v 13) (-2) (_J 31 (_E (_v 9) 1 (_V 7 0x126042c022b0107011d0113020c) Jq2B) (_J 31 (_E (_v 9) 2 Jq2x (_V 13 0xca260a9825e7203ac12b79a0ea3775c28901944c0e140ca26039e0f50440e0e327429315fc380e485e673038f04bce40e2c0db67c38a0121)) (_V 10 0x1944c03aaddd70a243d411038403d4110e580883a4393010c5f0e401ad4f038f15fc380e7c0db67c38a0121))) (_V 12 0x10c23903a63cffb80eac1944c03aaddd70a24220e9038406cca00e0c79ff703991c5ef30e5457f0e03911605800e3c0db67c38a0121))) (_V 12 0x10c23903a61b57440ea7775c28901944c0e14285fc03840328980e7814e1503831acaa70e5457f0e03911799cc0e3c0db67c38a0121))))))))))))))))))))) (_V 3 0x22501240119)) (_J 21 Jq1u (_J 23 (_E (_v 1) 0 (_V 12 0x16a5ef43a56188c00e908611c83a30651300e8b775c28910c2390e183d41103844ea59e0e5457f0e03910543470e3c0db67c38a0121) (_E (_v 3) 0 (_V 5 0x226012501050113010f) (_E (_v 6) 0 (_V 12 0x57f0e03a71605800e981944c03a2ddd70a242c0b003860f50440e0c087f0039702c0b00e5823875c39515fc380e440db67c38a0121) (_V 11 0x1107480e9c6188c03a40651300e8b775c2890f50440e0c0ea1503961641470e5457f0e03910764300e3c0db67c38a0121)))) (_J 23 (_V 11 0x1862300e901944c03a2ddd70a243d41103831107480e5c0ea1503961641470e5457f0e03910764300e3c0db67c38a0121) Jq1j))))))) 34 ⟨⟨⟨⟨⟨f3.1,⟨f3.2,f4.1⟩⟩,⟨f4.2,⟨f5,f6.1⟩⟩⟩,⟨⟨f6.2,⟨f7,f8⟩⟩,⟨f9,⟨f10,f11.1⟩⟩⟩⟩,⟨⟨⟨f11.2,⟨f12.1,f12.2⟩⟩,⟨f13,⟨f14,f15⟩⟩⟩,⟨⟨f16,⟨f19.1,f19.2⟩⟩,⟨⟨f20,f22⟩,⟨f30,f31⟩⟩⟩⟩⟩,⟨⟨⟨⟨f33.1,⟨f33.2,f35⟩⟩,⟨f36,⟨f45,f48⟩⟩⟩,⟨⟨f104,⟨f108,bad⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uBYX {j:ℕ} (lev:j=0):
 FnA ⟨319600,1443200,0,139497,-1440824,1440824,414000⟩ ulU 2 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have cap:=s.kind
 interval_cases k
 ·have v:=uDJK s div info lev
  norm_num [ulU,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=uDJL s div info lev
  norm_num [ulU,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=uDJM s div info lev
  by_cases ap:(1:ℤ) <= a<;>norm_num [ulU,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢<;>linarith only[v]
 ·have v:=uDJN s div info lev
  norm_num [ulU,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=uDJO s div info lev
  norm_num [ulU,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
end ProximityPrize.SubmissionBinaryLower.ufn.J60
end ProofsBetaTapeFirst70
