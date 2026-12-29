import ProximityPrize.SubmissionBinaryLower.BetaReceiptFourPlain76
import ProximityPrize.SubmissionBinaryLower.JPaint65
set_option Elab.async false
set_option linter.all false
private def _x0 (a s d:Nat):Nat:=Nat.xor a (Nat.shiftLeft d s)
private def _x2 (a s1 d1 s2 d2:Nat):Nat:=Nat.xor (Nat.xor a (Nat.shiftLeft d1 s1)) (Nat.shiftLeft d2 s2)
private def _xL (a k s d:Nat):Nat:=Nat.xor (Nat.shiftLeft a k) (Nat.shiftLeft d s)
private def _h0:=0xb56304144d7005403dc700500d539514013d4f90610df25d140190c14512df0cc141c00161a410816ac6050c4d5251d80
private def _h1:=0x344ca10236e73a260172829d402c9f304611f6151540385b2d50cfb35454015ea9db6046c41867ede52868245d40
private def _h2:=0xd8f2101b5210a500ba7881413e0a3c510822b6540e9c614108568c06b108250dc1276f5ba5007b0ed940
private def _h3:=0x1a26501421b739d10704699e388dc43ec2a2860070b65a184e2e2615030235bfd83d8108494dff58b4cb0fc8610575480580
private def _h4:=0x116ee0142124d1360707b7eeb018429d71706004b243c18410bb241601e45cffd83901085586e018b2b949d4611d1c2ad40
private def _h5:=0x4d7b014151568f060850de5144b9f4d8514568df518010a52cc60ca0466877c3c60d4df661433a6fb1860040d7c4d80
private def _h6:=0x9af610230b05f50632dc8144173e9b5193245514350084c8fd947a6fb340477d3054471fcbf508b563100
private def _h7:=0xb2438c5047310eb18420106286050448301861f254e0602530f814313f439c60865dfc3181528974504804a42cae0500b2438c181a512e8510e621d618283b979500f92a70180
private def _h8:=0x7bf8304678099406a8e040469c531444a61f4188dff501d184740440a216574084651a1401a308e5076a58d00
private def _h9:=0x222be4515d3b490320890650656d69044a61f4008595d021115f2507d4111041000cef739411ffa6651074ed214035ba2450622be4140
private def _ha:=0x78285450461d0fd18313b20c50186822d402bd5235132da53140762c4850c5441334950508a40749452764185048cc54a980
private def _hb:=0x2089060607063a31444a61f05008595c144f50440510404010a80fc600e5863540102c17c606cf42c140
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
def ulU4Geo76 : Rate:=⟨6251243,2944490,3936928,1003588,136791,283376,304671⟩
open BCertFP76 BCertFP76.BTree
private def bc0:=L 0x1000400
private def bc1:=L 0x4191000800
private def bc2:=L 0x10284192001000
private def bc3:=L 0x41a4038400
private def bc4:=L 0x140580008043024c0a2011850431002c00
private def bc5:=L 0x10284162001000
private def bc6:=L 0x10284152001000
private def bc7:=L 0x100c400
private def bc8:=L 0x1004400
private def bc9:=L 0x4241000800
private def bc10:=L 0x41e1004800
private def bc11:=L 0x41d1000800
private def bc12:=L 0x41b1000800
private def bc13:=L 0x41a4040400
private def bc14:=L 0x41a1000800
private def bc15:=L 0x4151000800
private def bc16:=L 0x4141000800
private theorem uDJP76 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3 <= l/\l <= 4) :
 0  <=  288026*((8*a+20*ρ-8*τ))+1732940*(H)-37148*(a)-31736*(y)-1695782*(τ)+2132230*((ucQ76 4 τ))+136791*(i)+304671*(m)-1003588*((a%2))+6251243:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol⟩:=s.z rfl
 have f:=s.fl lev.2
 have az:=f.az (by lia)
 have sz:=f.sz (by lia)
 have rz:=f.rz (by lia)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;lia
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have f4 : 0 <= (a%2) /\ 0 <= 1-(a%2) := by lia
 have f5 : 0 <= a-(a%2) := by clear * - ha;lia
 have f6 : 0 <= 2*t-a-H-y /\ 0 <= -(2*t-a-H-y) := by clear * - tt0;lia
 have f7 : 0 <= a := by clear * - ha;lia
 have f9 : 0 <= i := by clear * - hn;lia
 have f10 : 0 <= m := by clear * - mn;lia
 have f11 : 0 <= τ-2*(τ/2) /\ 0 <= -(τ-2*(τ/2)) := by clear * - dv;lia
 have f12 : 0 <= (ρ)-2*(ρ/2) /\ 0 <= 1-(ρ)+2*(ρ/2) := by lia
 have f13 : 0 <= H+1 := by clear * - mh;lia
 have f14 : 0 <= (8*a+20*ρ-8*τ)+12 := by clear * - d;lia
 have f15 : 0 <= (ucQ76 4 τ) := by unfold ucQ76 ucQ;split_ifs <;> lia
 have f16 : 0 <= (ucQ76 4 τ)-τ+4 := by unfold ucQ76 ucQ;split_ifs <;> lia
 have f17 : 0 <= 7-τ \/ 0 <= τ-9 \/ 0 <= (ucQ76 4 τ)-τ := by unfold ucQ76 ucQ;split_ifs <;> lia
 have f18 : 0 <= y /\ 0 <= 1-y := by clear * - hy;split_ifs at hy <;> lia
 have f19 : 0 <= -τ /\ 0 <= -y \/ 0 <= τ-1 /\ 0 <= y-1 := by clear * - hy;split_ifs at hy <;> lia
 have f20 : 0 <= -τ \/ 0 <= (8*a+20*ρ-8*τ)+4*H-4*a+16 \/ 0 <= (8*a+20*ρ-8*τ)-a-16*τ-3*H+13 \/ 0 <= (8*a+20*ρ-8*τ)-3*a-32*τ+20 := by clear * - hp;lia
 have f21 : 0 <= τ-1 \/ 0 <= (8*a+20*ρ-8*τ)-a+13 := by clear * - pol;lia
 have f24 : 0 <= τ-4*(τ/4) /\ 0 <= -(τ-4*(τ/4)) := by clear * - dv;lia
 have f25 : 0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) /\ 0 <= -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * - az;lia
 have f26 : 0 <= t-2*(t/2) /\ 0 <= -(t-2*(t/2)) := by clear * - sz;lia
 have f27 : 0 <= (a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4) /\ 0 <= -((a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)) := by clear * - hrz;lia
 have f112 : 0 <= τ := by exact s.ht
 have hq:τ%8=0/\ucQ76 4 τ=τ\/4<=τ/\ucQ76 4 τ=τ-4\/τ<4/\ucQ76 4 τ=0:=by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs<;>lia
 by_contra! bad64
 have bad : 0 <= -1-(288026*((8*a+20*ρ-8*τ))+1732940*(H)-37148*(a)-31736*(y)-1695782*(τ)+2132230*((ucQ76 4 τ))+136791*(i)+304671*(m)-1003588*((a%2))+6251243) := by clear * - bad64;lia
 refine checkBTree_sound (xs:=[a,H,ρ,τ,y,t,φ,i,m,(a%2),(a/2),(ρ/2),(τ/2),(τ/4),(τ/8),(t/2),(ucQ76 4 τ),((a+y+ρ-2*τ)/2),((a+y+ρ-2*τ+t)/2),((a+y+ρ-2*τ+t)/4),((t+(a+y+ρ-2*τ+t)/2)/4),(if (1:ℤ) <= a then (1:ℤ) else 0)])
  (ds:=[[[R [(0,-7),(4,1)]],[R [(0,9),(4,-1)]],[R [(4,1),(17,-1)]]],[[R [(4,1)],R [(5,1)]],[R [(0,1),(4,-1)],R [(0,1),(5,-1)]]],[[R [(4,1)]],[R [(0,-16),(1,-4),(2,-4),(3,-20),(4,8)]],[R [(0,-13),(1,-7),(2,3),(3,-20),(4,24)]],[R [(0,-20),(1,-5),(3,-20),(4,40)]]],[[R [(0,1),(4,-1)]],[R [(0,-13),(1,-7),(3,-20),(4,8)]]],[[R [(4,-1),(15,8)],R [(4,1),(15,-8)],R [(4,1),(17,-1)],R [(4,-1),(17,1)]],[R [(0,4),(4,-1)],R [(0,-4),(4,1),(17,-1)],R [(0,4),(4,-1),(17,1)]],[R [(0,-3),(4,1)],R [(17,-1)],R [(17,1)]]]]) ?_ (D' 1 [D' 4 [D' 3 [L 0x1010400,L 0x14c1cc26a8e040469c531444a61f4008595d033d3fe402df119011000a3c4c219e0265091946900],L 0x1008400,D' 3 [bc7,L 0x14c1cc269c5305104a61f1408595c40fd3fe1002df1185050001efe04019cb6454181d1115044651a140]],S 13 0 (L 0x40b1000800) (S 14 0 (L 0x102840b2001000) (S 12 0 (S 20 (-2) (D' 0 [L 0x404b30020002c11e0041810d604040102000,D' 2 [bc0,L 0x802c4012011d004c00d004020104400,L 0x380c10100b847701054435c100e0402c100c00,L 0x280c5000c8475013c0364100a04064100c00],L 0x5ab18149341709500402fe0180c282b050125b3d0184cc8d545016f5bd142b5630404a872ec1812c1032cfc1045ab18050118ad9fd80]) (S 2 2 (S 1 0 (L 0x201500030148061020404040020001000c00) (S 16 0 (L 0x202840810104061001000) (S 18 (-3) (S 4 4 (L 0x1411c40e1411b001281008040) (S 13 2 bc16 (S 14 1 (L 0x10284142001000) (D' 0 [L 0x41f4000400,D' 2 [bc0,L 0x919c91463982865070cd891422a419a5106f92e940c860a40448ce494136c0e65009482c9416016467241476233e050062329d40,L 0x7020c00d031c031a113803a000400,L 0x1409f0314031e1128031e100400],L _h0])))) (S 20 (-1) (L 0x100840110748002001000) (S 3 0 (D' 2 [L 0x4164020400,S 6 3 (S 16 1 (L 0x801200e40110022011c504010044040) bc9) (L 0x14080346049b40e41809fd500500602b95456f92e8500c860a141134e0f4604d0a610016c43c8604604c516f8b5009a707a180),L 0x502f82500762861427c0a66e60291b6a540783fbb761046e558d807f52bb50d145775403610a57604f443140be086219ea62540,L _h1]) (L 0x19c61b41869d8c738605ac6d56180581ace8601a74ca5406b1b9186106f92e8180c860a0504ce30da1825be1980605804a19c61b407004900f3f1c0)))))) (D' 4 [D' 2 [L 0x416401c400,L 0x7bf810139f81f5006a8e01401b3084144a61f1408595c40cf50441424018a8fec1412d887950bf858100,L 0x7bf8101433998500fbaa0140f4ff8400adf28d4412987c50216571043d41105050064515dd510911c100,L 0x173e8101edf3c850261e201403278c8501302da54437c97450064305144b7c330507006f14427510911c100],D' 2 [bc0,L 0x173e81024fea80500ca86454537c974500643051431a14c402d8879141c0184d383d18113681c860486e9d00,L 0x7bf81023eea80503d3fe1002b7ca35104a61f1408595c410f5044141401914577541433998504911c100,L 0x173e8102987880500c9e321404c0b69510df25d140190c14512df0cc141c01bc5109d41edf3c8504911c100],L 0x4164014400]))) (S 18 (-3) (S 4 4 (L 0x40a1010406100c8002000800) (S 13 2 (L 0x4101000800) (S 14 1 (L 0x10284102001000) (D' 0 [L 0x41b4000400,S 13 4 (L 0x4131000800) (S 14 2 (L 0x10284132001000) (S 12 1 (D' 2 [bc7,L 0x62e8a21809af60404a2ad1e1822e094c500a406a51835cfa6c500a6fb3143d1096c50184ef91411412d8ba2881805203528601e2d0a540,L 0x7020c00d031c04e00e8021a100400,L 0x1409f031404a00c78421e100400]) (S 18 (-10) (S 3 4 (D' 2 [L 0x1014400,L 0x5273345160890614186b794144a61f1408595c40cbec43140d90044050005083545329399a140107341060069c53140,L 0x30083019406c03060408000400,L 0x50594081e10e800f000400]) (SLin [(1,1),(3,1),(4,-2),(5,1)] (-21) (S 4 13 (L 0x40610344001000800) (S 14 3 (L 0x4241001000) (S 12 2 (D' 2 [L 0x1008400,L 0x204fe21405cfa0404619b1218251b02c501ed52514337c97450064305143b37d0c5011189101c044813f88180f6a928500eb9f6540,L 0xc008015406c03b00210100400,L 0xf018504e1410c400]) (SLin [(1,1),(3,1),(4,-2),(5,1)] (-26) (S 4 16 (L 0x407c0185052141008040) (S 13 8 (L 0x41e1000800) (D' 2 [bc8,L 0x7bf8304822419428dce440c4d325004a61f4008595d001b30840bd41110210515d05d00269924011946900,L 0x9e5bed9802449d070700dbd9e6d8024fe483b711627abbd8027c9da760c600ab458010be76337044c49393b278508751bb9580,L 0xf018505214108400]))) (L 0x3ae6a450441120c181ebe374034e2981411614d1060894c3e14010b2b850d9f14114012bd1c5060122c29a20600dc1b9140))))) (L 0x1627591411044830605d421d00d38a6051094c3e14010b2b8502be691027a822050a00e1d8281060152f69140))) (S 1 0 (L 0xac85cd1814bab320600ae75ad18120890606048f41dd401a714c06112987c14021657050fd41101421012c4bab3201c15642e68600a708fb180) (S 6 0 (L 0x408101040d1000800) (S 16 0 (L 0x4271000800) (L 0x6a4bba181731b3450853dc8a181208906060470e44d40d27d4c504b5b3f41824a61f05008595c141d4977450bd4110141101316b67e8180e63668508d49774180))))))),L (_x0 _h0 74 0x3)])))) (L 0x60297218218e34e8604c421381807e77c85004d953d402e46450605a6263b182822b64500e9c611431acc7706087044d3131d8600c052e4180))))]) [R [(0,6251244),(1,2267060),(2,1732940),(3,5760520),(4,-3999990),(5,-31736),(8,136791),(9,304671),(10,-1003588),(17,2132230)],R [(10,-1)],R [(0,-1),(10,1)],R [(1,-1),(10,1)],R [(1,1),(2,1),(5,1),(6,-2)],R [(1,-1),(2,-1),(5,-1),(6,2)],R [(1,-1)],R [(8,-1)],R [(9,-1)],R [(4,-1),(13,2)],R [(4,1),(13,-2)],R [(3,-1),(12,2)],R [(0,-1),(3,1),(12,-2)],R [(0,-1),(2,-1)],R [(0,-12),(1,-8),(3,-20),(4,8)],R [(17,-1)],R [(0,-4),(4,1),(17,-1)],R [(5,-1)],R [(0,-1),(5,1)],R [(4,-1),(14,4)],R [(4,1),(14,-4)],R [(1,-1),(3,-1),(4,2),(5,-1),(18,2)],R [(1,1),(3,1),(4,-2),(5,1),(18,-2)],R [(6,-1),(16,2)],R [(6,1),(16,-2)],R [(1,-1),(3,-1),(4,2),(5,-1),(6,-1),(20,4)],R [(1,1),(3,1),(4,-2),(5,1),(6,1),(20,-4)],R [(4,-1)]] ?_ (by decide +kernel)
 . intro _ hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
   rcases hmem with rfl | rfl | rfl | rfl | rfl
   . rcases f17 with h|h|h
     . exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     . exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     . exact ⟨_,.tail _ (.tail _ (.head _)),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
   . rcases f19 with ⟨h0,h1⟩|⟨h0,h1⟩
     . exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h0]),V (by simp only [termsVal,evalAt];linarith only [h1]),trivial⟩
     . exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h0]),V (by simp only [termsVal,evalAt];linarith only [h1]),trivial⟩
   . rcases f20 with h|h|h|h
     . exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     . exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     . exact ⟨_,.tail _ (.tail _ (.head _)),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     . exact ⟨_,.tail _ (.tail _ (.tail _ (.head _))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
   . rcases f21 with h|h
     . exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     . exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
   . rcases hq with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩
     . exact ⟨_,.head _,V (by simp only [termsVal,evalAt];omega),V (by simp only [termsVal,evalAt];omega),V (by simp only [termsVal,evalAt];omega),V (by simp only [termsVal,evalAt];omega),trivial⟩
     . exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];omega),V (by simp only [termsVal,evalAt];omega),V (by simp only [termsVal,evalAt];omega),trivial⟩
     . exact ⟨_,.tail _ (.tail _ (.head _)),V (by simp only [termsVal,evalAt];omega),V (by simp only [termsVal,evalAt];omega),V (by simp only [termsVal,evalAt];omega),trivial⟩
 . (refine ⟨V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,trivial⟩ <;> simp only [termsVal,evalAt])
   . linarith only [bad]
   . linarith only [f4.1]
   . linarith only [f4.2]
   . linarith only [f5]
   . linarith only [f6.1]
   . linarith only [f6.2]
   . linarith only [f7]
   . linarith only [f9]
   . linarith only [f10]
   . linarith only [f11.1]
   . linarith only [f11.2]
   . linarith only [f12.1]
   . linarith only [f12.2]
   . linarith only [f13]
   . linarith only [f14]
   . linarith only [f15]
   . linarith only [f16]
   . linarith only [f18.1]
   . linarith only [f18.2]
   . linarith only [f24.1]
   . linarith only [f24.2]
   . linarith only [f25.1]
   . linarith only [f25.2]
   . linarith only [f26.1]
   . linarith only [f26.2]
   . linarith only [f27.1]
   . linarith only [f27.2]
   . linarith only [f112]
private theorem uDJQ76 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3 <= l/\l <= 4) :
 0  <=  288026*((8*a+20*ρ-8*τ))+1732940*(H)-37148*(a)-31736*(y)-1695782*(τ)+2132230*((ucQ76 4 τ))+136791*(i)+304671*(m)-1003588*((a%2))+2944490:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 have pay:=s.one rfl
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl
 have f:=s.fl lev.2
 have az:=f.az (by lia)
 have sz:=f.sz (by lia)
 have rz:=f.rz (by lia)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;lia
 have hit (h₀:τ=4) (h₁:a=3) (h₂:ρ=0) (h₃:H=4):1 <= m:=s.hit rfl h₀ h₁ h₂ h₃ lev.1 lev.2
 have hard (h₀:8 <= τ) (h₁:8*a+20*ρ-8*τ= -8) (h₂:t+((a+y+ρ-2*τ+t)/2)<0):
    (t+((a+y+ρ-2*τ+t)/2))%4=0:=
  (s.hard lev.2 h₀ (.inl ⟨rfl,h₁⟩)).odd lev.1 h₂
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have f3 : 0 <= (a%2)-a+2*(a/2) /\ 0 <= -((a%2)-a+2*(a/2)) := by lia
 have f4 : 0 <= (a%2) /\ 0 <= 1-(a%2) := by lia
 have f5 : 0 <= a-(a%2) := by clear * - ha;lia
 have f6 : 0 <= 2*t-a-H-y /\ 0 <= -(2*t-a-H-y) := by clear * - tt0;lia
 have f7 : 0 <= a := by clear * - ha;lia
 have f8 : 0 <= τ := by clear * - ht;lia
 have f9 : 0 <= i := by clear * - hn;lia
 have f10 : 0 <= m := by clear * - mn;lia
 have f11 : 0 <= τ-2*(τ/2) /\ 0 <= -(τ-2*(τ/2)) := by clear * - dv;lia
 have f12 : 0 <= (ρ)-2*(ρ/2) /\ 0 <= 1-(ρ)+2*(ρ/2) := by lia
 have f13 : 0 <= H+1 := by clear * - mh;lia
 have f14 : 0 <= (8*a+20*ρ-8*τ)+8 := by clear * - d;lia
 have f15 : 0 <= (ucQ76 4 τ) := by unfold ucQ76 ucQ;split_ifs <;> lia
 have f16 : 0 <= (ucQ76 4 τ)-τ+4 := by unfold ucQ76 ucQ;split_ifs <;> lia
 have f17 : 0 <= 7-τ \/ 0 <= τ-9 \/ 0 <= (ucQ76 4 τ)-τ := by unfold ucQ76 ucQ;split_ifs <;> lia
 have f18 : 0 <= y /\ 0 <= 1-y := by clear * - hy;split_ifs at hy <;> lia
 have f19 : 0 <= -τ /\ 0 <= -y \/ 0 <= τ-1 /\ 0 <= y-1 := by clear * - hy;split_ifs at hy <;> lia
 have f20 : 0 <= -τ \/ 0 <= (8*a+20*ρ-8*τ)+4*H-4*a+12 \/ 0 <= (8*a+20*ρ-8*τ)-a-16*τ-3*H+11 \/ 0 <= (8*a+20*ρ-8*τ)-3*a-32*τ+15 := by clear * - hp;lia
 have f21 : 0 <= τ-1 \/ 0 <= (8*a+20*ρ-8*τ)-a+11 := by clear * - pol;lia
 have f24 : 0 <= 1-a \/ 0 <= -H \/ 0 <= 3-τ \/ 0 <= i-1 := by clear * - pay;lia
 have f25 : 0 <= (8*a+20*ρ-8*τ)+7 \/ 0 <= H-a-1 /\ 0 <= τ-1 := by clear * - d pos;lia
 have f30 : 0 <= τ-4*(τ/4) /\ 0 <= -(τ-4*(τ/4)) := by clear * - dv;lia
 have f31 : 0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) /\ 0 <= -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * - az;lia
 have f32 : 0 <= t-2*(t/2) /\ 0 <= -(t-2*(t/2)) := by clear * - sz;lia
 have f33 : 0 <= (a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4) /\ 0 <= -((a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)) := by clear * - hrz;lia
 have f34 : 0 <= 2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t /\ 0 <= -(2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t) := by clear * - hrz;lia
 have f35 : 0 <= (8*a+20*ρ-8*τ)+7 \/ 0 <= 7-τ \/ 0 <= t+((a+y+ρ-2*τ+t)/2) \/ 0 <= t+((a+y+ρ-2*τ+t)/2)-4*((t+(a+y+ρ-2*τ+t)/2)/4) /\ 0 <= 4*((t+(a+y+ρ-2*τ+t)/2)/4)-t-((a+y+ρ-2*τ+t)/2) := by clear * - hard d;lia
 have f36 : 0 <= τ-(5) \/ 0 <= (3)-τ \/ 0 <= a-(4) \/ 0 <= (2)-a \/ 0 <= ρ-(1) \/ 0 <= (-1)-ρ \/ 0 <= H-(5) \/ 0 <= (3)-H \/ 0 <= m-1 := by clear * - hit;lia
 have f112 : 0 <= τ := by exact s.ht
 have hq:τ%8=0/\ucQ76 4 τ=τ\/4<=τ/\ucQ76 4 τ=τ-4\/τ<4/\ucQ76 4 τ=0:=by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs<;>lia
 by_contra! bad64
 have bad : 0 <= -1-(288026*((8*a+20*ρ-8*τ))+1732940*(H)-37148*(a)-31736*(y)-1695782*(τ)+2132230*((ucQ76 4 τ))+136791*(i)+304671*(m)-1003588*((a%2))+2944490) := by clear * - bad64;lia
 refine checkBTree_sound (xs:=[a,H,ρ,τ,y,t,φ,i,m,(a%2),(a/2),(ρ/2),(τ/2),(τ/4),(τ/8),(t/2),(ucQ76 4 τ),((a+y+ρ-2*τ)/2),((a+y+ρ-2*τ+t)/2),((a+y+ρ-2*τ+t)/4),((t+(a+y+ρ-2*τ+t)/2)/4),(if (1:ℤ) <= a then (1:ℤ) else 0)])
  (ds:=[[[R [(0,-7),(4,1)]],[R [(0,9),(4,-1)]],[R [(4,1),(17,-1)]]],[[R [(4,1)],R [(5,1)]],[R [(0,1),(4,-1)],R [(0,1),(5,-1)]]],[[R [(4,1)]],[R [(0,-12),(1,-4),(2,-4),(3,-20),(4,8)]],[R [(0,-11),(1,-7),(2,3),(3,-20),(4,24)]],[R [(0,-15),(1,-5),(3,-20),(4,40)]]],[[R [(0,1),(4,-1)]],[R [(0,-11),(1,-7),(3,-20),(4,8)]]],[[R [(0,-1),(1,1)]],[R [(2,1)]],[R [(0,-3),(4,1)]],[R [(0,1),(8,-1)]]],[[R [(0,-7),(1,-8),(3,-20),(4,8)]],[R [(0,1),(1,1),(2,-1)],R [(0,1),(4,-1)]]],[[R [(0,-7),(1,-8),(3,-20),(4,8)]],[R [(0,-7),(4,1)]],[R [(6,-1),(19,-1)]],[R [(6,-1),(19,-1),(21,4)],R [(6,1),(19,1),(21,-4)]]],[[R [(0,5),(4,-1)]],[R [(0,-3),(4,1)]],[R [(0,4),(1,-1)]],[R [(0,-2),(1,1)]],[R [(0,1),(3,-1)]],[R [(0,1),(3,1)]],[R [(0,5),(2,-1)]],[R [(0,-3),(2,1)]],[R [(0,1),(9,-1)]]],[[R [(4,-1),(15,8)],R [(4,1),(15,-8)],R [(4,1),(17,-1)],R [(4,-1),(17,1)]],[R [(0,4),(4,-1)],R [(0,-4),(4,1),(17,-1)],R [(0,4),(4,-1),(17,1)]],[R [(0,-3),(4,1)],R [(17,-1)],R [(17,1)]]]]) ?_ (D' 1 [S 6 (-1) (L 0x403101c4011020800) (D' 5 [S 3 (-1) (S 12 (-1) (S 19 0 (L 0x10124604380260078004c002c1048040) (S 20 0 (L 0x10044232001000) (S 11 1 (L 0x249d5c0624fc25ee98120ecd546124077054040b4895021cc59941124eae06091c2d70182295fd846007c4037dc3a8609abcdd94392757006014afec2180) (D' 3 [L 0x101c400,S 2 (-1) (SLin [(1,1),(3,1),(4,-2),(5,1)] 2 (L 0x1a11dc0cd020804568104400d000b840) (S 18 1 bc9 (S 12 (-2) (S 16 1 (L 0x802101c400101480210488002001000) (SLin [(1,2),(3,5),(4,-2)] (-1) (L 0x812101c40810004034001000) (D' 8 [S 3 (-4) (S 12 (-3) (L 0x1a1a545053d4f9140f4f4240f7c9750064305414b7c3314330005cfa1087d3084146203c9414780be50c7a7a1140) (S 11 4 (L 0x201080220404045005000) (L 0x3990610169c5305047a7a114212987c502165710523399d504681dcd4140007bf8108100c7b51dcf0001433d3d08500d03b9940))) (L 0x113f8107101f5c50534afd144df25d40190c1502227f0408b7c331433000e6f610d89fc0400cb3e5941517bb650a690a900),L 0x1040400,S 3 (-4) (S 12 (-3) (L 0x4f53e4503d3d0903df25d40190c15052df0cc50cc00173e84011e02f9477d3084146203c941619b125087a7a1140) (S 11 4 (L 0x201080220404035005000) (L 0x1a714c1411e9e845084a61f1408595c4148ce675411a07735050001efe0401cf000147100c7b51e089061423d3d08500d03b9940))) (L 0x113f81094d2bf45137c975006430540889fc1022df0cc50cc0039bd840145eed94c89fc0400cb3e5941619b12506690a900)]))) (L 0x334ba59451a6f54e60455f037181eeddaa508f1be4d401b226b5171c4dd143d0034de8b94067a34251c8bba094219a5d2c600776ed5180)))) (L 0x2089065192987d0021657416f97110136a804044007bf830067809941697e311b5401003fb9c40069c53140)])))) (L 0x4121000800)) (L 0x7a01d698118ca37461116ef45401f4f19513630c7140cf0e040fc007438840099597e98125c40e5008cca58180),L 0x1004401]),D' 5 [S 13 0 (L 0x40e1004800) (S 14 0 (L 0x102840f2001000) (S 20 (-2) (S 4 5 (L 0x14132807161068061e104402501008040) (S 14 1 (L 0x41d1001000) (D' 0 [L 0x41d4000400,S 13 4 bc15 (S 14 2 bc6 (S 3 4 (D' 2 [bc7,S 12 1 (L 0x9908b6180a2b58404aacf5f98349cb52c60d86822d402bd5235111c6de140fa7a1c50c5442c816241e6422d81818ad2cf5024e5a96180) (S 16 0 (L 0x801200f401900920100504010044040) (D' 4 [L 0x2018101c80401410e000,S 4 12 (L 0xe34758511ce4e31418224185138fc1b14212987c502165710271a3ac508f504414340318bb25001c7e0d860071a3ac1802099a05010225e140) (S 13 6 bc11 (L 0x83b784048a46599861def1586013c203d40237bc751128a2e140ba2bcc50c444280c86420e4948b180706183510ef78ac180)),L 0x1018400,SLin [(1,2),(3,5),(4,-2)] (-2) (L 0x1035000) (S 1 1 (L 0x82080014041000800) (S 11 0 (L 0x10084121000800) (S 11 1 (S 18 (-9) (S 13 6 (L 0x140b803540f1000c02a0004040) (L 0x807200880c50104024005000)) (L 0x1337578604e0c07142d5ca9850441120c184165f1f060894c3e14399babc509c5fbf1419032440600ce73e9400b2f8f8180266eaf060042cae142120648505c180e140)) (L 0x35470100f7f03050448314211b9c8512530f907a44b3007d134d412028d51c01418ca344090b2b9012c1c5404fa269940))))])),L 0xe03040497018544438108b0422e100c00,L 0xa031409501bc0428109904232100c00]) (S 20 (-5) (S 13 6 (L 0x80c1009004300440630288008002000) (S 14 3 bc2 (S 12 2 (D' 2 [L 0x101c400,L 0x566ff618064b9840469bd53983287ef2c60cf1be4d401b226b51134d7e14079dd7c50f402397aa42d59bfd818050fde5860157c0dd40,L 0xe03040402e108b0457018544b3810160415c100c00,L 0xa031400321099045501bc0b28103204164100c00]) (S 18 (-13) (S 20 (-7) (S 14 4 (L 0x50452011a807161068061e10440e501020040) (S 3 7 (D' 2 [L 0x102c400,L 0x4c42685007bf810182241850aa90710412987c50216571042b3dbc500480d514340484c42681807c0d445005f211540,L 0x3008301d408c03c60428000400,L 0x5050f020504f2810c400]) (S 12 3 (L 0x4221000800) (SLin [(1,2),(3,5),(4,-2)] (-2) (L 0x1049000) (S 13 10 (L 0x173e8405866c49424f53e45093535101df25d40190c1504171c205005b52b143304cf81a894128557e5026a6a100) (L 0x7bf8304822419421a714c50d35351004a61f4008595d04142f04038355103104d248790110aa625026a6a100)))))) (L 0x59c1a6182f688b850c4a5535181165e342609bd6be1412791b90608cc8d554016f5bd50ace0d3142a872ec50ec02b10724313c8dc81801ed1170601670698180)) (S 1 0 (L 0xb5bdc8181509ada0600b80aa218126a2b726087d9a2918458544d5009ea1d544122f50c6104c422f27c652c509ada01c15adee40600b87a00180) (S 6 0 (L 0x40910184101000800) (S 16 0 (L 0x42d1000800) (L 0x7220b6181707de0508577cad18126a2b726084489ce1812fe4d106096151354027a87550b9105b142122f50c60c4c422790625317f2688180e0fbc0508e4416c180)))))))) (L 0x3f0cf41461847910604aacf5f9821ad315461186822d402bd523509f867a141fe0cfc5010e2261431510af0b890854e7130600fc33d0180)))),L 0x4405214a3ea94d504dc46dc1849969ff5011384dd43880a44047e56311832110261bd10191e2045091014814081e653504fcc01e580]))) (S 3 1 (S 1 0 (L 0x20181004804114102000) (S 11 0 (S 16 0 (L 0x202840910184061005000) (S 18 (-3) (L 0x40510024005001100c40418006000) (L 0x4012000410100840580044012004800))) (S 16 0 (L 0x2028409100840010084072001000) (D' 4 [L 0x100040a2004400,S 18 (-2) (D' 2 [L 0x1416450411013003281008040,S 3 0 (L 0x4065009400200010004040) (S 4 4 (L 0x2000411104100010008011000800) (S 13 2 bc12 (S 14 1 (L 0x102841b2001000) (L 0x4214ee1804d7b040451568f1872e7d36500537d994551df2c5051d0df141a0187b94db1818e86f85068f2510144aa6350d0853b8180)))),L 0x1800c044c079016000200700118100400,L 0x50591411bc0328100400]) (S 11 1 (L 0x4012000410100840580044042000800) (S 12 0 (SLin [(1,2),(3,5),(4,-2)] 4 (S 3 0 (D' 2 [L 0x41a402c400,S 16 1 (L 0x801200f401900320128504010004040) (S 3 (-1) (L 0x40684045400c8011006800) (D' 8 [L 0xf7f030b547010111b9c8512530f90042cae4105b97dd427ba9140480736610413dd489038ca3440ccf013142,S 20 0 (L 0x1008401108c8052011000) (L 0x401980d2044803300ec0220004040),bc13])),L 0x2211581488125c005000800,L 0x1185a118225400f000800]) (L 0x1008411100040d20008011001000)) (S 1 4 (L 0x7bf8304678099406a8e040469c531444a61f4008595d0521a6307cba790110307974f141119468503efee900) (S 6 2 (L 0x409101840e1000800) (S 16 1 (L 0x42b1000800) (S 1 7 (L 0x870f9144115dea504678099406a8e040663d69044a61f4008595d0210e1f250bd41110310384651a1424387c850045cc3940) (D' 2 [bc3,L _h2,L _h3,L _h4])))))) (L 0x4141018800))),L 0x41a4014400,S 20 (-1) (S 13 2 (L 0x5042141308049c0030021410440518100a041501010040) (S 14 1 (L 0x10284182001000) (D' 0 [L 0x4234000400,D' 2 [bc0,L _h5,L 0xe0304049701854452e110e0422c100c00,L 0xa031409501bc0532110a04264100c00],L 0x220290529f66fdd416e236e060c40e0d2580132d3fe610440521413f2b18860d0840130de850448f10218789c26e502202901402070692605f96de5580]))) (D' 7 [S 13 2 bc1 (S 14 1 bc2 (D' 0 [L 0x4244000400,D' 2 [bc0,L (_x0 _h5 76 0x7),L 0x10b4ec1421189dd3c704452d8515c42818cb6616d4d95d4078c0e5160e284215b109561c4802b9984244227460040dbdbd80,L 0x2242ca14223f779a270474ecfc11c4523a4456149a7916580e83d6d360c46c823d8544f61c93ac8b5843d323de60040dbdbd80],D' 8 [D' 2 [L 0x101c400,L 0x1efe0c23fc5140637391044a61f417d411104101c6cc210221657404ab23d041c8cb55091946900,L _h6,L 0x1d0e21026c16c95046328dd18445bbd151b96cff143f008fc5be9471f4f1950549ff5d4417bf091608b563100],L 0x1000402,L 0x4021000402]])),L 0x41a401c400,S 11 1 (L 0x100840d1000800) (S 12 0 (SLin [(1,2),(3,5),(4,-2)] 4 (S 6 2 bc4 (S 11 2 (S 16 1 (L 0x42b1004800) (S 20 0 (S 4 4 (L 0x14108505a14104409c014a040501008040) (D' 2 [bc0,S 13 2 (L 0x4211004800) (L _h7),L 0xc1c100900410100400,L 0x300900420100400])) (L 0x423f0c4605ce2f79183110bf766027b3a981826fd704a61bfec2a5435ae575460ae4ee741828497b34600dc42bcb95950510bf7618572ccb1518424bd9a1c0e717bc8600423f0c41c0))) (D' 2 [L 0x41a4034400,S 3 (-1) (L 0x7bf8040449e962180e0ead85054a7f51444a61f05187ff7b141d50654504404a2165705186a832a180551d3b50049fa07180) (S 16 1 (L 0x42b100c800) (L 0x83f51851117693141fe76e850174521062530f850d07ea31447a822050600a10b2b8510729dc141f50440500918fd54076a64c50041fa8c180)),L 0x10100404202040b401290002004400,L 0x80523000c06801290016000400]))) (S 6 2 (L 0x678099406a8e0404a06abd444a61f4136a58d01237fd4074611d0110034b5ad092165740868c239411194685006d4b1940) (S 11 2 (L 0x38956d0119e026501aa38101cc7e94112987d03da963408762b0d42e3a7f40040a216574104651a1401b52c650071d3f940) (S 6 3 (L 0x678099406a8e0404a4f39d444a61f413b2e6d01115c54078e9fd01100393e8d09216574104651a1411c74fe500765cd940) (D' 2 [bc3,S 1 7 (L 0x3d1e4c5059e0261401aa3805184a61f1433b2e6c508f5044143402a165710417badc509d9736140ba5b1403b706100) (L (_xL _h2 4 6 0x172af400449a01b4a182a7df110bdc6604d4198e4065)),L (_x0 _h3 38 0x5fecff7d623a8d278c3189deb21a5b5c50e7ee9503c10d2c8007),L (_x0 _h4 34 0x502722b1011a6b06f803e907ba72fb01c507a8b7003c0d62d0007)]))))) (L 0x414101c800)),L 0x1a02b9c60478b81f183e1fcda500da7b4818222919666193c203d431c1860c61041152118111108d79efd41387f36860c822a421803c5c0f86008def1d40680ae70600f24c4c180,SLin [(1,2),(3,5),(4,-2)] 4 (L 0x1e6421146b7ccae5044a2e11404f0f8e5044a2e8944df25d40cf32109422df0cc50cc0a643054007990841801528dbd6009d235540) (S 10 0 (L (_x2 _h1 264 0x31a78254003e0842c01 6 0x288d2e963cead1b03cb03b812f634b17491f9e14b877e3b3)) (S 11 1 (L 0x811200880580054061005000) (L 0xe010641855f605412089065084dc325444a61f40dc020d02237fd4074611d0110288595d0038041850122a921403ef230468c23940))),D' 2 [L 0x41a4020400,L 0x47ab61414b97be5011a0d88186ac027b5152e64c1401eb00a460c94421c3e7b51d34ea4d4189c8260603d25ffd40,L 0x88a16a1801d0e20509e8075a1817bc208b61045bbd1186335a19760584b965413c10a1204bd4188a16a060f0972c9417d3c6450a0cc3a540,L 0xffaf84090c6a719813689acc61265a7fd4616b5bfb60637f3254121104d70a7e9805b77e351446fe6498144e137508d641dd40],D' 8 [D' 2 [L 0x41a4030400,L 0x7bf810130ba775006a8e014612987c514f504414440086cc21078595c404a8fec14136c62150bf858100,L 0xb9f410164d664501797f014147ad675106f92e9465be19850d80216f7f451f2182901612e59510d9aa100,L 0xb9f410176f9e450130f1014133d6935106f92e9465be19850d802193c6451f21829016ad135510488e100],D' 2 [bc0,L 0xd8f21022e9e20518822b65452229b05012420b143700854ed6547e9c614064bde8141b5210a5066217500,L 0xb9f41025e5fc05005bdfd14043d9695106f92e9465be19850d80ac860a40594095d4164d664504d9aa100,L 0x5cfa0142619b120602b0929d403e3c4826137c974145593b6b500a174555833012990c1414111179be60c9b40e540],L 0x41a4028400],SLin [(1,2),(3,5),(4,-2)] 4 (S 6 2 (L 0x140580008043024c0a2011850411002c00) (S 16 1 (L 0x4291000800) (S 11 1 (L 0x201040d100840210344024000800) (S 18 (-2) (S 4 4 (L 0x14157000c008504110346040281008040) (S 13 2 (L 0x41f1000800) (D' 2 [bc8,L (_x0 _h7 6 0xa726a775c33d95b0302f7cf955836710b93),L 0x4042020414400080310104400,L 0x301500420104400]))) (S 20 0 (L 0x1008401109c8012001000) (D' 2 [bc3,L 0x13e150618679b3ba460489488140a087fc060489550144173e9b060c9f0a831824c9154060d404aa6fb30508493fcb18413e150607005a4e87580,L 0x80310100404202040b40121001400c400,L 0x80523000c06801210026008400])))))) (S 11 1 (L 0x811200880580054061001000) (S 12 0 (S 1 4 (L _h8) (S 6 2 (L 0x409101840f1000800) (S 16 1 (L 0x42c1000800) (S 1 7 (L (_x2 _h8 143 0xecb9b2891f0208843f121a8d84dc8880ea7e8800000002e7e330064900601 12 0x4211ee2004bd75)) (D' 2 [L 0x41a403c400,L (_xL _h2 4 6 0x172af400449a01b4a182a7df110bc6e131941f2f8d35),L (_x0 _h3 39 0x2ff67fbeb11d4693c618c4ef590d2dae2873f74a812086964001),L (_x0 _h4 35 0x28139158808d35837c01f483dd397d80e283d45b801206b168001)]))))) (L 0x4141020800))),SLin [(1,2),(3,5),(4,-2)] (-2) (L 0x1029000) (S 2 3 (SLin [(1,2),(3,5),(4,-2)] 4 (S 6 2 bc4 (S 16 1 (L 0x42b1000800) (S 11 1 (L 0x201040d1008402103c4024000800) (S 18 (-2) (S 4 4 (L 0x5054c00300940c1011800a002000) (S 13 2 (L 0x4211000800) (D' 2 [bc8,L 0xaa92440502069144322e68506089061462bb2205109655914227509450457c1f141402a16571002aa4905004a61f144810348500af83e142576440500442fcd40,L 0x4042020416400080310104400,L 0x301d00420104400]))) (S 20 0 (L 0x100840110a48012001000) (D' 2 [bc13,L 0x21f2fa146d0898c504a5ecf14011bdf00604a5ee814843e5f450a648aa143a028537d99412e7d365099a0710421f2fa06009b0b6540,L 0x80310100404202040b40129001400c400,L 0x80523000c06801290026008400])))))) (S 11 1 (L 0x811200880580054081001000) (S 12 0 (S 1 4 (L (_x2 _h8 111 0x1e4f00603d22ea8018359e323216d609 10 0x2b5378004aa27)) (S 6 2 (L 0x40910184111000800) (S 16 1 (L 0x42e1000800) (D' 2 [bc13,L 0x512be144aa174404678099406a8e0405654e108a257c40bd41110310288595d014a61f409b7741042895f0500ab69900,L (_x0 _h3 38 0x3b70830f58c14fb69e6e58fa8de5b6deca8fd6ac1c32c91dd5025ce23b0001),L 0x5cfa0142619b1206053d4f9018a593b6b500a1745558330109f80b81476430505077c974142b8871c5149b40e540])))) (L 0x4141028800)))) (D' 8 [D' 2 [bc3,L 0x3dfc0c1156855503547010c1ea088510802d98431d0b2b90194c3e404547f61411e57f7509fc2c100,L (_x2 _h6 210 0xd92de8401c212000149c41f40d 31 0x5652d00a5ae90a03),L 0x9af60142a2ad1e0605a90df058a94b85d5010d1738d835010847b9f0587a6fb305045cfa6c18119f2fff61102c17d40],D' 2 [bc0,L 0x20ede1027136e053046533140f2bfb850c444243e8d051c8def1d414f080f5046993991811b7e286605b37a900,L (_x0 _h6 30 0x1f855fc00a5c55000000000006ea6a6045e6474260a659a531144a7eb07101497ed0403),L 0x9af60142a2ad1e06058e1c18584173e9b06029becc14494b85d5010d1738d835010847b9f058b20af75f60d02c17d40],L 0x41a4030400]))])])))) (S 12 0 bc15 (S 16 0 (L 0xc95c89407076865109e95394013c368508822419413980fe5112987d002165740c7c3ec940f50444104049e953850325722140258ee650783b43140) (L 0x2abfe8505317d714467c372505866c494213c4425137c9750064305408ee3e894117792400b1e4e9433016abfe8140dcf23050662fae140)))))),S 16 0 (L 0x204880110184021001000) (S 12 0 (S 18 (-3) (S 4 4 (L 0x2007100700f8010604010102000) (D' 4 [L 0x40114150a0418002000,L 0x201040d1028400400c800,bc0,S 13 2 (L 0x4141004800) (S 14 1 bc6 (L 0x10f6a614319e5bb8600bdf1b14138efca86065e2cfd41239b80c60e08ad914321ed4c5046b31dc1841c10cb09dc118087b5305011cdc061823a71845059e5bb8180))])) (S 20 (-1) (L 0x100840110708012001000) (S 14 0 (L 0x4191015000) (D' 4 [L 0x1004800101441420008018000400,L 0x201040d10284004010800,L 0x41e4000400,D' 7 [L 0x50c6611861f425466050448301817c7b93516530f8143a18cc25044dc418180b2f82050c80432ac9cbe60d43198418142cae0500b68468180,L 0x41e4004400,L 0x5cfa1014da0725004fea8140d2f4e4177c975051680a95005dc08d43300d3d4f914564305400dc7f9d40,L 0x248fa4c615afc8814037cf6726090448301806f6389516530f81431247d266087a82201832010c8a6b16983923e9306006bf22018042cae0501afc38140,L 0x2207fd146d00fae50841120c1801b00f951494c3e143440ffa50540407a81d050e0038f7a6650c881ff418110b2b85006bf36140,L 0x45bb81411ea8620600aa2fae180d5578f5169d7171451ea8788600f30821432410cedfbac1854b243c501139f83180,L 0x5cfa1014da0725004fea8140d2f4e4028d4a504df25d40190c15052df0cc50cc031b3544190dad9d40,L 0x201500030148071028c01400600010105000,L 0x1f8c1d146c1286e5054684100ff2e2050073665d493f183a50546981007567c050e00394722650c7e307418110b2b850094c3e140]])))) (S 14 1 (L 0x58e60218294ee78506de6e91411866c486046088654223c1e6c608df25d140190c1450ac7301141b7c3305130038b838c500b1cc041804783cd860094ee78180) (D' 0 [L 0x41c4000400,D' 6 [S 13 4 (L 0x4141004800) (S 14 2 bc6 (L 0xa1a1040daa3810058900404822419474a61f4008595d0175dc3014342101f504441040315644450050d081434651a4046a8e0140)),bc0,L 0x3bc8ab149278b46e60649a26c1811307a6161453ae2e18096487850859ad009813ea2a4860191a361434810d824a5798335e1ce0600779156180,S 13 4 (L 0x4141008800) (S 14 2 bc5 (S 21 (-2) (L 0x27586c50c8d0866183cb6f205032c49f94151568f0606c70ebd45b9f4d85014df66142df0c2a5049922a81842810cd0a9ed980468433060d3ac3614232dbc806004eb0d8180) (L 0x243de91482e2152060063ce2e9819a8adc860451b108d8516151346027a875141118d82860365cdd94148bd43061130437002f1a614487bd2181b88548060121ef48180)))],L 0x3dfc0c174d4b40354701008ca34400547f614494c3e4010b2b9041ea0885108031fc2c050cb1cc0540])))]]) [R [(0,2944491),(1,2267060),(2,1732940),(3,5760520),(4,-3999990),(5,-31736),(8,136791),(9,304671),(10,-1003588),(17,2132230)],R [(1,1),(10,-1),(11,-2)],R [(1,-1),(10,1),(11,2)],R [(10,-1)],R [(0,-1),(10,1)],R [(1,-1),(10,1)],R [(1,1),(2,1),(5,1),(6,-2)],R [(1,-1),(2,-1),(5,-1),(6,2)],R [(1,-1)],R [(4,-1)],R [(8,-1)],R [(9,-1)],R [(4,-1),(13,2)],R [(4,1),(13,-2)],R [(3,-1),(12,2)],R [(0,-1),(3,1),(12,-2)],R [(0,-1),(2,-1)],R [(0,-8),(1,-8),(3,-20),(4,8)],R [(17,-1)],R [(0,-4),(4,1),(17,-1)],R [(5,-1)],R [(0,-1),(5,1)],R [(4,-1),(14,4)],R [(4,1),(14,-4)],R [(1,-1),(3,-1),(4,2),(5,-1),(18,2)],R [(1,1),(3,1),(4,-2),(5,1),(18,-2)],R [(6,-1),(16,2)],R [(6,1),(16,-2)],R [(1,-1),(3,-1),(4,2),(5,-1),(6,-1),(20,4)],R [(1,1),(3,1),(4,-2),(5,1),(6,1),(20,-4)],R [(1,1),(3,1),(4,-2),(5,1),(6,1),(19,-2)],R [(1,-1),(3,-1),(4,2),(5,-1),(6,-1),(19,2)],R [(4,-1)]] ?_ (by decide +kernel)
 . intro _ hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
   rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   . rcases f17 with h|h|h
     . exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     . exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     . exact ⟨_,.tail _ (.tail _ (.head _)),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
   . rcases f19 with ⟨h0,h1⟩|⟨h0,h1⟩
     . exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h0]),V (by simp only [termsVal,evalAt];linarith only [h1]),trivial⟩
     . exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h0]),V (by simp only [termsVal,evalAt];linarith only [h1]),trivial⟩
   . rcases f20 with h|h|h|h
     . exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     . exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     . exact ⟨_,.tail _ (.tail _ (.head _)),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     . exact ⟨_,.tail _ (.tail _ (.tail _ (.head _))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
   . rcases f21 with h|h
     . exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     . exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
   . rcases f24 with h|h|h|h
     . exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     . exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     . exact ⟨_,.tail _ (.tail _ (.head _)),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     . exact ⟨_,.tail _ (.tail _ (.tail _ (.head _))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
   . rcases f25 with h|⟨h0,h1⟩
     . exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     . exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h0]),V (by simp only [termsVal,evalAt];linarith only [h1]),trivial⟩
   . rcases f35 with h|h|h|⟨h0,h1⟩
     . exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     . exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     . exact ⟨_,.tail _ (.tail _ (.head _)),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     . exact ⟨_,.tail _ (.tail _ (.tail _ (.head _))),V (by simp only [termsVal,evalAt];linarith only [h0]),V (by simp only [termsVal,evalAt];linarith only [h1]),trivial⟩
   . rcases f36 with h|h|h|h|h|h|h|h|h
     . exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     . exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     . exact ⟨_,.tail _ (.tail _ (.head _)),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     . exact ⟨_,.tail _ (.tail _ (.tail _ (.head _))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     . exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.head _)))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     . exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     . exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     . exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     . exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
   . rcases hq with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩
     . exact ⟨_,.head _,V (by simp only [termsVal,evalAt];omega),V (by simp only [termsVal,evalAt];omega),V (by simp only [termsVal,evalAt];omega),V (by simp only [termsVal,evalAt];omega),trivial⟩
     . exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];omega),V (by simp only [termsVal,evalAt];omega),V (by simp only [termsVal,evalAt];omega),trivial⟩
     . exact ⟨_,.tail _ (.tail _ (.head _)),V (by simp only [termsVal,evalAt];omega),V (by simp only [termsVal,evalAt];omega),V (by simp only [termsVal,evalAt];omega),trivial⟩
 . (refine ⟨V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,trivial⟩ <;> simp only [termsVal,evalAt])
   . linarith only [bad]
   . linarith only [f3.1]
   . linarith only [f3.2]
   . linarith only [f4.1]
   . linarith only [f4.2]
   . linarith only [f5]
   . linarith only [f6.1]
   . linarith only [f6.2]
   . linarith only [f7]
   . linarith only [f8]
   . linarith only [f9]
   . linarith only [f10]
   . linarith only [f11.1]
   . linarith only [f11.2]
   . linarith only [f12.1]
   . linarith only [f12.2]
   . linarith only [f13]
   . linarith only [f14]
   . linarith only [f15]
   . linarith only [f16]
   . linarith only [f18.1]
   . linarith only [f18.2]
   . linarith only [f30.1]
   . linarith only [f30.2]
   . linarith only [f31.1]
   . linarith only [f31.2]
   . linarith only [f32.1]
   . linarith only [f32.2]
   . linarith only [f33.1]
   . linarith only [f33.2]
   . linarith only [f34.1]
   . linarith only [f34.2]
   . linarith only [f112]
private theorem uDJR76 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3 <= l/\l <= 4) :
 0  <=  288026*((8*a+20*ρ-8*τ))+1732940*(H)-37148*(a)-31736*(y)-1695782*(τ)+2132230*((ucQ76 4 τ))+136791*(i)+304671*(m)-1003588*((a%2))-283376*(if (1:ℤ) <= a then (1:ℤ) else 0)+0:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl
 have f:=s.fl lev.2
 have az:=f.az (by lia)
 have sz:=f.sz (by lia)
 have rz:=f.rz (by lia)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;lia
 have hp:=s.umi
 have f4 : 0 <= (a%2) /\ 0 <= 1-(a%2) := by lia
 have f5 : 0 <= a-(a%2) := by clear * - ha;lia
 have f6 : 0 <= 2*t-a-H-y /\ 0 <= -(2*t-a-H-y) := by clear * - tt0;lia
 have f7 : 0 <= a := by clear * - ha;lia
 have f9 : 0 <= i := by clear * - hn;lia
 have f10 : 0 <= m := by clear * - mn;lia
 have f11 : 0 <= τ-2*(τ/2) /\ 0 <= -(τ-2*(τ/2)) := by clear * - dv;lia
 have f12 : 0 <= (ρ)-2*(ρ/2) /\ 0 <= 1-(ρ)+2*(ρ/2) := by lia
 have f13 : 0 <= H := by clear * - mh;lia
 have f14 : 0 <= (8*a+20*ρ-8*τ) := by clear * - d;lia
 have f15 : 0 <= (ucQ76 4 τ) := by unfold ucQ76 ucQ;split_ifs <;> lia
 have f16 : 0 <= (ucQ76 4 τ)-τ+4 := by unfold ucQ76 ucQ;split_ifs <;> lia
 have f17 : 0 <= 7-τ \/ 0 <= τ-9 \/ 0 <= (ucQ76 4 τ)-τ := by unfold ucQ76 ucQ;split_ifs <;> lia
 have f18 : 0 <= y /\ 0 <= 1-y := by clear * - hy;split_ifs at hy <;> lia
 have f19 : 0 <= -τ /\ 0 <= -y \/ 0 <= τ-1 /\ 0 <= y-1 := by clear * - hy;split_ifs at hy <;> lia
 have f20 : 0 <= -τ \/ 0 <= (8*a+20*ρ-8*τ)+4*H-4*a+(-4) \/ 0 <= (8*a+20*ρ-8*τ)-a-16*τ-3*H+3 \/ 0 <= (8*a+20*ρ-8*τ)-3*a-32*τ+5 := by clear * - hp;lia
 have f21 : 0 <= τ-1 \/ 0 <= (8*a+20*ρ-8*τ)-a+0 := by clear * - pol;lia
 have f25 : 0 <= -a /\ 0 <= -(if (1:ℤ) <= a then (1:ℤ) else 0) \/ 0 <= a-1 /\ 0 <= (if (1:ℤ) <= a then (1:ℤ) else 0)-1 /\ 0 <= 1-(if (1:ℤ) <= a then (1:ℤ) else 0) := by split_ifs <;> lia
 have f26 : 0 <= 1-(if (1:ℤ) <= a then (1:ℤ) else 0) := by split_ifs <;> lia
 have f34 : 0 <= τ-4*(τ/4) /\ 0 <= -(τ-4*(τ/4)) := by clear * - dv;lia
 have f35 : 0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) /\ 0 <= -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * - az;lia
 have f36 : 0 <= t-2*(t/2) /\ 0 <= -(t-2*(t/2)) := by clear * - sz;lia
 have f37 : 0 <= (a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4) /\ 0 <= -((a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)) := by clear * - hrz;lia
 have f112 : 0 <= τ := by exact s.ht
 have hq:τ%8=0/\ucQ76 4 τ=τ\/4<=τ/\ucQ76 4 τ=τ-4\/τ<4/\ucQ76 4 τ=0:=by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs<;>lia
 by_contra! bad64
 have bad : 0 <= -1-(288026*((8*a+20*ρ-8*τ))+1732940*(H)-37148*(a)-31736*(y)-1695782*(τ)+2132230*((ucQ76 4 τ))+136791*(i)+304671*(m)-1003588*((a%2))-283376*(if (1:ℤ) <= a then (1:ℤ) else 0)+0) := by clear * - bad64;lia
 refine checkBTree_sound (xs:=[a,H,ρ,τ,y,t,φ,i,m,(a%2),(a/2),(ρ/2),(τ/2),(τ/4),(τ/8),(t/2),(ucQ76 4 τ),((a+y+ρ-2*τ)/2),((a+y+ρ-2*τ+t)/2),((a+y+ρ-2*τ+t)/4),((t+(a+y+ρ-2*τ+t)/2)/4),(if (1:ℤ) <= a then (1:ℤ) else 0)])
  (ds:=[[[R [(0,-7),(4,1)]],[R [(0,9),(4,-1)]],[R [(4,1),(17,-1)]]],[[R [(4,1)],R [(5,1)]],[R [(0,1),(4,-1)],R [(0,1),(5,-1)]]],[[R [(4,1)]],[R [(0,4),(1,-4),(2,-4),(3,-20),(4,8)]],[R [(0,-3),(1,-7),(2,3),(3,-20),(4,24)]],[R [(0,-5),(1,-5),(3,-20),(4,40)]]],[[R [(0,1),(4,-1)]],[R [(1,-7),(3,-20),(4,8)]]],[[R [(1,1)],R [(22,1)]],[R [(0,1),(1,-1)],R [(0,1),(22,-1)],R [(0,-1),(22,1)]]],[[R [(4,-1),(15,8)],R [(4,1),(15,-8)],R [(4,1),(17,-1)],R [(4,-1),(17,1)]],[R [(0,4),(4,-1)],R [(0,-4),(4,1),(17,-1)],R [(0,4),(4,-1),(17,1)]],[R [(0,-3),(4,1)],R [(17,-1)],R [(17,1)]]]]) ?_ (D' 4 [D' 1 [L 0x822419404651a40069c531444a61f4008595d03f5044408400452f0403f8581007bf830067809940,D' 2 [bc0,S 13 0 (L 0x40d1004800) (S 14 0 (L 0x102c40e2001000) (S 16 0 (L 0x202c40610044061011000) (S 3 1 (L 0x2005103e004201045040) (S 12 0 bc16 (SLin [(1,1),(3,1),(4,-2),(5,1)] (-6) (S 4 4 (L 0x40810144011000800) (S 13 2 bc15 (S 14 1 (L 0x102c4152001000) (L 0x1973e2143d51c0404cf7ed14141120c50612dfd0594c3e4010b2b90132e7c45047a8221422002297810050afb0509fad4c2cb9f10514d51c0140)))) (L 0xbe8a185163ed2a14182241851c4a61f1408595c4057d1431413d4110509000114bc05012c9cb1422a0094085f450c180fc97b0504b9fef140)))))),L 0x7bf83088224194025e04400821a39444a61f4008595d03f5044408400452f040376929016913a40081c5900,L (_x0 (_xL _h1 38 312 0xed07) 6 0x9c688e58345b9c64f92d0193a5d23480c13b2d401a5c1e5)]],D' 1 [S 6 0 (L 0x40310204061008800) (D' 3 [bc8,S 16 0 bc10 (SLin [(1,1),(3,1),(4,-2),(5,1)] 2 (L 0x1106fe5208224194111edcd5112987d002165740620dfd02f5044404400452f04087284d002568c65053057d00220dfc501cd59100) (D' 5 [S 18 1 (L 0x41f1010800) (L 0x66687146d1132050455f0371843c6f935006c89ad44c713745074003836305094b6dc142354e54504cbd6f141d5e22e508ccd0e140),L 0x1018400,S 18 1 (L 0x41f100c800) (L 0x66687148157c0dc610f1be4d401b226b5131c4dd141d000e0d8c14252db705035788b941354e54504cbd6f1411a6f54e604ccd0e140)]))]),D' 2 [bc0,S 13 0 (L 0x40e1004800) (S 14 0 (L 0x102c40f2001000) (S 18 (-3) (S 3 1 (S 4 5 (L 0x802041180104040c002000) (L 0x7bf830482241941af013152987d002165740cab98100ca1e4404400452f0411a714d0339fc88500776ac140)) (S 13 2 (L 0x40c203040010108001001000) (S 14 1 (L 0x102c4132001000) (D' 0 [L 0x41f4000400,S 13 4 (L 0x4161000800) (S 14 2 (L 0x102c4162001000) (S 3 4 (L 0x62c0a1417bf8304822419419b02152987d002165740df63a1007775c404400452f0411a714d0862c0a0500b448d140) (S 16 0 (L 0x202c40810184001031000) (S 13 6 (L 0x164efa1452e11dc505866c49451013f05077c9750064305404b277d14118733850055f6514130033e341048ad7c4256891a140b277d0500809f8140) (S 14 3 (L 0x102c41a2001000) (L 0x247641036a8e040542b010120890650913871044a61f4008595d0148ec84071d211002dbc0404400452f0411194690a123b205046a8e0140)))))),L 0x7bf8304e7889006a8e040637391044a61f4008595d03f5044408400452f04046cc21024651a41859081140])))) (S 12 0 (S 3 0 (L 0x173e8405948a9005b48e85009107905df25d40190c1503652484009e7a114130033e3410413d4f9512c90ed140) (S 6 2 (L 0x801c5047401d0011004804128106000) (S 16 1 bc9 (L 0x12a8ae1419909840cbf67914141120c5075e1cc594c3e4010b2b90125515c5087a822141200229781043e44f4084c84c141478ec05065515c140)))) (S 16 0 (L 0x202c40810184001019000) (S 20 (-1) (L 0x100840110788012001000) (L 0x1ec3aa147bb7dcc505289ff140790e2850528a0e1411217c5c6086f92e940c860a404f61d51425be19850580019f1a05116f83d03242f8b86047b0ea8180)))))),L 0x363c840b8efca94077b7f403fbc6e544208ad9503a7185031350735015f85a541700079124143bf62665005d20dd40,L 0x7bf8308822419402d7c140069c531444a61f4008595d03416ef402ce55501100114bc10317cafa5006356500]]]) [R [(0,1),(1,2267060),(2,1732940),(3,5760520),(4,-3999990),(5,-31736),(8,136791),(9,304671),(10,-1003588),(17,2132230),(22,-283376)],R [(10,-1)],R [(0,-1),(10,1)],R [(1,-1),(10,1)],R [(1,1),(2,1),(5,1),(6,-2)],R [(1,-1),(2,-1),(5,-1),(6,2)],R [(1,-1)],R [(8,-1)],R [(9,-1)],R [(4,-1),(13,2)],R [(4,1),(13,-2)],R [(3,-1),(12,2)],R [(0,-1),(3,1),(12,-2)],R [(2,-1)],R [(1,-8),(3,-20),(4,8)],R [(17,-1)],R [(0,-4),(4,1),(17,-1)],R [(5,-1)],R [(0,-1),(5,1)],R [(0,-1),(22,1)],R [(4,-1),(14,4)],R [(4,1),(14,-4)],R [(1,-1),(3,-1),(4,2),(5,-1),(18,2)],R [(1,1),(3,1),(4,-2),(5,1),(18,-2)],R [(6,-1),(16,2)],R [(6,1),(16,-2)],R [(1,-1),(3,-1),(4,2),(5,-1),(6,-1),(20,4)],R [(1,1),(3,1),(4,-2),(5,1),(6,1),(20,-4)],R [(4,-1)]] ?_ (by decide +kernel)
 . intro _ hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
   rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
   . rcases f17 with h|h|h
     . exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     . exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     . exact ⟨_,.tail _ (.tail _ (.head _)),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
   . rcases f19 with ⟨h0,h1⟩|⟨h0,h1⟩
     . exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h0]),V (by simp only [termsVal,evalAt];linarith only [h1]),trivial⟩
     . exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h0]),V (by simp only [termsVal,evalAt];linarith only [h1]),trivial⟩
   . rcases f20 with h|h|h|h
     . exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     . exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     . exact ⟨_,.tail _ (.tail _ (.head _)),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     . exact ⟨_,.tail _ (.tail _ (.tail _ (.head _))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
   . rcases f21 with h|h
     . exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     . exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
   . rcases f25 with ⟨h0,h1⟩|⟨h0,h1,h2⟩
     . exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h0]),V (by simp only [termsVal,evalAt];linarith only [h1]),trivial⟩
     . exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h0]),V (by simp only [termsVal,evalAt];linarith only [h1]),V (by simp only [termsVal,evalAt];linarith only [h2]),trivial⟩
   . rcases hq with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩
     . exact ⟨_,.head _,V (by simp only [termsVal,evalAt];omega),V (by simp only [termsVal,evalAt];omega),V (by simp only [termsVal,evalAt];omega),V (by simp only [termsVal,evalAt];omega),trivial⟩
     . exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];omega),V (by simp only [termsVal,evalAt];omega),V (by simp only [termsVal,evalAt];omega),trivial⟩
     . exact ⟨_,.tail _ (.tail _ (.head _)),V (by simp only [termsVal,evalAt];omega),V (by simp only [termsVal,evalAt];omega),V (by simp only [termsVal,evalAt];omega),trivial⟩
 . (refine ⟨V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,trivial⟩ <;> simp only [termsVal,evalAt])
   . linarith only [bad]
   . linarith only [f4.1]
   . linarith only [f4.2]
   . linarith only [f5]
   . linarith only [f6.1]
   . linarith only [f6.2]
   . linarith only [f7]
   . linarith only [f9]
   . linarith only [f10]
   . linarith only [f11.1]
   . linarith only [f11.2]
   . linarith only [f12.1]
   . linarith only [f12.2]
   . linarith only [f13]
   . linarith only [f14]
   . linarith only [f15]
   . linarith only [f16]
   . linarith only [f18.1]
   . linarith only [f18.2]
   . linarith only [f26]
   . linarith only [f34.1]
   . linarith only [f34.2]
   . linarith only [f35.1]
   . linarith only [f35.2]
   . linarith only [f36.1]
   . linarith only [f36.2]
   . linarith only [f37.1]
   . linarith only [f37.2]
   . linarith only [f112]
private theorem uDJS76 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3 <= l/\l <= 4) :
 0  <=  288026*((8*a+20*ρ-8*τ))+1732940*(H)-37148*(a)-31736*(y)-1695782*(τ)+2132230*((ucQ76 4 τ))+136791*(i)+304671*(m)-1003588*((a%2))-3936928:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have f:=s.fl lev.2
 have az:=f.az (by lia)
 have sz:=f.sz (by lia)
 have rz:=f.rz (by lia)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;lia
 have f4 : 0 <= (a%2) /\ 0 <= 1-(a%2) := by lia
 have f5 : 0 <= a-(a%2) := by clear * - ha;lia
 have f6 : 0 <= 2*t-a-H-y /\ 0 <= -(2*t-a-H-y) := by clear * - tt0;lia
 have f8 : 0 <= τ := by clear * - ht;lia
 have f9 : 0 <= i := by clear * - hn;lia
 have f10 : 0 <= m := by clear * - mn;lia
 have f11 : 0 <= τ-2*(τ/2) /\ 0 <= -(τ-2*(τ/2)) := by clear * - dv;lia
 have f13 : 0 <= H := by clear * - mh;lia
 have f14 : 0 <= (8*a+20*ρ-8*τ)-16 := by clear * - d;lia
 have f15 : 0 <= (ucQ76 4 τ) := by unfold ucQ76 ucQ;split_ifs <;> lia
 have f16 : 0 <= (ucQ76 4 τ)-τ+4 := by unfold ucQ76 ucQ;split_ifs <;> lia
 have f17 : 0 <= 7-τ \/ 0 <= τ-9 \/ 0 <= (ucQ76 4 τ)-τ := by unfold ucQ76 ucQ;split_ifs <;> lia
 have f18 : 0 <= y /\ 0 <= 1-y := by clear * - hy;split_ifs at hy <;> lia
 have f19 : 0 <= -τ /\ 0 <= -y \/ 0 <= τ-1 /\ 0 <= y-1 := by clear * - hy;split_ifs at hy <;> lia
 have f21 : 0 <= a-1 /\ 0 <= -(a-1) := by clear * - sim;lia
 have f23 : 0 <= τ-4*(τ/4) /\ 0 <= -(τ-4*(τ/4)) := by clear * - dv;lia
 have f24 : 0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) /\ 0 <= -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * - az;lia
 have f25 : 0 <= t-2*(t/2) /\ 0 <= -(t-2*(t/2)) := by clear * - sz;lia
 have f26 : 0 <= (a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4) /\ 0 <= -((a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)) := by clear * - hrz;lia
 have f112 : 0 <= τ := by exact s.ht
 have hq:τ%8=0/\ucQ76 4 τ=τ\/4<=τ/\ucQ76 4 τ=τ-4\/τ<4/\ucQ76 4 τ=0:=by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs<;>omega
 by_contra! bad64
 have bad : 0 <= -1-(288026*((8*a+20*ρ-8*τ))+1732940*(H)-37148*(a)-31736*(y)-1695782*(τ)+2132230*((ucQ76 4 τ))+136791*(i)+304671*(m)-1003588*((a%2))-3936928) := by clear * - bad64;lia
 refine checkBTree_sound (xs:=[a,H,ρ,τ,y,t,φ,i,m,(a%2),(a/2),(ρ/2),(τ/2),(τ/4),(τ/8),(t/2),(ucQ76 4 τ),((a+y+ρ-2*τ)/2),((a+y+ρ-2*τ+t)/2),((a+y+ρ-2*τ+t)/4),((t+(a+y+ρ-2*τ+t)/2)/4),(if (1:ℤ) <= a then (1:ℤ) else 0)])
  (ds:=[[[R [(0,-7),(4,1)]],[R [(0,9),(4,-1)]],[R [(4,1),(17,-1)]]],[[R [(4,1)],R [(5,1)]],[R [(0,1),(4,-1)],R [(0,1),(5,-1)]]],[[R [(4,-1),(15,8)],R [(4,1),(15,-8)],R [(4,1),(17,-1)],R [(4,-1),(17,1)]],[R [(0,4),(4,-1)],R [(0,-4),(4,1),(17,-1)],R [(0,4),(4,-1),(17,1)]],[R [(0,-3),(4,1)],R [(17,-1)],R [(17,1)]]]]) ?_ (S 6 0 (L 0x401100c4061010800) (D' 1 [L 0x6337c410822419404651a400533bb1424a61f4008595d015a26040bd4111011002d13010061e5840067809940,S 13 0 (L 0x40c1000800) (S 14 0 (L 0x102840c2001000) (S 16 0 (L 0x4181010800) (S 20 (-1) (S 3 2 (L 0x4009004401440d400e000101004040) (S 4 5 (L 0x1008405104840320010001000800) (S 14 1 (L 0x41c1001000) (D' 0 [L 0x41c4000400,S 13 4 bc16 (S 14 2 (L 0x10284142001000) (S 10 0 (L 0x2907ac50daa381001514f250453ff394120890650519469005ed764092987d0021657404520f59441015483d61461aa380503d411100) (S 18 (-9) (L 0x3359485010a6310317be6c50457fc41412089065052698500c4a83092987d002165740466b29142f504440440566b29052214c6100) (L 0x1a714c1418a55c4046c9c81403b34d4504f9ff914141120c50616e250394c3e4010b2b90134e2985087a82214120174e2981466c9c80504452ae140)))),L 0x6cd5101173e840843add140d2f4e4013d4f9142df25d40190c15042df0cc504c0830f2c40542be7940])))) (L 0x2375b71417a961c50d86428940dc268c504451e4c182a2ad1e503b87dd03173e9b5029becd0184367c5093245514150106190a2180f52c385008dd6dc180))))])) [R [(0,-3936927),(1,2267060),(2,1732940),(3,5760520),(4,-3999990),(5,-31736),(8,136791),(9,304671),(10,-1003588),(17,2132230)],R [(10,-1)],R [(0,-1),(10,1)],R [(1,-1),(10,1)],R [(1,1),(2,1),(5,1),(6,-2)],R [(1,-1),(2,-1),(5,-1),(6,2)],R [(4,-1)],R [(8,-1)],R [(9,-1)],R [(4,-1),(13,2)],R [(4,1),(13,-2)],R [(2,-1)],R [(0,16),(1,-8),(3,-20),(4,8)],R [(17,-1)],R [(0,-4),(4,1),(17,-1)],R [(5,-1)],R [(0,-1),(5,1)],R [(0,1),(1,-1)],R [(0,-1),(1,1)],R [(4,-1),(14,4)],R [(4,1),(14,-4)],R [(1,-1),(3,-1),(4,2),(5,-1),(18,2)],R [(1,1),(3,1),(4,-2),(5,1),(18,-2)],R [(6,-1),(16,2)],R [(6,1),(16,-2)],R [(1,-1),(3,-1),(4,2),(5,-1),(6,-1),(20,4)],R [(1,1),(3,1),(4,-2),(5,1),(6,1),(20,-4)],R [(4,-1)]] ?_ (by decide +kernel)
 . intro _ hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
   rcases hmem with rfl | rfl | rfl
   . rcases f17 with h|h|h
     . exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     . exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     . exact ⟨_,.tail _ (.tail _ (.head _)),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
   . rcases f19 with ⟨h0,h1⟩|⟨h0,h1⟩
     . exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h0]),V (by simp only [termsVal,evalAt];linarith only [h1]),trivial⟩
     . exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h0]),V (by simp only [termsVal,evalAt];linarith only [h1]),trivial⟩
   . rcases hq with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩
     . exact ⟨_,.head _,V (by simp only [termsVal,evalAt];omega),V (by simp only [termsVal,evalAt];omega),V (by simp only [termsVal,evalAt];omega),V (by simp only [termsVal,evalAt];omega),trivial⟩
     . exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];omega),V (by simp only [termsVal,evalAt];omega),V (by simp only [termsVal,evalAt];omega),trivial⟩
     . exact ⟨_,.tail _ (.tail _ (.head _)),V (by simp only [termsVal,evalAt];omega),V (by simp only [termsVal,evalAt];omega),V (by simp only [termsVal,evalAt];omega),trivial⟩
 . (refine ⟨V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,trivial⟩ <;> simp only [termsVal,evalAt])
   . linarith only [bad]
   . linarith only [f4.1]
   . linarith only [f4.2]
   . linarith only [f5]
   . linarith only [f6.1]
   . linarith only [f6.2]
   . linarith only [f8]
   . linarith only [f9]
   . linarith only [f10]
   . linarith only [f11.1]
   . linarith only [f11.2]
   . linarith only [f13]
   . linarith only [f14]
   . linarith only [f15]
   . linarith only [f16]
   . linarith only [f18.1]
   . linarith only [f18.2]
   . linarith only [f21.1]
   . linarith only [f21.2]
   . linarith only [f23.1]
   . linarith only [f23.2]
   . linarith only [f24.1]
   . linarith only [f24.2]
   . linarith only [f25.1]
   . linarith only [f25.2]
   . linarith only [f26.1]
   . linarith only [f26.2]
   . linarith only [f112]
private theorem uDJT76 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3 <= l/\l <= 4) :
 0  <=  288026*((8*a+20*ρ-8*τ))+1732940*(H)-37148*(a)-31736*(y)-1695782*(τ)+2132230*((ucQ76 4 τ))+136791*(i)+304671*(m)-1003588*((a%2))+0:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have ext0:=s.uuO
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have f:=s.fl lev.2
 have az:=f.az (by lia)
 have sz:=f.sz (by lia)
 have rz:=f.rz (by lia)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;lia
 have f3 : 0 <= (a%2)-a+2*(a/2) /\ 0 <= -((a%2)-a+2*(a/2)) := by lia
 have f4 : 0 <= (a%2) /\ 0 <= 1-(a%2) := by lia
 have f5 : 0 <= a-(a%2) := by clear * - ha;lia
 have f6 : 0 <= 2*t-a-H-y /\ 0 <= -(2*t-a-H-y) := by clear * - tt0;lia
 have f7 : 0 <= a := by clear * - ha;lia
 have f8 : 0 <= τ := by clear * - ht;lia
 have f9 : 0 <= i := by clear * - hn;lia
 have f10 : 0 <= m := by clear * - mn;lia
 have f11 : 0 <= τ-2*(τ/2) /\ 0 <= -(τ-2*(τ/2)) := by clear * - dv;lia
 have f12 : 0 <= (ρ)-2*(ρ/2) /\ 0 <= 1-(ρ)+2*(ρ/2) := by lia
 have f13 : 0 <= H := by clear * - mh;lia
 have f14 : 0 <= (8*a+20*ρ-8*τ) := by clear * - d;lia
 have f15 : 0 <= (ucQ76 4 τ) := by unfold ucQ76 ucQ;split_ifs <;> lia
 have f16 : 0 <= (ucQ76 4 τ)-τ+4 := by unfold ucQ76 ucQ;split_ifs <;> lia
 have f17 : 0 <= 7-τ \/ 0 <= τ-9 \/ 0 <= (ucQ76 4 τ)-τ := by unfold ucQ76 ucQ;split_ifs <;> lia
 have f18 : 0 <= y /\ 0 <= 1-y := by clear * - yl yh;lia
 have f19 : 0 <= -τ \/ 0 <= -y := by clear * - yu;lia
 have f21 : 0 <= (8*a+20*ρ-8*τ)-a+3*y \/ 0 <= (8*a+20*ρ-8*τ)-4*a+4*H := by clear * - pol;lia
 have f22 : 0 <= -τ \/ 0 <= (8*a+20*ρ-8*τ)-1 \/ 0 <= H-a := by clear * - pos d;lia
 have f30 : 0 <= (8*a+20*ρ-8*τ)+4*H-4*a-4*y \/ 0 <= (8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H \/ 0 <= (8*a+20*ρ-8*τ)+5*y-3*a-32*τ := by clear * - ext0;lia
 have f32 : 0 <= τ-4*(τ/4) /\ 0 <= -(τ-4*(τ/4)) := by clear * - dv;lia
 have f33 : 0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) /\ 0 <= -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * - az;lia
 have f34 : 0 <= t-2*(t/2) /\ 0 <= -(t-2*(t/2)) := by clear * - sz;lia
 have f35 : 0 <= (a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4) /\ 0 <= -((a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)) := by clear * - hrz;lia
 have f112 : 0 <= τ := by exact s.ht
 have hq:τ%8=0/\ucQ76 4 τ=τ\/4<=τ/\ucQ76 4 τ=τ-4\/τ<4/\ucQ76 4 τ=0:=by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs<;>lia
 have hext62 : 0 <= τ - 1 \/ 0 <= ρ \/ 0 <= a + 3 * ρ \/ (0 <= y /\ 0 <= -y /\ 0 <= 7 * a - 3 * H + 20 * ρ) \/ (0 <= y - 1 /\ 0 <= 1 - y /\ 0 <= 4 * a + 11 * ρ) := by
  by_cases hτ : τ = 0
  . by_cases hρ : ρ < 0
    . have pol := (s.ext62 rfl).2 hτ hρ; unfold ubQ.BetaExteriorPoleClass at pol; rcases pol with h|⟨h1,h2⟩|⟨h1,h2⟩
      . exact .inr (.inr (.inl (by omega)))
      . exact .inr (.inr (.inr (.inl ⟨by omega, by omega, by omega⟩)))
      . exact .inr (.inr (.inr (.inr ⟨by omega, by omega, by omega⟩)))
    . exact .inr (.inl (by omega))
  . exact .inl (by omega)
 by_contra! bad64
 have bad : 0 <= -1-(288026*((8*a+20*ρ-8*τ))+1732940*(H)-37148*(a)-31736*(y)-1695782*(τ)+2132230*((ucQ76 4 τ))+136791*(i)+304671*(m)-1003588*((a%2))+0) := by clear * - bad64;lia
 refine checkBTree_sound (xs:=[a,H,ρ,τ,y,t,φ,i,m,(a%2),(a/2),(ρ/2),(τ/2),(τ/4),(τ/8),(t/2),(ucQ76 4 τ),((a+y+ρ-2*τ)/2),((a+y+ρ-2*τ+t)/2),((a+y+ρ-2*τ+t)/4),((t+(a+y+ρ-2*τ+t)/2)/4),(if (1:ℤ) <= a then (1:ℤ) else 0)])
  (ds:=[[[R [(0,-7),(4,1)]],[R [(0,9),(4,-1)]],[R [(4,1),(17,-1)]]],[[R [(4,1)]],[R [(5,1)]]],[[R [(1,-7),(3,-20),(4,8),(5,-3)]],[R [(1,-4),(2,-4),(3,-20),(4,8)]]],[[R [(4,1)]],[R [(0,1),(1,-8),(3,-20),(4,8)]],[R [(1,1),(2,-1)]]],[[R [(1,-4),(2,-4),(3,-20),(4,8),(5,4)]],[R [(1,-7),(2,3),(3,-20),(4,24),(5,-3)]],[R [(1,-5),(3,-20),(4,40),(5,-5)]]],[[R [(4,-1),(15,8)],R [(4,1),(15,-8)],R [(4,1),(17,-1)],R [(4,-1),(17,1)]],[R [(0,4),(4,-1)],R [(0,-4),(4,1),(17,-1)],R [(0,4),(4,-1),(17,1)]],[R [(0,-3),(4,1)],R [(17,-1)],R [(17,1)]]],[[R [(0,1),(4,-1)]],[R [(3,-1)]],[R [(1,-1),(3,-3)]],[R [(5,-1)],R [(5,1)],R [(1,-7),(2,3),(3,-20)]],[R [(0,1),(5,-1)],R [(0,-1),(5,1)],R [(1,-4),(3,-11)]]]]) ?_ (S 5 0 (D' 2 [S 1 0 (SLin [(1,1),(3,1),(4,-2),(5,1)] (-1) (S 18 (-1) (S 3 0 (L 0x40104151000c0180004040) (S 4 1 (L 0x101040b10308001000800) (S 14 0 (L 0x41d1001000) (S 3 1 (L 0x2004104e004201005040) (S 12 0 (L 0x4171000800) (S 20 (-2) (S 13 2 (L 0x808300c4024010c0110388018002000) (S 14 1 (L 0x10284172001000) (D' 0 [L 0x4224000400,S 13 4 bc14 (S 14 2 (L 0x102841a2001000) (S 18 (-10) (S 4 12 (L 0x14110444bd02440e281008040) (S 13 6 (L 0x41e1000800) (S 14 3 (L 0x102841e2001000) (S 3 6 (L 0x2004104e010201005040) (S 13 8 (L 0x619b12505d2721004f53e45086cc64141df25d40190c15042df0cc510c00173e8405dfc0d175ee78500d98c8140) (S 14 4 (L 0x10284212001000) (L 0x570504088224194143e0840069c531444a61f4008595d04f50444104007bf8307aa3411130d6840457050140))))))) (L 0x1f63ff141dce100509866c49416e81b4013d4f9144df25d40190c15042df0cc510c007f03e4505ebea114c3738400603ec7fe140))),L 0x28684100c50364013d4f9144df25d40190c15046b9544009cdde143300c5cfa10412e1c85115e040940]))) (L _h9))))))) bc12) (L 0x2089060600e58635401a714c06112987c140216570513d41101441010042a03f18119956e460040b05f180)) (S 6 0 (L 0x40310244081000800) (D' 4 [S 16 0 bc10 (S 11 1 (S 14 0 (L 0x3f61bd9431f1aac50051b2259863323555005bd6f542826bfc50480169140886d4850ec0183b8c4044135fe180281c92508fd86f6180) (S 11 0 (S 12 0 (L 0x200614129c027004c0010148040e000a040) (S 13 2 (L 0xaa2a4a1861c77e54610bcd013180d0dd785050456c9401d38c2508551525182d663b850f80016e250060041334142777654015454941835e68098600686ebc180) (S 14 1 bc5 (D' 0 [L 0x4214000400,S 13 4 bc1 (L 0x24cc6e146619b125184fea8140df25d40190c15024998dc5099f05a14239d09c500c00689360502f02310216ec24004998dc18273a1385109fd50140),L _ha])))) (SLin [(1,2),(3,5),(4,-2)] 0 (L 0x100040230004062001000) (S 3 1 (S 12 0 (S 20 (-1) (L 0x20081013500a1011000201048040) (L 0xa9716c1851b58bca60ccb5865981123d5c511d0e41d40342e7f50854b8b61823469ed060871f20b18019100b534e21834bfc0e504e3e4161806d62f28612a5c5b0180)) (L 0x4181000800)) (S 12 0 bc1 (S 4 5 (L 0x211b9851882241942729dc4112987d002165740842373144f5044404400e502040eb9a4c04237305087a8221414a45d45045c32a140) (S 14 1 (L 0x4231001000) (D' 0 [L 0x4234000400,S 13 4 bc12 (S 14 2 (L 0x102841b2001000) (S 12 1 (L 0x201940a200880740084068002800) (S 1 2 (L 0x46e721436a8e04060ee310020890651d2987d002165740a3739102186c8407725f101101119469002373905086e4be1471aa38050568c5100) (S 18 (-9) (S 4 12 (L 0x501141d1020c00a002000) (L 0x3eb8c1059415840082241942105cc4112987d0021657409f5c6102f504440c4044651a4007d71814c92c34405aa38100)) (L 0x18f9c41411c2f64505399401411b4304028ab47947173e9b5029becd0231f3885093245514350105242f540c7ce205284e6500181c90a4400e17b2140))))),L (_x2 _ha 296 0x7828545058171ac59294f1f831 50 0x8d3585)])))))))) (S 18 (-1) (S 6 3 (S 16 1 (S 3 0 (L 0x2001401300d400900040184018002001101004040) (SLin [(1,2),(3,5),(4,-2)] 5 (S 18 (-2) (S 4 4 (L 0x10104101000408200c4012000800) (S 13 2 bc14 (S 14 1 (L 0x102841a2001000) (D' 0 [L 0x4254000400,S 13 4 bc11 (L 0x4461c14020890650a3739103227084012987d00216574186cc210011034c5044044651a404881a6149481d84011384100),L 0x306ca214128c1bec6128ad8f540490de551054c135180c4f47850c8c41557a3050911617948276418508ec4252980])))) (L 0x10504001008405200d0001000800)) (S 18 (-2) (L 0x456fe1414298c41316e41002089065088c7d21444a61f4008595d038adfc4052d04101a9c344044061538685088adfc14112698450214c6100) (L 0x43ca21427fd4c410652bd94073e104048baa41444a61f4008595d038794440fd41110110187a82214221e5105007a00e1409e1b4403fea6100)))) (L 0x4221000800)) (S 18 (-2) (S 4 4 (L 0x141104450d00340310106842281008040) (S 13 2 (L 0x4171000800) (L 0x165e34261878ef01403323555005bd6f542826bfc50a21b521412005a4506c0183b8c408a0724941400b485044135fe1812b05e0500f1de0140))) (L 0x23d084511204c79405a9a005185cfa6d40a6fb3408cde8a14247a1d05053be110150023e8c103142f1550677c210166f4505011e842140))) (L 0x38fc2104314e640075d08141bb64c4112987d00216574107080c09b29840560631011010ebb0101b031840071f84140))),S 16 0 bc10 (D' 5 [D' 4 [L 0x214c60504f8d56144173e9b5029becd0213b20c50494b4f14027641850d401965bc4049d9061438160be50b24f1900,D' 6 [L 0x3d3fe1007042bb5104a61f1408595c414f504414340022f4c1001a9731608906142229d9400f5044140,L 0xf5044147121d985007b0e8d40b4e9d851094c3e14010b2b85087a8221427a822050e000228048511ea088141f22a9850d5f9e1140,L 0x1ea089076a7184045a74ed444a61f4008595d023d41140bd411103100045fab140464e140fd41110119e1ee50c5f080,S 11 1 (L 0x7a894424647159444a61f4008595d023d44a40bd4241024c10040138ffe40fd44a10120890650f5470c0f003c4066040) (L 0x3d3b240242cc8144173e9b5029becd053d4110507d41110150077f11105a2ad1e50d0a631002c60a45047a822140),L 0x1030400],L 0x1ea0881472089060600677bd940169d3b06112987c140216570508f5044142f5044050c4040e438b45007e0a5d43f504405133c04d00],L 0x210b2a1980a649a2502073a8d18412e2ddf6021eb05d445289dc500e435da183411006167f81837761f850f90d76940,D' 4 [L 0x2b3bbdd612e7d36140537d9850a7641814112969e06004ec830183281069f6050113b20c060102c17d4251568f06059278c140,D' 6 [L 0x83d4d14023eca9e6113c203d40237bc7510807aa940e435da50c444085800a5188a465998129c18650390d76940,L 0x822a421889b8c47501db40e418413c203c60237bc7142104548460904548418344100a42092184411521060629196618179154c5006f1ea9180,L 0xf5044149dbbcbd51094c3e14010b2b85087a8221427a822050e0008bf56050058d845437a822050441120c181cf0f7402f8080,S 11 1 (L 0x3d44a05276ee125442530f850042cae1421ea250509ea1201422602020011638bd50dea25014110448306073c04d018bfc8050530080) (L 0x1e9d9050138f13f584b9f4d85014df661451ea0880605ea0881412810541f8854551568f060502c17d411c6ea40607d4110140),L 0x102c400],L 0x1ea08814819def65005a74ec1844a61f05008595c1423d411050bd41101431010390e2d1401f829750fd411014120890606073c04d00]]),L 0x2089065044b24a9444a61f4008595d0023621a505ea08902f504440c40019278c5009ec2101f50444007a84900])),SLin [(1,1),(3,1),(4,-2),(5,1)] (-1) (S 18 (-1) (S 3 0 (S 14 0 (L 0x2001800a00210504040c0008040) (S 10 0 (L 0x82241850104cbd0512987c5021657104281110001efe040069c53142102c17c604f503a140) (S 11 1 (L 0x2004103200280145040201044040) (S 18 (-2) (L 0x1ca6d1046adbc40059e71940a0f404192987d0021657414a041f501c40440169c53408949b01421ea03850394da100) (L 0x729b44058b429032089065192987d002165741794e4101fcb43044007a5ac401a714d02337a2850062d0a1411f96840394da100))))) (S 4 1 (L 0x101040b102c8001000800) (S 14 0 (L 0x41c1001000) (S 3 1 (S 1 1 (L 0x2004105c804014102000) (S 11 0 (L 0x10084091000800) (S 6 1 (L 0x20014035007101080401410a000) (S 18 (-3) (S 4 4 (L 0x1411050421067002281008040) (S 13 2 bc1 (S 14 1 bc2 (L 0x6f2b4850b8efca947208ad9503a7185021dc3a8508c8941141390cd8505c002127705009b556d45a160e4505c866c1403b875050c6f2b48180)))) (S 20 (-1) (L 0x40410884002001000) (S 1 5 (S 2 0 (S 1 4 (L 0x80540384073014404020120011000c00) (S 6 2 (L 0x40310244151000800) (L 0x40710304001004800))) (L 0x25f6b01485ecda250213c62146208ad9503a7185024bed60509acc7714370039cafa1403977340861e69f18725f6b006057b37a140)) (L 0x1aff110820890650be44d9044a61f4008595d0235fe240bd4111031002a6e79001e00d408ae9501471aff1050043df6940))))))) (S 12 0 (L 0x4161000800) (S 20 (-2) (S 13 2 (L 0x808300c4024010c0110348018002000) (S 14 1 bc5 (D' 0 [L 0x4214000400,S 13 4 bc1 (S 14 2 bc2 (S 18 (-10) (S 4 12 (L 0x1411050421023017281008040) (S 13 6 bc11 (S 14 3 (L 0x102841d2001000) (S 3 6 (S 12 2 (L 0x37d241022089065094dc3100123d3850d2987d0021657413575d1001f2d040c4007bf830153a411037d24050491e9c140) (S 16 0 (L 0x8012001403500710408040141044040) (L 0xe976040daa38102208906508644d1044a61f4008595d0274bb04066de7100598a840c4007c7a840119469101aa38050874bb0140))) (S 13 8 (L 0x619b12508c8b311421b31905077c975006430540472bcc1422df0cc510c00173e8401d27211175ee78500d98c8140) (S 14 4 (L 0x10284202001000) (L 0x1488b10220890650a3739103186b44012987d00216574046cc2102f50444104007bf8301194691230d684005222c140))))))) (S 6 0 (L 0x7d8ffc50773840142619b1250a4c364144df25d40190c15035f5a18500b7c3314430007ea731406e81b430dce100180fb1ff8502fad0c140) (S 11 0 (L 0x3194171411514800609866c4947df25d40190c150242405850b6f37c142addd24500c0010a049c600d138d0c545200060063282e1808480b050056ee92180) (D' 3 [L 0x1014400,S 12 1 (L 0x227a98509866c49421356b050090ffb143df25d40190c1505226e4404af27a14130005cfa100eff4d43227a981425793d050521ff6140) (S 2 1 (S 6 1 (S 16 0 (L 0x42b1014800) (L 0x42f1000800)) (S 18 (-9) (S 4 12 (L 0x1411100c10120412141008040281008040) (L 0x82241942105cc4112987d0021657409f5c6102624104064b0d101100214c41004651a43c4961a143fae30405aa38100)) (L 0x70bd91414e650050a8ab47947173e9b5029becd0231f3885090002c141c90a4405400508ec45005242f54c13994006086485214363e710500e17b2140))) (L 0x4fea8142619b1251f7c9750064305415f38a1012622a4504c00173e84027d5f90c4fea8050931152140339d04049df7b140)),L 0x6a8e0408822419474a61f4008595d02c36430e424910018596850440013f5c401194690c1aa38050461b210030b2d05020660100]))))),L 0x6a8e040637391044a61f4008595d011b30840bd4111041001efe0c04651a42867809940]))) (S 1 0 (L (_x0 _h9 11 0x805825c021440b60037a2b6800cbaafb)) (S 16 0 (L 0x201840310244101001000) (S 14 1 (L 0x413341414aba4850a6a0a10341120c51e530f90042cae408b60e31421ea08850c8003ec84c50075f0d057aa40450504cd01419574905009a828140) (L 0x2efa4a0615a986a818298824c26086dce2718415cab15602722df542177d2506044ab51d180351af7860d2c4048bc898600490265987bbe92806086a61aa01c0)))))))))) bc14) (D' 3 [L 0x41120c5044a4d314494c3e4010b2b9041ea0885108005378440224f4d0043f94400b3d0b140,S 1 0 (L _hb) (S 6 0 (L 0x403102440a1000800) (S 16 0 (L 0x4201000800) (L 0x59e858187619b1206046436bd184df25d050190c14142b3d0b0507f2801002cf42c060cc0403d353a4602b0929d40308447460cb3d0b0180))),L (_x2 _hb 270 0x8a0659999dc33501 34 0x1)])]) (S 6 0 (L 0x40710044061000800) (S 16 0 (L 0x41c1000800) (D' 4 [D' 1 [L 0xf6569001cafac501b308c0a8fec4112987d0021657413d4111041003d95a1023f858400581b3140,bc7],S 12 (-1) (S 1 2 (L 0x4011411600d28102000) (S 18 1 (L 0xc020c00803e4021000404050006040) (S 16 1 (L 0x802101c400101480210288012001000) (D' 5 [D' 4 [L 0x1044830180a7d81400abf52618494c3e05010b2b814415b32986023b57a143201023b57a14233c04c5213995cd40,D' 6 [L 0xa10e5033b7af40071e635444a61f4008595d05f504440c4051c4f30c82241942ad6b30045fe4140,L 0x4132020400,L 0x13de810448e3c40c7e62900198bf05112987d00216574089ef4102f504440c4079ef4040482241942877c30326cc100,L 0x1034401,L 0x35288a148ad54a4010742fa184b54eb9501459d05426a5114508954e971832711c6a51141814f4dfea608aacde140d64e30503f5391141],L 0x191d21049ccdc40882241940328da4005d36a1444a61f4008595d00da7da404c8e9102f504440c407c8e904104f10100],L 0x30b3fc1423f097ba601313cb9403e7851c6124077054040b489510a97251401b05ba860c7c433beef851a732b9940,D' 4 [L 0x29f605002afd498612530f814042cae051056cca61808ed5e850c80408ed5e8508cf01314541120c06053995cd40,D' 6 [L 0x113bd4543d78f540045267c5842530f850042cae1457a822050e0051126fb50c41120c18115afdb5022ff20140,L 0x413201c400,L 0x6cd8649842bc343860d14da71407edfcf66104f080f1808def1c50b66c32542411521060d1047366c32460629196618195dc8550084f7a1180,L 0x1030401,S 3 (-3) (L 0xff3c5540bfecf486106aecc9180c0074451560361c1835c126ec4f8a181d4b2a850049f2971802aaa518604ae4a76180) (L 0x6ddfc9497a8db25104a61f1408595c40b6efe5023d411050d00736efe450608906141a2c2940356db9002e30545044dcc900)],L 0x191d21049ccdc40cca36900174da85112987d002165740369f6901323a440bd411103101f23a41012089065044f10100]])))) (L 0x73f696511b5ac314210448306035e3d500c91f16505d29f01422530f850042cae14239fb4b509ea088143800b9fb4b140fdaab403a53e0140),L 0x6474814422e9fc5088224194053620378af1044a61f4008595d00721c5a50723a4102f504440c402323a4050117f9100])))) [R [(0,1),(1,2267060),(2,1732940),(3,5760520),(4,-3999990),(5,-31736),(8,136791),(9,304671),(10,-1003588),(17,2132230)],R [(1,1),(10,-1),(11,-2)],R [(1,-1),(10,1),(11,2)],R [(10,-1)],R [(0,-1),(10,1)],R [(1,-1),(10,1)],R [(1,1),(2,1),(5,1),(6,-2)],R [(1,-1),(2,-1),(5,-1),(6,2)],R [(1,-1)],R [(4,-1)],R [(8,-1)],R [(9,-1)],R [(4,-1),(13,2)],R [(4,1),(13,-2)],R [(3,-1),(12,2)],R [(0,-1),(3,1),(12,-2)],R [(2,-1)],R [(1,-8),(3,-20),(4,8)],R [(17,-1)],R [(0,-4),(4,1),(17,-1)],R [(5,-1)],R [(0,-1),(5,1)],R [(4,-1),(14,4)],R [(4,1),(14,-4)],R [(1,-1),(3,-1),(4,2),(5,-1),(18,2)],R [(1,1),(3,1),(4,-2),(5,1),(18,-2)],R [(6,-1),(16,2)],R [(6,1),(16,-2)],R [(1,-1),(3,-1),(4,2),(5,-1),(6,-1),(20,4)],R [(1,1),(3,1),(4,-2),(5,1),(6,1),(20,-4)],R [(4,-1)]] ?_ (by decide +kernel)
 . intro _ hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
   rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
   . rcases f17 with h|h|h
     . exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     . exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     . exact ⟨_,.tail _ (.tail _ (.head _)),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
   . rcases f19 with h|h
     . exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     . exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
   . rcases f21 with h|h
     . exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     . exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
   . rcases f22 with h|h|h
     . exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     . exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     . exact ⟨_,.tail _ (.tail _ (.head _)),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
   . rcases f30 with h|h|h
     . exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     . exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     . exact ⟨_,.tail _ (.tail _ (.head _)),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
   . rcases hq with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩
     . exact ⟨_,.head _,V (by simp only [termsVal,evalAt];omega),V (by simp only [termsVal,evalAt];omega),V (by simp only [termsVal,evalAt];omega),V (by simp only [termsVal,evalAt];omega),trivial⟩
     . exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];omega),V (by simp only [termsVal,evalAt];omega),V (by simp only [termsVal,evalAt];omega),trivial⟩
     . exact ⟨_,.tail _ (.tail _ (.head _)),V (by simp only [termsVal,evalAt];omega),V (by simp only [termsVal,evalAt];omega),V (by simp only [termsVal,evalAt];omega),trivial⟩
   . rcases hext62 with h|h|h|⟨h1,h2,h3⟩|⟨h1,h2,h3⟩
     . exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     . exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     . exact ⟨_,.tail _ (.tail _ (.head _)),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     . exact ⟨_,.tail _ (.tail _ (.tail _ (.head _))),V (by simp only [termsVal,evalAt];linarith only [h1]),V (by simp only [termsVal,evalAt];linarith only [h2]),V (by simp only [termsVal,evalAt];linarith only [h3]),trivial⟩
     . exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.head _)))),V (by simp only [termsVal,evalAt];linarith only [h1]),V (by simp only [termsVal,evalAt];linarith only [h2]),V (by simp only [termsVal,evalAt];linarith only [h3]),trivial⟩
 . (refine ⟨V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,trivial⟩ <;> simp only [termsVal,evalAt])
   . linarith only [bad]
   . linarith only [f3.1]
   . linarith only [f3.2]
   . linarith only [f4.1]
   . linarith only [f4.2]
   . linarith only [f5]
   . linarith only [f6.1]
   . linarith only [f6.2]
   . linarith only [f7]
   . linarith only [f8]
   . linarith only [f9]
   . linarith only [f10]
   . linarith only [f11.1]
   . linarith only [f11.2]
   . linarith only [f12.1]
   . linarith only [f12.2]
   . linarith only [f13]
   . linarith only [f14]
   . linarith only [f15]
   . linarith only [f16]
   . linarith only [f18.1]
   . linarith only [f18.2]
   . linarith only [f32.1]
   . linarith only [f32.2]
   . linarith only [f33.1]
   . linarith only [f33.2]
   . linarith only [f34.1]
   . linarith only [f34.2]
   . linarith only [f35.1]
   . linarith only [f35.2]
   . linarith only [f112]
theorem cert76 {h:ℤ} {l:ℕ} (level:h=4) (jl:3<=l/\l<=4):
 uik76 ⟨288026,1732940,-37148,-31736,-1695782,2132230,0⟩ ulU4Geo76 h l:=by
 subst h
 intro k a H ρ τ y t φ i m s dv
 have cap:=s.kind
 interval_cases k
 .have v:=uDJP76 s dv jl
  norm_num [ulU4Geo76,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 .have v:=uDJQ76 s dv jl
  norm_num [ulU4Geo76,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 .have v:=uDJR76 s dv jl
  by_cases ap : (1:ℤ) <= a <;> norm_num [ulU4Geo76,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 .have v:=uDJS76 s dv jl
  norm_num [ulU4Geo76,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 .have v:=uDJT76 s dv jl
  norm_num [ulU4Geo76,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
end ProximityPrize.SubmissionBinaryLower.ufn.J60
