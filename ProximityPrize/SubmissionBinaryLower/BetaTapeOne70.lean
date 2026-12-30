import ProximityPrize.SubmissionBinaryLower.BetaReceiptDefs76
import ProximityPrize.SubmissionBinaryLower.TerminalCompanion6407
import ProximityPrize.SubmissionBinaryLower.BetaLocal0Step63
import ProximityPrize.SubmissionBinaryLower.Beta9bOne69
import ProximityPrize.SubmissionBinaryLower.BetaReceiptFourPlain76
set_option Elab.async false
set_option linter.all false
private def _x0 (a s d:Nat):Nat:=Nat.xor a (Nat.shiftLeft d s)
private def _x2 (a s1 d1 s2 d2:Nat):Nat:=Nat.xor (Nat.xor a (Nat.shiftLeft d1 s1)) (Nat.shiftLeft d2 s2)
private def _xL (a k s d:Nat):Nat:=Nat.xor (Nat.shiftLeft a k) (Nat.shiftLeft d s)
private def _xR (a k s d:Nat):Nat:=Nat.xor (Nat.shiftRight a k) (Nat.shiftLeft d s)
private def _h0:=0x1812d0039cddd70a249a12003870f50440e0c0ba4183983cffaa0e48a88fb438d1684800e2c0db67c38a0117
private def _h1:=0xb9a1e039e1ea0880e76bef0299604b400e87775c28917343c0e183d41103811a1d420e60f3fea83922a23ed0e340db67c38a0117
private def _h2:=0xddd70a183d41103840452f00e5c3d411039102e9060e6059eca838e2a23ed0e281342403891684800e200db67c3870116
private def _h3:=0x1892f3c12641bbae038622c3f80e15ea08803842297800e5c5d20c038d01511f68122c4b6ef4389b424000e206db3e03870816
private def _h4:=0x5a120039addd70a183d41103830452f00e480ba41838d167b2a0e2c4ea30c38a04d0900e240db67c3870116
private def _h5:=0x2e9060e6f775c2880f50440e0c4ea30c3902a23ed0e3c13424038d1684800e300db67c389011a
private def _h6:=0x1812d0039ccf239e0e6c1154cc3884c91540e0c4d09003980291f22e12534ace8438e7096800e3044906c389051a
private def _h7:=0x3833e9039c887d080e6c3775c038821b8bf0e60804ab0397f504400e500a88fb4048ee165040e30db67c0389101a
private def _h8:=0x109e8803a3ddd70a183d411038106a5d00e540f9060392247efb0e40b143f038f07da800e300db67c387011f
private def _h9:=0x72d0800eaff25e003aaddd70a2489c7003860f50440e0ce5a10039e7e4bc00e6c18c6e03987e43410e544c49a03932c50fc0e3c0db67c38a0124
private def _ha:=0x427a200ed8d4ba003b1ddd70a242d1bf03821a97400e040f90603a63d00810e54b143f038f2271c00e340db67c38a0124
private def _hb:=0x109e8803a8ddd70a243d411038306a5d00e580f9060394247efb0e44b143f039007da800e340db67c38a0124
private def _hc:=0xc61a9c0ece79eec03ae06eeb80e24ad11203834f3dd80e0442be143981f20c00e50058a1f8049101138e0012346db3e038a0824
private def _hd:=0xc76e600ea017b4fbd84a70455330e253245503831a97400e584dd1e0394dd94ec0e3eb0e30038d02f69f7b122c44906c38a0524
private def _he:=0x89c7000e83775c2882271c00e183d411038444e3800e58114bc039d31c2040e509957603902269410e34279eec38c0352e80e2c0db67c389011c
private def _hf:=0xddd70a2027e2e03870f50440e0c114bc039d0352e80e491fcefc39103e4180e40b143f038c2271c00e280db67c389011c
private def _hg:=0x857c283a4427a200e8da974003a2ddd70a206a5d003860f50440e0cd4ba003960452f00e5479ed603902c50fc0e341f6a0038a10af850e640db67c389011c
private def _hh:=0x44e3800e5f775c2842271c00e0c3d41103812271c00e409957603982269410e38b143f038a0352e80e240db67c3850116
private def _hi:=0xac0e4504aa018dcc2812987c83003a506eeb80e25ea0880384016287e01244f4020439001138e00123c6db3e038a0824
private def _hj:=0xf402043ab427a200ea80f90603a5ddd70a242d1bf03870f50440e10b143f03912271c00e3c0db67c38a0124
private def _hk:=0x560722812a40e1bde304a6032cbc1412946eeb8038901ea088012100ac0e45049b058a1f8012451fcefc390044e3800123db6cf8038a2024
private def _hl:=0x709ce20ea1d112ec3b0215f0a0eb8f3dac03a501bbae0e2491fbec3861ea0880e0c42be1439f384e710e756287e03922064850e3c1b6cf838a0224
private def _hm:=0x65cd2084a82269410ebcc7e6843a51f6a000e8c0ddd703895498800e18f50440383cb9a410e74352e8039ab143f00e4436d9f038a0424
private def _hn:=0x30c460039dddd70a185eccf03850f50440e081944c03983cffb80e480883a439015fc380e3858160038c6188c00e280db67c387011c
private def _ho:=0x1944c00e8b775c286099d540e081944c039a05b2f00e040d30903940430470e4457f0e038f1605800e300db67c387011c
private def _hp:=0x1f1cce03b21ea0880ec5a912703afddd70a245816003863e399c0e8c1944c03a10f50440e041ff3ac39a798b980e58a9541439415fc380e440db67c38a012b
private def _hq:=0x3775c2890f50440e0c1944c03a11605800e6c1381c039a15fc380e580883a439415fc380e440db67c38a012b
private def _hr:=0xc311803ba0651300ee7775c2891107480e203d41103831862300e700ea1503991641470ec057f0e03910764300e3c0db67c38a012b
private def _hs:=0x4e07003b8ddd70a243d41103830651300e8457f0e03960220e90e5057f0e03911605800e3c0db67c38a012b
private def _ht:=0x142f802e07050e2601180715070f400b
private def _hu:=0x2e2f682e07050e260318072d070f340b
private def _hv:=0x1030142f102e08030800011a080b
private def _hw:=0x2300105022601020101012d010f
private def _hx:=0x2300c2e012c012601020101060b
private def _hy:=0x230102e01050226010201010115010f080b
private def _hz:=0x630082e022c0105022603020301012d010f040b
private def _hA:=0x23102300232012c012601020101012d
private def _hB:=0x651300edf775c2890f50440e0c1381c039a0220e90eb458160038f15fc380ea80db67c38a012b
private def _hC:=0x12104e03b20299850e2412f3903852df0cc0e1025e7203a94e25a00e9806975c3ad02034d40125907d2a039246cd640e3c29237438a032b
private def _hD:=0xc311800e8d6cde403a2ddd70a261847203880f50440e0d86230039a0452f00e84ea15003965f67d70e9057f0e038f1605800e340db67c38a0120
private def _hE:=0x1944c03a2ddd70a243d41103840452f00e843d411039615fc380e4c0883a439115fc380e3c1381c038e1605800e340db67c38a0120
private def _hF:=0x4e07003a82c0b000e9c1944c03a5ddd70a245816003860f50440e10114bc03a12555c40e584f925c39215fc380e400db67c38a0120
private def _hG:=0xb02c003a70651300e97775c2891605800e183d41103830452f00e8458160039613e4970e481381c038e15fc380e7c0db67c38a0120
private def _hH:=0x47b5d004a70299850e2412f39039d0d30900e70b7c3303830cf8d00e5df5f8b03960c90d50e4907d2a03904210800e3429237438a0320
private def _hI:=0x651300eb3775c2890f50440e0c114bc03a21381c00e581381c03940220e90e9057f0e03900283c00e340db67c38a0120
private def _hJ:=0x4308e4049bddd70a103d41103816188c00e4c1944c03923a85400e417d9f5c38d15fc380e285816003888611c80e180db67c3850118
private def _hK:=0x5b37900e77775c2840f50440e04065130394256f340e3c10c11c38d15fc380e2c5816003881a61200e580db67c3850118
private def _hL:=0x1e7fdc3a630c4600e8c4844003a2ddd70a24441d203880f50440e0c6188c039b03a8540e6057f0e03910764300e3c0db67c38a0121
private def _hM:=0xa954143a63e399c0e94b02c003a4ddd70a245816003860f50440e101944c039c07fceb0e5de62e6039515fc380e440db67c38a0121
private def _hN:=0x1b7b4603ab1db1cc0e880ddd703893d41100e0cdbda3039b0568090e602d68c03963ae1540e555fc3803914275dc0e3c36d9f038a0421
private def _hO:=0x36f68c0e989531f03a30651300e8b775c2890f50440e101e7fdc3970220e90e4c57f0e03911605800e3c0db67c38a0121
private def _hP:=0x1431a1c12984bce403a20299850e259666403872df0cc0e1079ff7039e0662bb0e4d07d2a03914210800e3c29237438a0321
private def _hQ:=0x3d41103a30651300ea7775c2890f50440e101381c03970220e90e4c58160038f15fc380e800db67c38a0121
private def _hR:=0x42a022901070105021e0113010f
private def _hS:=0x102810271429080301170800080b
private def _hT:=0xfeaafc04a76624210e958623003a92c38500e881843843896b31dc0e0c9c0e0039899e5880e44043cc40048f01fd55f8122c5ffd6438a0721
private def _hU:=0x10230c07051e0f130110080b
private def _hV:=0x602316070a05141e0a1301100a0f300b
private def _hW:=0x102301070105021d0114010f080b
private def _hX:=0x82710260825041d0403040004130110
open ProximityPrize.SubmissionBinaryLower.CutSumF
section ProofsBetaTapeOne70
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 12500000
private theorem uDJb {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0  ≤  315536*((8*a+20*ρ-8*τ))+1475712*(H)-190726*(y)-1473322*(τ)+2761709*((ucQ 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))+6291243:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol⟩:=s.z rfl
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ ∧ 0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f1 : 0 ≤ (a+y+ρ-2*τ)-a-y-ρ+2*τ ∧ 0 ≤ -((a+y+ρ-2*τ)-a-y-ρ+2*τ) := by omega
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f7 : 0 ≤ a := by clear * - ha;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f11 : 0 ≤ (τ)-2*(τ/2) ∧ 0 ≤ 1-(τ)+2*(τ/2) := by omega
 have f12 : 0 ≤ (ρ)-2*(ρ/2) ∧ 0 ≤ 1-(ρ)+2*(ρ/2) := by omega
 have f13 : 0 ≤ H+1 := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ)+12 := by clear * - d;omega
 have f15 : 0 ≤ (ucQ 1 τ) := by unfold ucQ;split_ifs <;> omega
 have f16 : 0 ≤ (ucQ 1 τ)-τ+1 := by unfold ucQ;split_ifs <;> omega
 have f18 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f19 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+16 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+13 ∨ 0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+20 := by clear * - hp;omega
 have f21 : 0 ≤ τ-1 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a+13 := by clear * - pol;omega
 have f22 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)-a ∨ 0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H+(16) := by clear * - pol;omega
 have f98 : 0 ≤ (ucQ 1 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f111 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 ≤ τ := by exact s.ht
 have f102 : 0 ≤ 1-τ ∨ 0 ≤ τ-3 ∨ 0 ≤ (ucQ 1 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 ≤ -1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)-190726*(y)-1473322*(τ)+2761709*((ucQ 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))+6291243) := by clear * - bad64;omega
 exact _go 120 (_B 4 (_B 2 (_B 1 (_L (a%2)) (_L (a))) (_B 3 (_L (i)) (_L (m)))) (_B 6 (_B 5 (_L (H)) (_L (ρ))) (_B 7 (_L (τ)) (_B 8 (_L (((ucQ 1 τ)))) (_L (y)))))) (_B 8 (_B 4 (_B 2 (_B 1 (_L (_le (_n 0) (_v 0))) (_L (_le (_n 0) (_s (_n 1) (_v 0))))) (_B 3 (_L (_le (_n 0) (_s (_v 1) (_v 0)))) (_L (_le (_n 0) (_v 1))))) (_B 6 (_B 5 (_L (_le (_n 0) (_v 2))) (_L (_le (_n 0) (_v 3)))) (_B 7 (_L (_le (_n 0) (_a (_v 4) (_n 1)))) (_L (_le (_n 0) (_a (_s (_a (_m 8 (_v 1)) (_m 20 (_v 5))) (_m 8 (_v 6))) (_n 12))))))) (_B 12 (_B 10 (_B 9 (_L (_le (_n 0) (_v 7))) (_L (_le (_n 0) (_a (_s (_v 7) (_v 6)) (_n 1))))) (_B 11 (_L (_le (_n 0) (_v 8))) (_L (_le (_n 0) (_s (_n 1) (_v 8)))))) (_B 14 (_B 13 (_L (_al (_bo (_le (_n 0) (_g (_v 6))) (_le (_n 0) (_g (_v 8)))) (_bo (_le (_n 0) (_s (_v 6) (_n 1))) (_le (_n 0) (_s (_v 8) (_n 1)))))) (_L (_al (_le (_n 0) (_g (_v 6))) (_al (_le (_n 0) (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 5))) (_m 8 (_v 6))) (_v 1))) (_le (_n 0) (_a (_a (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 5))) (_m 8 (_v 6))) (_m 4 (_v 1))) (_m 4 (_v 4))) (_n 16))))))) (_B 15 (_L (_le (_n 0) (_s (_g (_n 1)) (_a (_s (_a (_a (_a (_s (_s (_a (_m 315536 (_s (_a (_m 8 (_v 1)) (_m 20 (_v 5))) (_m 8 (_v 6)))) (_m 1475712 (_v 4))) (_m 190726 (_v 8))) (_m 1473322 (_v 6))) (_m 2761709 (_v 7))) (_m 56791 (_v 2))) (_m 224671 (_v 3))) (_m 1003588 (_v 0))) (_n 6291243))))) (_B 16 (_L _0) (_L _0)))))) (_J 12 (_V 9 0xddd70a103d411038102e9060e3c59eca838c2a23ed0e201342403871684800e180db67c385010e) (_E (_v 5) (-1) (_J 13 (_Z 12 13) (_J 13 (_V 10 0x1812d003900610e10e11acc7703812684800e34517ca838b76d9a60e26c087543889d9f800e185ffd64385070e) (_V 10 0xe12d00390ddd70a103d411038105a1200e34255828c02e9060e2ca88fb43880200000e1c0db67c385010e))) (_V 10 0x624bcf049006eeb80e108b0fe03837a82200e085d20c038b01511f6812244b6ef4387b424000e186db3e0385080e))) 15 ⟨⟨⟨⟨f4.1,f4.2⟩,⟨f5,f7⟩⟩,⟨⟨f9,f10⟩,⟨f13,f14⟩⟩⟩,⟨⟨⟨f15,f16⟩,⟨f18.1,f18.2⟩⟩,⟨⟨f19,f22⟩,⟨bad,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)

private theorem uDJc {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0  ≤  315536*((8*a+20*ρ-8*τ))+1475712*(H)-190726*(y)-1473322*(τ)+2761709*((ucQ 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))+3002490:=by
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
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ ∧ 0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f1 : 0 ≤ (a+y+ρ-2*τ)-a-y-ρ+2*τ ∧ 0 ≤ -((a+y+ρ-2*τ)-a-y-ρ+2*τ) := by omega
 have f2 : 0 ≤ (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ) ∧ 0 ≤ -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)) := by omega
 have f3 : 0 ≤ (a%2)-a+2*(a/2) ∧ 0 ≤ -((a%2)-a+2*(a/2)) := by omega
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ -(2*t-a-H-y) := by clear * - tt0;omega
 have f7 : 0 ≤ a := by clear * - ha;omega
 have f8 : 0 ≤ τ := by clear * - ht;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f11 : 0 ≤ (τ)-2*(τ/2) ∧ 0 ≤ 1-(τ)+2*(τ/2) := by omega
 have f13 : 0 ≤ H+1 := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ)+8 := by clear * - d;omega
 have f15 : 0 ≤ (ucQ 1 τ) := by unfold ucQ;split_ifs <;> omega
 have f16 : 0 ≤ (ucQ 1 τ)-τ+1 := by unfold ucQ;split_ifs <;> omega
 have f17 : 0 ≤ 1-τ ∨ 0 ≤ τ-3 ∨ 0 ≤ (ucQ 1 τ)-τ := by unfold ucQ;split_ifs <;> omega
 have f18 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f19 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+12 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+11 ∨ 0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+15 := by clear * - hp;omega
 have f21 : 0 ≤ τ-1 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a+11 := by clear * - pol;omega
 have f22 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)-a ∨ 0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H+(12) := by clear * - pol;omega
 have f25 : 0 ≤ (8*a+20*ρ-8*τ)+7 ∨ 0 ≤ H-a-1 ∧ 0 ≤ τ-1 := by clear * - d pos;omega
 have f26 : 0 ≤ (8*a+20*ρ-8*τ)-(-3) ∨ 0 ≤ (-5)-(8*a+20*ρ-8*τ) ∨ 0 ≤ τ-(1) ∨ 0 ≤ (-1)-τ ∨ 0 ≤ a-(8) ∨ 0 ≤ (6)-a ∨ 0 ≤ H-5 := by clear * - first;omega
 have f98 : 0 ≤ (ucQ 1 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f111 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 ≤ τ := by exact s.ht
 have f102 : 0 ≤ 1-τ ∨ 0 ≤ τ-3 ∨ 0 ≤ (ucQ 1 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 ≤ -1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)-190726*(y)-1473322*(τ)+2761709*((ucQ 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))+3002490) := by clear * - bad64;omega
 exact _go 120 (_B 5 (_B 2 (_B 1 (_L (a%2)) (_L (a))) (_B 3 (_L (a/2)) (_B 4 (_L (t)) (_L (H))))) (_B 8 (_B 6 (_L (y)) (_B 7 (_L (τ)) (_L (i)))) (_B 9 (_L (m)) (_B 10 (_L (ρ)) (_L (((ucQ 1 τ)))))))) (_B 17 (_B 8 (_B 4 (_B 2 (_B 1 (_L (_le (_n 0) (_a (_s (_v 0) (_v 1)) (_m 2 (_v 2))))) (_L (_le (_n 0) (_g (_a (_s (_v 0) (_v 1)) (_m 2 (_v 2))))))) (_B 3 (_L (_le (_n 0) (_v 0))) (_L (_le (_n 0) (_s (_n 1) (_v 0)))))) (_B 6 (_B 5 (_L (_le (_n 0) (_s (_v 1) (_v 0)))) (_L (_le (_n 0) (_s (_s (_s (_m 2 (_v 3)) (_v 1)) (_v 4)) (_v 5))))) (_B 7 (_L (_le (_n 0) (_g (_s (_s (_s (_m 2 (_v 3)) (_v 1)) (_v 4)) (_v 5))))) (_L (_le (_n 0) (_v 1)))))) (_B 12 (_B 10 (_B 9 (_L (_le (_n 0) (_v 6))) (_L (_le (_n 0) (_v 7)))) (_B 11 (_L (_le (_n 0) (_v 8))) (_L (_le (_n 0) (_a (_v 4) (_n 1)))))) (_B 14 (_B 13 (_L (_le (_n 0) (_a (_s (_a (_m 8 (_v 1)) (_m 20 (_v 9))) (_m 8 (_v 6))) (_n 8)))) (_L (_le (_n 0) (_v 10)))) (_B 15 (_L (_le (_n 0) (_a (_s (_v 10) (_v 6)) (_n 1)))) (_B 16 (_L (_al (_le (_n 0) (_s (_n 1) (_v 6))) (_al (_le (_n 0) (_s (_v 6) (_n 3))) (_le (_n 0) (_s (_v 10) (_v 6)))))) (_L (_le (_n 0) (_v 5)))))))) (_B 25 (_B 21 (_B 19 (_B 18 (_L (_le (_n 0) (_s (_n 1) (_v 5)))) (_L (_al (_bo (_le (_n 0) (_g (_v 6))) (_le (_n 0) (_g (_v 5)))) (_bo (_le (_n 0) (_s (_v 6) (_n 1))) (_le (_n 0) (_s (_v 5) (_n 1))))))) (_B 20 (_L (_al (_le (_n 0) (_s (_v 6) (_n 1))) (_le (_n 0) (_a (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 9))) (_m 8 (_v 6))) (_v 1)) (_n 11))))) (_L (_al (_le (_n 0) (_g (_v 6))) (_al (_le (_n 0) (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 9))) (_m 8 (_v 6))) (_v 1))) (_le (_n 0) (_a (_a (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 9))) (_m 8 (_v 6))) (_m 4 (_v 1))) (_m 4 (_v 4))) (_n 12)))))))) (_B 23 (_B 22 (_L (_al (_le (_n 0) (_a (_s (_a (_m 8 (_v 1)) (_m 20 (_v 9))) (_m 8 (_v 6))) (_n 7))) (_bo (_le (_n 0) (_s (_s (_v 4) (_v 1)) (_n 1))) (_le (_n 0) (_s (_v 6) (_n 1)))))) (_L (_al (_le (_n 0) (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 9))) (_m 8 (_v 6))) (_g (_n 3)))) (_al (_le (_n 0) (_s (_g (_n 5)) (_s (_a (_m 8 (_v 1)) (_m 20 (_v 9))) (_m 8 (_v 6))))) (_al (_le (_n 0) (_s (_v 6) (_n 1))) (_al (_le (_n 0) (_s (_g (_n 1)) (_v 6))) (_al (_le (_n 0) (_s (_v 1) (_n 8))) (_al (_le (_n 0) (_s (_n 6) (_v 1))) (_le (_n 0) (_s (_v 4) (_n 5))))))))))) (_B 24 (_L (_le (_n 0) (_s (_g (_n 1)) (_a (_s (_a (_a (_a (_s (_s (_a (_m 315536 (_s (_a (_m 8 (_v 1)) (_m 20 (_v 9))) (_m 8 (_v 6)))) (_m 1475712 (_v 4))) (_m 190726 (_v 5))) (_m 1473322 (_v 6))) (_m 2761709 (_v 10))) (_m 56791 (_v 7))) (_m 224671 (_v 8))) (_m 1003588 (_v 0))) (_n 3002490))))) (_L _0)))) (_B 29 (_B 27 (_B 26 (_L _0) (_L _0)) (_B 28 (_L _0) (_L _0))) (_B 31 (_B 30 (_L _0) (_L _0)) (_B 32 (_L _0) (_B 33 (_L _0) (_L _0))))))) (_J 18 (_J 21 (_E (_v 4) (-1) (_E (_v 3) (-1) (_V 5 0x21a010701050110010b) (_E (_v 2) 0 (_E (_v 9) (-1) (_V 6 0x141c101b0808080308000115) (_V 10 _h0)) (_E (_v 3) 0 (_V 7 0x21c021b0105010201010110010b) (_E (_v 2) 1 (_E (_s (_a (_m 2 (_v 1)) (_m 5 (_v 9))) (_m 2 (_v 6))) (-1) (_E (_v 9) (-2) (_V 6 0x141f101d0808080308000115) (_V 11 (_x0 _h0 207 0xc096801cf96a120000e000000018d85e000a53a988001))) (_V 9 (_x2 _h0 245 0xc096801ce674aa51570b2ae087 151 0x5509))) (_E (_v 3) 1 (_V 7 0x21e021d0105010201010110010b) (_E (_v 2) 2 (_E (_s (_a (_m 2 (_v 1)) (_m 5 (_v 9))) (_m 2 (_v 6))) (-1) (_E (_v 9) (-3) (_V 6 0x101f14210808080308000115) (_V 12 _h1)) (_V 9 (_x2 _h0 245 0xc096801ce674aa5150cb2ae087 151 0x5509))) (_E (_v 3) 2 (_V 7 0x220021f0105010201010110010b) (_J 19 (_Z 18 19) (_E (_s (_a (_m 2 (_v 1)) (_m 5 (_v 9))) (_m 2 (_v 6))) (-1) (_J 22 (_V 2 0x4210116) (_J 22 (_V 6 0x22001190106011601130118) (_J 22 (_Z 18 22) (_J 22 (_Z 22 8) (_J 22 (_V 3 0x42101160113) (_J 22 (_V 5 0x2200119010601160118) (_Z 22 25))))))) (_V 9 (_x2 _h0 245 0xc096801ce674aa5150eb2ae087 151 0x5509))))))))))) (_E (_v 3) 0 (_V 11 (_x0 _h1 93 0x5cd0f01c05f14433370f6f00805ece25155d1b260860c323c00041701a800a0633340014613128001)) (_E (_v 2) 0 (_V 12 (_x0 _h1 113 0x5a4ed0ecc598bd0433280f16c5c7f265a70b08122608500d85e000c1701a800a01b86200005509)) (_E (_v 9) (-2) (_J 19 (_Z 18 19) (_E (_v 2) 1 (_V 6 0x101d141c0808080308000115) (_V 11 (_x0 _h1 113 0x5cd0f01cbdfc0433d1656780805ece25155744c608509f256000e1701a80090c7a2200005509)))) (_V 11 (_x2 _h1 277 0x5cd0f01ff2af0433fa14d780813b67e0007 146 0x429d4c4000063d11)))))) (_Z 18 25)) (_J 21 (_E (_v 3) 0 (_E (_s (_a (_m 2 (_v 1)) (_m 5 (_v 9))) (_m 2 (_v 6))) (-2) (_V 2 0x41a0115) (_E (_v 9) 0 (_V 7 0x141b10190805011508180812080b) (_V 10 0x624bcf049b06eeb80e248b0fe03877a82200e104b6ef43951748300e4405447da048eb424000e2c6db3e038a0817))) (_E (_s (_a (_m 2 (_v 1)) (_m 5 (_v 9))) (_m 2 (_v 6))) (-2) (_V 2 0x41a0115) (_E (_s (_a (_a (_v 1) (_v 5)) (_v 9)) (_m 2 (_v 6))) (-1) (_J 15 (_V 11 0xbd27d40e6d7e6e1039a871b000e640a6614389438d800e18b7c33038470df420e6005c85e7848f7e6bc70e3429237438a0317) (_J 15 (_V 9 (_x2 _h0 245 0xc096801ce674aa51578b2ae087 92 0x92f57690074000000003)) (_V 9 (_x0 _h0 93 0xc096801ce674aa51578b2ae087000000000022838a0051f0b560006000000001)))) (_E (_v 9) (-1) (_J 20 (_Z 18 20) (_J 20 (_V 10 0x1812d0039c0610e10e25acc7703832684800e50517ca839176d9a60e3ac0875438d9d9f800e2c5ffd6438a0717) (_V 10 0xe12d0039c0800000e6b775c2890f50440e0c16848039409560a480ba4183912a23ed0e340db67c38a0117))) (_V 11 0xadbac30e704b6ef439b5a12000e6406eeb83892d09000e1834910c384117c450e0d16db243915447da0e381b6cf838a0217))))) (_V 10 (_x0 _h0 54 0xbd9c4a2a6fa7ac10e29d4c4000c6753100160000000024aa120001c398b2e0000495040007)))) 24 ⟨⟨⟨⟨⟨f3.1,f3.2⟩,⟨f4.1,f4.2⟩⟩,⟨⟨f5,f6.1⟩,⟨f6.2,f7⟩⟩⟩,⟨⟨⟨f8,f9⟩,⟨f10,f13⟩⟩,⟨⟨f14,f15⟩,⟨f16,⟨f17,f18.1⟩⟩⟩⟩⟩,⟨⟨⟨⟨f18.2,f19⟩,⟨f21,f22⟩⟩,⟨⟨f25,f26⟩,⟨bad,_r0⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)

private theorem uDJd {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0  ≤  315536*((8*a+20*ρ-8*τ))+1475712*(H)-190726*(y)-1473322*(τ)+2761709*((ucQ 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))-283376*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl
 have hp:=s.umi
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ ∧ 0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f2 : 0 ≤ (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ) ∧ 0 ≤ -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)) := by omega
 have f3 : 0 ≤ (a%2)-a+2*(a/2) ∧ 0 ≤ -((a%2)-a+2*(a/2)) := by omega
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f7 : 0 ≤ a := by clear * - ha;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f13 : 0 ≤ H := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ) := by clear * - d;omega
 have f15 : 0 ≤ (ucQ 1 τ) := by unfold ucQ;split_ifs <;> omega
 have f16 : 0 ≤ (ucQ 1 τ)-τ+1 := by unfold ucQ;split_ifs <;> omega
 have f18 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f19 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+(-4) ∨ 0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+3 ∨ 0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+5 := by clear * - hp;omega
 have f23 : 0 ≤ (8*a+20*ρ-8*τ)-a+0 ∨ 0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H+(-4) := by clear * - pol;omega
 have f25 : 0 ≤ -a ∧ 0 ≤ -(if (1:ℤ) ≤ a then (1:ℤ) else 0) ∨ 0 ≤ a-1 ∧ 0 ≤ (if (1:ℤ) ≤ a then (1:ℤ) else 0)-1 ∧ 0 ≤ 1-(if (1:ℤ) ≤ a then (1:ℤ) else 0) := by split_ifs <;> omega
 have f26 : 0 ≤ 1-(if (1:ℤ) ≤ a then (1:ℤ) else 0) := by split_ifs <;> omega
 have f98 : 0 ≤ (ucQ 1 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f111 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 ≤ τ := by exact s.ht
 have f102 : 0 ≤ 1-τ ∨ 0 ≤ τ-3 ∨ 0 ≤ (ucQ 1 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 ≤ -1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)-190726*(y)-1473322*(τ)+2761709*((ucQ 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))-283376*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0) := by clear * - bad64;omega
 exact _go 120 (_B 6 (_B 3 (_B 1 (_L (a%2)) (_B 2 (_L (a)) (_L (a/2)))) (_B 4 (_L (i)) (_B 5 (_L (m)) (_L (H))))) (_B 9 (_B 7 (_L (ρ)) (_B 8 (_L (τ)) (_L (((ucQ 1 τ)))))) (_B 10 (_L (y)) (_B 11 (_L (((if (1:ℤ) ≤ a then (1:ℤ) else 0)))) (_L (t)))))) (_B 15 (_B 7 (_B 3 (_B 1 (_L (_le (_n 0) (_a (_s (_v 0) (_v 1)) (_m 2 (_v 2))))) (_B 2 (_L (_le (_n 0) (_g (_a (_s (_v 0) (_v 1)) (_m 2 (_v 2)))))) (_L (_le (_n 0) (_v 0))))) (_B 5 (_B 4 (_L (_le (_n 0) (_s (_n 1) (_v 0)))) (_L (_le (_n 0) (_s (_v 1) (_v 0))))) (_B 6 (_L (_le (_n 0) (_v 1))) (_L (_le (_n 0) (_v 3)))))) (_B 11 (_B 9 (_B 8 (_L (_le (_n 0) (_v 4))) (_L (_le (_n 0) (_v 5)))) (_B 10 (_L (_le (_n 0) (_s (_a (_m 8 (_v 1)) (_m 20 (_v 6))) (_m 8 (_v 7))))) (_L (_le (_n 0) (_v 8))))) (_B 13 (_B 12 (_L (_le (_n 0) (_a (_s (_v 8) (_v 7)) (_n 1)))) (_L (_le (_n 0) (_v 9)))) (_B 14 (_L (_le (_n 0) (_s (_n 1) (_v 9)))) (_L (_al (_bo (_le (_n 0) (_g (_v 7))) (_le (_n 0) (_g (_v 9)))) (_bo (_le (_n 0) (_s (_v 7) (_n 1))) (_le (_n 0) (_s (_v 9) (_n 1)))))))))) (_B 22 (_B 18 (_B 16 (_L (_al (_le (_n 0) (_g (_v 7))) (_al (_le (_n 0) (_a (_s (_a (_s (_a (_m 8 (_v 1)) (_m 20 (_v 6))) (_m 8 (_v 7))) (_m 4 (_v 5))) (_m 4 (_v 1))) (_g (_n 4)))) (_al (_le (_n 0) (_a (_s (_s (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 6))) (_m 8 (_v 7))) (_v 1)) (_m 16 (_v 7))) (_m 3 (_v 5))) (_n 3))) (_le (_n 0) (_a (_s (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 6))) (_m 8 (_v 7))) (_m 3 (_v 1))) (_m 32 (_v 7))) (_n 5))))))) (_B 17 (_L (_al (_le (_n 0) (_a (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 6))) (_m 8 (_v 7))) (_v 1)) (_n 0))) (_le (_n 0) (_a (_a (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 6))) (_m 8 (_v 7))) (_m 4 (_v 1))) (_m 4 (_v 5))) (_g (_n 4)))))) (_L (_al (_bo (_le (_n 0) (_g (_v 1))) (_le (_n 0) (_g (_v 10)))) (_bo (_le (_n 0) (_s (_v 1) (_n 1))) (_bo (_le (_n 0) (_s (_v 10) (_n 1))) (_le (_n 0) (_s (_n 1) (_v 10))))))))) (_B 20 (_B 19 (_L (_le (_n 0) (_s (_n 1) (_v 10)))) (_L (_le (_n 0) (_s (_s (_s (_m 2 (_v 11)) (_v 1)) (_v 5)) (_v 9))))) (_B 21 (_L (_le (_n 0) (_s (_a (_a (_v 1) (_v 5)) (_v 9)) (_m 2 (_v 11))))) (_L (_le (_n 0) (_v 7)))))) (_B 26 (_B 24 (_B 23 (_L (_le (_n 0) (_s (_g (_n 1)) (_a (_s (_s (_a (_a (_a (_s (_s (_a (_m 315536 (_s (_a (_m 8 (_v 1)) (_m 20 (_v 6))) (_m 8 (_v 7)))) (_m 1475712 (_v 5))) (_m 190726 (_v 9))) (_m 1473322 (_v 7))) (_m 2761709 (_v 8))) (_m 56791 (_v 3))) (_m 224671 (_v 4))) (_m 1003588 (_v 0))) (_m 283376 (_v 10))) (_n 0))))) (_L _0)) (_B 25 (_L _0) (_L _0))) (_B 28 (_B 27 (_L _0) (_L _0)) (_B 29 (_L _0) (_L _0)))))) (_J 17 (_J 14 (_V 11 _h2) (_J 15 (_Z 14 15) (_J 15 (_E (_v 6) 0 (_V 4 0x14190811080e0109) (_V 11 _h3)) (_J 15 (_V 11 (_x0 _h2 72 0x2e03500010b02b400502c0ad0006063996005c83dbf000028caeb001cbbcdf40033272b)) (_V 11 (_x0 _h2 92 0x487d00010b02b400502c0ad0006063996005e57b7f000028caeb001cbbcdf4003)))))) (_J 14 (_J 16 (_E (_v 11) 0 (_V 5 0x21a0111010c01080113) (_E (_v 6) (-1) (_E (_v 11) 1 (_V 7 0x101c141b080c0109080808150813) (_E (_v 2) 1 (_V 13 (_x2 _h2 206 0xb4240039d2d09000e7000000002a8480001c4b59c00170b02b4000c6e1200001 56 0x7)) (_V 12 (_x0 _h2 92 0x26848039d0000000014bfc000700826000582c0ad000306399600205248b00173c58c70010bbcdf4003)))) (_V 11 (_x0 _h2 92 0xbd9c4a1652364c1020b02b400502c0ad0003246d8600245248b001716dc470010bbcdf4003)))) (_V 11 (_x0 _h2 74 0x1c0000000051c1204000018e65800814922c005cf1631c0042ef37d000c571b))) (_J 16 (_J 15 (_Z 14 15) (_J 15 (_E (_v 5) 1 (_E (_v 11) 1 (_E (_v 0) 0 (_V 11 (_x0 _h2 74 0x34a1d385938d93040800000000f1c1204000018e65801714922c000cf1631c001177853000c571b)) (_E (_v 6) 0 (_V 7 0x141d0e1b01100719080e07080713) (_V 11 (_x0 _h3 215 0x20000000000b083b00032c0ad0002d7fa330003)))) (_V 12 (_x0 _h2 56 0x9a120039bcdd70a1656364c1020b02b400502c0ad0003063996005c0141b00033c58c700045de14c00305c6c0007))) (_V 10 _h4)) (_J 15 (_V 11 (_x0 _h2 72 0x7000000003c2e0350000063996005c83dbf000028caeb001cbbcdf40033272b)) (_V 11 (_x0 _h2 92 0x7000000003c0487d0000063996005e57b7f000028caeb001cbbcdf4003))))) (_E (_v 5) 1 (_E (_v 11) 1 (_E (_v 0) 0 (_V 11 (_x2 _h4 207 0x1ea0881ce65a9c50b3d1e4e08f0e090200240104c0001 54 0x1e4b40001)) (_E (_v 6) 0 (_V 11 (_x2 _h4 333 0x3025a0073a0d09 54 0xb4826007419c9f00051141c5001cbbcdf4003)) (_V 11 (_x0 _h3 215 0x20000000000b083b00032c0ad0002d7fa330003)))) (_V 12 (_x2 _h4 188 0x9a120039b1000000e6b2d4e285958d9304142c0ad001100826000085309 54 0x5e4b4001d))) (_V 10 _h4))))) 23 ⟨⟨⟨⟨f3.1,⟨f3.2,f4.1⟩⟩,⟨⟨f4.2,f5⟩,⟨f7,f9⟩⟩⟩,⟨⟨⟨f10,f13⟩,⟨f14,f15⟩⟩,⟨⟨f16,f18.1⟩,⟨f18.2,f19⟩⟩⟩⟩,⟨⟨⟨f20,⟨f23,f25⟩⟩,⟨⟨f26,f111.1⟩,⟨f111.2,f112⟩⟩⟩,⟨⟨⟨bad,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)

private theorem uDJe {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0  ≤  315536*((8*a+20*ρ-8*τ))+1475712*(H)-190726*(y)-1473322*(τ)+2761709*((ucQ 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))-3936928:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ ∧ 0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f13 : 0 ≤ H := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ)-16 := by clear * - d;omega
 have f15 : 0 ≤ (ucQ 1 τ) := by unfold ucQ;split_ifs <;> omega
 have f16 : 0 ≤ (ucQ 1 τ)-τ+1 := by unfold ucQ;split_ifs <;> omega
 have f17 : 0 ≤ 1-τ ∨ 0 ≤ τ-3 ∨ 0 ≤ (ucQ 1 τ)-τ := by unfold ucQ;split_ifs <;> omega
 have f18 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f19 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0 ≤ a-1 ∧ 0 ≤ -(a-1) := by clear * - sim;omega
 have f98 : 0 ≤ (ucQ 1 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f111 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 ≤ τ := by exact s.ht
 have f117 : 0 ≤ -τ ∨ 0 ≤ τ-2 ∨ 0 ≤ -ρ ∨ 0 ≤ ρ-2 ∨ 0 ≤ H-1 := by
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
 have f102 : 0 ≤ 1-τ ∨ 0 ≤ τ-3 ∨ 0 ≤ (ucQ 1 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 ≤ -1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)-190726*(y)-1473322*(τ)+2761709*((ucQ 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))-3936928) := by clear * - bad64;omega
 exact _go 120 (_B 5 (_B 2 (_B 1 (_L (a%2)) (_L (i))) (_B 3 (_L (m)) (_B 4 (_L (H)) (_L (a))))) (_B 7 (_B 6 (_L (ρ)) (_L (τ))) (_B 8 (_L (((ucQ 1 τ)))) (_B 9 (_L (y)) (_L (t)))))) (_B 10 (_B 5 (_B 2 (_B 1 (_L (_le (_n 0) (_v 0))) (_L (_le (_n 0) (_s (_n 1) (_v 0))))) (_B 3 (_L (_le (_n 0) (_v 1))) (_B 4 (_L (_le (_n 0) (_v 2))) (_L (_le (_n 0) (_v 3)))))) (_B 7 (_B 6 (_L (_le (_n 0) (_s (_s (_a (_m 8 (_v 4)) (_m 20 (_v 5))) (_m 8 (_v 6))) (_n 16)))) (_L (_le (_n 0) (_v 7)))) (_B 8 (_L (_le (_n 0) (_a (_s (_v 7) (_v 6)) (_n 1)))) (_B 9 (_L (_al (_le (_n 0) (_s (_n 1) (_v 6))) (_al (_le (_n 0) (_s (_v 6) (_n 3))) (_le (_n 0) (_s (_v 7) (_v 6)))))) (_L (_le (_n 0) (_v 8))))))) (_B 15 (_B 12 (_B 11 (_L (_le (_n 0) (_s (_n 1) (_v 8)))) (_L (_al (_bo (_le (_n 0) (_g (_v 6))) (_le (_n 0) (_g (_v 8)))) (_bo (_le (_n 0) (_s (_v 6) (_n 1))) (_le (_n 0) (_s (_v 8) (_n 1))))))) (_B 13 (_L (_le (_n 0) (_s (_v 4) (_n 1)))) (_B 14 (_L (_le (_n 0) (_g (_s (_v 4) (_n 1))))) (_L (_le (_n 0) (_s (_s (_s (_m 2 (_v 9)) (_v 4)) (_v 3)) (_v 8))))))) (_B 17 (_B 16 (_L (_le (_n 0) (_s (_a (_a (_v 4) (_v 3)) (_v 8)) (_m 2 (_v 9))))) (_L (_al (_le (_n 0) (_g (_v 6))) (_al (_le (_n 0) (_s (_v 6) (_n 2))) (_al (_le (_n 0) (_g (_v 5))) (_al (_le (_n 0) (_s (_v 5) (_n 2))) (_le (_n 0) (_s (_v 3) (_n 1))))))))) (_B 18 (_L (_le (_n 0) (_s (_g (_n 1)) (_s (_s (_a (_a (_a (_s (_s (_a (_m 315536 (_s (_a (_m 8 (_v 4)) (_m 20 (_v 5))) (_m 8 (_v 6)))) (_m 1475712 (_v 3))) (_m 190726 (_v 8))) (_m 1473322 (_v 6))) (_m 2761709 (_v 7))) (_m 56791 (_v 1))) (_m 224671 (_v 2))) (_m 1003588 (_v 0))) (_n 3936928))))) (_B 19 (_L _0) (_L _0)))))) (_J 11 (_V 9 0xddd70a083d411038102e9060e4859eca838b2a23ed0e181342403851684800e100db67c3830111) (_J 16 (_Z 16 11) (_J 16 (_J 8 (_Z 16 8) (_J 8 (_V 9 0xddd70a083d411038102e9060e284ea30c3882a23ed0e1c1342403851684800e100db67c3830111) (_V 9 0xddd70a083d411038102e9060e28a88fb438804d0900e145a120038413a8c30e400db67c3830111))) (_J 16 (_V 4 0x80d080b01051410) (_J 16 (_V 10 0x1bbae03827a82200e0675186038c1748300e2805447da048712dbbd0e16d0900038401892f3c12406db3e03830811) (_E (_v 9) 1 (_V 5 0x213010c01120110010e) (_V 11 0x2d09000e4f775c2820f50440e045a120038d196d860e2859eca838713a8c30e181342403851684800e3c0db67c3830111))))))) 18 ⟨⟨⟨⟨f4.1,f4.2⟩,⟨f9,⟨f10,f13⟩⟩⟩,⟨⟨f14,f15⟩,⟨f16,⟨f17,f18.1⟩⟩⟩⟩,⟨⟨⟨f18.2,f19⟩,⟨f21.1,⟨f21.2,f111.1⟩⟩⟩,⟨⟨f111.2,f117⟩,⟨bad,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)

private theorem uDJf {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0  ≤  315536*((8*a+20*ρ-8*τ))+1475712*(H)-190726*(y)-1473322*(τ)+2761709*((ucQ 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))+0:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have ext0:=s.uuO
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ ∧ 0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f1 : 0 ≤ (a+y+ρ-2*τ)-a-y-ρ+2*τ ∧ 0 ≤ -((a+y+ρ-2*τ)-a-y-ρ+2*τ) := by omega
 have f2 : 0 ≤ (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ) ∧ 0 ≤ -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)) := by omega
 have f3 : 0 ≤ (a%2)-a+2*(a/2) ∧ 0 ≤ -((a%2)-a+2*(a/2)) := by omega
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ -(2*t-a-H-y) := by clear * - tt0;omega
 have f7 : 0 ≤ a := by clear * - ha;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f11 : 0 ≤ (τ)-2*(τ/2) ∧ 0 ≤ 1-(τ)+2*(τ/2) := by omega
 have f12 : 0 ≤ (ρ)-2*(ρ/2) ∧ 0 ≤ 1-(ρ)+2*(ρ/2) := by omega
 have f13 : 0 ≤ H := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ) := by clear * - d;omega
 have f15 : 0 ≤ (ucQ 1 τ) := by unfold ucQ;split_ifs <;> omega
 have f16 : 0 ≤ (ucQ 1 τ)-τ+1 := by unfold ucQ;split_ifs <;> omega
 have f17 : 0 ≤ 1-τ ∨ 0 ≤ τ-3 ∨ 0 ≤ (ucQ 1 τ)-τ := by unfold ucQ;split_ifs <;> omega
 have f18 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - yl yh;omega
 have f19 : 0 ≤ -τ ∨ 0 ≤ -y := by clear * - yu;omega
 have f20 : 0 ≤ τ-1 ∨ 0 ≤ -(a%2) ∨ 0 ≤ (8*a+20*ρ-8*τ)-1 := by have hn70:=s.ht;clear * - do0 hn70;omega
 have f21 : 0 ≤ (8*a+20*ρ-8*τ)-a+3*y ∨ 0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H := by clear * - pol;omega
 have f23 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)-1 ∨ 0 ≤ -(a%2) ∨ 0 ≤ -ρ-2 ∧ 0 ≤ 3*a-8*τ := by clear * - pos d;omega
 have f29 : 0 ≤ (8*a+20*ρ-8*τ)-1 ∨ 0 ≤ τ-1 ∨ 0 ≤ -a := by have hn70:=s.ht;clear * - d e0 hn70;omega
 have f30 : 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a-4*y ∨ 0 ≤ (8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H ∨ 0 ≤ (8*a+20*ρ-8*τ)+5*y-3*a-32*τ := by clear * - ext0;omega
 have f98 : 0 ≤ (ucQ 1 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f111 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 ≤ τ := by exact s.ht
 have f102 : 0 ≤ 1-τ ∨ 0 ≤ τ-3 ∨ 0 ≤ (ucQ 1 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 ≤ -1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)-190726*(y)-1473322*(τ)+2761709*((ucQ 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))+0) := by clear * - bad64;omega
 exact _go 120 (_B 6 (_B 3 (_B 1 (_L (a%2)) (_B 2 (_L (a)) (_L (a/2)))) (_B 4 (_L (t)) (_B 5 (_L (H)) (_L (y))))) (_B 9 (_B 7 (_L (i)) (_B 8 (_L (m)) (_L (ρ)))) (_B 10 (_L (ρ/2)) (_B 11 (_L (τ)) (_L (((ucQ 1 τ)))))))) (_B 17 (_B 8 (_B 4 (_B 2 (_B 1 (_L (_le (_n 0) (_a (_s (_v 0) (_v 1)) (_m 2 (_v 2))))) (_L (_le (_n 0) (_g (_a (_s (_v 0) (_v 1)) (_m 2 (_v 2))))))) (_B 3 (_L (_le (_n 0) (_v 0))) (_L (_le (_n 0) (_s (_n 1) (_v 0)))))) (_B 6 (_B 5 (_L (_le (_n 0) (_s (_v 1) (_v 0)))) (_L (_le (_n 0) (_s (_s (_s (_m 2 (_v 3)) (_v 1)) (_v 4)) (_v 5))))) (_B 7 (_L (_le (_n 0) (_g (_s (_s (_s (_m 2 (_v 3)) (_v 1)) (_v 4)) (_v 5))))) (_L (_le (_n 0) (_v 1)))))) (_B 12 (_B 10 (_B 9 (_L (_le (_n 0) (_v 6))) (_L (_le (_n 0) (_v 7)))) (_B 11 (_L (_le (_n 0) (_s (_v 8) (_m 2 (_v 9))))) (_L (_le (_n 0) (_a (_s (_n 1) (_v 8)) (_m 2 (_v 9))))))) (_B 14 (_B 13 (_L (_le (_n 0) (_v 4))) (_L (_le (_n 0) (_s (_a (_m 8 (_v 1)) (_m 20 (_v 8))) (_m 8 (_v 10)))))) (_B 15 (_L (_le (_n 0) (_v 11))) (_B 16 (_L (_le (_n 0) (_a (_s (_v 11) (_v 10)) (_n 1)))) (_L (_al (_le (_n 0) (_s (_n 1) (_v 10))) (_al (_le (_n 0) (_s (_v 10) (_n 3))) (_le (_n 0) (_s (_v 11) (_v 10))))))))))) (_B 26 (_B 21 (_B 19 (_B 18 (_L (_le (_n 0) (_v 5))) (_L (_le (_n 0) (_s (_n 1) (_v 5))))) (_B 20 (_L (_al (_le (_n 0) (_g (_v 10))) (_le (_n 0) (_g (_v 5))))) (_L (_al (_le (_n 0) (_s (_v 10) (_n 1))) (_al (_le (_n 0) (_g (_v 0))) (_le (_n 0) (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 8))) (_m 8 (_v 10))) (_n 1)))))))) (_B 23 (_B 22 (_L (_al (_le (_n 0) (_a (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 8))) (_m 8 (_v 10))) (_v 1)) (_m 3 (_v 5)))) (_le (_n 0) (_a (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 8))) (_m 8 (_v 10))) (_m 4 (_v 1))) (_m 4 (_v 4)))))) (_L (_al (_le (_n 0) (_g (_v 10))) (_al (_le (_n 0) (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 8))) (_m 8 (_v 10))) (_n 1))) (_al (_le (_n 0) (_g (_v 0))) (_bo (_le (_n 0) (_s (_g (_v 8)) (_n 2))) (_le (_n 0) (_s (_m 3 (_v 1)) (_m 8 (_v 10)))))))))) (_B 24 (_L (_al (_le (_n 0) (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 8))) (_m 8 (_v 10))) (_n 1))) (_al (_le (_n 0) (_s (_v 10) (_n 1))) (_le (_n 0) (_g (_v 1)))))) (_B 25 (_L (_al (_le (_n 0) (_s (_s (_a (_s (_a (_m 8 (_v 1)) (_m 20 (_v 8))) (_m 8 (_v 10))) (_m 4 (_v 4))) (_m 4 (_v 1))) (_m 4 (_v 5)))) (_al (_le (_n 0) (_s (_s (_s (_a (_s (_a (_m 8 (_v 1)) (_m 20 (_v 8))) (_m 8 (_v 10))) (_m 3 (_v 5))) (_v 1)) (_m 16 (_v 10))) (_m 3 (_v 4)))) (_le (_n 0) (_s (_s (_a (_s (_a (_m 8 (_v 1)) (_m 20 (_v 8))) (_m 8 (_v 10))) (_m 5 (_v 5))) (_m 3 (_v 1))) (_m 32 (_v 10))))))) (_L (_le (_n 0) (_v 10))))))) (_B 30 (_B 28 (_B 27 (_L (_le (_n 0) (_s (_g (_n 1)) (_a (_s (_a (_a (_a (_s (_s (_a (_m 315536 (_s (_a (_m 8 (_v 1)) (_m 20 (_v 8))) (_m 8 (_v 10)))) (_m 1475712 (_v 4))) (_m 190726 (_v 5))) (_m 1473322 (_v 10))) (_m 2761709 (_v 11))) (_m 56791 (_v 6))) (_m 224671 (_v 7))) (_m 1003588 (_v 0))) (_n 0))))) (_L _0)) (_B 29 (_L _0) (_L _0))) (_B 32 (_B 31 (_L _0) (_L _0)) (_B 33 (_L _0) (_B 34 (_L _0) (_L _0))))))) (_E (_v 5) 0 (_E (_s (_a (_a (_v 1) (_v 5)) (_v 8)) (_m 2 (_v 10))) (-1) (_E (_v 10) 0 (_V 10 0x2f7ce7839d4c91540e700a66143882df0cc0e110f59083917e6bc70e3849170438d438d800e30292374389031a) (_E (_v 8) 0 (_J 21 (_J 16 (_V 5 0xd1e071c011504110610) (_J 16 (_V 9 _h5) (_V 9 (_x0 _h5 130 0x450714006df3e0c2e52364c10b1cf887004c00000001f)))) (_J 22 (_Z 22 29) (_J 22 (_J 16 (_V 5 0xc1e081c011608110810) (_J 16 (_V 9 (_x0 _h5 93 0x2ef0a60031cc597003e5de6fa001)) (_V 9 (_x0 _h5 92 0x1141c5001b7cf830b948d93042c73e21c0132ef37d0064bbcdf401d)))) (_J 22 (_V 10 0xe12d0039e09560a740ba41839bddd70a203d411039605a1200e54a88fb438e0200000e340db67c389011a) (_V 4 0x141c041f1411010d))))) (_V 10 0x624bcf049e1748300e6c1bbae038822c3f80e1dea088038401511f68123c4b6ef438db424000e306db3e0389081a))) (_J 21 (_J 20 (_J 24 (_V 10 (_x2 _h5 293 0x3025a01ce07319 72 0x40d2bc0083a2abb006cbbcdf40031e965)) (_J 24 (_V 10 (_x2 _h5 295 0x3b42007382a9f 74 0x17d90300205964ec01b2ef37d000cd575)) (_V 10 _h6))) (_J 20 (_J 23 (_J 24 (_V 10 _h7) (_J 24 (_V 10 0x3833e9039c03bb6b38126d84384038886e2fc0e60062479bc49706b31dc0125049bedec048e0b6ea0f4123005ffd640489701a) (_V 10 0x3833e9039c02aa7128126d154cc03882cf6540e600523e45c49704c91540125034ace84048e070968001230044906c0489501a))) (_J 23 (_J 24 (_V 10 (_x2 _h5 293 0x3025a01ce07319 72 0xccc28006c0e86540072573a9006cbbcdf40031e965)) (_J 24 (_V 10 (_x2 _h5 295 0x3b42007382a9f 74 0x2c861001b2fd215001c95cea401b2ef37d000cd575)) (_V 10 (_x0 _h6 138 0x17f4c5001b11d3b2207257758de87)))) (_V 10 (_x0 _h7 62 0xe0cf44c1d40a4fa1e469896d0ad7e2c3b0d12c546d2452a25e555cea4071a436955de263e24b4107)))) (_E (_v 1) 0 (_V 10 (_x0 _h7 62 0x17be7dcddd38d4cb1cde02946dd9626217f322c4b6d2452a21f58f9bd39796a09ceec22a3e24b4107)) (_E (_v 3) 0 (_V 5 0x21e011d01050111010c) (_E (_v 10) 0 (_J 24 (_V 11 0x9d5e260e7eb67e0039e545f2a0e6c18438438856cfc00e19acc77038311b3f00e604000003950126fb7b12385ffd64389071a) (_J 24 (_E (_v 2) 0 (_V 12 (_x2 _h5 295 0x16848007402cf6541cf968480073c3709 55 0x33a9880029b3e038026794eda0078000000032794eda001)) (_E (_v 9) (-1) (_E (_v 3) 1 (_V 8 0x28211022080501140811080c140b0819) (_V 11 (_x2 _h5 294 0x59eca839f09a1200e885309 72 0xb80d4001473e21c0132ef37d0068bbcdf400307377))) (_V 12 (_x2 _h5 312 0x3025a003a14d09000e80f3fea839f 55 0x30c8f00009a96218022000000000892a080002ed9f80003)))) (_V 11 (_x0 _h5 54 0x738d8039e296d860e6f7cf830b95ac67043800000000017785300200000000010cc2400006544958015)))) (_J 24 (_V 10 (_x0 _h5 72 0x40255839f1afbd6001f4574b0b948d93042c73e21c01329bf81005cbbcdf40031e965)) (_J 24 (_V 10 (_x0 _h5 74 0x3c7ad60e7c160518007ca718c2e52364c10b1cf887004cb948b40172ef37d000cd575)) (_V 10 (_x0 _h6 132 0x18b6ac88185043d54e6262684240bd795013d026c3b4569b8182b06e1c3))))))))) (_J 20 (_V 10 (_x2 _h5 292 0x604b4039c1812d 72 0x40d2bc0053a2abb006cbbcdf40031e965)) (_J 20 (_V 10 (_x2 _h7 298 0xe02f6baa7e761c74307 92 0x37545bb0003f7a67ede423208b1f0703)) (_E (_v 1) 0 (_V 10 (_x0 _h7 62 0x17be7dcddd38d4cb1cde02946dd9626217f322c4b6d2452a21f58f9bd39796a09ceec22a3e24b4107)) (_E (_v 3) 0 (_V 5 0x21e011d01050111010c) (_E (_v 10) 0 (_V 11 (_x2 _h5 294 0x59eca839f1684800e783309 55 0x824080028e7c43802651e6fa00d0368480032794eda001)) (_V 10 (_x0 _h5 72 0x40255839f1afbd6001f1cb370b948d93042c73e21c01329bf810068bbcdf40031e965))))))))) (_E (_v 3) 0 (_V 5 0x21c011b01070105010c) (_J 19 (_J 20 (_Z 19 20) (_J 20 (_J 23 (_V 9 (_x0 _h5 92 0xdf3e0c2e7c351c11f000000005c174fa400328caeb0074bbcdf4003)) (_J 23 (_Z 19 23) (_V 11 (_x0 _h5 54 0xb4240039cddd70a205a19a42058d5957047c00000001705d3e9000ccd39ac01d2ef37d000c495040001)))) (_E (_s (_a (_a (_v 1) (_v 5)) (_v 8)) (_m 2 (_v 10))) 1 (_V 11 0xbd27d40e761c6c0039c70df420e6c0a6614388438d800e18b7c33038417e6e10e5005c85e784937e6bc70e38292374389031a) (_E (_v 8) (-1) (_E (_v 9) (-1) (_E (_v 1) 2 (_V 4 0x820141e01140819) (_E (_s (_a (_m 2 (_v 1)) (_m 5 (_v 8))) (_m 2 (_v 10))) 0 (_V 2 0x4210114) (_V 9 (_x2 _h5 275 0x23568c01d 92 0x174fa400328caeb0074bbcdf4003)))) (_V 3 0x21f011e010a)) (_V 11 (_x0 _h5 55 0xc096801cf1684800739be7c185c5eeeb821e33a9880028e7c4380262db88e00e0ede8b003e794eda001)))))) (_Z 19 27)))) 27 ⟨⟨⟨⟨⟨f3.1,f3.2⟩,⟨f4.1,f4.2⟩⟩,⟨⟨f5,f6.1⟩,⟨f6.2,f7⟩⟩⟩,⟨⟨⟨f9,f10⟩,⟨f12.1,f12.2⟩⟩,⟨⟨f13,f14⟩,⟨f15,⟨f16,f17⟩⟩⟩⟩⟩,⟨⟨⟨⟨f18.1,f18.2⟩,⟨f19,f20⟩⟩,⟨⟨f21,f23⟩,⟨f29,⟨f30,f112⟩⟩⟩⟩,⟨⟨⟨bad,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)

theorem uBYh {j:ℕ} (lev:True) :
 uAC6 ⟨315536,1475712,0,-190726,-1473322,2761709,0⟩ ulU 1 5 j:=by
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
  by_cases ap : (1:ℤ) ≤ a <;> norm_num [ulU,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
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
private theorem uDJV {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2 ≤ j) :
 0  ≤  217832*((8*a+20*ρ-8*τ))+2257344*(H)-255000*(y)-2255169*(τ)+2904316*((ucQ 2 τ))+56791*(i)+224671*(m)-1003588*((a%2))+6291243:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol⟩:=s.z rfl
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ ∧ 0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f1 : 0 ≤ (a+y+ρ-2*τ)-a-y-ρ+2*τ ∧ 0 ≤ -((a+y+ρ-2*τ)-a-y-ρ+2*τ) := by omega
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ -(2*t-a-H-y) := by clear * - tt0;omega
 have f7 : 0 ≤ a := by clear * - ha;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f11 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ -(τ-2*(τ/2)) := by clear * - dv;omega
 have f12 : 0 ≤ (ρ)-2*(ρ/2) ∧ 0 ≤ 1-(ρ)+2*(ρ/2) := by omega
 have f13 : 0 ≤ H+1 := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ)+12 := by clear * - d;omega
 have f15 : 0 ≤ (ucQ 2 τ) := by unfold ucQ;split_ifs <;> omega
 have f16 : 0 ≤ (ucQ 2 τ)-τ+2 := by unfold ucQ;split_ifs <;> omega
 have f17 : 0 ≤ 3-τ ∨ 0 ≤ τ-5 ∨ 0 ≤ (ucQ 2 τ)-τ := by unfold ucQ;split_ifs <;> omega
 have f19 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+16 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+13 ∨ 0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+20 := by clear * - hp;omega
 have f22 : 0 ≤ τ-1 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a+13 := by clear * - pol;omega
 have f23 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)-a ∨ 0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H+(16) := by clear * - pol;omega
 have f27 : 0 ≤ ((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2) ∧ 0 ≤ 1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2) := by omega
 have f28 : 0 ≤ ((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2) ∧ 0 ≤ -(((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)) := by omega
 have f29 : 0 ≤ (((a+y+ρ-2*τ+t)/2))-2*((a+y+ρ-2*τ+t)/4) ∧ 0 ≤ 1-(((a+y+ρ-2*τ+t)/2))+2*((a+y+ρ-2*τ+t)/4) := by omega
 have f32 : 0 ≤ (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1) ∧ 0 ≤ -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)) := by omega
 have f33 : 0 ≤ (t+4*τ-y)-(t+4*τ-y) ∧ 0 ≤ -((t+4*τ-y)-(t+4*τ-y)) := by omega
 have f34 : 0 ≤ (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ)) ∧ 0 ≤ -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))) := by omega
 have f36 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ)+t ∨ 0 ≤ 2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.2
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f37 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ ((a+y+ρ-2*τ+t)/2) ∨ 0 ≤ 2*((a+y+ρ-2*τ+t)/4)-((a+y+ρ-2*τ+t)/2) := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).shifted lev |>.1
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f97 : 0 ≤ 1-τ ∨ 0 ≤ τ-3 ∨ 0 ≤ 1-t ∨ 0 ≤ t-3 ∨ 0 ≤ 3-a-y ∨ 0 ≤ a+y-5 ∨ 0 ≤ ρ-1 ∨ 0 ≤ -ρ-1 ∨ 0 ≤ -y-1 ∨ 0 ≤ y-2 := by have q0:=info.jet74 lev; clear * - q0; by_contra! bad; apply q0 <;> omega
 have f98 : 0 ≤ (ucQ 2 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f110 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ 2*(τ/2)-τ := by clear * - dv; omega
 have f111 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 ≤ τ := by exact s.ht
 have f113 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear * - xx;omega
 have f114 : 0 ≤ t-2*(t/2) ∧ 0 ≤ 2*(t/2)-t := by have xx:=info.floor.secondEven lev;clear * - xx;omega
 have f104 : 0 ≤ 3-τ ∨ 0 ≤ τ-5 ∨ 0 ≤ (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f108 : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 ≤ -1-(217832*((8*a+20*ρ-8*τ))+2257344*(H)-255000*(y)-2255169*(τ)+2904316*((ucQ 2 τ))+56791*(i)+224671*(m)-1003588*((a%2))+6291243) := by clear * - bad64;omega
 exact _go 120 (_B 8 (_B 4 (_B 2 (_B 1 (_L (a%2)) (_L (a))) (_B 3 (_L (t)) (_L (H)))) (_B 6 (_B 5 (_L (y)) (_L (i))) (_B 7 (_L (m)) (_L (τ))))) (_B 12 (_B 10 (_B 9 (_L (τ/2)) (_L (ρ))) (_B 11 (_L (ρ/2)) (_L (((ucQ 2 τ)))))) (_B 14 (_B 13 (_L ((a+y+ρ-2*τ+t)/2)) (_L ((a+y+ρ-2*τ+t)/4))) (_B 15 (_L ((a+y+ρ-2*τ)/2)) (_L (t/2)))))) (_B 21 (_B 10 (_B 5 (_B 2 (_B 1 (_L (_le (_n 0) (_v 0))) (_L (_le (_n 0) (_s (_n 1) (_v 0))))) (_B 3 (_L (_le (_n 0) (_s (_v 1) (_v 0)))) (_B 4 (_L (_le (_n 0) (_s (_s (_s (_m 2 (_v 2)) (_v 1)) (_v 3)) (_v 4)))) (_L (_le (_n 0) (_g (_s (_s (_s (_m 2 (_v 2)) (_v 1)) (_v 3)) (_v 4)))))))) (_B 7 (_B 6 (_L (_le (_n 0) (_v 1))) (_L (_le (_n 0) (_v 5)))) (_B 8 (_L (_le (_n 0) (_v 6))) (_B 9 (_L (_le (_n 0) (_s (_v 7) (_m 2 (_v 8))))) (_L (_le (_n 0) (_g (_s (_v 7) (_m 2 (_v 8)))))))))) (_B 15 (_B 12 (_B 11 (_L (_le (_n 0) (_s (_v 9) (_m 2 (_v 10))))) (_L (_le (_n 0) (_a (_s (_n 1) (_v 9)) (_m 2 (_v 10)))))) (_B 13 (_L (_le (_n 0) (_a (_v 3) (_n 1)))) (_B 14 (_L (_le (_n 0) (_a (_s (_a (_m 8 (_v 1)) (_m 20 (_v 9))) (_m 8 (_v 7))) (_n 12)))) (_L (_le (_n 0) (_v 11)))))) (_B 18 (_B 16 (_L (_le (_n 0) (_a (_s (_v 11) (_v 7)) (_n 2)))) (_B 17 (_L (_al (_le (_n 0) (_s (_n 3) (_v 7))) (_al (_le (_n 0) (_s (_v 7) (_n 5))) (_le (_n 0) (_s (_v 11) (_v 7)))))) (_L (_le (_n 0) (_v 4))))) (_B 19 (_L (_le (_n 0) (_s (_n 1) (_v 4)))) (_B 20 (_L (_al (_bo (_le (_n 0) (_g (_v 7))) (_le (_n 0) (_g (_v 4)))) (_bo (_le (_n 0) (_s (_v 7) (_n 1))) (_le (_n 0) (_s (_v 4) (_n 1)))))) (_L (_al (_le (_n 0) (_g (_v 7))) (_al (_le (_n 0) (_a (_s (_a (_s (_a (_m 8 (_v 1)) (_m 20 (_v 9))) (_m 8 (_v 7))) (_m 4 (_v 3))) (_m 4 (_v 1))) (_n 16))) (_al (_le (_n 0) (_a (_s (_s (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 9))) (_m 8 (_v 7))) (_v 1)) (_m 16 (_v 7))) (_m 3 (_v 3))) (_n 13))) (_le (_n 0) (_a (_s (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 9))) (_m 8 (_v 7))) (_m 3 (_v 1))) (_m 32 (_v 7))) (_n 20)))))))))))) (_B 31 (_B 26 (_B 23 (_B 22 (_L (_al (_le (_n 0) (_g (_v 7))) (_al (_le (_n 0) (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 9))) (_m 8 (_v 7))) (_v 1))) (_le (_n 0) (_a (_a (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 9))) (_m 8 (_v 7))) (_m 4 (_v 1))) (_m 4 (_v 3))) (_n 16)))))) (_L (_le (_n 0) (_s (_a (_s (_a (_a (_v 1) (_v 4)) (_v 9)) (_m 2 (_v 7))) (_v 2)) (_m 2 (_v 12)))))) (_B 24 (_L (_le (_n 0) (_a (_s (_n 1) (_a (_s (_a (_a (_v 1) (_v 4)) (_v 9)) (_m 2 (_v 7))) (_v 2))) (_m 2 (_v 12))))) (_B 25 (_L (_le (_n 0) (_s (_v 12) (_m 2 (_v 13))))) (_L (_le (_n 0) (_a (_s (_n 1) (_v 12)) (_m 2 (_v 13)))))))) (_B 28 (_B 27 (_L (_al (_le (_n 0) (_g (_v 7))) (_al (_le (_n 0) (_s (_g (_v 2)) (_n 1))) (_al (_le (_n 0) (_s (_s (_s (_n 1) (_v 1)) (_v 9)) (_m 6 (_v 7)))) (_al (_le (_n 0) (_s (_g (_a (_a (_a (_m 4 (_v 1)) (_m 3 (_v 4))) (_m 4 (_v 9))) (_n 1))) (_n 1))) (_al (_le (_n 0) (_s (_g (_s (_a (_v 2) (_m 4 (_v 7))) (_v 4))) (_n 1))) (_al (_le (_n 0) (_s (_g (_a (_s (_a (_v 2) (_m 4 (_v 7))) (_v 4)) (_s (_a (_a (_v 1) (_v 4)) (_v 9)) (_m 2 (_v 7))))) (_n 1))) (_al (_le (_n 0) (_a (_s (_a (_a (_v 1) (_v 4)) (_v 9)) (_m 2 (_v 7))) (_v 2))) (_le (_n 0) (_s (_s (_m 2 (_v 12)) (_s (_a (_a (_v 1) (_v 4)) (_v 9)) (_m 2 (_v 7)))) (_v 2))))))))))) (_L (_le (_n 0) (_s (_s (_a (_a (_v 1) (_v 4)) (_v 9)) (_m 2 (_v 7))) (_m 2 (_v 14)))))) (_B 29 (_L (_le (_n 0) (_s (_m 2 (_v 14)) (_s (_a (_a (_v 1) (_v 4)) (_v 9)) (_m 2 (_v 7)))))) (_B 30 (_L (_le (_n 0) (_s (_v 2) (_m 2 (_v 15))))) (_L (_le (_n 0) (_s (_m 2 (_v 15)) (_v 2)))))))) (_B 36 (_B 33 (_B 32 (_L (_le (_n 0) (_s (_g (_n 1)) (_a (_s (_a (_a (_a (_s (_s (_a (_m 217832 (_s (_a (_m 8 (_v 1)) (_m 20 (_v 9))) (_m 8 (_v 7)))) (_m 2257344 (_v 3))) (_m 255000 (_v 4))) (_m 2255169 (_v 7))) (_m 2904316 (_v 11))) (_m 56791 (_v 5))) (_m 224671 (_v 6))) (_m 1003588 (_v 0))) (_n 6291243))))) (_L _0)) (_B 34 (_L _0) (_B 35 (_L _0) (_L _0)))) (_B 39 (_B 37 (_L _0) (_B 38 (_L _0) (_L _0))) (_B 40 (_L _0) (_B 41 (_L _0) (_L _0))))))) (_J 19 (_V 9 (_xR _h2 76 0 0x507b6e800dcb4e4140022eb9fa005854a70800308522d00181ef43c00e179b)) (_E (_v 8) 0 (_V 3 0x22101130109) (_E (_v 14) (-2) (_E (_v 9) 0 (_J 16 (_V 6 0xc23102208200810010d081c) (_J 16 (_J 21 (_Z 19 21) (_J 21 (_V 10 0x109e8803a30610e10e19acc7703811a97400e546cf2a03925fed5d0e4004d8db9048ff11c400e305ffd64387071f) (_V 10 _h8))) (_V 10 (_x2 _h8 313 0xa36aac001 56 0x541c8001cbed390002272c1300743884f00030e3d3b001)))) (_E (_v 8) 1 (_V 11 (_x2 _h8 352 0x7a01020e9 54 0x416b8001027d650017000000000020b81c01e0e213c000ceb6804005)) (_J 16 (_V 3 0x22401100108) (_J 16 (_E (_v 8) 2 (_V 3 0x22501100109) (_E (_v 10) 0 (_J 21 (_Z 19 21) (_J 21 (_V 12 0x213d1003a6bfdaba0e941843843866b31dc0e046a5d003951b3ca80e4804d8db9048ff11c400e3109e88038b5fed5d0e205ffd64387071f) (_V 12 (_x0 _h8 56 0x213d1003a648fdf60e967eb4a85ac8d93041c27d6500140541c8001cbed39001d23a47b0071b8ab7000423a47b001)))) (_E (_v 14) (-5) (_E (_v 7) 6 (_V 11 (_x0 _h8 55 0x215f0a1d4634730000a0000000020b5c000813eb2800b8000000000105c0e00f87109e00068b4140003)) (_E (_v 8) 3 (_V 3 0x12802290109) (_J 21 (_Z 19 21) (_J 21 (_V 11 (_x2 _h8 223 0x279eec1d4cfd6950b411e7e08202568c00000bee7 56 0x82e07007c3884f00030e3d3b001)) (_V 11 (_x2 _h8 223 0x279eec1d4cfd6950b5d2cee08206aa7000000bee7 56 0x82e07007ce5db700030e3d3b001)))))) (_V 12 0x857c283a7e889760e9806eeb838605de730e147a82203821877b50e496287e038f44e3800e31d112ec38a10af850e6c1b6cf8387021f)))) (_V 10 0x3186a703a306eeb80e193cf7603822b44480e047c8300392016287e0124042be1438d01138e0012306db3e0387081f))))) (_E (_v 13) (-1) (_J 26 (_Z 19 26) (_J 26 (_V 5 0x1050103021a0120010c) (_J 26 (_V 6 0x2221021011a0112011b0808) (_J 26 (_V 6 0x8221021011a0112041b0808) (_J 26 (_V 13 (_x0 _h8 56 0x84f4400e88100c66f84a1ddd70a18dccd99d0b0cf399d903a1a461299fc97f9de46e54c6058dcb809af53f4959c3c988d06565f1c1)) (_J 26 (_V 13 (_x0 _h8 56 0x161c0d01288100c66f84a1ddd70a18dccd99d0b0cf399d903a1a461299fc97f9de46e54c6058dcb809af53c8330e3c988d06565f1c1)) (_J 26 (_V 4 0x423011a02190117) (_V 15 (_x0 _h8 56 0x1b99920128c058703404a28fe77e0e87775c2863733240e0c3c48f8b81cdbb9f04734e7350018098ec4001cbed39001c7dda1f007272c25001440293f001))))))))) (_E (_v 9) (-1) (_J 21 (_Z 19 21) (_J 21 (_J 20 (_Z 19 20) (_J 20 (_V 10 (_x2 _h8 312 0x7 92 0x400000000023acfa007c20b81c001)) (_J 20 (_V 11 0x427a200e90069953c84a10610e10e19acc7703811a97400e506cf2a0392013636e412380503880048cd32a790e205ffd64387071f) (_V 11 0xc76e600e9017b4fbd84a10455330e193245503811a97400e504dd1e0392dd94ec0e3ab0e30038c02f69f7b122044906c387051f)))) (_V 10 (_x2 _h8 312 0x7 92 0x23acfa007c20b81c001)))) (_E (_v 1) 1 (_V 14 (_x0 _h8 56 0x1247fc03a50109e880128e3f9df83a1ddd70a1885fda8b87ac8d93041e2e901001944dff0000d91fd40000082e070078b5913000340293f001)) (_E (_v 15) 0 (_V 6 0x426012501030120010c021e) (_V 14 0x1c273883a67444bb0e910af8503a301bbae0e1891fbec3841ea0880e04857c2839810af850e58f3dac039258a1f80e3c81921438c384e710e741b6cf8387021f)))))))) 32 ⟨⟨⟨⟨⟨f4.1,f4.2⟩,⟨f5,⟨f6.1,f6.2⟩⟩⟩,⟨⟨f7,f9⟩,⟨f10,⟨f11.1,f11.2⟩⟩⟩⟩,⟨⟨⟨f12.1,f12.2⟩,⟨f13,⟨f14,f15⟩⟩⟩,⟨⟨f16,⟨f17,f19.1⟩⟩,⟨f19.2,⟨f20,f21⟩⟩⟩⟩⟩,⟨⟨⟨⟨f23,f27.1⟩,⟨f27.2,⟨f29.1,f29.2⟩⟩⟩,⟨⟨f36,f113.1⟩,⟨f113.2,⟨f114.1,f114.2⟩⟩⟩⟩,⟨⟨⟨bad,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)

private theorem uDJW {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2 ≤ j) :
 0  ≤  217832*((8*a+20*ρ-8*τ))+2257344*(H)-255000*(y)-2255169*(τ)+2904316*((ucQ 2 τ))+56791*(i)+224671*(m)-1003588*((a%2))+3002490:=by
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
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ ∧ 0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f1 : 0 ≤ (a+y+ρ-2*τ)-a-y-ρ+2*τ ∧ 0 ≤ -((a+y+ρ-2*τ)-a-y-ρ+2*τ) := by omega
 have f2 : 0 ≤ (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ) ∧ 0 ≤ -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)) := by omega
 have f3 : 0 ≤ (a%2)-a+2*(a/2) ∧ 0 ≤ -((a%2)-a+2*(a/2)) := by omega
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ -(2*t-a-H-y) := by clear * - tt0;omega
 have f7 : 0 ≤ a := by clear * - ha;omega
 have f8 : 0 ≤ τ := by clear * - ht;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f11 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ -(τ-2*(τ/2)) := by clear * - dv;omega
 have f13 : 0 ≤ H+1 := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ)+8 := by clear * - d;omega
 have f15 : 0 ≤ (ucQ 2 τ) := by unfold ucQ;split_ifs <;> omega
 have f16 : 0 ≤ (ucQ 2 τ)-τ+2 := by unfold ucQ;split_ifs <;> omega
 have f17 : 0 ≤ 3-τ ∨ 0 ≤ τ-5 ∨ 0 ≤ (ucQ 2 τ)-τ := by unfold ucQ;split_ifs <;> omega
 have f18 : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (ucQ 2 τ)-τ := by unfold ucQ;split_ifs <;> omega
 have f19 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+12 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+11 ∨ 0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+15 := by clear * - hp;omega
 have f22 : 0 ≤ τ-1 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a+11 := by clear * - pol;omega
 have f26 : 0 ≤ (8*a+20*ρ-8*τ)+7 ∨ 0 ≤ H-a-1 ∧ 0 ≤ τ-1 := by clear * - d pos;omega
 have f31 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * - ze;omega
 have f32 : 0 ≤ t-2*(t/2) ∧ 0 ≤ -(t-2*(t/2)) := by clear * - te;omega
 have f33 : 0 ≤ ((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2) ∧ 0 ≤ 1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2) := by omega
 have f34 : 0 ≤ ((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2) ∧ 0 ≤ -(((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)) := by omega
 have f35 : 0 ≤ (((a+y+ρ-2*τ+t)/2))-2*((a+y+ρ-2*τ+t)/4) ∧ 0 ≤ 1-(((a+y+ρ-2*τ+t)/2))+2*((a+y+ρ-2*τ+t)/4) := by omega
 have f38 : 0 ≤ (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1) ∧ 0 ≤ -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)) := by omega
 have f39 : 0 ≤ (t+4*τ-y)-(t+4*τ-y) ∧ 0 ≤ -((t+4*τ-y)-(t+4*τ-y)) := by omega
 have f40 : 0 ≤ (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ)) ∧ 0 ≤ -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))) := by omega
 have f42 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ)+t ∨ 0 ≤ 2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.2
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f43 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ ((a+y+ρ-2*τ+t)/2) ∨ 0 ≤ 2*((a+y+ρ-2*τ+t)/4)-((a+y+ρ-2*τ+t)/2) := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).shifted lev |>.1
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f97 : 0 ≤ 1-τ ∨ 0 ≤ τ-3 ∨ 0 ≤ 1-t ∨ 0 ≤ t-3 ∨ 0 ≤ 3-a-y ∨ 0 ≤ a+y-5 ∨ 0 ≤ ρ-1 ∨ 0 ≤ -ρ-1 ∨ 0 ≤ -y-1 ∨ 0 ≤ y-2 := by have q0:=info.jet74 lev; clear * - q0; by_contra! bad; apply q0 <;> omega
 have f98 : 0 ≤ (ucQ 2 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f110 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ 2*(τ/2)-τ := by clear * - dv; omega
 have f111 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 ≤ τ := by exact s.ht
 have f113 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear * - xx;omega
 have f114 : 0 ≤ t-2*(t/2) ∧ 0 ≤ 2*(t/2)-t := by have xx:=info.floor.secondEven lev;clear * - xx;omega
 have f104 : 0 ≤ 3-τ ∨ 0 ≤ τ-5 ∨ 0 ≤ (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f108 : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 ≤ -1-(217832*((8*a+20*ρ-8*τ))+2257344*(H)-255000*(y)-2255169*(τ)+2904316*((ucQ 2 τ))+56791*(i)+224671*(m)-1003588*((a%2))+3002490) := by clear * - bad64;omega
 exact _go 120 (_B 8 (_B 4 (_B 2 (_B 1 (_L (a%2)) (_L (a))) (_B 3 (_L (a/2)) (_L (t)))) (_B 6 (_B 5 (_L (H)) (_L (y))) (_B 7 (_L (τ)) (_L (i))))) (_B 12 (_B 10 (_B 9 (_L (m)) (_L (τ/2))) (_B 11 (_L (ρ)) (_L (((ucQ 2 τ)))))) (_B 14 (_B 13 (_L ((a+y+ρ-2*τ)/2)) (_L (t/2))) (_B 15 (_L ((a+y+ρ-2*τ+t)/2)) (_L ((a+y+ρ-2*τ+t)/4)))))) (_B 27 (_B 13 (_B 6 (_B 3 (_B 1 (_L (_le (_n 0) (_a (_s (_v 0) (_v 1)) (_m 2 (_v 2))))) (_B 2 (_L (_le (_n 0) (_g (_a (_s (_v 0) (_v 1)) (_m 2 (_v 2)))))) (_L (_le (_n 0) (_v 0))))) (_B 4 (_L (_le (_n 0) (_s (_n 1) (_v 0)))) (_B 5 (_L (_le (_n 0) (_s (_v 1) (_v 0)))) (_L (_le (_n 0) (_s (_s (_s (_m 2 (_v 3)) (_v 1)) (_v 4)) (_v 5))))))) (_B 9 (_B 7 (_L (_le (_n 0) (_g (_s (_s (_s (_m 2 (_v 3)) (_v 1)) (_v 4)) (_v 5))))) (_B 8 (_L (_le (_n 0) (_v 1))) (_L (_le (_n 0) (_v 6))))) (_B 11 (_B 10 (_L (_le (_n 0) (_v 7))) (_L (_le (_n 0) (_v 8)))) (_B 12 (_L (_le (_n 0) (_s (_v 6) (_m 2 (_v 9))))) (_L (_le (_n 0) (_g (_s (_v 6) (_m 2 (_v 9)))))))))) (_B 20 (_B 16 (_B 14 (_L (_le (_n 0) (_a (_v 4) (_n 1)))) (_B 15 (_L (_le (_n 0) (_a (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_n 8)))) (_L (_le (_n 0) (_v 11))))) (_B 18 (_B 17 (_L (_le (_n 0) (_a (_s (_v 11) (_v 6)) (_n 2)))) (_L (_al (_le (_n 0) (_s (_n 3) (_v 6))) (_al (_le (_n 0) (_s (_v 6) (_n 5))) (_le (_n 0) (_s (_v 11) (_v 6))))))) (_B 19 (_L (_al (_le (_n 0) (_s (_n 7) (_v 6))) (_al (_le (_n 0) (_s (_v 6) (_n 9))) (_le (_n 0) (_s (_v 11) (_v 6)))))) (_L (_le (_n 0) (_v 5)))))) (_B 23 (_B 21 (_L (_le (_n 0) (_s (_n 1) (_v 5)))) (_B 22 (_L (_al (_bo (_le (_n 0) (_g (_v 6))) (_le (_n 0) (_g (_v 5)))) (_bo (_le (_n 0) (_s (_v 6) (_n 1))) (_le (_n 0) (_s (_v 5) (_n 1)))))) (_L (_al (_le (_n 0) (_g (_v 6))) (_al (_le (_n 0) (_a (_s (_a (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_m 4 (_v 4))) (_m 4 (_v 1))) (_n 12))) (_al (_le (_n 0) (_a (_s (_s (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_v 1)) (_m 16 (_v 6))) (_m 3 (_v 4))) (_n 11))) (_le (_n 0) (_a (_s (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_m 3 (_v 1))) (_m 32 (_v 6))) (_n 15))))))))) (_B 25 (_B 24 (_L (_al (_le (_n 0) (_s (_v 6) (_n 1))) (_le (_n 0) (_a (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_v 1)) (_n 11))))) (_L (_al (_le (_n 0) (_a (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_n 7))) (_bo (_le (_n 0) (_s (_s (_v 4) (_v 1)) (_n 1))) (_le (_n 0) (_s (_v 6) (_n 1))))))) (_B 26 (_L (_le (_n 0) (_s (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))) (_m 2 (_v 12))))) (_L (_le (_n 0) (_g (_s (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))) (_m 2 (_v 12))))))))))) (_B 41 (_B 34 (_B 30 (_B 28 (_L (_le (_n 0) (_s (_v 3) (_m 2 (_v 13))))) (_B 29 (_L (_le (_n 0) (_g (_s (_v 3) (_m 2 (_v 13)))))) (_L (_le (_n 0) (_s (_a (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))) (_v 3)) (_m 2 (_v 14))))))) (_B 32 (_B 31 (_L (_le (_n 0) (_a (_s (_n 1) (_a (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))) (_v 3))) (_m 2 (_v 14))))) (_L (_le (_n 0) (_s (_v 14) (_m 2 (_v 15)))))) (_B 33 (_L (_le (_n 0) (_a (_s (_n 1) (_v 14)) (_m 2 (_v 15))))) (_L (_al (_le (_n 0) (_g (_v 6))) (_al (_le (_n 0) (_s (_g (_v 3)) (_n 1))) (_al (_le (_n 0) (_s (_s (_s (_n 1) (_v 1)) (_v 10)) (_m 6 (_v 6)))) (_al (_le (_n 0) (_s (_g (_a (_a (_a (_m 4 (_v 1)) (_m 3 (_v 5))) (_m 4 (_v 10))) (_n 1))) (_n 1))) (_al (_le (_n 0) (_s (_g (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5))) (_n 1))) (_al (_le (_n 0) (_s (_g (_a (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5)) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))))) (_n 1))) (_al (_le (_n 0) (_a (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))) (_v 3))) (_le (_n 0) (_s (_s (_m 2 (_v 14)) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6)))) (_v 3)))))))))))))) (_B 37 (_B 35 (_L (_al (_le (_n 0) (_g (_v 6))) (_al (_le (_n 0) (_s (_g (_v 3)) (_n 1))) (_al (_le (_n 0) (_s (_s (_s (_n 1) (_v 1)) (_v 10)) (_m 6 (_v 6)))) (_al (_le (_n 0) (_s (_g (_a (_a (_a (_m 4 (_v 1)) (_m 3 (_v 5))) (_m 4 (_v 10))) (_n 1))) (_n 1))) (_al (_le (_n 0) (_s (_g (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5))) (_n 1))) (_al (_le (_n 0) (_s (_g (_a (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5)) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))))) (_n 1))) (_al (_le (_n 0) (_v 14)) (_le (_n 0) (_s (_m 2 (_v 15)) (_v 14))))))))))) (_B 36 (_L (_al (_le (_n 0) (_s (_n 1) (_v 6))) (_al (_le (_n 0) (_s (_v 6) (_n 3))) (_al (_le (_n 0) (_s (_n 1) (_v 3))) (_al (_le (_n 0) (_s (_v 3) (_n 3))) (_al (_le (_n 0) (_s (_s (_n 3) (_v 1)) (_v 5))) (_al (_le (_n 0) (_s (_a (_v 1) (_v 5)) (_n 5))) (_al (_le (_n 0) (_s (_v 10) (_n 1))) (_al (_le (_n 0) (_s (_g (_v 10)) (_n 1))) (_al (_le (_n 0) (_s (_g (_v 5)) (_n 1))) (_le (_n 0) (_s (_v 5) (_n 2))))))))))))) (_L (_le (_n 0) (_s (_g (_n 1)) (_a (_s (_a (_a (_a (_s (_s (_a (_m 217832 (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6)))) (_m 2257344 (_v 4))) (_m 255000 (_v 5))) (_m 2255169 (_v 6))) (_m 2904316 (_v 11))) (_m 56791 (_v 7))) (_m 224671 (_v 8))) (_m 1003588 (_v 0))) (_n 3002490))))))) (_B 39 (_B 38 (_L _0) (_L _0)) (_B 40 (_L _0) (_L _0))))) (_B 48 (_B 44 (_B 42 (_L _0) (_B 43 (_L _0) (_L _0))) (_B 46 (_B 45 (_L _0) (_L _0)) (_B 47 (_L _0) (_L _0)))) (_B 51 (_B 49 (_L _0) (_B 50 (_L _0) (_L _0))) (_B 53 (_B 52 (_L _0) (_L _0)) (_B 54 (_L _0) (_L _0))))))) (_E (_v 3) (-1) (_V 5 0x225010701050113010d) (_J 21 (_J 24 (_E (_v 10) (-1) (_E (_v 1) 1 (_V 4 0x828142708080118) (_E (_v 3) 0 (_V 5 0x229012801050113010d) (_E (_v 13) 0 (_V 3 0x22a0129011c) (_J 23 (_Z 21 23) (_E (_v 14) 1 (_V 13 _h9) (_E (_v 15) 0 (_V 3 0x22c012b0120) (_E (_v 2) 1 (_V 13 (_x2 _h9 388 0xfb17800006e1d000007 93 0x1f49200000fb1780002ae1d0000360ac6a00002c0b4c806662f652003)) (_E (_v 1) 4 (_V 13 (_x0 _h9 93 0x7d8bc000039aab0800261bbc1151f582e0879690c2000afb1780002b88dc200340ac6a00002c0b4c806662f652003)) (_E (_v 12) 1 (_V 6 0x282f0c2e141a011820151413) (_E (_v 10) (-3) (_E (_v 2) 3 (_E (_v 13) 1 (_V 8 0x4320130022f02080105021c0119010d) (_V 14 (_x0 _h9 92 0x2271c003b2e679c00069e18f00005000000019609fc00e2d2184001583329001d3aa8400001112e600013417e10055ef7640035))) (_E (_v 3) 3 (_V 7 0x23202310105010201010113010d) (_E (_v 15) 1 (_V 14 0xf8ca1404b301c7749412c96f86603b10299850e259d550038601f194281283e3285039e2df0cc0e0459a4e439801f54be3125617223039384f2f40e3c29237438a0324) (_E (_s (_a (_m 2 (_v 1)) (_m 5 (_v 10))) (_m 2 (_v 6))) (-1) (_V 12 (_x0 _h9 93 0x39684007568a57e000f4c9a451520dec10c2df46c9821436330000c388dc200346fe778007ac0b4c806662f652003)) (_E (_v 13) 2 (_E (_v 10) (-4) (_V 8 0x1436203508080805101c01180813080d) (_V 11 _ha)) (_V 12 (_x2 _ha 150 0xd4ba00ed67eb4a8ab567c68e16fa364c10a0de32c00646716a001604d31800007da7 71 0x7ade3))))))) (_V 11 (_x0 _ha 151 0xcb3180003000000003c0000000020b5c000200000000c0ecfa0000075a5)))))))))))) (_V 10 (_x2 _ha 313 0x213d10076ceea94000b 206 0x14571c10005))) (_Z 21 39)) (_J 24 (_E (_v 9) 0 (_V 3 0x2270115010c) (_E (_v 10) 0 (_J 22 (_Z 21 22) (_J 22 (_E (_v 13) 0 (_V 9 0x2029142810270805101c01180826080d080b) (_E (_s (_a (_m 2 (_v 1)) (_m 5 (_v 10))) (_m 2 (_v 6))) (-2) (_V 2 0x42a0118) (_E (_v 1) 1 (_V 5 0x82b142810270118080b) (_E (_v 2) 0 (_V 4 0x22c012b01030100) (_E (_s (_a (_m 2 (_v 1)) (_m 5 (_v 10))) (_m 2 (_v 6))) (-1) (_E (_v 12) (-1) (_E (_v 6) 2 (_V 6 0xc2b202f282e141a01181426) (_E (_v 9) 1 (_V 3 0x230012f010c) (_V 12 (_x0 _ha 55 0x30f2100750150fac0031d4dc0003e0000000020b5c00023a9b8000d85bc3400607dedd2019800000003e0c1e76003)))) (_V 12 (_x0 _ha 55 0x3970bf074e61554000c0ac7f000380000000020b5c000247fe0000c05bc3400600099b200080000000003602fe003))) (_J 35 (_V 3 0x2270123010b) (_J 35 (_E (_v 9) 1 (_V 3 0x22e0123010c) (_J 17 (_V 3 0x22e0111010b) (_J 17 (_V 10 _hb) (_V 10 (_x2 _hb 313 0xa36aac003 55 0xbee700070000000000105c0e00007109e003a1c7a76003))))) (_J 35 (_V 3 0x2290123011b) (_J 35 (_E (_v 13) 1 (_V 3 0x22e0123011c) (_V 12 (_x0 _hb 92 0xd4ba003aeddd70a24342768b85a78d930428571c1001805f73800004b2e800000617ba000496dd1c01f))) (_J 35 (_V 13 (_x0 _h9 68 0x6c7008001dd54200003d09caa2a3d0008285ac8d9304286c66000183aa84000002587f0019752f6d00ccc5eca400325b747)) (_J 35 (_E (_v 2) 1 (_V 5 0x22e0123010301000114) (_E (_v 12) 0 (_E (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5)) 10 (_V 9 0x830282f282e04051402141a140101161026) (_E (_v 4) 0 (_E (_v 3) 2 (_E (_v 6) 2 (_V 9 0x20330431282f202e1002141a100101161426) (_E (_v 9) 1 (_V 3 0x2340133010c) (_V 7 0x142810340832040501160426080b))) (_E (_v 10) (-1) (_V 6 0x10330431082f041a01160426) (_J 17 (_V 11 (_x0 _hb 145 0x213d100766eea94000d000000002b8e0800284faca002a3b3e800001a68bf)) (_J 17 (_V 10 _hb) (_V 11 _hc))))) (_V 11 (_x0 _ha 55 0xaeb80000397dce0003e000000004a12c00022fb9c0000005b7800607dc932000871cde803e572cf6001)))) (_E (_v 3) 2 (_V 13 (_x0 _h9 56 0xfd37fe0032cd490001a59234a2a36b05c10f28b2a40018d8e01001d3c31e00008612b8000c5213bd0069651b2001e6ba343001)) (_E (_v 13) 1 (_V 3 0x2310130011c) (_V 12 (_x0 _hb 92 0xd4ba003b1ddd70a24342768b85a78d930428571c1001805f73800004b2e800000617ba000496dd1c01f)))))) (_J 35 (_Z 35 40) (_J 35 (_E (_v 3) 3 (_V 7 0x1027082e1423040501160426080b) (_V 11 (_x0 _hb 92 0x1a97400eba7eb4a8aa59677043c00000000005f73800004b2e800000617ba000496dd1c01f))) (_J 35 (_Z 19 35) (_Z 20 35))))))))))))))) (_J 22 (_E (_v 3) 2 (_V 8 0xe29142830270705011607260a0d180b) (_V 12 (_x0 _ha 55 0x352e80752cfe0bc008f47cc515651e7e087820b5c0002338b5000b82698c006422a0fa00d02a3b600046169fe003))) (_V 11 _hd)))) (_E (_v 15) (-1) (_J 34 (_Z 21 34) (_J 34 (_Z 34 37) (_J 34 (_V 5 0x1280c2701070122060b) (_J 34 (_V 4 0x428040701220326) (_J 34 (_V 5 0x827012501220114040b) (_J 34 (_V 6 0x1280427012501070122020b) (_J 34 (_V 3 0x22901220120) (_J 33 (_Z 21 33) (_J 33 (_Z 33 37) (_J 33 (_V 4 0x128010701210615) (_J 33 (_V 4 0x428040701210326) (_J 33 (_V 8 0x42901280225010702220121011e0215) (_J 33 (_V 5 0x1280125010701210215) (_J 33 (_V 4 0x42902220121011e) (_E (_v 9) 1 (_V 9 0x42a0429012801250107022201210126020c) (_J 17 (_V 3 0x22a0111010b) (_J 17 (_E (_v 9) 2 (_V 3 0x22b0111010c) (_E (_v 12) (-5) (_E (_v 15) (-3) (_J 18 (_V 8 0x502d14250c0728221421011814262012) (_J 18 (_E (_v 9) 4 (_V 3 0x22e0112010c) (_E (_v 10) 3 (_J 22 (_Z 21 22) (_J 22 (_V 11 (_x2 _hb 313 0x213d10075e150fac003 55 0x105c0e00095c53e003a4748f6003)) (_J 22 (_V 11 0x427a200ebc104b0ae84ae0610e10e25acc7703831a97400e586cf2a0394013636e412400503880048d0209615d122c5ffd6438a0724) (_V 11 (_x2 _hd 328 0x1c091558e0009 70 0x1f0000000000048aac7))))) (_J 22 (_Z 21 22) (_J 22 (_V 10 0x3186a703af06eeb80e25ea088038405de730e602b44483961f20c00e50058a1f80490e849b80e346db3e038a0824) (_J 22 (_V 10 0x4fa9be704af75da380e24208a908048499dafd0e60ad112039602112cc012505e2c178049012ce3ad812340748f1e048a8824) (_V 10 0x289af9d412bfca8ca038910bfca60121005bea71c4982b44480e581105e900494307893a0124096b1a80048d03bfe5e8122804602a4)))))) (_V 10 (_x2 _hb 312 0x146d558003 55 0xbee700070000000000105c0e00187109e003a1c7a76003)))) (_J 18 (_V 14 0x44e38004adfc97800eb3775c2892271c00e183d411038389c7000e7d138e0039d7e4bc00e6818c6e03981312680e9947c9143922c50fc0e400db67c38a0124) (_J 18 (_J 22 (_Z 21 22) (_J 22 (_V 13 0x213d10012b42d0fac389427a200e1b1c4dd03830109e880127e13d10039d248ff80e5be80e6039401557e7f124809007330490eb0cc00e34b2444c38a0d24) (_J 22 (_V 10 (_x2 _hb 223 0x4fd69515571e7e08700000000000bee7 71 0x36d18000180000000005761f)) (_V 13 0x31db98012b456a7fc38963b7300e1805fb5a90483018edcc0127f1db98039d491ff00e580631afa04940b5ab6431248114fa27049002f96490123556d21c38a1924)))) (_V 10 (_x2 _hb 312 0x146d558003 55 0xbee700070000000000105c0e00187109e003a1c7a76003))))) (_E (_v 3) 0 (_V 13 (_x0 _h9 56 0x3d15400019e18f00006355e7c2a26b05c10f28b2a40018d8e01001d3c31e00008612b8000c5213bd0015651b2001e581447001)) (_E (_v 13) 0 (_V 3 0x22e012d011c) (_J 22 (_Z 21 22) (_J 22 (_E (_v 12) (-4) (_V 13 0x18c353812bc247efb004ae1bbae00e24091fbec048601ea0880120c123f7d8049bc61a9c0e69d112ec39601fe5814125016287e004903535640e35b6cf8038a2024) (_E (_v 2) 1 (_V 13 (_x0 _h9 56 0x3d1540006de18f00005355e7c2a26b05c10f3863600001ec498000759a920006d01be0000c5213bd0014c58ea001e581447001)) (_V 12 (_x0 (_x0 (_x0 _hb 312 0x285cd03a81ea0880ec1271b18003) 220 0x204746f) 55 0x105c0e0009dbd1c003a0409e6003)))) (_J 22 (_V 13 (_x2 _h9 337 0x3fcd90000b0577ec0008000000042465 56 0xff36400057d19280034041ae000c5213bd0014e817e001e1346c7001)) (_V 13 (_x2 _h9 337 0x2a9930000a283dec000800000005712f 56 0xaa64c00057d192800342fb5a000c5213bd00142dad8001e581447001))))))))) (_V 10 (_x0 _hc 223 0x18c35381d9ac3096000c000000000323cc8000ec8f320001))))))))))))))))))) (_E (_v 3) 0 (_V 14 (_x0 _h9 56 0x248ff803aa017b38001c09cdc3f800d00000000164c800030000000002f670000013c31e00018612b8000c5213bd0069651b2001e6ba343001)) (_E (_v 13) 0 (_V 3 0x22b012a011c) (_V 14 0x1c273883ab42be140ea5d112ec3a801bbae0e2491fbec3861ea0880e0c857c2839f10af850e74e139c439b3cf6b00e516287e03902064850e341b6cf838a0224)))))) (_E (_v 13) 0 (_V 6 0x42802070105021c01180126) (_V 12 (_x0 _ha 54 0x44e3800ea27eb4a8aa70dce8e16fa364c10a29373c00642ebe8001916f8e000c87da70000525b7470000848ca0003)))))) 37 ⟨⟨⟨⟨⟨f3.1,⟨f3.2,f4.1⟩⟩,⟨f4.2,⟨f5,f6.1⟩⟩⟩,⟨⟨f6.2,⟨f7,f8⟩⟩,⟨⟨f9,f10⟩,⟨f11.1,f11.2⟩⟩⟩⟩,⟨⟨⟨f13,⟨f14,f15⟩⟩,⟨⟨f16,f17⟩,⟨f18,f19.1⟩⟩⟩,⟨⟨f19.2,⟨f20,f21⟩⟩,⟨⟨f22,f26⟩,⟨f31.1,f31.2⟩⟩⟩⟩⟩,⟨⟨⟨⟨f32.1,⟨f32.2,f33.1⟩⟩,⟨⟨f33.2,f35.1⟩,⟨f35.2,f42⟩⟩⟩,⟨⟨f43,⟨f97,bad⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)

private theorem uDJX {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2 ≤ j) :
 0  ≤  217832*((8*a+20*ρ-8*τ))+2257344*(H)-255000*(y)-2255169*(τ)+2904316*((ucQ 2 τ))+56791*(i)+224671*(m)-1003588*((a%2))-283376*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl
 have hp:=s.umi
 have te:=info.floor.secondEven lev
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ ∧ 0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f2 : 0 ≤ (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ) ∧ 0 ≤ -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)) := by omega
 have f3 : 0 ≤ (a%2)-a+2*(a/2) ∧ 0 ≤ -((a%2)-a+2*(a/2)) := by omega
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ -(2*t-a-H-y) := by clear * - tt0;omega
 have f7 : 0 ≤ a := by clear * - ha;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f13 : 0 ≤ H := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ) := by clear * - d;omega
 have f15 : 0 ≤ (ucQ 2 τ) := by unfold ucQ;split_ifs <;> omega
 have f16 : 0 ≤ (ucQ 2 τ)-τ+2 := by unfold ucQ;split_ifs <;> omega
 have f17 : 0 ≤ 3-τ ∨ 0 ≤ τ-5 ∨ 0 ≤ (ucQ 2 τ)-τ := by unfold ucQ;split_ifs <;> omega
 have f19 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+(-4) ∨ 0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+3 ∨ 0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+5 := by clear * - hp;omega
 have f22 : 0 ≤ τ-1 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a+0 := by clear * - pol;omega
 have f26 : 0 ≤ -a ∧ 0 ≤ -(if (1:ℤ) ≤ a then (1:ℤ) else 0) ∨ 0 ≤ a-1 ∧ 0 ≤ (if (1:ℤ) ≤ a then (1:ℤ) else 0)-1 ∧ 0 ≤ 1-(if (1:ℤ) ≤ a then (1:ℤ) else 0) := by split_ifs <;> omega
 have f27 : 0 ≤ 1-(if (1:ℤ) ≤ a then (1:ℤ) else 0) := by split_ifs <;> omega
 have f36 : 0 ≤ t-2*(t/2) ∧ 0 ≤ -(t-2*(t/2)) := by clear * - te;omega
 have f97 : 0 ≤ 1-τ ∨ 0 ≤ τ-3 ∨ 0 ≤ 1-t ∨ 0 ≤ t-3 ∨ 0 ≤ 3-a-y ∨ 0 ≤ a+y-5 ∨ 0 ≤ ρ-1 ∨ 0 ≤ -ρ-1 ∨ 0 ≤ -y-1 ∨ 0 ≤ y-2 := by have q0:=info.jet74 lev; clear * - q0; by_contra! bad; apply q0 <;> omega
 have f98 : 0 ≤ (ucQ 2 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f110 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ 2*(τ/2)-τ := by clear * - dv; omega
 have f111 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 ≤ τ := by exact s.ht
 have f113 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear * - xx;omega
 have f114 : 0 ≤ t-2*(t/2) ∧ 0 ≤ 2*(t/2)-t := by have xx:=info.floor.secondEven lev;clear * - xx;omega
 have f104 : 0 ≤ 3-τ ∨ 0 ≤ τ-5 ∨ 0 ≤ (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f108 : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 ≤ -1-(217832*((8*a+20*ρ-8*τ))+2257344*(H)-255000*(y)-2255169*(τ)+2904316*((ucQ 2 τ))+56791*(i)+224671*(m)-1003588*((a%2))-283376*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0) := by clear * - bad64;omega
 exact _go 120 (_B 7 (_B 3 (_B 1 (_L (a%2)) (_B 2 (_L (a)) (_L (a/2)))) (_B 5 (_B 4 (_L (t)) (_L (H))) (_B 6 (_L (y)) (_L (i))))) (_B 11 (_B 9 (_B 8 (_L (m)) (_L (ρ))) (_B 10 (_L (τ)) (_L (((ucQ 2 τ)))))) (_B 13 (_B 12 (_L (((if (1:ℤ) ≤ a then (1:ℤ) else 0)))) (_L (t/2))) (_B 14 (_L (τ/2)) (_L ((a+y+ρ-2*τ)/2)))))) (_B 19 (_B 9 (_B 4 (_B 2 (_B 1 (_L (_le (_n 0) (_a (_s (_v 0) (_v 1)) (_m 2 (_v 2))))) (_L (_le (_n 0) (_g (_a (_s (_v 0) (_v 1)) (_m 2 (_v 2))))))) (_B 3 (_L (_le (_n 0) (_v 0))) (_L (_le (_n 0) (_s (_n 1) (_v 0)))))) (_B 6 (_B 5 (_L (_le (_n 0) (_s (_v 1) (_v 0)))) (_L (_le (_n 0) (_s (_s (_s (_m 2 (_v 3)) (_v 1)) (_v 4)) (_v 5))))) (_B 7 (_L (_le (_n 0) (_g (_s (_s (_s (_m 2 (_v 3)) (_v 1)) (_v 4)) (_v 5))))) (_B 8 (_L (_le (_n 0) (_v 1))) (_L (_le (_n 0) (_v 6))))))) (_B 14 (_B 11 (_B 10 (_L (_le (_n 0) (_v 7))) (_L (_le (_n 0) (_v 4)))) (_B 12 (_L (_le (_n 0) (_s (_a (_m 8 (_v 1)) (_m 20 (_v 8))) (_m 8 (_v 9))))) (_B 13 (_L (_le (_n 0) (_v 10))) (_L (_le (_n 0) (_a (_s (_v 10) (_v 9)) (_n 2))))))) (_B 16 (_B 15 (_L (_al (_le (_n 0) (_s (_n 3) (_v 9))) (_al (_le (_n 0) (_s (_v 9) (_n 5))) (_le (_n 0) (_s (_v 10) (_v 9)))))) (_L (_le (_n 0) (_v 5)))) (_B 17 (_L (_le (_n 0) (_s (_n 1) (_v 5)))) (_B 18 (_L (_al (_bo (_le (_n 0) (_g (_v 9))) (_le (_n 0) (_g (_v 5)))) (_bo (_le (_n 0) (_s (_v 9) (_n 1))) (_le (_n 0) (_s (_v 5) (_n 1)))))) (_L (_al (_le (_n 0) (_g (_v 9))) (_al (_le (_n 0) (_a (_s (_a (_s (_a (_m 8 (_v 1)) (_m 20 (_v 8))) (_m 8 (_v 9))) (_m 4 (_v 4))) (_m 4 (_v 1))) (_g (_n 4)))) (_al (_le (_n 0) (_a (_s (_s (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 8))) (_m 8 (_v 9))) (_v 1)) (_m 16 (_v 9))) (_m 3 (_v 4))) (_n 3))) (_le (_n 0) (_a (_s (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 8))) (_m 8 (_v 9))) (_m 3 (_v 1))) (_m 32 (_v 9))) (_n 5)))))))))))) (_B 28 (_B 23 (_B 21 (_B 20 (_L (_al (_le (_n 0) (_s (_v 9) (_n 1))) (_le (_n 0) (_a (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 8))) (_m 8 (_v 9))) (_v 1)) (_n 0))))) (_L (_al (_bo (_le (_n 0) (_g (_v 1))) (_le (_n 0) (_g (_v 11)))) (_bo (_le (_n 0) (_s (_v 1) (_n 1))) (_bo (_le (_n 0) (_s (_v 11) (_n 1))) (_le (_n 0) (_s (_n 1) (_v 11)))))))) (_B 22 (_L (_le (_n 0) (_s (_n 1) (_v 11)))) (_L (_le (_n 0) (_s (_v 3) (_m 2 (_v 12))))))) (_B 25 (_B 24 (_L (_le (_n 0) (_g (_s (_v 3) (_m 2 (_v 12)))))) (_L (_le (_n 0) (_s (_v 9) (_m 2 (_v 13)))))) (_B 26 (_L (_le (_n 0) (_s (_m 2 (_v 13)) (_v 9)))) (_B 27 (_L (_le (_n 0) (_s (_s (_a (_a (_v 1) (_v 5)) (_v 8)) (_m 2 (_v 9))) (_m 2 (_v 14))))) (_L (_le (_n 0) (_s (_m 2 (_v 14)) (_s (_a (_a (_v 1) (_v 5)) (_v 8)) (_m 2 (_v 9)))))))))) (_B 33 (_B 30 (_B 29 (_L (_le (_n 0) (_s (_g (_n 1)) (_a (_s (_s (_a (_a (_a (_s (_s (_a (_m 217832 (_s (_a (_m 8 (_v 1)) (_m 20 (_v 8))) (_m 8 (_v 9)))) (_m 2257344 (_v 4))) (_m 255000 (_v 5))) (_m 2255169 (_v 9))) (_m 2904316 (_v 10))) (_m 56791 (_v 6))) (_m 224671 (_v 7))) (_m 1003588 (_v 0))) (_m 283376 (_v 11))) (_n 0))))) (_L _0)) (_B 31 (_L _0) (_B 32 (_L _0) (_L _0)))) (_B 35 (_B 34 (_L _0) (_L _0)) (_B 36 (_L _0) (_B 37 (_L _0) (_L _0))))))) (_J 20 (_J 17 (_V 11 (_x2 _h2 359 0x7 1 0x1400000000280868f000c6824d600f833988800c0f04f00011a7aa000040000000070005)) (_J 18 (_Z 17 18) (_J 18 (_E (_v 13) 0 (_V 3 0x21f01110119) (_E (_v 12) 0 (_V 6 0x420010701050217011e010a) (_V 13 _he))) (_J 18 (_V 11 (_x2 _h2 359 0x7 1 0x14095a3000280ddf70014097c2a00f94e3fa80345100d80029d777c00040000000070005)) (_V 11 _hf))))) (_J 17 (_E (_v 3) 0 (_V 5 0x22001050114010f010a) (_J 19 (_Z 17 19) (_E (_v 12) 0 (_V 3 0x22101200117) (_E (_s (_a (_a (_v 1) (_v 5)) (_v 8)) (_m 2 (_v 9))) 2 (_V 13 0x26e68e012881bfc6c004a10b43eb0e2006ff1b00486c713740e0c0dfe36004963836300e5529528039305a3334d1245f033a038f02401ccc1230b2444c3890d1c) (_E (_v 14) 1 (_V 14 (_x0 (_x0 (_x0 _he 426 0x72d0800e8c000000001) 320 0x7) 58 0x213e05140053547b0007c38e6f40010fd603001ce8eaa001)) (_V 12 0x213d1003a30b43eb0e231c4dd03833836300e549f8b80393750f580e7c0553ed3449102401ccc123006ff1b0048a427a200e68b2444c3890d1c)))))) (_J 18 (_Z 17 18) (_J 18 (_E (_v 13) 0 (_V 3 0x22001110119) (_E (_v 2) 0 (_E (_v 12) 0 (_V 6 0x422010502170114011f010a) (_E (_v 8) 0 (_V 14 0xac0e4504a3044e380012881136c0404a106eeb80e20044e380048602a15a28120c089c70004960226d80812008a5e003950132aec01240058a1f8048c3d00810e2c6db3e0389081c) (_E (_v 13) 1 (_V 14 _hg) (_J 14 (_V 3 0x224010e0118) (_J 14 (_V 14 (_x2 _he 426 0x89c7000e8b349200001 92 0xfa49000070000000000988cc001d3590f400040000000002b8efa000c96dd1c001)) (_V 11 0xc61a9c0e8c1bbae03887a82200e0c8a5e0039e4f3dd80e507c8300390016287e0123842be1438b01138e0012286db3e0389081c)))))) (_E (_v 3) 2 (_E (_v 3) 1 (_V 7 0x2230221010501020101011f010a) (_E (_v 8) 0 (_V 7 0x14240822102004050112041f0818) (_J 14 (_E (_v 13) 1 (_V 14 (_x2 _hg 184 0x1000000001df343e0001c377822eed2a5c10e0416b80014e9fb10017000000000045413 108 0x43c11)) (_V 3 0x225010e0118)) (_J 14 (_E (_v 13) 2 (_V 3 0x225010e0119) (_V 14 (_x2 _hg 184 0xca41f00014673680005d3f62000300000000624f900030000000008c5f1c0003070018001c7e90b 54 0x10f04400006520f8001))) (_V 13 0xc61a9c0e915a22403a2f504400e841bbae03882b44480e15ea08803812297800e54308e2039f016287e0123842be1438b013ed24812286db3e0389081c))))) (_E (_v 12) 1 (_V 3 0x22301220117) (_V 13 (_x0 (_x0 (_x0 (_x0 _he 377 0x5e74c000060000000179d3) 302 0x1d79d3) 187 0x106521d80031bbd3) 54 0x1221a0001)))))) (_J 18 (_E (_v 13) 0 (_V 3 0x22001110119) (_V 12 0x9629f83a0ddd70a203d41103830452f00e540d4ba03940352e80e480f90603902c50fc0e30b1a9e038a12c53f0e600db67c389011c)) (_V 11 (_x0 _hf 244 0x1aa3f00040b02b4007436a920009))))))) 29 ⟨⟨⟨⟨⟨f3.1,f3.2⟩,⟨f4.1,f4.2⟩⟩,⟨⟨f5,f6.1⟩,⟨f6.2,⟨f7,f9⟩⟩⟩⟩,⟨⟨⟨f10,f13⟩,⟨f14,⟨f15,f16⟩⟩⟩,⟨⟨f17,f19.1⟩,⟨f19.2,⟨f20,f21⟩⟩⟩⟩⟩,⟨⟨⟨⟨f22,f26⟩,⟨f27,f36.1⟩⟩,⟨⟨f36.2,f110.1⟩,⟨f110.2,⟨f113.1,f113.2⟩⟩⟩⟩,⟨⟨⟨bad,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)

private theorem uDJY {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2 ≤ j) :
 0  ≤  217832*((8*a+20*ρ-8*τ))+2257344*(H)-255000*(y)-2255169*(τ)+2904316*((ucQ 2 τ))+56791*(i)+224671*(m)-1003588*((a%2))-3936928:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have te:=info.floor.secondEven lev
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ ∧ 0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ -(2*t-a-H-y) := by clear * - tt0;omega
 have f8 : 0 ≤ τ := by clear * - ht;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f11 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ -(τ-2*(τ/2)) := by clear * - dv;omega
 have f13 : 0 ≤ H := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ)-16 := by clear * - d;omega
 have f15 : 0 ≤ (ucQ 2 τ) := by unfold ucQ;split_ifs <;> omega
 have f16 : 0 ≤ (ucQ 2 τ)-τ+2 := by unfold ucQ;split_ifs <;> omega
 have f19 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f22 : 0 ≤ a-1 ∧ 0 ≤ -(a-1) := by clear * - sim;omega
 have f25 : 0 ≤ t-2*(t/2) ∧ 0 ≤ -(t-2*(t/2)) := by clear * - te;omega
 have f97 : 0 ≤ 1-τ ∨ 0 ≤ τ-3 ∨ 0 ≤ 1-t ∨ 0 ≤ t-3 ∨ 0 ≤ 3-a-y ∨ 0 ≤ a+y-5 ∨ 0 ≤ ρ-1 ∨ 0 ≤ -ρ-1 ∨ 0 ≤ -y-1 ∨ 0 ≤ y-2 := by have q0:=info.jet74 lev; clear * - q0; by_contra! bad; apply q0 <;> omega
 have f98 : 0 ≤ (ucQ 2 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f110 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ 2*(τ/2)-τ := by clear * - dv; omega
 have f111 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 ≤ τ := by exact s.ht
 have f113 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear * - xx;omega
 have f114 : 0 ≤ t-2*(t/2) ∧ 0 ≤ 2*(t/2)-t := by have xx:=info.floor.secondEven lev;clear * - xx;omega
 have f104 : 0 ≤ 3-τ ∨ 0 ≤ τ-5 ∨ 0 ≤ (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f108 : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 ≤ -1-(217832*((8*a+20*ρ-8*τ))+2257344*(H)-255000*(y)-2255169*(τ)+2904316*((ucQ 2 τ))+56791*(i)+224671*(m)-1003588*((a%2))-3936928) := by clear * - bad64;omega
 exact _go 120 (_B 6 (_B 3 (_B 1 (_L (a%2)) (_B 2 (_L (t)) (_L (a)))) (_B 4 (_L (H)) (_B 5 (_L (y)) (_L (i))))) (_B 9 (_B 7 (_L (m)) (_B 8 (_L (τ)) (_L (τ/2)))) (_B 11 (_B 10 (_L (ρ)) (_L (((ucQ 2 τ))))) (_B 12 (_L (t/2)) (_L ((a+y+ρ-2*τ)/2)))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L (_le (_n 0) (_v 0))) (_B 2 (_L (_le (_n 0) (_s (_n 1) (_v 0)))) (_L (_le (_n 0) (_s (_s (_s (_m 2 (_v 1)) (_v 2)) (_v 3)) (_v 4)))))) (_B 5 (_B 4 (_L (_le (_n 0) (_g (_s (_s (_s (_m 2 (_v 1)) (_v 2)) (_v 3)) (_v 4))))) (_L (_le (_n 0) (_v 5)))) (_B 6 (_L (_le (_n 0) (_v 6))) (_L (_le (_n 0) (_s (_v 7) (_m 2 (_v 8)))))))) (_B 10 (_B 8 (_L (_le (_n 0) (_g (_s (_v 7) (_m 2 (_v 8)))))) (_B 9 (_L (_le (_n 0) (_v 3))) (_L (_le (_n 0) (_s (_s (_a (_m 8 (_v 2)) (_m 20 (_v 9))) (_m 8 (_v 7))) (_n 16)))))) (_B 12 (_B 11 (_L (_le (_n 0) (_v 10))) (_L (_le (_n 0) (_a (_s (_v 10) (_v 7)) (_n 2))))) (_B 13 (_L (_le (_n 0) (_v 4))) (_L (_le (_n 0) (_s (_n 1) (_v 4)))))))) (_B 21 (_B 17 (_B 15 (_L (_al (_bo (_le (_n 0) (_g (_v 7))) (_le (_n 0) (_g (_v 4)))) (_bo (_le (_n 0) (_s (_v 7) (_n 1))) (_le (_n 0) (_s (_v 4) (_n 1)))))) (_B 16 (_L (_le (_n 0) (_s (_v 2) (_n 1)))) (_L (_le (_n 0) (_g (_s (_v 2) (_n 1))))))) (_B 19 (_B 18 (_L (_le (_n 0) (_s (_v 1) (_m 2 (_v 11))))) (_L (_le (_n 0) (_g (_s (_v 1) (_m 2 (_v 11))))))) (_B 20 (_L (_le (_n 0) (_s (_s (_a (_a (_v 2) (_v 4)) (_v 9)) (_m 2 (_v 7))) (_m 2 (_v 12))))) (_L (_le (_n 0) (_s (_m 2 (_v 12)) (_s (_a (_a (_v 2) (_v 4)) (_v 9)) (_m 2 (_v 7))))))))) (_B 25 (_B 23 (_B 22 (_L (_al (_le (_n 0) (_s (_n 3) (_v 7))) (_al (_le (_n 0) (_s (_v 7) (_n 5))) (_le (_n 0) (_s (_v 10) (_v 7)))))) (_L (_le (_n 0) (_s (_g (_n 1)) (_s (_s (_a (_a (_a (_s (_s (_a (_m 217832 (_s (_a (_m 8 (_v 2)) (_m 20 (_v 9))) (_m 8 (_v 7)))) (_m 2257344 (_v 3))) (_m 255000 (_v 4))) (_m 2255169 (_v 7))) (_m 2904316 (_v 10))) (_m 56791 (_v 5))) (_m 224671 (_v 6))) (_m 1003588 (_v 0))) (_n 3936928)))))) (_B 24 (_L _0) (_L _0))) (_B 27 (_B 26 (_L _0) (_L _0)) (_B 28 (_L _0) (_L _0)))))) (_E (_v 1) 0 (_V 5 0x2170102010f010c0108) (_J 14 (_V 11 _hh) (_E (_v 8) 0 (_V 3 0x219010e0107) (_E (_v 11) 0 (_V 3 0x21a01170112) (_E (_v 12) (-1) (_E (_v 9) 1 (_V 5 0x141c1019081001090806) (_J 21 (_V 12 (_x2 _hh 350 0x427a200e7334920000d 56 0x6692400004863d60008043c99000c00000000113fd6d007)) (_J 21 (_V 12 (_x2 _hh 248 0x2271c0039a99348a1ed6b05c1072d218400092ecf1001 56 0x150e39bd0014bc08500030ab553007)) (_V 10 0x3186a7039c06eeb80e11ea08803814f3dd80e3c7c830038d10af850e24044e3800488016287e012546db3e03850816)))) (_V 14 (_x0 _hh 54 0x84f4400e6e271c0039a8fe77e0e6664d2287b5ac17041cb486100024bb3c40041a095800004e9a20005438e6f40046e2adc006512855c00f))))))) 23 ⟨⟨⟨⟨f4.1,⟨f4.2,f6.1⟩⟩,⟨⟨f6.2,f9⟩,⟨f10,f11.1⟩⟩⟩,⟨⟨f11.2,⟨f13,f14⟩⟩,⟨⟨f15,f16⟩,⟨f19.1,f19.2⟩⟩⟩⟩,⟨⟨⟨f20,⟨f22.1,f22.2⟩⟩,⟨⟨f25.1,f25.2⟩,⟨f113.1,f113.2⟩⟩⟩,⟨⟨⟨f104,bad⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)

private theorem uDJZ {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2 ≤ j) :
 0  ≤  217832*((8*a+20*ρ-8*τ))+2257344*(H)-255000*(y)-2255169*(τ)+2904316*((ucQ 2 τ))+56791*(i)+224671*(m)-1003588*((a%2))+0:=by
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
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ ∧ 0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f1 : 0 ≤ (a+y+ρ-2*τ)-a-y-ρ+2*τ ∧ 0 ≤ -((a+y+ρ-2*τ)-a-y-ρ+2*τ) := by omega
 have f2 : 0 ≤ (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ) ∧ 0 ≤ -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)) := by omega
 have f3 : 0 ≤ (a%2)-a+2*(a/2) ∧ 0 ≤ -((a%2)-a+2*(a/2)) := by omega
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ -(2*t-a-H-y) := by clear * - tt0;omega
 have f7 : 0 ≤ a := by clear * - ha;omega
 have f8 : 0 ≤ τ := by clear * - ht;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f11 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ -(τ-2*(τ/2)) := by clear * - dv;omega
 have f12 : 0 ≤ (ρ)-2*(ρ/2) ∧ 0 ≤ 1-(ρ)+2*(ρ/2) := by omega
 have f13 : 0 ≤ H := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ) := by clear * - d;omega
 have f15 : 0 ≤ (ucQ 2 τ) := by unfold ucQ;split_ifs <;> omega
 have f16 : 0 ≤ (ucQ 2 τ)-τ+2 := by unfold ucQ;split_ifs <;> omega
 have f17 : 0 ≤ 3-τ ∨ 0 ≤ τ-5 ∨ 0 ≤ (ucQ 2 τ)-τ := by unfold ucQ;split_ifs <;> omega
 have f18 : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (ucQ 2 τ)-τ := by unfold ucQ;split_ifs <;> omega
 have f19 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - yl yh;omega
 have f20 : 0 ≤ -τ ∨ 0 ≤ -y := by clear * - yu;omega
 have f22 : 0 ≤ (8*a+20*ρ-8*τ)-a+3*y ∨ 0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H := by clear * - pol;omega
 have f24 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)-1 ∨ 0 ≤ -(a%2) ∨ 0 ≤ -ρ-2 ∧ 0 ≤ 3*a-8*τ := by clear * - pos d;omega
 have f31 : 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a-4*y ∨ 0 ≤ (8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H ∨ 0 ≤ (8*a+20*ρ-8*τ)+5*y-3*a-32*τ := by clear * - ext0;omega
 have f33 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * - ze;omega
 have f34 : 0 ≤ t-2*(t/2) ∧ 0 ≤ -(t-2*(t/2)) := by clear * - te;omega
 have f35 : 0 ≤ ((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2) ∧ 0 ≤ 1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2) := by omega
 have f36 : 0 ≤ ((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2) ∧ 0 ≤ -(((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)) := by omega
 have f37 : 0 ≤ (((a+y+ρ-2*τ+t)/2))-2*((a+y+ρ-2*τ+t)/4) ∧ 0 ≤ 1-(((a+y+ρ-2*τ+t)/2))+2*((a+y+ρ-2*τ+t)/4) := by omega
 have f40 : 0 ≤ (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1) ∧ 0 ≤ -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)) := by omega
 have f41 : 0 ≤ (t+4*τ-y)-(t+4*τ-y) ∧ 0 ≤ -((t+4*τ-y)-(t+4*τ-y)) := by omega
 have f42 : 0 ≤ (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ)) ∧ 0 ≤ -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))) := by omega
 have f44 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ)+t ∨ 0 ≤ 2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.2
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f45 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ ((a+y+ρ-2*τ+t)/2) ∨ 0 ≤ 2*((a+y+ρ-2*τ+t)/4)-((a+y+ρ-2*τ+t)/2) := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).shifted lev |>.1
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f97 : 0 ≤ 1-τ ∨ 0 ≤ τ-3 ∨ 0 ≤ 1-t ∨ 0 ≤ t-3 ∨ 0 ≤ 3-a-y ∨ 0 ≤ a+y-5 ∨ 0 ≤ ρ-1 ∨ 0 ≤ -ρ-1 ∨ 0 ≤ -y-1 ∨ 0 ≤ y-2 := by have q0:=info.jet74 lev; clear * - q0; by_contra! bad; apply q0 <;> omega
 have f98 : 0 ≤ (ucQ 2 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f110 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ 2*(τ/2)-τ := by clear * - dv; omega
 have f111 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 ≤ τ := by exact s.ht
 have f113 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear * - xx;omega
 have f114 : 0 ≤ t-2*(t/2) ∧ 0 ≤ 2*(t/2)-t := by have xx:=info.floor.secondEven lev;clear * - xx;omega
 have f104 : 0 ≤ 3-τ ∨ 0 ≤ τ-5 ∨ 0 ≤ (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f108 : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 ≤ -1-(217832*((8*a+20*ρ-8*τ))+2257344*(H)-255000*(y)-2255169*(τ)+2904316*((ucQ 2 τ))+56791*(i)+224671*(m)-1003588*((a%2))+0) := by clear * - bad64;omega
 exact _go 120 (_B 8 (_B 4 (_B 2 (_B 1 (_L (a%2)) (_L (a))) (_B 3 (_L (a/2)) (_L (t)))) (_B 6 (_B 5 (_L (H)) (_L (y))) (_B 7 (_L (τ)) (_L (i))))) (_B 12 (_B 10 (_B 9 (_L (m)) (_L (τ/2))) (_B 11 (_L (ρ)) (_L (ρ/2)))) (_B 14 (_B 13 (_L (((ucQ 2 τ)))) (_L ((a+y+ρ-2*τ)/2))) (_B 15 (_L (t/2)) (_B 16 (_L ((a+y+ρ-2*τ+t)/2)) (_L ((a+y+ρ-2*τ+t)/4))))))) (_B 26 (_B 13 (_B 6 (_B 3 (_B 1 (_L (_le (_n 0) (_a (_s (_v 0) (_v 1)) (_m 2 (_v 2))))) (_B 2 (_L (_le (_n 0) (_g (_a (_s (_v 0) (_v 1)) (_m 2 (_v 2)))))) (_L (_le (_n 0) (_v 0))))) (_B 4 (_L (_le (_n 0) (_s (_n 1) (_v 0)))) (_B 5 (_L (_le (_n 0) (_s (_v 1) (_v 0)))) (_L (_le (_n 0) (_s (_s (_s (_m 2 (_v 3)) (_v 1)) (_v 4)) (_v 5))))))) (_B 9 (_B 7 (_L (_le (_n 0) (_g (_s (_s (_s (_m 2 (_v 3)) (_v 1)) (_v 4)) (_v 5))))) (_B 8 (_L (_le (_n 0) (_v 1))) (_L (_le (_n 0) (_v 6))))) (_B 11 (_B 10 (_L (_le (_n 0) (_v 7))) (_L (_le (_n 0) (_v 8)))) (_B 12 (_L (_le (_n 0) (_s (_v 6) (_m 2 (_v 9))))) (_L (_le (_n 0) (_g (_s (_v 6) (_m 2 (_v 9)))))))))) (_B 19 (_B 16 (_B 14 (_L (_le (_n 0) (_s (_v 10) (_m 2 (_v 11))))) (_B 15 (_L (_le (_n 0) (_a (_s (_n 1) (_v 10)) (_m 2 (_v 11))))) (_L (_le (_n 0) (_v 4))))) (_B 17 (_L (_le (_n 0) (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))))) (_B 18 (_L (_le (_n 0) (_v 12))) (_L (_le (_n 0) (_a (_s (_v 12) (_v 6)) (_n 2))))))) (_B 22 (_B 20 (_L (_al (_le (_n 0) (_s (_n 3) (_v 6))) (_al (_le (_n 0) (_s (_v 6) (_n 5))) (_le (_n 0) (_s (_v 12) (_v 6)))))) (_B 21 (_L (_al (_le (_n 0) (_s (_n 7) (_v 6))) (_al (_le (_n 0) (_s (_v 6) (_n 9))) (_le (_n 0) (_s (_v 12) (_v 6)))))) (_L (_le (_n 0) (_v 5))))) (_B 24 (_B 23 (_L (_le (_n 0) (_s (_n 1) (_v 5)))) (_L (_al (_le (_n 0) (_g (_v 6))) (_le (_n 0) (_g (_v 5)))))) (_B 25 (_L (_al (_le (_n 0) (_a (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_v 1)) (_m 3 (_v 5)))) (_le (_n 0) (_a (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_m 4 (_v 1))) (_m 4 (_v 4)))))) (_L (_al (_le (_n 0) (_g (_v 6))) (_al (_le (_n 0) (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_n 1))) (_al (_le (_n 0) (_g (_v 0))) (_bo (_le (_n 0) (_s (_g (_v 10)) (_n 2))) (_le (_n 0) (_s (_m 3 (_v 1)) (_m 8 (_v 6)))))))))))))) (_B 39 (_B 32 (_B 29 (_B 27 (_L (_al (_le (_n 0) (_s (_s (_a (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_m 4 (_v 4))) (_m 4 (_v 1))) (_m 4 (_v 5)))) (_al (_le (_n 0) (_s (_s (_s (_a (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_m 3 (_v 5))) (_v 1)) (_m 16 (_v 6))) (_m 3 (_v 4)))) (_le (_n 0) (_s (_s (_a (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_m 5 (_v 5))) (_m 3 (_v 1))) (_m 32 (_v 6))))))) (_B 28 (_L (_le (_n 0) (_s (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))) (_m 2 (_v 13))))) (_L (_le (_n 0) (_g (_s (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))) (_m 2 (_v 13)))))))) (_B 30 (_L (_le (_n 0) (_s (_v 3) (_m 2 (_v 14))))) (_B 31 (_L (_le (_n 0) (_g (_s (_v 3) (_m 2 (_v 14)))))) (_L (_le (_n 0) (_s (_a (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))) (_v 3)) (_m 2 (_v 15)))))))) (_B 35 (_B 33 (_L (_le (_n 0) (_a (_s (_n 1) (_a (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))) (_v 3))) (_m 2 (_v 15))))) (_B 34 (_L (_le (_n 0) (_s (_v 15) (_m 2 (_v 16))))) (_L (_le (_n 0) (_a (_s (_n 1) (_v 15)) (_m 2 (_v 16))))))) (_B 37 (_B 36 (_L (_al (_le (_n 0) (_s (_n 1) (_v 6))) (_al (_le (_n 0) (_s (_v 6) (_n 3))) (_al (_le (_n 0) (_s (_n 1) (_v 3))) (_al (_le (_n 0) (_s (_v 3) (_n 3))) (_al (_le (_n 0) (_s (_s (_n 3) (_v 1)) (_v 5))) (_al (_le (_n 0) (_s (_a (_v 1) (_v 5)) (_n 5))) (_al (_le (_n 0) (_s (_v 10) (_n 1))) (_al (_le (_n 0) (_s (_g (_v 10)) (_n 1))) (_al (_le (_n 0) (_s (_g (_v 5)) (_n 1))) (_le (_n 0) (_s (_v 5) (_n 2))))))))))))) (_L (_le (_n 0) (_s (_g (_n 1)) (_a (_s (_a (_a (_a (_s (_s (_a (_m 217832 (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6)))) (_m 2257344 (_v 4))) (_m 255000 (_v 5))) (_m 2255169 (_v 6))) (_m 2904316 (_v 12))) (_m 56791 (_v 7))) (_m 224671 (_v 8))) (_m 1003588 (_v 0))) (_n 0)))))) (_B 38 (_L _0) (_L _0))))) (_B 45 (_B 42 (_B 40 (_L _0) (_B 41 (_L _0) (_L _0))) (_B 43 (_L _0) (_B 44 (_L _0) (_L _0)))) (_B 48 (_B 46 (_L _0) (_B 47 (_L _0) (_L _0))) (_B 50 (_B 49 (_L _0) (_L _0)) (_B 51 (_L _0) (_L _0))))))) (_E (_v 5) 0 (_J 24 (_E (_v 1) 0 (_E (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5)) 0 (_V 11 0x44d2820e9d60637c3a6418a010e941bbae03892269410e15ea0880384016287e012446a5d003900135f741123c6db3e038a0824) (_E (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))) (-1) (_E (_v 13) (-1) (_E (_v 10) 0 (_V 10 _hi) (_E (_v 6) 1 (_V 10 _hj) (_E (_v 13) (-2) (_E (_v 6) 2 (_V 6 0x22d022c012a0107011c0115) (_E (_v 9) 1 (_V 3 0x12d022e010c) (_J 19 (_V 3 0x22e0113010b) (_J 19 (_E (_v 9) 2 (_V 3 0x22f0113010c) (_E (_v 10) 2 (_V 5 0x8261430102f0110080b) (_E (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5)) 26 (_V 11 (_x0 _hi 68 0x215f0a0ecec8ab144aeb1a21c6d1c0c6739e002c6c09dd0039a8b6940017be0a7ee02417e1d847020037b385)) (_E (_s (_a (_m 2 (_v 1)) (_m 5 (_v 10))) (_m 2 (_v 6))) 1 (_E (_v 9) 3 (_V 11 (_x0 (_xL _hj 38 313 0xe2fc5803000000000d) 2 0x300000000004f086800602499f0e28049)) (_J 20 (_V 3 0x2330114010b) (_J 20 (_V 10 (_x0 _hj 92 0xc9431400d419e38003f78cc48aaa8d9304340a851c0132300b80058bc0850001)) (_V 10 (_x0 _hj 56 0xbb3fdc018419e38003f78cc48aaa8d9304289c58000130c02ac00503884f001e2b967b001))))) (_V 11 (_x2 _hi 274 0x211a76c116534912a6ce780d787170a19c5 68 0x1cd966c0027be0a7ee02417e1d84702001a2845)))))) (_V 10 (_x0 _hj 56 0xbb3fdc005419e38003f78cc48aaa8d9304289c58000140c02ac00503884f001e2b967b001)))))) (_V 11 (_x2 _hj 255 0x109e8801d63d799f0000ea920800622dd1 130 0x416b8000d34a99001f))))) (_V 11 _hk)) (_V 11 (_x0 _hi 62 0x84f44004aa3fde6a1c340e3103dc0001eca3e0f868fa15ad8af3c5d3b11e1c6017007153c6206ee52436051047)))) (_E (_v 3) 0 (_V 5 0x227012601050115010f) (_E (_v 14) 0 (_V 3 0x2280127011e) (_E (_s (_a (_m 2 (_v 1)) (_m 5 (_v 10))) (_m 2 (_v 6))) 0 (_V 12 (_x0 _ha 56 0x1f1ed803a9cbbd20007ae2166001400000000a4dcf000415c70400091c1e6003b1f7141003438e6f401d2b967b007)) (_J 26 (_J 35 (_V 12 (_x0 _hj 74 0x352e800ea00f90603a51f69c000227eb4a8aa748441616aa364c10a11d1bc0068300ab001e000000000096ad)) (_J 35 (_E (_v 9) 1 (_V 3 0x22a0123010c) (_J 19 (_V 3 0x22a0113010b) (_J 19 (_E (_v 9) 2 (_V 3 0x22b0113010c) (_V 13 (_x0 _h9 56 0x47fe00000fbd63d8001de33122a1eb05c10f021be40014d8e01001d64dc800018158d400025213bd001c5323a001c25b747001))) (_V 10 (_x0 _hj 56 0xbb3fdc001419e38003f78cc48aaa8d9304289c58000140c02ac00503884f001e2b967b001))))) (_J 35 (_V 3 0x2280123011d) (_J 35 (_E (_v 14) 1 (_V 3 0x22a0123011e) (_V 12 (_x0 _hj 74 0x352e800ea80f90603a5e0d78b2a982768b85a553a01602fd2a5c1140814140074b4e41401625b747000096ad))) (_J 35 (_E (_v 3) 2 (_E (_v 2) 0 (_V 13 (_x0 _h9 54 0xd8cc00000755080000bee0b48a87ac17043cb4861000508aa440074eaa100006244078006170a8000071af5d30008bc085001f)) (_E (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))) (-2) (_E (_v 1) 2 (_V 13 (_x0 _ha 54 0x7a82203ab89c7000ea1cee09001b137b580050000000029373c001179d30001c0cb45c009c7da70000725b7470078848ca001d)) (_E (_v 15) (-1) (_J 19 (_V 8 0x2828282e0d2d1420141d011811152013) (_J 19 (_V 12 (_x0 _ha 54 0x5498800ea10678e001332f400004800000001e60dc0010571c1000229a85800ecf949a400f25b74700703884f001f)) (_V 13 (_x0 _hk 70 0xd9ea1204a8018c352d9370155e30023ec36f296296983407231a50e88e3608b048707240303ed3000180000000000233b70400001e658cf)))) (_E (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5)) 12 (_V 6 0x82f142d142c0405011a1415) (_E (_v 10) 0 (_V 7 0x82a1030042d042c0405011a0c15) (_V 13 _hl))))) (_E (_v 13) (-1) (_V 3 0x22d012c011c) (_E (_v 15) 0 (_V 6 0x228022e022d0120011d011b) (_E (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5)) 7 (_V 12 _hm) (_V 13 (_x0 _hm 92 0x197348212a11fcefa662229779227bf5c95a43dcd428c4dea128281d0ad48a0093988e16edf1447804851db4f7a70128c80701))))))) (_V 11 (_x0 _ha 56 0x6836600070db2a60014da0d8a2aa26cac10b0fb160001c32d1700253e5269003c38e6f401d2b967b007))) (_J 35 (_E (_v 14) 1 (_V 5 0x42a01230105021e010f) (_V 12 (_x0 _hj 74 0x352e800ea80f90603a5e0d78b2a982768b85a553a01602fd2a5c1140814140074b4e41401625b747000096ad))) (_J 35 (_J 19 (_V 12 (_x0 _hj 74 0x6a5d000ea079ed603a57f7aa100227eb4a8ab094a41616aa364c10a3e687c00687fff04017000000000c96ad)) (_J 19 (_E (_v 9) 2 (_V 3 0x22a0113010c) (_V 13 (_x0 _h9 56 0x611ff6000726e400002de33122a1eb05c10f021be40014d8e01001d64dc800018158d400025213bd001c5323a001c25b747001))) (_V 11 (_x0 _hi 62 0x279eeeb39e7a4c3008a028ca3a5bc262eb69a3e861758afcf8a22e1e098f959fc95ae102e8b4e475f78a07)))) (_J 35 (_V 10 (_x2 _hb 312 0xb 55 0x60aab9800024759f40018417038002000000001)) (_J 35 (_Z 21 35) (_Z 22 35)))))))))) (_J 26 (_E (_v 2) 1 (_V 13 (_x0 _h9 55 0x41ff40000a69f300005cf2084543d60b821e3b2af60058a811c00308c582800c2f72a4000afa23520079d02fc002600000000f)) (_V 11 0x6a5d000eab7734003a50ddd700e26ff57003832269410e68d4ba0038112c53f0e600b143f00491028e57c3123cdb67c038a1024)) (_V 12 (_x0 _hj 71 0x13f17007503cf6b01d2f06bc595d9638a5c5d1fdae0b0b551b260850c5bc6003418055800f000000000074119)))))))) (_E (_v 1) 0 (_E (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5)) 0 (_V 11 (_x2 _hi 224 0x44d282045d8433369a7cc46291c0c6739e002c2487f9003 68 0x9e5f0400000267941)) (_E (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))) (-1) (_E (_v 13) (-1) (_E (_v 10) 0 (_V 10 _hi) (_E (_v 6) 1 (_V 10 _hj) (_E (_v 13) (-2) (_E (_v 6) 2 (_V 6 0x22d022c012a0107011c0115) (_E (_v 9) 1 (_V 3 0x12d022e010c) (_J 19 (_V 3 0x22e0113010b) (_J 19 (_E (_v 9) 2 (_V 3 0x22f0113010c) (_E (_v 10) 2 (_V 5 0x8261430102f0110080b) (_E (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5)) 26 (_V 11 (_x0 _hi 68 0x215f0a0ecec8ab144aeb1a21c6d1c0c6739e002c6c09dd0039a8b6940017be0a7ee02417e1d847020037b385)) (_E (_s (_a (_m 2 (_v 1)) (_m 5 (_v 10))) (_m 2 (_v 6))) 1 (_E (_v 9) 3 (_V 11 (_x0 (_xL _hj 38 313 0xe2fc5803000000000d) 2 0x300000000004f086800602499f0e28049)) (_J 20 (_V 3 0x2330114010b) (_J 20 (_V 10 (_x0 _hj 92 0xc9431400d419e38003f78cc48aaa8d9304340a851c0132300b80058bc0850001)) (_V 10 (_x0 _hj 56 0xbb3fdc018419e38003f78cc48aaa8d9304289c58000130c02ac00503884f001e2b967b001))))) (_V 11 (_x2 _hi 274 0x211a76c116534912a6ce780d787170a19c5 68 0x1cd966c0027be0a7ee02417e1d84702001a2845)))))) (_V 10 (_x0 _hj 56 0xbb3fdc005419e38003f78cc48aaa8d9304289c58000140c02ac00503884f001e2b967b001)))))) (_V 11 (_x2 _hj 255 0x109e8801d63d799f0000ea920800622dd1 130 0x416b8000d34a99001f))))) (_V 11 _hk)) (_V 11 (_x0 _hi 62 0x84f44004aa3fde6a1c340e3103dc0001eca3e0f868fa15ad8af3c5d3b11e1c6017007153c6206ee52436051047)))) (_E (_v 3) 0 (_V 5 0x227012601050115010f) (_J 25 (_V 11 (_x0 _hj 74 0x6a5d003a72c2f39003a7eb4a8aa748441616aa364c10a292fbd0078300ab001c000000000096ad)) (_J 25 (_E (_v 14) 0 (_V 3 0x2280127011e) (_E (_v 1) 1 (_V 12 (_x0 _ha 56 0x89c7003a9cbbd2000784ded6001400000000a4dcf000415c70400091c1e6003b3e5269003038e6f401d2b967b007)) (_E (_v 2) 0 (_V 4 0x22a012901030100) (_E (_s (_a (_m 2 (_v 1)) (_m 5 (_v 10))) (_m 2 (_v 6))) 0 (_V 2 0x42b0119) (_J 35 (_V 12 (_x0 _hj 74 0x352e800ea044bee03a51f69c000227eb4a8aa748441616aa364c10a11d1bc0068300ab001c000000000096ad)) (_J 35 (_E (_v 9) 1 (_V 3 0x22c0123010c) (_J 19 (_V 3 0x22c0113010b) (_J 19 (_E (_v 9) 2 (_V 3 0x22d0113010c) (_V 13 (_x0 _h9 56 0x47fe00000fbd63d8007ccf8b22a1eb05c10f021be40014d8e01001d64dc800018158d400005213bd001c5323a001c25b747001))) (_V 10 (_x0 _hj 56 0xbb3fdc007419e38003f78cc48aaa8d93042820505001e2300b8005c3884f001e2b967b001))))) (_J 35 (_V 3 0x2280123011d) (_J 35 (_E (_v 2) 2 (_V 12 (_x0 _ha 56 0x3ed4003ac5b7018004c7d8b00012000000007983700040dbd84000810fa600263e5269003438e6f401d2b967b007)) (_V 11 (_x0 _hj 73 0xd4ba007587dc9320074fd69515500e802c0544b3b821010282800f969c82802c4b6e8e0001babf))) (_J 35 (_E (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))) (-2) (_E (_v 1) 2 (_V 13 (_x0 _h9 55 0xd8e010000baa8400005d82a1c547abcaeb0b551b260850d8cc0003075508000304b0fe0032fa235200618bd9480024b6e8e00f)) (_E (_v 15) (-1) (_J 19 (_V 8 0x2828282e0c2d1420141d011914152013) (_J 19 (_V 12 (_x0 _ha 54 0x5498800ea14d566001332f400004800000001e60dc0010571c1000229a85800ecf949a400d25b74700703884f001f)) (_V 13 (_x0 _hk 70 0xd9ea1204a8018c352d9370155e30023ec36f296296983407231a50e88e3608b048707240303ed300019c73a9239d94cdec3f1c0c1e658cf)))) (_E (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5)) 12 (_V 6 0x82f142d142c040501181015) (_E (_v 10) 0 (_V 10 0x27d25143b0247efb0eb4d0cfec3ac01bbae0e247a82203831138e00e60b1af2c39558a1f80e481b6cf838a0224) (_V 13 _hl))))) (_E (_v 2) 1 (_E (_v 13) (-1) (_V 3 0x22e012c011c) (_E (_v 15) 0 (_V 6 0x228022f022e0120011d011b) (_E (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5)) 7 (_V 13 (_x0 (_x0 (_xL _hm 38 321 0xf8796d0801133f042003) 229 0x30f5) 2 0x48868001abc08500026f3d63001b09927c0e28109)) (_V 14 (_x0 _hm 93 0x32e690425423f9df87600427a20025733cfc2c25d4b36161f1c46db59a7c88a61389461adeb328d6245479038f89ec8145118d29b13848324038d))))) (_V 5 0x22d0123010201010115))) (_J 35 (_E (_v 3) 2 (_V 4 0x22c01230105010f) (_E (_v 14) 1 (_V 3 0x22d012c011e) (_V 12 (_x0 _hj 74 0x352e800eb444bee03a5e0d78b2a982768b85a553a01602fd2a5c114081414007cb4e41401625b747000096ad)))) (_J 35 (_J 19 (_V 13 (_x2 _ha 313 0xf504407545a37e01d426a89a0026eea940009 55 0x818357000e065a2e004e5b5e08003000000003a6ab608001)) (_J 19 (_E (_v 9) 2 (_V 3 0x22c0113010c) (_V 13 (_x0 _h9 56 0x47fe00000fbd63d8006ccf8b22a1eb05c10f021be40014d8e01001d64dc800018158d400005213bd001c5323a001c25b747001))) (_V 11 (_x0 _hi 100 0x9e7bb0046898d34a9a44bd6b41c146739e002c2daaf00028d6ffe000511cd02ee76417e1d84703)))) (_J 35 (_V 10 (_x0 _hj 74 0x3ee4990038000000009de33122aaa364c10a0de32c007c220914016082e07000096ad)) (_J 35 (_Z 21 35) (_Z 22 35)))))))))))))) (_J 25 (_E (_v 2) 0 (_V 4 0x228012601000119) (_E (_v 14) 0 (_V 3 0x2290127011e) (_J 35 (_V 12 (_x0 _hj 74 0x352e800ea444bee03a51f69c000227eb4a8aa748441616fd2a5c1140416b80078300ab001c000000000096ad)) (_J 35 (_E (_v 9) 1 (_V 3 0x22a0123010c) (_V 13 (_x0 _h9 56 0x611ff6000726e400003ccf8b22a1eb05c10f021be400148ffc00003711b840008158d400005213bd001c5323a001c25b747001))) (_J 35 (_V 3 0x2290123011d) (_J 35 (_V 11 (_x0 _hj 74 0x44bee03a52797c100227eb4a8aa748441616aa364c110081414007cb4e41401625b747000096ad)) (_J 35 (_E (_s (_a (_m 2 (_v 1)) (_m 5 (_v 10))) (_m 2 (_v 6))) 0 (_V 12 (_x0 _ha 56 0xfb5003aa0699a0007c80c9e00140000000069f87000438e680007032d17003f394eb9003438e6f401d2b967b007)) (_E (_v 1) 2 (_V 12 0x89c7003ab89c7000ea49957603a5ddd70a2489c70038644e3800e743d41103992269410e48279eec3910352e80e400db67c38a0124) (_E (_v 2) 1 (_V 4 0x12b022c01000119) (_V 5 0x22c0123010201010115)))) (_J 35 (_E (_v 2) 2 (_V 5 0x22a0125012301000119) (_V 11 (_x0 _hj 73 0xd4ba007547dc9320074fd695154e90882c153ecb9822010282800f969c82802c4b6e8e0001babf))) (_J 35 (_V 12 (_x0 _hi 62 0x247efb012a6c472b0115ff0e8ea68a2c8a4072f8edb2c008c1f353f58de7f8a22e1e61c8a1947093c6206ee524cb568007)) (_J 35 (_V 10 (_x0 _hj 74 0x3ee4990038000000009de33122aaa364c1100de32c007c220914016082e07000096ad)) (_J 35 (_Z 21 35) (_Z 22 35)))))))))))) (_V 10 0x7c83003a506eeb80e25ea08803831f48040ea0fa63103991db87d0e60058a1f804919cac0c0e3c6db3e038a0824))))))) (_E (_v 3) 0 (_V 5 0x226012501070105010f) (_J 23 (_E (_v 14) 0 (_V 3 0x2270126011e) (_J 26 (_V 12 (_x0 _hj 74 0x352e800e9f775c2890d76a08f169048f8b80b094a4167a9a3cfc113292fbd004032d170012000000000096ad)) (_J 26 (_E (_v 2) 1 (_E (_v 16) 0 (_V 14 (_x2 _h9 388 0x39684003a98e47000033be17a000f 54 0x4bb8c000f11c8e0003b787a7800140000000023f42940008a9851001f)) (_E (_v 11) (-1) (_E (_v 1) 2 (_V 5 0x82b282a08080110140e) (_E (_v 13) 1 (_V 6 0x282c0c2b1425141c20170110) (_V 12 (_x0 _hj 131 0x427a2007589f8b801d4706bc595d9638a5c5ce98600b01cf4fee08916520e000e921cf8009)))) (_V 12 (_x0 _ha 73 0x109e8801d52a7bec0021d1f31455d4d95821e082d7000313cbe0802c199e1801808a83e800876f4700003005f)))) (_E (_v 3) 2 (_V 7 0x22902280125010501020101010f) (_E (_v 14) 1 (_V 3 0x22a0129011e) (_E (_v 10) (-3) (_E (_v 11) (-2) (_E (_v 2) 3 (_V 6 0x142b102d0808080308000110) (_V 11 (_x0 _hj 71 0xd4ba01d6f06bc595730e8a5c5d0ff5c0b014d1e7e089840a0a000c05192800900000000001c377))) (_V 3 0x22c012b010d)) (_V 13 (_x0 _h9 71 0x61554000068c638000186ef04545560b821e082d7000297f2dc0006e2370800d1d989c801ee2d0aa0019fa14a000476f47)))))) (_E (_v 11) (-1) (_E (_v 13) 1 (_V 7 0x102918280825081c081701100c0e) (_V 11 0x84f4400ea41154cc3890167c2bb1221324550383427a200e6c352e8039a9868b80e5b7653b0391ac38c00e3c44906c38a0524)) (_V 12 (_x0 _ha 73 0x109e8801d42a7bec0021d1f31455d4d95821e082d7000313cbe0802c199e1801808a83e800876f4700003005f)))))) (_Z 23 37)))) 37 ⟨⟨⟨⟨⟨f3.1,⟨f3.2,f4.1⟩⟩,⟨f4.2,⟨f5,f6.1⟩⟩⟩,⟨⟨f6.2,⟨f7,f8⟩⟩,⟨⟨f9,f10⟩,⟨f11.1,f11.2⟩⟩⟩⟩,⟨⟨⟨f12.1,⟨f12.2,f13⟩⟩,⟨f14,⟨f15,f16⟩⟩⟩,⟨⟨f17,⟨f18,f19.1⟩⟩,⟨⟨f19.2,f20⟩,⟨f22,f24⟩⟩⟩⟩⟩,⟨⟨⟨⟨f31,⟨f33.1,f33.2⟩⟩,⟨f34.1,⟨f34.2,f35.1⟩⟩⟩,⟨⟨f35.2,⟨f37.1,f37.2⟩⟩,⟨⟨f97,bad⟩,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)

theorem uBYg {j:ℕ} (lev:2≤j) :
 uAC6 ⟨217832,2257344,0,-255000,-2255169,2904316,0⟩ ulU 2 5 j:=by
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
  by_cases ap : (1:ℤ) ≤ a <;> norm_num [ulU,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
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
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0) :
 0  ≤  319600*((8*a+20*ρ-8*τ))+1443200*(H)+139497*(y)-1440824*(τ)+1440824*((ucQ 2 τ))+414000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+6291243:=by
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
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ ∧ 0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f1 : 0 ≤ (a+y+ρ-2*τ)-a-y-ρ+2*τ ∧ 0 ≤ -((a+y+ρ-2*τ)-a-y-ρ+2*τ) := by omega
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ -(2*t-a-H-y) := by clear * - tt0;omega
 have f7 : 0 ≤ a := by clear * - ha;omega
 have f8 : 0 ≤ τ := by clear * - ht;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f11 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ -(τ-2*(τ/2)) := by clear * - dv;omega
 have f12 : 0 ≤ (ρ)-2*(ρ/2) ∧ 0 ≤ 1-(ρ)+2*(ρ/2) := by omega
 have f13 : 0 ≤ H+1 := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ)+12 := by clear * - d;omega
 have f15 : 0 ≤ (ucQ 2 τ) := by unfold ucQ;split_ifs <;> omega
 have f16 : 0 ≤ (ucQ 2 τ)-τ+2 := by unfold ucQ;split_ifs <;> omega
 have f19 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+16 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+13 ∨ 0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+20 := by clear * - hp;omega
 have f22 : 0 ≤ τ-1 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a+13 := by clear * - pol;omega
 have f23 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)-a ∨ 0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H+(16) := by clear * - pol;omega
 have f25 : 0 ≤ ((a+y+ρ-2*τ))-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ 1-((a+y+ρ-2*τ))+2*((a+y+ρ-2*τ)/2) := by omega
 have f27 : 0 ≤ φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) := by clear * - floor0;omega
 have f28 : 0 ≤ φ+1 := by clear * - floor0;omega
 have f34 : 0 ≤ (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1) ∧ 0 ≤ -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)) := by omega
 have f35 : 0 ≤ (t+4*τ-y)-(t+4*τ-y) ∧ 0 ≤ -((t+4*τ-y)-(t+4*τ-y)) := by omega
 have f36 : 0 ≤ (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ)) ∧ 0 ≤ -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))) := by omega
 have f37 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ) ∨ 0 ≤ 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.1
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f40 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ) ∨ 0 ≤ φ+(a+y+ρ-2*τ)+1 ∨ 0 ≤ 2*φ+(a+y+ρ-2*τ)+2-t := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,root1,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98 : 0 ≤ (ucQ 2 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f110 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ 2*(τ/2)-τ := by clear * - dv; omega
 have f111 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 ≤ τ := by exact s.ht
 have f104 : 0 ≤ 3-τ ∨ 0 ≤ τ-5 ∨ 0 ≤ (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f108 : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 ≤ -1-(319600*((8*a+20*ρ-8*τ))+1443200*(H)+139497*(y)-1440824*(τ)+1440824*((ucQ 2 τ))+414000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+6291243) := by clear * - bad64;omega
 exact _go 120 (_B 7 (_B 3 (_B 1 (_L (a%2)) (_B 2 (_L (a)) (_L (t)))) (_B 5 (_B 4 (_L (H)) (_L (y))) (_B 6 (_L (i)) (_L (m))))) (_B 10 (_B 8 (_L (τ)) (_B 9 (_L (τ/2)) (_L (ρ)))) (_B 12 (_B 11 (_L (ρ/2)) (_L (((ucQ 2 τ))))) (_B 13 (_L ((a+y+ρ-2*τ)/2)) (_L (φ)))))) (_B 19 (_B 9 (_B 4 (_B 2 (_B 1 (_L (_le (_n 0) (_v 0))) (_L (_le (_n 0) (_s (_n 1) (_v 0))))) (_B 3 (_L (_le (_n 0) (_s (_v 1) (_v 0)))) (_L (_le (_n 0) (_s (_s (_s (_m 2 (_v 2)) (_v 1)) (_v 3)) (_v 4)))))) (_B 6 (_B 5 (_L (_le (_n 0) (_g (_s (_s (_s (_m 2 (_v 2)) (_v 1)) (_v 3)) (_v 4))))) (_L (_le (_n 0) (_v 1)))) (_B 7 (_L (_le (_n 0) (_v 5))) (_B 8 (_L (_le (_n 0) (_v 6))) (_L (_le (_n 0) (_s (_v 7) (_m 2 (_v 8))))))))) (_B 14 (_B 11 (_B 10 (_L (_le (_n 0) (_g (_s (_v 7) (_m 2 (_v 8)))))) (_L (_le (_n 0) (_s (_v 9) (_m 2 (_v 10)))))) (_B 12 (_L (_le (_n 0) (_a (_s (_n 1) (_v 9)) (_m 2 (_v 10))))) (_B 13 (_L (_le (_n 0) (_a (_v 3) (_n 1)))) (_L (_le (_n 0) (_a (_s (_a (_m 8 (_v 1)) (_m 20 (_v 9))) (_m 8 (_v 7))) (_n 12))))))) (_B 16 (_B 15 (_L (_le (_n 0) (_v 11))) (_L (_le (_n 0) (_a (_s (_v 11) (_v 7)) (_n 2))))) (_B 17 (_L (_le (_n 0) (_v 4))) (_B 18 (_L (_le (_n 0) (_s (_n 1) (_v 4)))) (_L (_al (_bo (_le (_n 0) (_g (_v 7))) (_le (_n 0) (_g (_v 4)))) (_bo (_le (_n 0) (_s (_v 7) (_n 1))) (_le (_n 0) (_s (_v 4) (_n 1))))))))))) (_B 29 (_B 24 (_B 21 (_B 20 (_L (_al (_le (_n 0) (_s (_v 7) (_n 1))) (_le (_n 0) (_a (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 9))) (_m 8 (_v 7))) (_v 1)) (_n 13))))) (_L (_al (_le (_n 0) (_g (_v 7))) (_al (_le (_n 0) (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 9))) (_m 8 (_v 7))) (_v 1))) (_le (_n 0) (_a (_a (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 9))) (_m 8 (_v 7))) (_m 4 (_v 1))) (_m 4 (_v 3))) (_n 16))))))) (_B 22 (_L (_le (_n 0) (_s (_s (_a (_a (_v 1) (_v 4)) (_v 9)) (_m 2 (_v 7))) (_m 2 (_v 12))))) (_B 23 (_L (_le (_n 0) (_a (_s (_n 1) (_s (_a (_a (_v 1) (_v 4)) (_v 9)) (_m 2 (_v 7)))) (_m 2 (_v 12))))) (_L (_le (_n 0) (_s (_a (_v 13) (_s (_a (_a (_v 1) (_v 4)) (_v 9)) (_m 2 (_v 7)))) (_m 2 (_v 12)))))))) (_B 26 (_B 25 (_L (_le (_n 0) (_a (_v 13) (_n 1)))) (_L (_al (_le (_n 0) (_g (_v 7))) (_al (_le (_n 0) (_s (_g (_v 2)) (_n 1))) (_al (_le (_n 0) (_s (_s (_s (_n 1) (_v 1)) (_v 9)) (_m 6 (_v 7)))) (_al (_le (_n 0) (_s (_g (_a (_a (_a (_m 4 (_v 1)) (_m 3 (_v 4))) (_m 4 (_v 9))) (_n 1))) (_n 1))) (_al (_le (_n 0) (_s (_g (_s (_a (_v 2) (_m 4 (_v 7))) (_v 4))) (_n 1))) (_al (_le (_n 0) (_s (_g (_a (_s (_a (_v 2) (_m 4 (_v 7))) (_v 4)) (_s (_a (_a (_v 1) (_v 4)) (_v 9)) (_m 2 (_v 7))))) (_n 1))) (_al (_le (_n 0) (_s (_a (_a (_v 1) (_v 4)) (_v 9)) (_m 2 (_v 7)))) (_le (_n 0) (_s (_m 2 (_v 12)) (_s (_a (_a (_v 1) (_v 4)) (_v 9)) (_m 2 (_v 7)))))))))))))) (_B 27 (_L (_al (_le (_n 0) (_g (_v 7))) (_al (_le (_n 0) (_s (_g (_v 2)) (_n 1))) (_al (_le (_n 0) (_s (_s (_s (_n 1) (_v 1)) (_v 9)) (_m 6 (_v 7)))) (_al (_le (_n 0) (_s (_g (_a (_a (_a (_m 4 (_v 1)) (_m 3 (_v 4))) (_m 4 (_v 9))) (_n 1))) (_n 1))) (_al (_le (_n 0) (_s (_g (_s (_a (_v 2) (_m 4 (_v 7))) (_v 4))) (_n 1))) (_al (_le (_n 0) (_s (_g (_a (_s (_a (_v 2) (_m 4 (_v 7))) (_v 4)) (_s (_a (_a (_v 1) (_v 4)) (_v 9)) (_m 2 (_v 7))))) (_n 1))) (_al (_le (_n 0) (_s (_a (_a (_v 1) (_v 4)) (_v 9)) (_m 2 (_v 7)))) (_al (_le (_n 0) (_a (_a (_v 13) (_s (_a (_a (_v 1) (_v 4)) (_v 9)) (_m 2 (_v 7)))) (_n 1))) (_le (_n 0) (_s (_a (_a (_m 2 (_v 13)) (_s (_a (_a (_v 1) (_v 4)) (_v 9)) (_m 2 (_v 7)))) (_n 2)) (_v 2)))))))))))) (_B 28 (_L (_al (_le (_n 0) (_s (_n 3) (_v 7))) (_al (_le (_n 0) (_s (_v 7) (_n 5))) (_le (_n 0) (_s (_v 11) (_v 7)))))) (_L (_le (_n 0) (_s (_g (_n 1)) (_a (_s (_a (_a (_a (_a (_s (_a (_a (_m 319600 (_s (_a (_m 8 (_v 1)) (_m 20 (_v 9))) (_m 8 (_v 7)))) (_m 1443200 (_v 3))) (_m 139497 (_v 4))) (_m 1440824 (_v 7))) (_m 1440824 (_v 11))) (_m 414000 (_v 13))) (_m 56791 (_v 5))) (_m 224671 (_v 6))) (_m 1003588 (_v 0))) (_n 6291243))))))))) (_B 34 (_B 31 (_B 30 (_L _0) (_L _0)) (_B 32 (_L _0) (_B 33 (_L _0) (_L _0)))) (_B 36 (_B 35 (_L _0) (_L _0)) (_B 37 (_L _0) (_B 38 (_L _0) (_L _0))))))) (_E (_v 10) (-1) (_E (_v 12) (-1) (_J 18 (_V 6 0x281e0c05141620121410010d) (_J 20 (_Z 18 20) (_J 20 (_V 13 0x2703800e7a70380039d0299850e18b7c33038112f3900e604e07003961381c00e506791ec39f41f4a80e3d08420038c4e07000e2c292374387031c) (_V 13 0x12900a79b8dd6039dddd70a183d41103810651300e6025202960581600e5008a8c439f15fc380e380883a438d371bac0e2c0db67c387011c)))) (_J 18 (_J 19 (_Z 18 19) (_V 12 0x32898039eddd70a183d41103810651300e5c0f29403930430470e7c2f82e039215fc380e3b151028d1605800e300db67c387011c)) (_J 20 (_Z 18 20) (_J 20 (_V 12 0x30c460039d0610e10e19acc7703812c38500e609c0e003940ee65f0e7dcb882038f2703800e3a689a0038c6188c00e2c5ffd64387071c) (_V 13 0xca2600e796c9fc039dddd70a183d41103810651300e5c160580394065a780e4810c11c39115fc380e3805566838d2d93f80e2c0db67c387011c))))) (_J 18 (_V 12 _hn) (_J 25 (_Z 18 25) (_J 25 (_V 5 0x10501030219011e010c) (_J 25 (_V 5 0x21d010501190612010a) (_J 25 (_V 5 0x81d04050119031e040a) (_J 25 (_V 13 (_x0 _hn 106 0x30c460039d1ec68a160a3b90103102ccb0018000000000096ede0004eaba2000a075fe700040000000000ba0f7)) (_J 25 (_V 8 0x41d030501030219011e0412010c020a) (_J 25 (_V 12 (_x0 (_x0 (_x0 _hn 405 0x8a009) 168 0x7cc260007099ce4000c60bbb00013aae88002879f868001) 70 0x8a009)) (_E (_s (_a (_a (_v 1) (_v 4)) (_v 9)) (_m 2 (_v 7))) (-2) (_E (_v 7) 1 (_V 12 (_x0 _hn 169 0x1ffdc7001e8f63450b14ddd60818c71bc000e1202e800d1d57440014000000007)) (_J 26 (_Z 18 26) (_J 26 (_V 5 0x1050103021a011e010c) (_J 26 (_V 4 0x80200c05141a010d) (_J 26 (_V 5 0x8200c05051a0f1e010d) (_J 26 (_V 6 0x82001050103021a0111010c) (_J 26 (_V 7 0x302016050a03141a0a1e010d0a0c) (_J 26 (_Z 26 31) (_J 26 (_E (_v 12) (-2) (_E (_v 9) 0 (_J 20 (_Z 18 20) (_J 20 (_V 12 0x1381c003a24ceaa00e840a661438612f3900e68b7c3303812675500e644e070039419e47b0e7907d2a038f4210800e30292374387031c) (_V 12 (_x0 _hn 54 0x9b078000ff95e9a85b66eeb040c2405d0018090174006482a42000b07a189001037694401003f9b8000d95a2c0007)))) (_J 20 (_Z 18 20) (_J 20 (_V 11 _ho) (_V 11 (_x2 _ho 300 0x6cd1 70 0x1e34d4015077c6300144731fc01e14f06700086c0fb))))) (_E (_v 3) (-1) (_E (_v 2) 0 (_V 13 (_x2 _ho 146 0x24eac203a3c311800e867d54200020000000101234000109017400600f8f0001962c4e4000446885 70 0x5277a1)) (_V 14 (_x2 _hn 409 0x4e07001d18d30900742be3f 74 0x432fc00042405d00180901740064c73ca000726c27e00040000000011486400000be3f))) (_V 13 (_x2 _ho 148 0x1605800e890592803a1084388000aa37628594408304100000000000ae2b400008ff9d000120d2d 55 0x2590180003)))) (_E (_v 13) 0 (_V 13 (_x0 _hn 76 0x95bcd00e86707f2003dfad48a1629bbac1032853c400052158c000233affc004c9b09f80010000000000ac32000007209)) (_E (_v 12) (-2) (_E (_v 9) 0 (_J 20 (_Z 18 20) (_J 20 (_V 13 0x674bc00e8d1a65c03a20299850e1812f3903830979c80e68b7c330381234cb80e6454583039424f28f0e7907d2a038f46cd640e30292374387031c) (_V 13 0x64b8600e8ce2b5803a2ddd70a180651303830328980e683d41103811c56b00e641799cc3941ce34d0e7857f0e038f0545830e340db67c387011c))) (_J 27 (_V 11 0x6188c00e8c1944c03a1ddd70a185eccf03850f50440e080883a439e15fc380e3c58160038c2703800e6c0db67c387011c) (_J 27 (_E (_v 8) 2 (_V 3 0x2240109011b) (_E (_v 10) 0 (_J 20 (_Z 18 20) (_J 20 (_V 14 0x2c077c03a58d32e00e901843843860b0e140e0c5870a039a6b31dc0e0495bcd039403d84b0e7a67962038fa534940e31603be038b4699700e205ffd64387071c) (_V 14 0x1d1b2c03a538ad600e93775c28601944c0e0c0ca26039a0f50440e041799cc3948c9d0a7857f0e038f01baad0e34e8d96038b1c56b00e200db67c387011c))) (_E (_v 7) 6 (_V 13 0x20b2500e9af301403a5ddd70a18587bc038501944c0e0c3d41103820328980e6a327429e15fc380e3c5e673038c5e60280e280db67c387011c) (_J 20 (_Z 18 20) (_J 20 (_V 12 (_x0 _ho 70 0xddd70a18634230021d9b02c162e79f25819c5bd9106612d92030297c0b9042804f61c003000000000006713)) (_V 12 (_x0 _ho 70 0x50dc06b88776605bd69e5428796d79305d33326f018a3cf99300d8a8935a6896ecd929a3382040847f4b))))))) (_V 9 0x651300e87775c2860f50440e040883a439e04e0700e3458160038c15fc380e6c0db67c387011c)))) (_E (_v 2) 0 (_V 13 (_x2 _ho 146 0x24eac203a3c311800e887c57c00035bc6c216a5020c1044f84b400642b8ad000362c4e4000446885 70 0x5277a1)) (_V 14 (_x0 _hn 74 0x2703800e8c9c0e003a2c540b000f107642858a6eeb040c7346100060901740064bdf9e000726c27e00040000000011486400000be3f)))))))))))))) (_V 13 (_x0 (_x0 (_x0 _hn 405 0xf3fee073e8a009) 168 0x7cc260007099ce4000c0000000013aae88001479f868001) 70 0x8a009)))))))))))) 29 ⟨⟨⟨⟨⟨f4.1,f4.2⟩,⟨f5,f6.1⟩⟩,⟨⟨f6.2,f7⟩,⟨f9,⟨f10,f11.1⟩⟩⟩⟩,⟨⟨⟨f11.2,f12.1⟩,⟨f12.2,⟨f13,f14⟩⟩⟩,⟨⟨f15,f16⟩,⟨f19.1,⟨f19.2,f20⟩⟩⟩⟩⟩,⟨⟨⟨⟨f22,f23⟩,⟨f25.1,⟨f25.2,f27⟩⟩⟩,⟨⟨f28,f37⟩,⟨f40,⟨f104,bad⟩⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)

private theorem uDJL {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0) :
 0  ≤  319600*((8*a+20*ρ-8*τ))+1443200*(H)+139497*(y)-1440824*(τ)+1440824*((ucQ 2 τ))+414000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+3002490:=by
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
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ ∧ 0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f1 : 0 ≤ (a+y+ρ-2*τ)-a-y-ρ+2*τ ∧ 0 ≤ -((a+y+ρ-2*τ)-a-y-ρ+2*τ) := by omega
 have f2 : 0 ≤ (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ) ∧ 0 ≤ -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)) := by omega
 have f3 : 0 ≤ (a%2)-a+2*(a/2) ∧ 0 ≤ -((a%2)-a+2*(a/2)) := by omega
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ -(2*t-a-H-y) := by clear * - tt0;omega
 have f7 : 0 ≤ a := by clear * - ha;omega
 have f8 : 0 ≤ τ := by clear * - ht;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f11 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ -(τ-2*(τ/2)) := by clear * - dv;omega
 have f12 : 0 ≤ (ρ)-2*(ρ/2) ∧ 0 ≤ 1-(ρ)+2*(ρ/2) := by omega
 have f13 : 0 ≤ H+1 := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ)+8 := by clear * - d;omega
 have f15 : 0 ≤ (ucQ 2 τ) := by unfold ucQ;split_ifs <;> omega
 have f16 : 0 ≤ (ucQ 2 τ)-τ+2 := by unfold ucQ;split_ifs <;> omega
 have f17 : 0 ≤ 3-τ ∨ 0 ≤ τ-5 ∨ 0 ≤ (ucQ 2 τ)-τ := by unfold ucQ;split_ifs <;> omega
 have f19 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+12 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+11 ∨ 0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+15 := by clear * - hp;omega
 have f23 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)-a ∨ 0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H+(12) := by clear * - pol;omega
 have f24 : 0 ≤ (8*a+20*ρ-8*τ)-a+11 ∨ 0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H+(12) := by clear * - pol;omega
 have f26 : 0 ≤ (8*a+20*ρ-8*τ)+7 ∨ 0 ≤ H-a-1 ∧ 0 ≤ τ-1 := by clear * - d pos;omega
 have f27 : 0 ≤ (8*a+20*ρ-8*τ)-(-3) ∨ 0 ≤ (-5)-(8*a+20*ρ-8*τ) ∨ 0 ≤ τ-(1) ∨ 0 ≤ (-1)-τ ∨ 0 ≤ a-(8) ∨ 0 ≤ (6)-a ∨ 0 ≤ H-5 := by clear * - first;omega
 have f31 : 0 ≤ ((a+y+ρ-2*τ))-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ 1-((a+y+ρ-2*τ))+2*((a+y+ρ-2*τ)/2) := by omega
 have f32 : 0 ≤ (t)-2*(t/2) ∧ 0 ≤ 1-(t)+2*(t/2) := by omega
 have f33 : 0 ≤ φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) := by clear * - floor0;omega
 have f34 : 0 ≤ φ+1 := by clear * - floor0;omega
 have f35 : 0 ≤ ((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2) ∧ 0 ≤ 1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2) := by omega
 have f36 : 0 ≤ ((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2) ∧ 0 ≤ -(((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)) := by omega
 have f38 : 0 ≤ (((a+y+ρ-2*τ+t)/2)+t)-2*(((a+y+ρ-2*τ+t)/2+t)/2) ∧ 0 ≤ 1-(((a+y+ρ-2*τ+t)/2)+t)+2*(((a+y+ρ-2*τ+t)/2+t)/2) := by omega
 have f39 : 0 ≤ (3*a+1)-(3*a+1) ∧ 0 ≤ -((3*a+1)-(3*a+1)) := by omega
 have f40 : 0 ≤ (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1) ∧ 0 ≤ -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)) := by omega
 have f41 : 0 ≤ (t+4*τ-y)-(t+4*τ-y) ∧ 0 ≤ -((t+4*τ-y)-(t+4*τ-y)) := by omega
 have f42 : 0 ≤ (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ)) ∧ 0 ≤ -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))) := by omega
 have f43 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ) ∨ 0 ≤ 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.1
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f44 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ)+t ∨ 0 ≤ 2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.2
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f45 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ φ+(a+y+ρ-2*τ) ∨ 0 ≤ 4*φ+4*(a+y+ρ-2*τ)+4-(3*a+1)+1 ∨ 0 ≤ 4*φ+4*(a+y+ρ-2*τ)+4-(4*a+3*y+4*ρ+1)+1 ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y) ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y+(a+y+ρ-2*τ)) ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2-t ∨ 0 ≤ 2*φ+(a+y+ρ-2*τ)+2-t := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,root1,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f46 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ) ∨ 0 ≤ φ+(a+y+ρ-2*τ)+1 ∨ 0 ≤ 2*φ+(a+y+ρ-2*τ)+2-t := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,root1,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98 : 0 ≤ (ucQ 2 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f110 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ 2*(τ/2)-τ := by clear * - dv; omega
 have f111 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 ≤ τ := by exact s.ht
 have f104 : 0 ≤ 3-τ ∨ 0 ≤ τ-5 ∨ 0 ≤ (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f108 : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 ≤ -1-(319600*((8*a+20*ρ-8*τ))+1443200*(H)+139497*(y)-1440824*(τ)+1440824*((ucQ 2 τ))+414000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+3002490) := by clear * - bad64;omega
 exact _go 120 (_B 9 (_B 4 (_B 2 (_B 1 (_L (a%2)) (_L (a))) (_B 3 (_L (a/2)) (_L (t)))) (_B 6 (_B 5 (_L (H)) (_L (y))) (_B 7 (_L (τ)) (_B 8 (_L (i)) (_L (m)))))) (_B 13 (_B 11 (_B 10 (_L (τ/2)) (_L (ρ))) (_B 12 (_L (ρ/2)) (_L (((ucQ 2 τ)))))) (_B 15 (_B 14 (_L ((a+y+ρ-2*τ)/2)) (_L (t/2))) (_B 16 (_L (φ)) (_B 17 (_L ((a+y+ρ-2*τ+t)/2)) (_L (((a+y+ρ-2*τ+t)/2+t)/2))))))) (_B 33 (_B 16 (_B 8 (_B 4 (_B 2 (_B 1 (_L (_le (_n 0) (_a (_s (_v 0) (_v 1)) (_m 2 (_v 2))))) (_L (_le (_n 0) (_g (_a (_s (_v 0) (_v 1)) (_m 2 (_v 2))))))) (_B 3 (_L (_le (_n 0) (_v 0))) (_L (_le (_n 0) (_s (_n 1) (_v 0)))))) (_B 6 (_B 5 (_L (_le (_n 0) (_s (_v 1) (_v 0)))) (_L (_le (_n 0) (_s (_s (_s (_m 2 (_v 3)) (_v 1)) (_v 4)) (_v 5))))) (_B 7 (_L (_le (_n 0) (_g (_s (_s (_s (_m 2 (_v 3)) (_v 1)) (_v 4)) (_v 5))))) (_L (_le (_n 0) (_v 1)))))) (_B 12 (_B 10 (_B 9 (_L (_le (_n 0) (_v 6))) (_L (_le (_n 0) (_v 7)))) (_B 11 (_L (_le (_n 0) (_v 8))) (_L (_le (_n 0) (_s (_v 6) (_m 2 (_v 9))))))) (_B 14 (_B 13 (_L (_le (_n 0) (_g (_s (_v 6) (_m 2 (_v 9)))))) (_L (_le (_n 0) (_s (_v 10) (_m 2 (_v 11)))))) (_B 15 (_L (_le (_n 0) (_a (_s (_n 1) (_v 10)) (_m 2 (_v 11))))) (_L (_le (_n 0) (_a (_v 4) (_n 1)))))))) (_B 24 (_B 20 (_B 18 (_B 17 (_L (_le (_n 0) (_a (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_n 8)))) (_L (_le (_n 0) (_v 12)))) (_B 19 (_L (_le (_n 0) (_a (_s (_v 12) (_v 6)) (_n 2)))) (_L (_al (_le (_n 0) (_s (_n 3) (_v 6))) (_al (_le (_n 0) (_s (_v 6) (_n 5))) (_le (_n 0) (_s (_v 12) (_v 6)))))))) (_B 22 (_B 21 (_L (_le (_n 0) (_v 5))) (_L (_le (_n 0) (_s (_n 1) (_v 5))))) (_B 23 (_L (_al (_bo (_le (_n 0) (_g (_v 6))) (_le (_n 0) (_g (_v 5)))) (_bo (_le (_n 0) (_s (_v 6) (_n 1))) (_le (_n 0) (_s (_v 5) (_n 1)))))) (_L (_al (_le (_n 0) (_g (_v 6))) (_al (_le (_n 0) (_a (_s (_a (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_m 4 (_v 4))) (_m 4 (_v 1))) (_n 12))) (_al (_le (_n 0) (_a (_s (_s (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_v 1)) (_m 16 (_v 6))) (_m 3 (_v 4))) (_n 11))) (_le (_n 0) (_a (_s (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_m 3 (_v 1))) (_m 32 (_v 6))) (_n 15)))))))))) (_B 28 (_B 26 (_B 25 (_L (_al (_le (_n 0) (_g (_v 6))) (_al (_le (_n 0) (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_v 1))) (_le (_n 0) (_a (_a (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_m 4 (_v 1))) (_m 4 (_v 4))) (_n 12)))))) (_L (_al (_le (_n 0) (_a (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_v 1)) (_n 11))) (_le (_n 0) (_a (_a (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_m 4 (_v 1))) (_m 4 (_v 4))) (_n 12)))))) (_B 27 (_L (_al (_le (_n 0) (_a (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_n 7))) (_bo (_le (_n 0) (_s (_s (_v 4) (_v 1)) (_n 1))) (_le (_n 0) (_s (_v 6) (_n 1)))))) (_L (_al (_le (_n 0) (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_g (_n 3)))) (_al (_le (_n 0) (_s (_g (_n 5)) (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))))) (_al (_le (_n 0) (_s (_v 6) (_n 1))) (_al (_le (_n 0) (_s (_g (_n 1)) (_v 6))) (_al (_le (_n 0) (_s (_v 1) (_n 8))) (_al (_le (_n 0) (_s (_n 6) (_v 1))) (_le (_n 0) (_s (_v 4) (_n 5)))))))))))) (_B 30 (_B 29 (_L (_le (_n 0) (_s (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))) (_m 2 (_v 13))))) (_L (_le (_n 0) (_a (_s (_n 1) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6)))) (_m 2 (_v 13)))))) (_B 31 (_L (_le (_n 0) (_s (_v 3) (_m 2 (_v 14))))) (_B 32 (_L (_le (_n 0) (_a (_s (_n 1) (_v 3)) (_m 2 (_v 14))))) (_L (_le (_n 0) (_s (_a (_v 15) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6)))) (_m 2 (_v 13))))))))))) (_B 49 (_B 41 (_B 37 (_B 35 (_B 34 (_L (_le (_n 0) (_a (_v 15) (_n 1)))) (_L (_le (_n 0) (_s (_a (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))) (_v 3)) (_m 2 (_v 16)))))) (_B 36 (_L (_le (_n 0) (_a (_s (_n 1) (_a (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))) (_v 3))) (_m 2 (_v 16))))) (_L (_le (_n 0) (_s (_a (_v 16) (_v 3)) (_m 2 (_v 17))))))) (_B 39 (_B 38 (_L (_le (_n 0) (_a (_s (_n 1) (_a (_v 16) (_v 3))) (_m 2 (_v 17))))) (_L (_al (_le (_n 0) (_g (_v 6))) (_al (_le (_n 0) (_s (_g (_v 3)) (_n 1))) (_al (_le (_n 0) (_s (_s (_s (_n 1) (_v 1)) (_v 10)) (_m 6 (_v 6)))) (_al (_le (_n 0) (_s (_g (_a (_a (_a (_m 4 (_v 1)) (_m 3 (_v 5))) (_m 4 (_v 10))) (_n 1))) (_n 1))) (_al (_le (_n 0) (_s (_g (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5))) (_n 1))) (_al (_le (_n 0) (_s (_g (_a (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5)) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))))) (_n 1))) (_al (_le (_n 0) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6)))) (_le (_n 0) (_s (_m 2 (_v 13)) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6)))))))))))))) (_B 40 (_L (_al (_le (_n 0) (_g (_v 6))) (_al (_le (_n 0) (_s (_g (_v 3)) (_n 1))) (_al (_le (_n 0) (_s (_s (_s (_n 1) (_v 1)) (_v 10)) (_m 6 (_v 6)))) (_al (_le (_n 0) (_s (_g (_a (_a (_a (_m 4 (_v 1)) (_m 3 (_v 5))) (_m 4 (_v 10))) (_n 1))) (_n 1))) (_al (_le (_n 0) (_s (_g (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5))) (_n 1))) (_al (_le (_n 0) (_s (_g (_a (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5)) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))))) (_n 1))) (_al (_le (_n 0) (_a (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))) (_v 3))) (_le (_n 0) (_s (_s (_m 2 (_v 16)) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6)))) (_v 3))))))))))) (_L (_al (_le (_n 0) (_g (_v 6))) (_al (_le (_n 0) (_s (_g (_v 3)) (_n 1))) (_al (_le (_n 0) (_s (_s (_s (_n 1) (_v 1)) (_v 10)) (_m 6 (_v 6)))) (_al (_le (_n 0) (_s (_g (_a (_a (_a (_m 4 (_v 1)) (_m 3 (_v 5))) (_m 4 (_v 10))) (_n 1))) (_n 1))) (_al (_le (_n 0) (_s (_g (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5))) (_n 1))) (_al (_le (_n 0) (_s (_g (_a (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5)) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))))) (_n 1))) (_al (_le (_n 0) (_a (_v 15) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))))) (_al (_le (_n 0) (_a (_s (_a (_a (_m 4 (_v 15)) (_m 4 (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))))) (_n 4)) (_a (_m 3 (_v 1)) (_n 1))) (_n 1))) (_al (_le (_n 0) (_a (_s (_a (_a (_m 4 (_v 15)) (_m 4 (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))))) (_n 4)) (_a (_a (_a (_m 4 (_v 1)) (_m 3 (_v 5))) (_m 4 (_v 10))) (_n 1))) (_n 1))) (_al (_le (_n 0) (_s (_a (_a (_m 2 (_v 15)) (_m 2 (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))))) (_n 2)) (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5)))) (_al (_le (_n 0) (_s (_a (_a (_m 2 (_v 15)) (_m 2 (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))))) (_n 2)) (_a (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5)) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6)))))) (_al (_le (_n 0) (_s (_a (_a (_m 2 (_v 15)) (_m 2 (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))))) (_n 2)) (_v 3))) (_le (_n 0) (_s (_a (_a (_m 2 (_v 15)) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6)))) (_n 2)) (_v 3))))))))))))))))))) (_B 45 (_B 43 (_B 42 (_L (_al (_le (_n 0) (_g (_v 6))) (_al (_le (_n 0) (_s (_g (_v 3)) (_n 1))) (_al (_le (_n 0) (_s (_s (_s (_n 1) (_v 1)) (_v 10)) (_m 6 (_v 6)))) (_al (_le (_n 0) (_s (_g (_a (_a (_a (_m 4 (_v 1)) (_m 3 (_v 5))) (_m 4 (_v 10))) (_n 1))) (_n 1))) (_al (_le (_n 0) (_s (_g (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5))) (_n 1))) (_al (_le (_n 0) (_s (_g (_a (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5)) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))))) (_n 1))) (_al (_le (_n 0) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6)))) (_al (_le (_n 0) (_a (_a (_v 15) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6)))) (_n 1))) (_le (_n 0) (_s (_a (_a (_m 2 (_v 15)) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6)))) (_n 2)) (_v 3)))))))))))) (_L (_al (_le (_n 0) (_s (_n 7) (_v 6))) (_al (_le (_n 0) (_s (_v 6) (_n 9))) (_le (_n 0) (_s (_v 12) (_v 6))))))) (_B 44 (_L (_le (_n 0) (_s (_g (_n 1)) (_a (_s (_a (_a (_a (_a (_s (_a (_a (_m 319600 (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6)))) (_m 1443200 (_v 4))) (_m 139497 (_v 5))) (_m 1440824 (_v 6))) (_m 1440824 (_v 12))) (_m 414000 (_v 15))) (_m 56791 (_v 7))) (_m 224671 (_v 8))) (_m 1003588 (_v 0))) (_n 3002490))))) (_L _0))) (_B 47 (_B 46 (_L _0) (_L _0)) (_B 48 (_L _0) (_L _0))))) (_B 57 (_B 53 (_B 51 (_B 50 (_L _0) (_L _0)) (_B 52 (_L _0) (_L _0))) (_B 55 (_B 54 (_L _0) (_L _0)) (_B 56 (_L _0) (_L _0)))) (_B 61 (_B 59 (_B 58 (_L _0) (_L _0)) (_B 60 (_L _0) (_L _0))) (_B 63 (_B 62 (_L _0) (_L _0)) (_B 64 (_L _0) (_B 65 (_L _0) (_L _0)))))))) (_E (_v 10) (-1) (_J 26 (_E (_v 11) (-1) (_E (_v 1) 1 (_V 4 0x82e142c0808011a) (_E (_v 3) 0 (_V 5 0x22f012e01050114010f) (_J 22 (_E (_v 2) 0 (_V 4 0x231012e01030100) (_E (_v 16) 0 (_V 14 _hp) (_E (_v 17) 0 (_V 4 0x2330132012f0125) (_E (_v 1) 2 (_V 13 (_x2 _hp 282 0x7c73380ec8efd53000574e414007bc77028ab9d857043ca0f070025 93 0x63936000353787804c7f527a001)) (_E (_v 13) 0 (_V 6 0xc342835141d011a20161414) (_E (_v 14) 0 (_V 14 (_x0 _hp 55 0x4b331c0009bb62100025bc9cb1453983e080964060000662d3b00100000000000f4b58800f333a15800cbad21e0131fd49e800a8aedf000f)) (_E (_v 17) 1 (_V 16 0x810f1004b7040e9c6012d8979c803b50299850e250842003862df0cc0e0c040878804a5810f100e8c4bce403a002074e301278508ac039af220a80e58c9b6ec39441f4a80e4429237438a032b) (_E (_s (_a (_m 2 (_v 1)) (_m 5 (_v 10))) (_m 2 (_v 6))) (-1) (_E (_v 15) 1 (_E (_v 10) (-3) (_J 25 (_J 27 (_V 2 0x438011b) (_J 27 (_V 4 0x143a0808071b0819) (_J 27 (_Z 22 27) (_J 27 (_Z 27 8) (_J 27 (_V 3 0x438011b0119) (_J 27 (_V 4 0x143a0808081b011a) (_V 10 _hq))))))) (_V 11 (_x0 _hq 130 0xdc37003670add2e19643010b09017400884152c003a06ffb0000041f56000f))) (_E (_v 1) 4 (_E (_v 2) 1 (_V 13 (_x2 _hq 302 0x1d42a003bcc311800ed7775c28986cc1f04051a17 55 0xef1a800039f329800349537de0130bee68800a07f37000f)) (_V 14 (_x2 _hp 388 0x1763ce000e7f2848002cc94a70019 93 0x1fca10004200000000011ada2003e2e05d600db53787804c2d557a001))) (_V 11 (_x0 _hq 55 0x4e07001ddde2fe5156b1b260850480ba004420a96001d1c0fe400182fb9a20010bee68800a07f37000f)))) (_E (_v 13) 1 (_E (_v 10) (-3) (_V 6 0xc3b103a081d011a08160814) (_V 13 (_x0 _hq 93 0x1b86e007760ca2601dcac0b00076c00000000caae2000a1202e80111d0740000a0dff60000030c57804c5c42a2001))) (_J 25 (_V 12 0x30c46003ba521f700ee42d0fac389c713740e0d86230039c3a85400e651773ac3b081c0d80e5804773b60491011e4780123cb2444c38a0d2b) (_V 12 _hr)))) (_V 10 _hs))))))))) (_J 24 (_Z 22 24) (_J 24 (_J 23 (_Z 22 23) (_J 23 (_V 11 0x1abdb4012b01843843896b31dc0e0cb0e1403a110fe000e609a26803970ee65f0ec044fbe039699e5880e445ffd6438a072b) (_J 23 (_V 11 0x6188c00eb01843843896b31dc0e0cb0e1403a12703800e5c3b997c3b001fd55f8125a679620391010f3100123c5ffd6438a072b) (_V 11 (_x2 _hq 352 0x3a85400eb 55 0x23900000603604c8055ddc0e00000bee68800a07f37000f))))) (_V 11 (_x0 _hq 93 0x1b86e006e215ba5c32f8a25010aaec27d15b83cfe7313dcbe2dccc6ff0c73ab645342081))))))) (_V 3 0x22d012c010d)) (_V 11 (_x2 _hs 170 0xdc37003bf5c1704c74a1d38a8c56153e029d61e010c03f9b8003 54 0x46928001f))) (_J 22 (_V 11 (_x2 _hs 283 0xc311801d6672b65153fbcae087 189 0x5207)) (_J 26 (_E (_v 9) 0 (_V 3 0x22e0116010c) (_J 41 (_Z 22 41) (_J 41 (_V 5 0x10701050229012d010f) (_J 41 (_V 5 0x4002ae0c071429011a800b) (_J 41 (_V 6 0x102e0c070529011a0f2d080b) (_J 41 (_V 7 0x102e0107010502290115010f080b) (_J 41 (_V 8 0x602e16070a051429011a0a2d0a0f300b) (_J 41 (_J 40 (_Z 22 40) (_J 40 (_V 5 0x10701050228012d010f) (_J 40 (_V 5 0x102e012901280115080b) (_J 40 (_V 5 0x102e042901280115080b) (_J 40 (_V 13 (_x0 _hq 55 0x968ef202576eeb8512750a801c2b0c40eecd7f80ba0955c62b0a9f014e8e6b1d10174fbbf2d1fd3886c963447073992c9f8fe038d)) (_J 40 (_V 13 (_x0 _hq 55 0x968ef202576eeb8512750a801c2eb49ceecd7f80ba0955c62b0a9f014e8e6b1d10174fbbf2d1fd3886c963447073992c9f8fe038d)) (_J 40 (_V 12 (_x0 _hr 56 0x4b2bc00143cd4700054000000031b51800842405d002b173274007c9d2b0c00c03bd7f00840fe6e001e166378001)) (_J 40 (_V 12 (_x0 _hr 56 0x17190001433996c0054000000034687c00843b102002b173274007ca8dcbc00c03bd7f00840fe6e001e1de520001)) (_J 40 (_V 12 (_x0 _hr 56 0x2e5cc00143cd470005400000003604c800843b102002b173274007c977adc00c03bd7f00840fe6e001e1acd98001)) (_J 40 (_V 13 (_x0 _hq 55 0x8349001d71c787a0759bbae14480a4cd82185a2db001502bcd4001232ab8800c1675af801e0000000038adc9280366a5cf000d)) (_J 40 (_V 13 (_x0 _hq 55 0x8349001d71c787a0759bbae14480a4cd8218547ee001502bcd4001232ab8800c1675af801e0000000038adc9280366a5cf000d)) (_J 40 (_V 13 (_x0 _hq 55 0x50bf801d71c787a0759bbae14480a4cd82185a2db001502bcd4001232ab8800c100173801e0000000038adc92803603a7b000d)) (_V 13 (_x0 _hq 55 0x50bf801d71c787a0759bbae14480a4cd8218547ee001502bcd4001232ab8800c100173801e0000000038adc92803603a7b000d)))))))))))))) (_J 41 (_E (_v 10) 0 (_J 24 (_Z 22 24) (_J 24 (_J 38 (_Z 22 38) (_J 38 (_V 5 0x10701050226012d010f) (_J 38 (_V 5 0xd2f642e07260118320b) (_J 38 (_V 6 0x342f402e07260418152d200b) (_J 38 (_V 8 _ht) (_J 38 (_V 8 _hu) (_J 38 (_J 40 (_Z 22 40) (_J 40 (_V 5 0x10701050228012d010f) (_J 40 (_V 5 0x102e012801260115080b) (_J 40 (_V 5 0x102e012804260115080b) (_J 40 (_V 8 0x12f142e0105022801260215010f0a0b) (_J 40 (_V 8 0x12f142e0105022803260215010f0a0b) (_J 40 (_V 12 (_x0 _hr 56 0x4b2bc00143cd470005400000001756780080bf8850025173274007c9d2b0c00c03bd7f00840fe6e001e166378001)) (_J 40 (_V 12 (_x0 _hr 56 0x17190001433996c005400000001093040080a8fdc0025173274007ca8dcbc00c03bd7f00840fe6e001e1de520001)) (_J 40 (_V 12 (_x0 _hr 56 0x2e5cc00143cd470005400000001093040080a14f10025173274007c977adc00c03bd7f00840fe6e001e1acd98001)) (_J 40 (_V 13 (_x0 _hq 55 0x8349001d71c787a0759bbae14480a4cd821818f1b8015920bd6000e32ab8800c1675af801e0000000038adc9280366a5cf000d)) (_J 40 (_V 13 (_x0 _hq 55 0x8349001d71c787a0759bbae14480a4cd821818f1b8015919f02000e32ab8800c1675af801e0000000038adc9280366a5cf000d)) (_J 40 (_V 13 (_x0 _hq 55 0x50bf801d71c787a0759bbae14480a4cd821818f1b8015920bd6000e32ab8800c100173801e0000000038adc92803603a7b000d)) (_V 13 (_x0 _hq 55 0x50bf801d71c787a0759bbae14480a4cd821818f1b8015919f02000e32ab8800c100173801e0000000038adc92803603a7b000d)))))))))))))) (_E (_s (_a (_m 2 (_v 1)) (_m 5 (_v 10))) (_m 2 (_v 6))) 0 (_V 5 0x730052f042e0218020b) (_E (_v 1) 2 (_V 5 0x731142f102e0118080b) (_E (_v 3) 1 (_V 5 0x13102320105012d010f) (_J 19 (_V 12 (_x0 _hq 54 0x556680ec0b02c003b29d50822a8e364c10a1054b0009c4152c00320bb03400643f27fc0030d94b9001c000000003)) (_J 19 (_V 11 0xf69500ebc1843843892c38500ea5acc77038320b2500e607547c43954ceaa00e4e6796203929a26800e3c5ffd6438a072b) (_V 12 (_x0 _hr 73 0x78cc000040f8af8002a00000000bab3c001c1202e80150b993a003e01c8e00018e6018004a00000000104683)))))))))))))) (_E (_v 2) 0 (_V 7 _hv) (_E (_v 13) (-1) (_J 38 (_Z 22 38) (_J 38 (_V 7 _hw) (_J 38 (_V 7 _hx) (_J 38 (_V 6 0x830042c012604020401032d) (_J 38 (_V 9 _hy) (_J 38 (_V 10 _hz) (_J 38 (_V 3 0x2310126011d) (_E (_v 6) 2 (_V 8 _hA) (_E (_v 9) 1 (_V 3 0x2330132010c) (_V 12 (_x0 _hr 56 0x755e600153efc500028000000017567800840000000001937aa001818a4d000112710000940000000031b3280001))))))))))) (_V 13 (_x0 _hs 130 0xf3fee03b11107480ec10c23903acce56ca2af845dc10a090174008c79fe7003d1d7f9c005c79f868001)))))) (_E (_v 15) 1 (_V 11 (_x0 _hs 130 0x60bab03b0508924005c000000007d3e0001c60bbb0008133098005479f868001)) (_E (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5)) 8 (_V 12 (_x0 _hs 72 0x2703803b10651300ec1c82400017000000004f0fa000402b14000906ab1f0012009f6e00040000000030ce07)) (_E (_v 6) 2 (_V 11 (_x0 _hs 130 0xf3fee03b215d0f00022f17f28aa08d9304284788300261aac7c0048000000039)) (_E (_v 9) 1 (_V 3 0x2330132010c) (_J 19 (_V 3 0x2330113010b) (_J 19 (_E (_v 9) 2 (_V 3 0x2340113010c) (_E (_v 11) 0 (_J 24 (_Z 22 24) (_J 24 (_V 13 0x1ed2a00ed66755003b40610e10e24b0e1403a96b31dc0e0c82c9403981d51f10e566796203929a26800e3c3da54038e4ceaa00e2c5ffd6438a072b) (_V 13 (_x0 _hq 55 0xb64fe01da9c56b00769bbae144834673824000000000003825500762709c000180681b801e00000000217d988803413551000d)))) (_E (_v 13) (-5) (_J 38 (_Z 22 38) (_J 38 (_V 5 0x10701050226012d010f) (_J 38 (_V 4 0xc071426011a8016) (_J 38 (_V 5 0xc070526011a0f2d0816) (_J 38 (_Z 38 49) (_J 38 (_V 8 0x18361007040508260c1d011a102d040f) (_J 38 (_V 3 0x2360126011d) (_J 24 (_Z 22 24) (_J 24 (_V 12 (_x0 _hs 92 0x3289803b6ddd70a2413cfc7387be8ce704802405d00250c3ee4008844712000e00000000e4000000003)) (_V 12 (_x0 _hs 70 0xca2600edb775c2890f43c5ce1efa339c12009017400941d75bc03b1628290038000000039000000000c42c2f))))))))))) (_V 14 (_x0 _hp 55 0x1e8bcc0008d754100021221ce00360000000082a58005e62d3b00101371b0007a5765a600a0900698010df1c3000c886822803265ff7000d))))) (_V 11 (_x0 _hs 93 0xca260075f9cad9455f4673821a1202e801507571200442d60380060308570002000000001))))))))) (_E (_v 10) 0 (_J 24 (_Z 22 24) (_J 24 (_J 38 (_Z 22 38) (_J 38 (_V 5 0x10701050226012d010f) (_J 38 (_V 5 0xd2f642e07260118320b) (_J 38 (_V 6 0x342f402e07260418152d200b) (_J 38 (_V 8 _ht) (_J 38 (_V 8 _hu) (_J 38 (_V 13 (_x0 _hq 55 0x50bf801d71c787a0759bbae14480a4cd821818f1b8015119f02000e32ab8800c100173801e0000000038adc92803603a7b000d)) (_E (_s (_a (_m 2 (_v 1)) (_m 5 (_v 10))) (_m 2 (_v 6))) 0 (_V 5 0x730052f042e0218020b) (_E (_v 1) 2 (_V 5 0x731142f102e0118080b) (_E (_v 3) 1 (_V 5 0x13102320105012d010f) (_J 19 (_V 12 0x529a4a04b2017ff4f812b01843843899a26800e185870a03a96b31dc0e0c3755a0398a15c490e55d8d3c039399e5880e485ffd6438a072b) (_J 19 (_V 12 0x1603be03af0610e10e242c3850385161c280ea5acc770383256f340e600f612c3ad4699700e4e679620392a534940e3c5ffd6438a072b) (_V 12 (_x0 _hr 69 0x42c4780040579a8002a00000000b1cd5001c18f1b80150b993a003e0f7c3c0008f03eb004a00000000104d157)))))))))))))) (_E (_v 2) 0 (_V 7 _hv) (_E (_v 13) (-1) (_J 38 (_Z 22 38) (_J 38 (_V 7 _hw) (_J 38 (_V 7 _hx) (_J 38 (_V 6 0x830042c012604020401032d) (_J 38 (_V 9 _hy) (_J 38 (_V 10 _hz) (_J 38 (_V 13 (_x0 _hr 70 0x50bf803b073cc84005b6e18e8ab8499b043048bf40021140700009475699001f09bfa40060322f80025000000000043f7f)) (_E (_v 6) 2 (_V 8 _hA) (_E (_v 9) 1 (_V 3 0x2330132010c) (_V 13 (_x0 _hq 55 0x746cb01d79c56b00767bbae144ee21a31514a6d92c057af3025452a087546c4f72cb3eb31ae14a09d8bee68800c13551000d))))))))))) (_V 13 (_x0 _hs 130 0xf3fee03b11107480ec10c23903acce56ca2af845dc10a090174008c79fe7003d1d7f9c005c79f868001)))))) (_E (_v 17) (-1) (_E (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5)) 7 (_V 12 (_x0 _hr 69 0x71d1e8005ac188c002c0000000059939001e15f5a40030b993a00300101980180ae475004a0000000018e6a13)) (_E (_s (_a (_m 2 (_v 1)) (_m 5 (_v 10))) (_m 2 (_v 6))) 0 (_E (_v 6) 2 (_V 12 (_x0 _hs 70 0x36ae880ecd7980a03bc5c1704c72f27e8a8851d042020d79812a291ff109656aeb1d0139000000000006713)) (_E (_v 9) 1 (_V 3 0x1330234010c) (_J 19 (_V 3 0x2340113010b) (_J 19 (_E (_v 9) 2 (_V 3 0x2350113010c) (_E (_v 11) 0 (_J 24 (_Z 22 24) (_J 24 (_V 14 0x2c077c03b68d32e00ed41843843890b0e140e145870a03a96b31dc0e0c95bcd039803d84b0eb6679620392a534940e3d603be038e4699700e2c5ffd6438a072b) (_V 14 (_x0 _hq 55 0x3a3658076c715ac01daeeeb85120328981c2ef7fc9154cbe2894042a84551c51800ccfac4e3676826e0000000021c0b58803413551000d)))) (_E (_v 15) 3 (_V 13 (_x0 _hs 56 0x1381c00ebe56f3403b7ea15000ed7395b28a9fde570431055d1002a0901740088c47abc00317dcd10018a3d4e001e630f00001)) (_E (_v 13) (-5) (_J 38 (_Z 22 38) (_J 38 (_V 5 0x10701050226012d010f) (_J 38 (_V 4 0xc071426011a8016) (_J 38 (_V 5 0xc070526011a0f2d0816) (_J 38 (_Z 38 49) (_J 38 (_V 8 0x18381007040508260c1d011a102d040f) (_J 38 (_V 3 0x2380126011d) (_E (_v 17) (-3) (_E (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5)) 25 (_V 8 0x83a2838100704051426011a102d040f) (_J 39 (_Z 22 39) (_J 39 (_V 5 0x10701050227012d010f) (_J 39 (_V 4 0xc071427011a8016) (_J 39 (_V 5 0xc070527011a0f2d0816) (_J 39 (_Z 39 49) (_J 39 (_V 7 0xc3a100704051427011a102d040f) (_J 39 (_V 8 0x43901070105012702250123012d010f) (_E (_v 9) 3 (_V 7 0x403b28380c071426011a142d200c) (_J 42 (_V 3 0x23b010b012a) (_J 42 (_E (_v 9) 4 (_V 3 0x23c010c012a) (_E (_v 10) 3 (_J 24 (_Z 22 24) (_J 24 (_V 13 0x580ef80ef634cb803bc0610e10e242c3850385161c280ea5acc770383256f340e600f612c3ad99e5880e4a94d25038f4699700e2c5ffd6438a072b) (_V 13 (_x0 _hq 55 0x746cb01de9c56b00779bbae144ee21a31514a6d92c057af3025452a087546c4f72cb3eb31ae14a09d8bee68800c13551000d)))) (_E (_v 11) 1 (_V 3 0x23e013d010e) (_E (_s (_a (_m 2 (_v 1)) (_m 5 (_v 10))) (_m 2 (_v 6))) (-2) (_V 2 0x43f011a) (_E (_v 15) 7 (_V 12 (_x0 _hr 72 0x41d8c007a485630001000000001cf514003c1a4290006173274006040a65003011deb0009400000000318a25)) (_E (_v 3) 0 (_V 11 (_x0 _hs 70 0x7a82203c115d0f001e3395b28ab08d9304282405d00241aac7c00484d4710039000000000ccd411)) (_V 12 (_x0 _hs 71 0x4bce4078220b2501df8f91d0000a0000000063c6e000a0af3500040d563e002a0c215c000800000000609b2d)))))))) (_V 9 _hB)))))))))))) (_E (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5)) 26 (_V 15 (_x0 _hB 57 0xc71ec0774c03e801dcd96a040771bbae1448b02c0070c1ea0881c20197649f55dd6fa60979faff2004e39cf4001c02ee01006e0ee95a011000000007)) (_E (_v 1) 0 (_V 15 0x70014c0eeec0b0003b95816000ee04bce403b70299850e250842003862df0cc0e10b02c003a65816000e90b02c003a20ea1500e68eeb71439541f4a80e4829237438a032b) (_J 24 (_Z 22 24) (_J 24 (_V 15 0x33a5e00ee4b31a003b80299850e243a85403860979c80ea4598d003a62df0cc0e0c674bc03a40ce9780e883a8540398083e950e5507d2a0392336f300e3c29237438a032b) (_J 42 (_V 6 0xc3b28381426011a142d202a) (_J 42 (_V 14 0x3a365803b907cc8f0e25246b603861c6d580ea6274990383746cb00e90e8d9603a208494a0e687d16a83988c96570e571777e03928a9f800ea87b6a5c38a092b) (_V 9 _hB))))))))))))))) (_E (_v 3) 0 (_V 14 (_x0 _hp 55 0x3abb799b74e21e410dddb9dba49695dcb96146d1ec2b821e0979b80130480ba0044ddb10800e918f3e001ed8ef400023d6fe2803713e47000d)) (_V 14 (_x0 _hq 56 0x9c0e003b92703800ee01944c03b79c0e000ed800000001cd18400142405d0022058440001c800b9c00f0000000010028ca401b5bfb38007))))))) (_E (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))) (-6) (_J 24 (_Z 22 24) (_J 24 (_V 12 (_x0 _hs 70 0xca2600ebf775c28912158c00f7541090a8b536c9602bd5d3462296f82e44566ab1d0139000000000806713)) (_V 12 (_x0 _hs 70 0x328980ed7775c2890187cdce1ade364c10d0c78dc00a81c810803b1692c6003806577003900000000087f615)))) (_V 13 (_x0 _hq 55 0x9082701d78b0f78076a2e2e401da000000001d88100030480ba004a2a5a3001908b911801e0000000028adc9280363cef5000d))))))) (_E (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))) (-3) (_E (_v 13) (-2) (_J 38 (_Z 22 38) (_J 38 (_V 5 0x10701050226012d010f) (_J 38 (_V 12 _hC) (_J 38 (_V 12 (_xR _hC 8 3 0xbb59900001ef3ec000058d19a9c96bdaae5323a91752d4642a14ae993125)) (_J 38 (_Z 38 49) (_J 38 (_V 13 (_x0 _hr 69 0xb785f0764545e880076dc31d1579bd3a0860f2b86001818f1b80150f5fe600741dbb8c002039835003a0000000018e367d)) (_J 38 (_Z 38 51) (_J 19 (_V 6 0x1320a3403070526052d0813) (_J 19 (_V 12 (_x0 _hs 70 0x12b79a0ecb28982bc5c1704c7710d18a8a536c9602bd79812a29670a504ec1a7034007000000000c06713)) (_V 12 (_x0 _hs 70 0x1059280ec83289803bc5c1704c7710d18a8a54f8ea020948625a2bcf6ab6e5606b1d0139000000000806713))))))))))) (_V 12 (_x0 _hs 92 0x1381c003af2703800ed3395b28abcecab043800000000700000000046332a000a13403e0004000000003))) (_V 12 0x1a353a03b30b8b900ec405bc2f804af0455330e24087ed03854c91540e103f2be03a960500f0e55b7b460392703b340e3c44906c38a052b)))) (_J 25 (_J 24 (_Z 22 24) (_J 24 (_V 14 (_x0 _hC 70 0x8d32e00ec2cc68003e743a18bc62ea6ccf8a82b59dc61a1374f30878a3f517eaba81bb2da5a3a6b8beba695752d470300000000015c5cd)) (_V 14 (_x0 _hC 62 0xa8b0600ec33a5e04bee3a974d0442fe2d9073aed77dcb96787fb70afa9c56953606288a00207d6b96c066caa21dd5d4b55ca647519a101)))) (_V 14 (_x0 _hC 62 0xa8b0600ec33a5e04bee3a974d0442fe2d9073aed77dcb96787fb70afa9c56953606288a00207d6b96c0668aa21dd5d4b55ca647519a101)))))))))))))) (_J 38 (_Z 22 38) (_J 38 (_V 5 0x10701050226012d010f) (_J 38 (_V 4 0xc071426802e0110) (_J 38 (_V 5 0xc070526082e0f2d0110) (_J 38 (_V 6 0x20701050226082e011a0115) (_J 38 (_V 7 0x20070a051426302e0a1a0a2d0110) (_J 38 (_V 11 (_x2 _hq 352 0x33d0040eb 92 0x1cafa6300071054b000e86a46c003403f9b80030a6dce8001)) (_J 41 (_Z 22 41) (_J 41 (_V 5 0x10701050229012d010f) (_J 41 (_V 4 0xc071429802e0110) (_J 41 (_V 5 0xc070529082e0f2d0110) (_J 41 (_V 6 0x20701050229082e011a0115) (_J 41 (_V 7 0x20070a051429302e0a1a0a2d0110) (_J 41 (_V 12 (_x0 _hq 92 0xcf40103acddd70a243e364c10d22e8f800a80000000071054b000ec6a46c003403f9b80030a6dce8001)) (_J 41 (_E (_v 16) (-1) (_J 39 (_Z 22 39) (_J 39 (_V 5 0x10701050227012d010f) (_J 39 (_V 4 0xc071427802e0110) (_J 39 (_V 5 0xc070527082e0f2d0110) (_J 39 (_V 6 0x20701050227082e011a0115) (_J 39 (_V 7 0x20070a051427302e0a1a0a140110) (_J 39 (_V 12 0xddd703890ed8e60e1865a7803841944c00ea476c7303a723d7300e0d24f46839a3d4bce0e555fc38039110c2390e4036d9f038a042b) (_E (_v 10) 0 (_V 7 0x1030082f02050427021a062d0110) (_V 11 (_x0 _hB 55 0x3289801d86eeb85121a007a7c25c46c9821a1202e80150972f800000c215c01c01fcdc003a2d603801d)))))))))) (_V 13 0x1d2d380ebc1bbae0389074b4e0e19ea08803843289800ea43a5a703a2a8e0b20e68dd908839547ae600e49a0cd8039123c1e50e406db3e038a082b)) (_E (_v 6) 1 (_V 11 (_x0 _hq 92 0x3cffb80ebef17f28aa38d930428afa6300261955c4007c0ac50003b03f9b80030000000039)) (_E (_v 10) 0 (_V 12 0xe8d9603b0065a780ebf775c28901944c0e140ca2603a90f50440e0c5e673039a8c9d0ab457f0e039107a1200e400db67c38a012b) (_J 19 (_V 12 (_x2 _hB 186 0x6188c00ec3775c2892db8bc0e1c3d5854f87b18ce704bc2405d002312e5f 57 0x620c0000e000000007)) (_J 19 (_V 12 0x3775c28907f8ac0e1c0651303850f50440e100ca2603a91799cc0e6a32742ad050dc00e4c57f0e039204b8020e400db67c38a012b) (_V 11 (_x2 _hB 186 0x3775c28906b53c0e1c3d5854f87b18ce704bc2405d002312e5f 55 0x1fcdc003822389001d)))))))))))))))))))))))) 44 ⟨⟨⟨⟨⟨⟨f3.1,f3.2⟩,⟨f4.1,f4.2⟩⟩,⟨⟨f5,f6.1⟩,⟨f6.2,f7⟩⟩⟩,⟨⟨⟨f8,f9⟩,⟨f10,f11.1⟩⟩,⟨⟨f11.2,f12.1⟩,⟨f12.2,f13⟩⟩⟩⟩,⟨⟨⟨⟨f14,f15⟩,⟨f16,f17⟩⟩,⟨⟨f19.1,f19.2⟩,⟨f20,f21⟩⟩⟩,⟨⟨⟨f23,f24⟩,⟨f26,f27⟩⟩,⟨⟨f31.1,f31.2⟩,⟨f32.1,⟨f32.2,f33⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f34,f35.1⟩,⟨f35.2,f38.1⟩⟩,⟨⟨f38.2,f43⟩,⟨f44,f45⟩⟩⟩,⟨⟨⟨f46,f108⟩,⟨bad,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

private theorem uDJM {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0) :
 0  ≤  319600*((8*a+20*ρ-8*τ))+1443200*(H)+139497*(y)-1440824*(τ)+1440824*((ucQ 2 τ))+414000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))-283376*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0:=by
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
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ ∧ 0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f1 : 0 ≤ (a+y+ρ-2*τ)-a-y-ρ+2*τ ∧ 0 ≤ -((a+y+ρ-2*τ)-a-y-ρ+2*τ) := by omega
 have f2 : 0 ≤ (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ) ∧ 0 ≤ -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)) := by omega
 have f3 : 0 ≤ (a%2)-a+2*(a/2) ∧ 0 ≤ -((a%2)-a+2*(a/2)) := by omega
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ -(2*t-a-H-y) := by clear * - tt0;omega
 have f7 : 0 ≤ a := by clear * - ha;omega
 have f8 : 0 ≤ τ := by clear * - ht;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f11 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ -(τ-2*(τ/2)) := by clear * - dv;omega
 have f13 : 0 ≤ H := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ) := by clear * - d;omega
 have f15 : 0 ≤ (ucQ 2 τ) := by unfold ucQ;split_ifs <;> omega
 have f16 : 0 ≤ (ucQ 2 τ)-τ+2 := by unfold ucQ;split_ifs <;> omega
 have f19 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+(-4) ∨ 0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+3 ∨ 0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+5 := by clear * - hp;omega
 have f22 : 0 ≤ τ-1 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a+0 := by clear * - pol;omega
 have f26 : 0 ≤ -a ∧ 0 ≤ -(if (1:ℤ) ≤ a then (1:ℤ) else 0) ∨ 0 ≤ a-1 ∧ 0 ≤ (if (1:ℤ) ≤ a then (1:ℤ) else 0)-1 ∧ 0 ≤ 1-(if (1:ℤ) ≤ a then (1:ℤ) else 0) := by split_ifs <;> omega
 have f27 : 0 ≤ 1-(if (1:ℤ) ≤ a then (1:ℤ) else 0) := by split_ifs <;> omega
 have f35 : 0 ≤ ((a+y+ρ-2*τ))-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ 1-((a+y+ρ-2*τ))+2*((a+y+ρ-2*τ)/2) := by omega
 have f37 : 0 ≤ φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) := by clear * - floor0;omega
 have f38 : 0 ≤ φ+1 := by clear * - floor0;omega
 have f43 : 0 ≤ (3*a+1)-(3*a+1) ∧ 0 ≤ -((3*a+1)-(3*a+1)) := by omega
 have f44 : 0 ≤ (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1) ∧ 0 ≤ -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)) := by omega
 have f45 : 0 ≤ (t+4*τ-y)-(t+4*τ-y) ∧ 0 ≤ -((t+4*τ-y)-(t+4*τ-y)) := by omega
 have f46 : 0 ≤ (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ)) ∧ 0 ≤ -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))) := by omega
 have f47 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ) ∨ 0 ≤ 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.1
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f49 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ φ+(a+y+ρ-2*τ) ∨ 0 ≤ 4*φ+4*(a+y+ρ-2*τ)+4-(3*a+1)+1 ∨ 0 ≤ 4*φ+4*(a+y+ρ-2*τ)+4-(4*a+3*y+4*ρ+1)+1 ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y) ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y+(a+y+ρ-2*τ)) ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2-t ∨ 0 ≤ 2*φ+(a+y+ρ-2*τ)+2-t := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,root1,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f50 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ) ∨ 0 ≤ φ+(a+y+ρ-2*τ)+1 ∨ 0 ≤ 2*φ+(a+y+ρ-2*τ)+2-t := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,root1,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98 : 0 ≤ (ucQ 2 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f110 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ 2*(τ/2)-τ := by clear * - dv; omega
 have f111 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 ≤ τ := by exact s.ht
 have f104 : 0 ≤ 3-τ ∨ 0 ≤ τ-5 ∨ 0 ≤ (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f108 : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 ≤ -1-(319600*((8*a+20*ρ-8*τ))+1443200*(H)+139497*(y)-1440824*(τ)+1440824*((ucQ 2 τ))+414000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))-283376*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0) := by clear * - bad64;omega
 exact _go 120 (_B 7 (_B 3 (_B 1 (_L (a%2)) (_B 2 (_L (a)) (_L (a/2)))) (_B 5 (_B 4 (_L (t)) (_L (H))) (_B 6 (_L (y)) (_L (τ))))) (_B 11 (_B 9 (_B 8 (_L (i)) (_L (m))) (_B 10 (_L (τ/2)) (_L (ρ)))) (_B 13 (_B 12 (_L (((ucQ 2 τ)))) (_L (((if (1:ℤ) ≤ a then (1:ℤ) else 0))))) (_B 14 (_L ((a+y+ρ-2*τ)/2)) (_L (φ)))))) (_B 22 (_B 11 (_B 5 (_B 2 (_B 1 (_L (_le (_n 0) (_a (_s (_v 0) (_v 1)) (_m 2 (_v 2))))) (_L (_le (_n 0) (_g (_a (_s (_v 0) (_v 1)) (_m 2 (_v 2))))))) (_B 3 (_L (_le (_n 0) (_v 0))) (_B 4 (_L (_le (_n 0) (_s (_n 1) (_v 0)))) (_L (_le (_n 0) (_s (_v 1) (_v 0))))))) (_B 8 (_B 6 (_L (_le (_n 0) (_s (_s (_s (_m 2 (_v 3)) (_v 1)) (_v 4)) (_v 5)))) (_B 7 (_L (_le (_n 0) (_g (_s (_s (_s (_m 2 (_v 3)) (_v 1)) (_v 4)) (_v 5))))) (_L (_le (_n 0) (_v 1))))) (_B 9 (_L (_le (_n 0) (_v 6))) (_B 10 (_L (_le (_n 0) (_v 7))) (_L (_le (_n 0) (_v 8))))))) (_B 16 (_B 13 (_B 12 (_L (_le (_n 0) (_s (_v 6) (_m 2 (_v 9))))) (_L (_le (_n 0) (_g (_s (_v 6) (_m 2 (_v 9))))))) (_B 14 (_L (_le (_n 0) (_v 4))) (_B 15 (_L (_le (_n 0) (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))))) (_L (_le (_n 0) (_v 11)))))) (_B 19 (_B 17 (_L (_le (_n 0) (_a (_s (_v 11) (_v 6)) (_n 2)))) (_B 18 (_L (_le (_n 0) (_v 5))) (_L (_le (_n 0) (_s (_n 1) (_v 5)))))) (_B 20 (_L (_al (_bo (_le (_n 0) (_g (_v 6))) (_le (_n 0) (_g (_v 5)))) (_bo (_le (_n 0) (_s (_v 6) (_n 1))) (_le (_n 0) (_s (_v 5) (_n 1)))))) (_B 21 (_L (_al (_le (_n 0) (_g (_v 6))) (_al (_le (_n 0) (_a (_s (_a (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_m 4 (_v 4))) (_m 4 (_v 1))) (_g (_n 4)))) (_al (_le (_n 0) (_a (_s (_s (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_v 1)) (_m 16 (_v 6))) (_m 3 (_v 4))) (_n 3))) (_le (_n 0) (_a (_s (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_m 3 (_v 1))) (_m 32 (_v 6))) (_n 5))))))) (_L (_al (_le (_n 0) (_s (_v 6) (_n 1))) (_le (_n 0) (_a (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_v 1)) (_n 0)))))))))) (_B 33 (_B 27 (_B 24 (_B 23 (_L (_al (_bo (_le (_n 0) (_g (_v 1))) (_le (_n 0) (_g (_v 12)))) (_bo (_le (_n 0) (_s (_v 1) (_n 1))) (_bo (_le (_n 0) (_s (_v 12) (_n 1))) (_le (_n 0) (_s (_n 1) (_v 12))))))) (_L (_le (_n 0) (_s (_n 1) (_v 12))))) (_B 25 (_L (_le (_n 0) (_s (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))) (_m 2 (_v 13))))) (_B 26 (_L (_le (_n 0) (_a (_s (_n 1) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6)))) (_m 2 (_v 13))))) (_L (_le (_n 0) (_s (_a (_v 14) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6)))) (_m 2 (_v 13)))))))) (_B 30 (_B 28 (_L (_le (_n 0) (_a (_v 14) (_n 1)))) (_B 29 (_L (_al (_le (_n 0) (_g (_v 6))) (_al (_le (_n 0) (_s (_g (_v 3)) (_n 1))) (_al (_le (_n 0) (_s (_s (_s (_n 1) (_v 1)) (_v 10)) (_m 6 (_v 6)))) (_al (_le (_n 0) (_s (_g (_a (_a (_a (_m 4 (_v 1)) (_m 3 (_v 5))) (_m 4 (_v 10))) (_n 1))) (_n 1))) (_al (_le (_n 0) (_s (_g (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5))) (_n 1))) (_al (_le (_n 0) (_s (_g (_a (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5)) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))))) (_n 1))) (_al (_le (_n 0) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6)))) (_le (_n 0) (_s (_m 2 (_v 13)) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))))))))))))) (_L (_al (_le (_n 0) (_g (_v 6))) (_al (_le (_n 0) (_s (_g (_v 3)) (_n 1))) (_al (_le (_n 0) (_s (_s (_s (_n 1) (_v 1)) (_v 10)) (_m 6 (_v 6)))) (_al (_le (_n 0) (_s (_g (_a (_a (_a (_m 4 (_v 1)) (_m 3 (_v 5))) (_m 4 (_v 10))) (_n 1))) (_n 1))) (_al (_le (_n 0) (_s (_g (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5))) (_n 1))) (_al (_le (_n 0) (_s (_g (_a (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5)) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))))) (_n 1))) (_al (_le (_n 0) (_a (_v 14) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))))) (_al (_le (_n 0) (_a (_s (_a (_a (_m 4 (_v 14)) (_m 4 (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))))) (_n 4)) (_a (_m 3 (_v 1)) (_n 1))) (_n 1))) (_al (_le (_n 0) (_a (_s (_a (_a (_m 4 (_v 14)) (_m 4 (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))))) (_n 4)) (_a (_a (_a (_m 4 (_v 1)) (_m 3 (_v 5))) (_m 4 (_v 10))) (_n 1))) (_n 1))) (_al (_le (_n 0) (_s (_a (_a (_m 2 (_v 14)) (_m 2 (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))))) (_n 2)) (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5)))) (_al (_le (_n 0) (_s (_a (_a (_m 2 (_v 14)) (_m 2 (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))))) (_n 2)) (_a (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5)) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6)))))) (_al (_le (_n 0) (_s (_a (_a (_m 2 (_v 14)) (_m 2 (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))))) (_n 2)) (_v 3))) (_le (_n 0) (_s (_a (_a (_m 2 (_v 14)) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6)))) (_n 2)) (_v 3)))))))))))))))))) (_B 31 (_L (_al (_le (_n 0) (_g (_v 6))) (_al (_le (_n 0) (_s (_g (_v 3)) (_n 1))) (_al (_le (_n 0) (_s (_s (_s (_n 1) (_v 1)) (_v 10)) (_m 6 (_v 6)))) (_al (_le (_n 0) (_s (_g (_a (_a (_a (_m 4 (_v 1)) (_m 3 (_v 5))) (_m 4 (_v 10))) (_n 1))) (_n 1))) (_al (_le (_n 0) (_s (_g (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5))) (_n 1))) (_al (_le (_n 0) (_s (_g (_a (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5)) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))))) (_n 1))) (_al (_le (_n 0) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6)))) (_al (_le (_n 0) (_a (_a (_v 14) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6)))) (_n 1))) (_le (_n 0) (_s (_a (_a (_m 2 (_v 14)) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6)))) (_n 2)) (_v 3)))))))))))) (_B 32 (_L (_al (_le (_n 0) (_s (_n 3) (_v 6))) (_al (_le (_n 0) (_s (_v 6) (_n 5))) (_le (_n 0) (_s (_v 11) (_v 6)))))) (_L (_le (_n 0) (_s (_g (_n 1)) (_a (_s (_s (_a (_a (_a (_a (_s (_a (_a (_m 319600 (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6)))) (_m 1443200 (_v 4))) (_m 139497 (_v 5))) (_m 1440824 (_v 6))) (_m 1440824 (_v 11))) (_m 414000 (_v 14))) (_m 56791 (_v 7))) (_m 224671 (_v 8))) (_m 1003588 (_v 0))) (_m 283376 (_v 12))) (_n 0))))))))) (_B 39 (_B 36 (_B 34 (_L _0) (_B 35 (_L _0) (_L _0))) (_B 37 (_L _0) (_B 38 (_L _0) (_L _0)))) (_B 42 (_B 40 (_L _0) (_B 41 (_L _0) (_L _0))) (_B 43 (_L _0) (_B 44 (_L _0) (_L _0))))))) (_J 22 (_E (_v 14) (-1) (_E (_v 13) (-1) (_J 19 (_V 6 0x28230c07141920131411010e) (_J 20 (_Z 19 20) (_J 20 (_J 28 (_Z 19 28) (_J 28 (_V 5 0x1070105021c0124010d) (_J 28 (_V 4 0xc07141c8013010e) (_J 28 (_V 5 0xc07051c0f240813010e) (_J 28 (_V 7 0x282314070405081c141901141024) (_J 28 (_V 7 0x182314070405081c0c1901141024) (_J 28 (_V 3 0x223011c0119) (_V 3 0x122011c011a)))))))) (_J 20 (_V 13 0x11835e8128c06eeb838964d2650e1c7a82203830ca2600e6e306bd039908a5e00e844308e4394905cc60e90afe1c038f5e51ab0e341b6cf838a0220) (_V 5 0x28230f07141901141424))))) (_J 19 (_V 13 _hD) (_V 13 (_x0 _hD 131 0x43704d155b1b2608540207c0026ddb10800db2ed1800767daf6001bde4a44000a00000001b)))) (_J 19 (_V 12 _hE) (_J 20 (_Z 19 20) (_J 20 (_E (_v 9) 0 (_V 3 0x2240113010c) (_J 30 (_Z 19 30) (_J 30 (_V 5 0x1070105021e0123010d) (_J 30 (_V 5 0x4002a40c07141e010e800b) (_J 30 (_V 6 0x10240c07051e0f23010e080b) (_J 30 (_V 7 0x102401070105021e0112010d080b) (_J 30 (_V 8 0x60241a070a05141e01140a23060d300b) (_J 30 (_V 13 (_x2 _hE 428 0x10c2390129 55 0x376c42003416056801105815a006e5ef2f0002aea39f00060000000000972f80007202890003)) (_J 30 (_E (_v 14) 1 (_E (_v 3) 0 (_V 5 0x226010701050123010d) (_V 14 0xb02c003a65b37900e9404308e404a4ddd70a245816003866188c00e783d41103840452f00e857f6c10396756d570e4857f0e038f8611c80e2c0db67c38a0120)) (_E (_v 10) 0 (_V 5 0x142610240816010e080b) (_E (_v 3) 0 (_V 5 0x227010701050123010d) (_E (_s (_a (_m 2 (_v 1)) (_m 5 (_v 10))) (_m 2 (_v 6))) 0 (_E (_v 6) 2 (_V 13 (_x0 _hE 55 0x5816001d3b3ecf80009b70c74555365ddb0f5b1e4e094077efc002207f37000a86b856802a235d900170b8273803807f370001)) (_E (_v 9) 1 (_V 3 0x22a0129010c) (_V 14 0xb02c003a71437000eab775c2891605800e181944c039e0f50440e10114bc03a12920140e5868d71c39215fc380e40123e5038e0a1b800e2c0db67c38a0120))) (_V 12 _hF))))) (_E (_v 14) 0 (_V 14 0x2f301403a5010c23901293775c28930c4600e1586230039e0f50440e0c114bc03a109c0e00e58ba8ddc39215fc380e3d1b278038d8611c80e2c0db67c38a0120) (_E (_v 10) 0 (_V 5 0x142610240816010e080b) (_E (_v 3) 0 (_V 5 0x227010701050123010d) (_E (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5)) 8 (_V 13 (_x2 _hF 350 0x2703803a8264a20003d360f00001 111 0xbd41e000232ab8800105815a004a420e6801b8720f)) (_E (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))) (-3) (_E (_v 6) 2 (_V 13 (_x2 _hF 130 0xb02c003a77209000038a968c00023aae88003c000000017a83c00046557100020b02b40094841cd0037 54 0x1f)) (_E (_v 9) 1 (_V 3 0x22b012a010c) (_J 31 (_V 3 0x22b010b011f) (_J 31 (_E (_v 9) 2 (_V 3 0x22c010c011f) (_V 14 0xbcce603a70a1b800eb3775c2891605800e180ca26039e0f50440e10114bc03a1273aec0e585c34bc39215fc380e4012e00838e050dc00e2c0db67c38a0120)) (_V 12 _hG))))) (_V 13 (_x2 _hF 314 0x9c0e003a8168640003ca968c000267d9f0003 112 0x7a8ec000017635)))))))))))))))) (_J 20 (_V 12 (_x0 _hE 72 0x2ec0d00030b02b400882c0ad0037111c48001c0000000322df6f0007044712000132a35)) (_V 12 (_x0 _hE 92 0x7c4500030b02b400882c0ad0037111c48001c00000003293edf00070447120001))))))) (_E (_v 3) 0 (_V 5 0x223010501160111010d) (_J 19 (_J 21 (_Z 19 21) (_E (_v 10) (-1) (_E (_v 3) 1 (_V 7 0x10261425080808050811010e080d) (_E (_v 4) 0 (_E (_v 2) 1 (_V 7 0x228012702260106010301000124) (_E (_v 3) 2 (_V 14 (_x0 _hD 70 0x14dfa80ea776c42000b86e09a2aa2c80c10c8040f8004c00000000265da30003402ca000342f797800154fdda80350000000000d9c35)) (_V 13 (_x0 _hE 72 0x9c0e00ea76e18e8aa63da7043c0000000070203c000e82c0ad0001111c480018027db8035000000007044712000107209)))) (_V 13 (_x2 _hD 148 0xd2349000114bddc0004000000020bc6e000e00000000019f67c000100000000d8f994c00035dd85 55 0x3807f370001)))) (_V 12 (_x2 _hE 388 0x19f67c0007 92 0x70203c000e82c0ad003432ffb80014fb7d4400217dcd10078447120001)))) (_J 20 (_Z 19 20) (_J 20 (_J 29 (_Z 19 29) (_J 29 (_Z 29 35) (_J 29 (_V 12 (_x0 _hG 58 0xf1dc0a2aae5244f9eaa8d9304284152c001d0b02b400846708c00371384e000084711f80363e9bb8007400000001)) (_J 29 (_V 5 0x51d0c160f240813010e) (_J 29 (_V 6 0x105021d011608130112010d) (_J 29 (_V 7 0xa05141d1a1601140a243013060d) (_J 29 (_E (_v 9) 0 (_V 3 0x2250113010c) (_E (_v 0) 0 (_V 12 (_x0 _hE 72 0x2405d0004000000002405d0019000000000c0491100001173ac001c1842b80031e1c80007c3befc000115c2b)) (_E (_v 10) 0 (_V 13 (_x0 _hE 55 0x5b27f01d38572e0000e00000000480ba003216056801105815a000220fab0003830857000600000000002daf5000020bff0003)) (_E (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5)) 8 (_V 13 (_x2 _hG 282 0x1a61203a8773c9000000325e0006000000004152c001b 55 0x19b5be80000325830000088e24003c07f370009)) (_E (_v 14) 1 (_V 12 (_x2 _hG 282 0x3425ac00391567500020000000021e97001b 55 0x18f431200001f74c8000088e24000207f370009)) (_E (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))) (-2) (_E (_v 6) 2 (_V 12 (_x0 _hE 92 0xbbc5fca2aa1b2eed87af8f2704a000000001511aec80010948da400717dcd100ac447120001)) (_E (_v 9) 1 (_V 3 0x22c012b010c) (_V 13 (_x0 _hE 55 0x286e001d66dc31d154919ce08a000000000e00000001b009222000022e758003830857000600000000f8393a00006383c00003)))) (_V 13 (_x2 _hF 264 0x651300ea451310000012670000009537c000f00000000578d 54 0x700000000d8e1034c0040618af00081f8be001d)))))))) (_J 29 (_E (_v 9) 0 (_V 3 0x2250113010c) (_E (_v 0) 0 (_E (_v 2) 0 (_V 4 0x227012601000116) (_V 12 (_x0 _hE 74 0x2152b0001400000000b61380018080f0003a1cd184005c46bb2000406c09900145f734402b111c4800785219))) (_E (_v 10) 0 (_V 13 0x72d8640e9cb175c03a501bbae0e240ca26039d1ea0880e0c2297803970b02c00e502182383922bf8700e3c0f69b438e162eb80e2c1b6cf838a0220) (_E (_v 13) (-1) (_J 28 (_Z 19 28) (_J 28 (_Z 28 35) (_J 28 (_V 12 _hH) (_J 28 (_V 4 0x427011c04160324) (_J 28 (_V 13 (_x2 _hG 283 0xb66f201d39549a40009b70c7455224cd8228213b9000d 55 0x199b55a0000325830000088e24003c07f370009)) (_J 28 (_V 13 (_x2 _hG 283 0xd0d0401d3909dc80009b70c7455224cd8228366a2000d 55 0x1924d2200002fa9a0000088e24003c07f370009)) (_J 28 (_V 12 (_x0 _hE 93 0x90ac60002800000001d881000c84b130007a00000000a88d7640008343c9a003824e77803a22389000f)) (_E (_v 6) 2 (_V 6 0x22801270229011c01160124) (_E (_v 9) 1 (_V 3 0x22a0129010c) (_V 13 (_x0 _hE 55 0x286e001d56dc31d1546933608a000000000e00000001b0e3050000022e758003830857000600000000f8393a00006383c00003))))))))))) (_V 14 (_x2 _hE 388 0x1381c003a83a85400e9c917e80007 55 0xe04078001d1429e2001c235d9000213613f00060000000000972f800060e0590003)))))) (_J 29 (_E (_v 6) 1 (_V 12 (_x0 _hE 74 0x65869d685e02b74b8651d0421e6576812a28c5416fe56dfbee73909424097e4a05c29412b111c4800045219)) (_E (_v 13) (-1) (_J 28 (_Z 19 28) (_J 28 (_Z 28 35) (_J 28 (_V 4 0x8025141c0c16010e) (_J 28 (_V 5 0x825051c0c160f24010e) (_J 28 (_V 6 0x8250105021c01160112010d) (_J 28 (_V 7 0x30250a05141c1a1601140a24060d) (_J 28 (_V 3 0x226011c0119) (_V 13 (_x0 _hE 62 0x3f2be03a08ce704af710d18a9257a1721e6176812a28c5416fe560b97abf909425ac8d4a07d1285cca0f58c36361babd01))))))))) (_V 13 (_x2 _hE 388 0x30c4600e985d59e0007 72 0x70203c000ec75051000e11aec800100622f400503bd7f00744471200011161b)))) (_J 29 (_V 13 (_x0 _hE 70 0x3775c28907c57c009f7bfe48a925f144a1e1d5a8bfa298404c42560fe2de69096e141040840e2ac01d111c4800044d7bf)) (_J 29 (_V 13 (_x0 _hD 70 0x7b1a28aa2cf7b9e1a87d53c11489418c002c2c0ad00147307ec003003abc8035381ebb00116caf3c034044c1800004af11)) (_J 29 (_E (_v 9) 0 (_V 3 0x2250113010c) (_E (_v 0) 0 (_E (_v 2) 0 (_V 4 0x227012601000116) (_V 12 (_x0 _hE 74 0x2152b0001400000000b61380018080f0003a1cd184005c46bb2000406c09900145f734402b111c4800785219))) (_E (_v 10) 0 (_V 14 0xd5e5d03a71306200e97775c28901944c0e140ca26039d0f50440e0c114bc039705e6730e500a6fec39215fc380e3c05566838e0983100e2c0db67c38a0120) (_E (_v 13) (-1) (_J 28 (_Z 19 28) (_J 28 (_Z 28 35) (_J 28 (_V 13 (_x2 _hH 336 0x11ed74012985eba2070400000000003714b 184 0xd448e6b)) (_J 28 (_V 4 0x427011c04160324) (_J 28 (_V 13 (_x2 _hG 283 0xb66f201d392e5f00009b70c745537aa78228213b9000d 55 0x19b5be80000325830000088e24003c07f370009)) (_J 28 (_V 13 (_x2 _hG 283 0xd0d0401d39e29140009b70c745537aa78228366a2000d 55 0x19df3b000002fa9a0000088e24003c07f370009)) (_J 28 (_V 13 (_x2 _hG 283 0x9c0e001d39791cc0009b70c745537aa78228366a2000d 55 0x182c2200000050880000088e24003c07f370009)) (_E (_v 6) 2 (_V 6 0x22801270229011c01160124) (_E (_v 9) 1 (_V 3 0x22a0129010c) (_V 14 0x50dc003aaddd70a240651303850328980e743d41103830452f00e5c402130396048f940e500a6fec39215fc380e40156df038d0a1b800e2c0db67c38a0120)))))))))) (_V 14 (_x2 _hE 388 0x1381c003a83a85400e9c917e80007 55 0xe04078001d1429e2001c235d9000213613f00060000000000972f800060e0590003)))))) (_E (_v 9) 0 (_V 3 0x2250113010c) (_E (_v 2) 0 (_E (_v 10) 0 (_V 7 0x14271026102508030800010e080b) (_E (_v 13) (-1) (_J 28 (_Z 19 28) (_J 28 (_Z 28 35) (_J 28 (_V 5 0x1270c25011c0116060b) (_J 28 (_V 4 0x427011c04160324) (_J 28 (_V 5 0x8250123011c0112040b) (_J 28 (_V 6 0x12704250123011c0116020b) (_J 28 (_V 14 (_x2 _hG 283 0x1d42a0074e441d201d29791cc0009b70c745537aa782286bbed000d 56 0xd8cb9c5c0040618af00744b97c000304fb70005)) (_E (_v 6) 2 (_V 6 0x22801270229011c01160124) (_E (_v 9) 1 (_V 3 0x22a0129010c) (_J 31 (_V 3 0x22a010b011f) (_J 31 (_E (_v 9) 2 (_V 3 0x22b010c011f) (_E (_v 14) 3 (_V 14 (_x2 _hG 282 0x1381c00e9e56f3403acc61e0000336e18e8a82de570431600a0001b 56 0xd8cb9c5c0040618af0008e7a5c000360f6b8005)) (_V 11 _hI))) (_V 11 (_x2 _hI 285 0x6dc31d15471b260850480ba003 55 0xbbffc003a2efff0009))))))))))))) (_V 14 (_x2 _hE 388 0x1381c003a83a85400e9c917e80007 55 0xe04078001d1429e2001c235d9000213613f00060000000000972f800060e0590003)))) (_V 12 (_x0 _hI 206 0x2703800e9b6e18e8aa8ecab042c2405d001817d330008c5f4cc0001)))))))))))))))) (_J 20 (_V 12 (_xL _hq 76 5 0x1d092bb80018000000006088e24000400000001816fb7800042d234e00292c6e8071a06db3e1c5009)) (_V 12 (_xL _hq 76 5 0x1d092bb80018148240006088e24000400000001849f6f800042d234e0028b9740071a06db3e1c5009)))))))) 33 ⟨⟨⟨⟨⟨f3.1,f3.2⟩,⟨f4.1,⟨f4.2,f5⟩⟩⟩,⟨⟨f6.1,⟨f6.2,f7⟩⟩,⟨f8,⟨f9,f10⟩⟩⟩⟩,⟨⟨⟨f11.1,f11.2⟩,⟨f13,⟨f14,f15⟩⟩⟩,⟨⟨f16,⟨f19.1,f19.2⟩⟩,⟨f20,⟨f21,f22⟩⟩⟩⟩⟩,⟨⟨⟨⟨f26,f27⟩,⟨f35.1,⟨f35.2,f37⟩⟩⟩,⟨⟨f38,⟨f47,f49⟩⟩,⟨f50,⟨f104,bad⟩⟩⟩⟩,⟨⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)

private theorem uDJN {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0) :
 0  ≤  319600*((8*a+20*ρ-8*τ))+1443200*(H)+139497*(y)-1440824*(τ)+1440824*((ucQ 2 τ))+414000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))-3936928:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have floor0:=info.floor.first lev
 unfold zz at floor0
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ ∧ 0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f1 : 0 ≤ (a+y+ρ-2*τ)-a-y-ρ+2*τ ∧ 0 ≤ -((a+y+ρ-2*τ)-a-y-ρ+2*τ) := by omega
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ -(2*t-a-H-y) := by clear * - tt0;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f11 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ -(τ-2*(τ/2)) := by clear * - dv;omega
 have f13 : 0 ≤ H := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ)-16 := by clear * - d;omega
 have f15 : 0 ≤ (ucQ 2 τ) := by unfold ucQ;split_ifs <;> omega
 have f16 : 0 ≤ (ucQ 2 τ)-τ+2 := by unfold ucQ;split_ifs <;> omega
 have f19 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f22 : 0 ≤ a-1 ∧ 0 ≤ -(a-1) := by clear * - sim;omega
 have f25 : 0 ≤ (t)-2*(t/2) ∧ 0 ≤ 1-(t)+2*(t/2) := by omega
 have f26 : 0 ≤ φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) := by clear * - floor0;omega
 have f27 : 0 ≤ φ+1 := by clear * - floor0;omega
 have f32 : 0 ≤ (3*a+1)-(3*a+1) ∧ 0 ≤ -((3*a+1)-(3*a+1)) := by omega
 have f33 : 0 ≤ (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1) ∧ 0 ≤ -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)) := by omega
 have f34 : 0 ≤ (t+4*τ-y)-(t+4*τ-y) ∧ 0 ≤ -((t+4*τ-y)-(t+4*τ-y)) := by omega
 have f35 : 0 ≤ (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ)) ∧ 0 ≤ -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))) := by omega
 have f36 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ) ∨ 0 ≤ 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.1
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f38 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ φ+(a+y+ρ-2*τ) ∨ 0 ≤ 4*φ+4*(a+y+ρ-2*τ)+4-(3*a+1)+1 ∨ 0 ≤ 4*φ+4*(a+y+ρ-2*τ)+4-(4*a+3*y+4*ρ+1)+1 ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y) ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y+(a+y+ρ-2*τ)) ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2-t ∨ 0 ≤ 2*φ+(a+y+ρ-2*τ)+2-t := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,root1,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98 : 0 ≤ (ucQ 2 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f110 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ 2*(τ/2)-τ := by clear * - dv; omega
 have f111 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 ≤ τ := by exact s.ht
 have f118 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) := by omega
 have f115 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ) ∨ 0 ≤ 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by
  have ha0:=s.ha
  clear * - info ha0
  by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.1
   unfold zz at law;omega
  unfold uiu ufA at eq;omega
 have f104 : 0 ≤ 3-τ ∨ 0 ≤ τ-5 ∨ 0 ≤ (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f108 : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 ≤ -1-(319600*((8*a+20*ρ-8*τ))+1443200*(H)+139497*(y)-1440824*(τ)+1440824*((ucQ 2 τ))+414000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))-3936928) := by clear * - bad64;omega
 exact _go 120 (_B 6 (_B 3 (_B 1 (_L (a%2)) (_B 2 (_L (t)) (_L (a)))) (_B 4 (_L (H)) (_B 5 (_L (y)) (_L (i))))) (_B 9 (_B 7 (_L (m)) (_B 8 (_L (τ)) (_L (τ/2)))) (_B 11 (_B 10 (_L (ρ)) (_L (((ucQ 2 τ))))) (_B 12 (_L (φ)) (_L ((a+y+ρ-2*τ)/2)))))) (_B 17 (_B 8 (_B 4 (_B 2 (_B 1 (_L (_le (_n 0) (_v 0))) (_L (_le (_n 0) (_s (_n 1) (_v 0))))) (_B 3 (_L (_le (_n 0) (_s (_s (_s (_m 2 (_v 1)) (_v 2)) (_v 3)) (_v 4)))) (_L (_le (_n 0) (_g (_s (_s (_s (_m 2 (_v 1)) (_v 2)) (_v 3)) (_v 4))))))) (_B 6 (_B 5 (_L (_le (_n 0) (_v 5))) (_L (_le (_n 0) (_v 6)))) (_B 7 (_L (_le (_n 0) (_s (_v 7) (_m 2 (_v 8))))) (_L (_le (_n 0) (_g (_s (_v 7) (_m 2 (_v 8))))))))) (_B 12 (_B 10 (_B 9 (_L (_le (_n 0) (_v 3))) (_L (_le (_n 0) (_s (_s (_a (_m 8 (_v 2)) (_m 20 (_v 9))) (_m 8 (_v 7))) (_n 16))))) (_B 11 (_L (_le (_n 0) (_v 10))) (_L (_le (_n 0) (_a (_s (_v 10) (_v 7)) (_n 2)))))) (_B 14 (_B 13 (_L (_le (_n 0) (_v 4))) (_L (_le (_n 0) (_s (_n 1) (_v 4))))) (_B 15 (_L (_al (_bo (_le (_n 0) (_g (_v 7))) (_le (_n 0) (_g (_v 4)))) (_bo (_le (_n 0) (_s (_v 7) (_n 1))) (_le (_n 0) (_s (_v 4) (_n 1)))))) (_B 16 (_L (_le (_n 0) (_s (_v 2) (_n 1)))) (_L (_le (_n 0) (_g (_s (_v 2) (_n 1)))))))))) (_B 26 (_B 21 (_B 19 (_B 18 (_L (_le (_n 0) (_s (_a (_v 11) (_s (_a (_a (_v 2) (_v 4)) (_v 9)) (_m 2 (_v 7)))) (_m 2 (_v 12))))) (_L (_le (_n 0) (_a (_v 11) (_n 1))))) (_B 20 (_L (_al (_le (_n 0) (_g (_v 7))) (_al (_le (_n 0) (_s (_g (_v 1)) (_n 1))) (_al (_le (_n 0) (_s (_s (_s (_n 1) (_v 2)) (_v 9)) (_m 6 (_v 7)))) (_al (_le (_n 0) (_s (_g (_a (_a (_a (_m 4 (_v 2)) (_m 3 (_v 4))) (_m 4 (_v 9))) (_n 1))) (_n 1))) (_al (_le (_n 0) (_s (_g (_s (_a (_v 1) (_m 4 (_v 7))) (_v 4))) (_n 1))) (_al (_le (_n 0) (_s (_g (_a (_s (_a (_v 1) (_m 4 (_v 7))) (_v 4)) (_s (_a (_a (_v 2) (_v 4)) (_v 9)) (_m 2 (_v 7))))) (_n 1))) (_al (_le (_n 0) (_s (_a (_a (_v 2) (_v 4)) (_v 9)) (_m 2 (_v 7)))) (_le (_n 0) (_s (_m 2 (_v 12)) (_s (_a (_a (_v 2) (_v 4)) (_v 9)) (_m 2 (_v 7))))))))))))) (_L (_al (_le (_n 0) (_g (_v 7))) (_al (_le (_n 0) (_s (_g (_v 1)) (_n 1))) (_al (_le (_n 0) (_s (_s (_s (_n 1) (_v 2)) (_v 9)) (_m 6 (_v 7)))) (_al (_le (_n 0) (_s (_g (_a (_a (_a (_m 4 (_v 2)) (_m 3 (_v 4))) (_m 4 (_v 9))) (_n 1))) (_n 1))) (_al (_le (_n 0) (_s (_g (_s (_a (_v 1) (_m 4 (_v 7))) (_v 4))) (_n 1))) (_al (_le (_n 0) (_s (_g (_a (_s (_a (_v 1) (_m 4 (_v 7))) (_v 4)) (_s (_a (_a (_v 2) (_v 4)) (_v 9)) (_m 2 (_v 7))))) (_n 1))) (_al (_le (_n 0) (_a (_v 11) (_s (_a (_a (_v 2) (_v 4)) (_v 9)) (_m 2 (_v 7))))) (_al (_le (_n 0) (_a (_s (_a (_a (_m 4 (_v 11)) (_m 4 (_s (_a (_a (_v 2) (_v 4)) (_v 9)) (_m 2 (_v 7))))) (_n 4)) (_a (_m 3 (_v 2)) (_n 1))) (_n 1))) (_al (_le (_n 0) (_a (_s (_a (_a (_m 4 (_v 11)) (_m 4 (_s (_a (_a (_v 2) (_v 4)) (_v 9)) (_m 2 (_v 7))))) (_n 4)) (_a (_a (_a (_m 4 (_v 2)) (_m 3 (_v 4))) (_m 4 (_v 9))) (_n 1))) (_n 1))) (_al (_le (_n 0) (_s (_a (_a (_m 2 (_v 11)) (_m 2 (_s (_a (_a (_v 2) (_v 4)) (_v 9)) (_m 2 (_v 7))))) (_n 2)) (_s (_a (_v 1) (_m 4 (_v 7))) (_v 4)))) (_al (_le (_n 0) (_s (_a (_a (_m 2 (_v 11)) (_m 2 (_s (_a (_a (_v 2) (_v 4)) (_v 9)) (_m 2 (_v 7))))) (_n 2)) (_a (_s (_a (_v 1) (_m 4 (_v 7))) (_v 4)) (_s (_a (_a (_v 2) (_v 4)) (_v 9)) (_m 2 (_v 7)))))) (_al (_le (_n 0) (_s (_a (_a (_m 2 (_v 11)) (_m 2 (_s (_a (_a (_v 2) (_v 4)) (_v 9)) (_m 2 (_v 7))))) (_n 2)) (_v 1))) (_le (_n 0) (_s (_a (_a (_m 2 (_v 11)) (_s (_a (_a (_v 2) (_v 4)) (_v 9)) (_m 2 (_v 7)))) (_n 2)) (_v 1)))))))))))))))))) (_B 23 (_B 22 (_L (_le (_n 0) (_s (_s (_a (_a (_v 2) (_v 4)) (_v 9)) (_m 2 (_v 7))) (_m 2 (_v 12))))) (_L (_al (_le (_n 0) (_s (_n 3) (_v 7))) (_al (_le (_n 0) (_s (_v 7) (_n 5))) (_le (_n 0) (_s (_v 10) (_v 7))))))) (_B 24 (_L (_al (_le (_n 0) (_s (_n 7) (_v 7))) (_al (_le (_n 0) (_s (_v 7) (_n 9))) (_le (_n 0) (_s (_v 10) (_v 7)))))) (_B 25 (_L (_le (_n 0) (_s (_g (_n 1)) (_s (_s (_a (_a (_a (_a (_s (_a (_a (_m 319600 (_s (_a (_m 8 (_v 2)) (_m 20 (_v 9))) (_m 8 (_v 7)))) (_m 1443200 (_v 3))) (_m 139497 (_v 4))) (_m 1440824 (_v 7))) (_m 1440824 (_v 10))) (_m 414000 (_v 11))) (_m 56791 (_v 5))) (_m 224671 (_v 6))) (_m 1003588 (_v 0))) (_n 3936928))))) (_L _0))))) (_B 30 (_B 28 (_B 27 (_L _0) (_L _0)) (_B 29 (_L _0) (_L _0))) (_B 32 (_B 31 (_L _0) (_L _0)) (_B 33 (_L _0) (_B 34 (_L _0) (_L _0))))))) (_E (_v 1) 0 (_V 5 0x2190102010f010c0108) (_J 14 (_V 12 0xb02c00399ddd70a105816003830f50440e041944c03921605800e404f925c39a15fc380e3857f0e038a04e0700e240db67c3850118) (_E (_v 8) 0 (_V 3 0x21b010e0107) (_E (_v 12) (-1) (_J 19 (_Z 14 19) (_J 19 (_Z 19 25) (_J 19 (_V 5 0x40029b14130c0f01098006) (_J 19 (_V 6 0x101b05130c0f0f1a01090806) (_J 19 (_V 5 0x81b01190113010d0406) (_J 19 (_V 6 0x601b141914130c0f01093006) (_J 19 (_V 12 _hJ) (_J 20 (_Z 14 20) (_J 20 (_Z 20 25) (_J 20 (_V 4 0x14140c0f800e0109) (_J 20 (_V 5 0x5140c0f0f1a080e0109) (_J 20 (_V 7 0x281c1419141414130c0f300e0109) (_J 20 (_V 5 0x141914140c0f300e0109) (_J 20 (_E (_v 9) 1 (_V 5 0x141d101b081001090806) (_J 22 (_V 11 0x5b37900e77775c2840f50440e041944c039420b2500e3c10c11c38d15fc380e2c5816003881a61200e580db67c3850118) (_J 22 (_E (_v 8) 2 (_V 3 0x21e01070116) (_V 12 (_x2 _hJ 388 0x4605240705 71 0xcfb3e000382cdb000047d6a0e00ea54df7800c22e758001800000000118149))) (_V 10 0x3775c2840f50440e041944c03930651300e440883a439a04e0700e2458160038815fc380e580db67c3850118)))) (_J 20 (_E (_v 9) 1 (_V 5 0x141d101b081001090806) (_J 22 (_V 11 _hK) (_J 22 (_E (_v 8) 2 (_V 3 0x21e01070116) (_V 12 (_x0 _hJ 71 0x861bd389308615ba345af8a2505c112a88484951d2023a7d6a0e00ea54df7800c22e758001800000000118149))) (_V 10 (_x2 _hK 350 0x16cde4039d 71 0x3e2be000e467c0800f030857002e22389000100000000001f3a3))))) (_J 20 (_E (_v 9) 1 (_V 5 0x141d101b081001090806) (_V 11 0x1f95f00e77775c2840f50440e040651303940ca2600e3e327429a15fc380e2c0d30903891605800e200db67c3850118)) (_J 20 (_V 13 0x1c6d580e700ca260399ddd70a103d41103810328980e5038dab039304bce40e3c1b773439a15fc380e2c15160c3891605800e200db67c3850118) (_J 20 (_E (_v 9) 1 (_V 5 0x141d101b081001090806) (_V 12 (_x0 (_x0 (_x0 _hK 352 0xb0e14039d581f08001) 222 0x2bcd40000aa973) 55 0xa423f000218c94000f))) (_J 20 (_E (_v 9) 1 (_V 5 0x141d101b081001090806) (_J 22 (_V 12 (_x2 _hK 352 0x16cde4039d581f08001 222 0x2bcd4000017759)) (_J 22 (_E (_v 8) 2 (_V 3 0x21e01070116) (_V 13 (_x2 _hJ 389 0xa1b80073e1e1610381 71 0xc540b000382cdb000047d6a0e00ea54df7800c22e758001800000000118149))) (_V 10 (_x2 _hK 350 0x16cde4039d 71 0x3e2be000e467c0800f030857002e22389000100000000001f3a3))))) (_E (_v 9) 1 (_V 5 0x141d101b081001090806) (_J 22 (_V 12 (_x0 (_x0 (_x0 _hK 352 0x17980a039d581f08001) 185 0x579a8000035aee00000a6fd) 72 0x3ad37)) (_J 22 (_E (_v 8) 2 (_V 3 0x21e01070116) (_E (_v 12) (-4) (_E (_v 7) 6 (_V 6 0x281f202014130c0f141a0109) (_E (_v 8) 3 (_V 3 0x22101200107) (_J 23 (_V 3 0x22101060117) (_J 23 (_E (_v 8) 4 (_V 3 0x22201070117) (_V 13 (_x2 _hJ 389 0x50dc007461e1610381 71 0xc540b000383da0c00047705de00ea54df7800c228874001800000000106381))) (_V 10 0x3775c2840f50440e041944c03930651300e440883a439a04e0700e2458160038815fc380e5c0db67c3850118))))) (_V 13 (_x2 _hJ 388 0xc311800e7c00d0fe40005 71 0xcfb3e00011e6a380004cbc52e00ea54df7800c07f370001269908003a343f9)))) (_V 10 (_x2 _hK 350 0x16cde4039d 71 0x3e2be000e467c0800f030857002e22389000100000000001f3a3)))))))))))))))))))))))) (_V 13 (_x2 _hJ 436 0xc311800e7 92 0x67d9f00008f351c000265e29700752a6fbc00703f9b8000934c84001d)))))) 25 ⟨⟨⟨⟨⟨f4.1,f4.2⟩,⟨f6.1,f6.2⟩⟩,⟨⟨f9,f10⟩,⟨f11.1,f11.2⟩⟩⟩,⟨⟨⟨f13,f14⟩,⟨f15,f16⟩⟩,⟨⟨f19.1,f19.2⟩,⟨f20,⟨f22.1,f22.2⟩⟩⟩⟩⟩,⟨⟨⟨⟨f26,f27⟩,⟨f36,f38⟩⟩,⟨⟨f118,f104⟩,⟨f108,⟨bad,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)

private theorem uDJO {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0) :
 0  ≤  319600*((8*a+20*ρ-8*τ))+1443200*(H)+139497*(y)-1440824*(τ)+1440824*((ucQ 2 τ))+414000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+0:=by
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
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ ∧ 0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f1 : 0 ≤ (a+y+ρ-2*τ)-a-y-ρ+2*τ ∧ 0 ≤ -((a+y+ρ-2*τ)-a-y-ρ+2*τ) := by omega
 have f2 : 0 ≤ (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ) ∧ 0 ≤ -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)) := by omega
 have f3 : 0 ≤ (a%2)-a+2*(a/2) ∧ 0 ≤ -((a%2)-a+2*(a/2)) := by omega
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ -(2*t-a-H-y) := by clear * - tt0;omega
 have f7 : 0 ≤ a := by clear * - ha;omega
 have f8 : 0 ≤ τ := by clear * - ht;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f11 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ -(τ-2*(τ/2)) := by clear * - dv;omega
 have f12 : 0 ≤ (ρ)-2*(ρ/2) ∧ 0 ≤ 1-(ρ)+2*(ρ/2) := by omega
 have f13 : 0 ≤ H := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ) := by clear * - d;omega
 have f15 : 0 ≤ (ucQ 2 τ) := by unfold ucQ;split_ifs <;> omega
 have f16 : 0 ≤ (ucQ 2 τ)-τ+2 := by unfold ucQ;split_ifs <;> omega
 have f19 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - yl yh;omega
 have f20 : 0 ≤ -τ ∨ 0 ≤ -y := by clear * - yu;omega
 have f22 : 0 ≤ (8*a+20*ρ-8*τ)-a+3*y ∨ 0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H := by clear * - pol;omega
 have f30 : 0 ≤ (8*a+20*ρ-8*τ)-1 ∨ 0 ≤ τ-1 ∨ 0 ≤ -a := by have hn70:=s.ht;clear * - d e0 hn70;omega
 have f31 : 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a-4*y ∨ 0 ≤ (8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H ∨ 0 ≤ (8*a+20*ρ-8*τ)+5*y-3*a-32*τ := by clear * - ext0;omega
 have f33 : 0 ≤ ((a+y+ρ-2*τ))-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ 1-((a+y+ρ-2*τ))+2*((a+y+ρ-2*τ)/2) := by omega
 have f35 : 0 ≤ φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) := by clear * - floor0;omega
 have f36 : 0 ≤ φ+1 := by clear * - floor0;omega
 have f42 : 0 ≤ (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1) ∧ 0 ≤ -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)) := by omega
 have f43 : 0 ≤ (t+4*τ-y)-(t+4*τ-y) ∧ 0 ≤ -((t+4*τ-y)-(t+4*τ-y)) := by omega
 have f44 : 0 ≤ (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ)) ∧ 0 ≤ -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))) := by omega
 have f45 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ) ∨ 0 ≤ 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.1
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f48 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ) ∨ 0 ≤ φ+(a+y+ρ-2*τ)+1 ∨ 0 ≤ 2*φ+(a+y+ρ-2*τ)+2-t := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,root1,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98 : 0 ≤ (ucQ 2 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f110 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ 2*(τ/2)-τ := by clear * - dv; omega
 have f111 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 ≤ τ := by exact s.ht
 have f104 : 0 ≤ 3-τ ∨ 0 ≤ τ-5 ∨ 0 ≤ (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f108 : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 ≤ -1-(319600*((8*a+20*ρ-8*τ))+1443200*(H)+139497*(y)-1440824*(τ)+1440824*((ucQ 2 τ))+414000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+0) := by clear * - bad64;omega
 exact _go 120 (_B 7 (_B 3 (_B 1 (_L (a%2)) (_B 2 (_L (a)) (_L (a/2)))) (_B 5 (_B 4 (_L (t)) (_L (H))) (_B 6 (_L (y)) (_L (τ))))) (_B 11 (_B 9 (_B 8 (_L (i)) (_L (m))) (_B 10 (_L (τ/2)) (_L (ρ)))) (_B 13 (_B 12 (_L (ρ/2)) (_L (((ucQ 2 τ))))) (_B 14 (_L ((a+y+ρ-2*τ)/2)) (_L (φ)))))) (_B 25 (_B 12 (_B 6 (_B 3 (_B 1 (_L (_le (_n 0) (_a (_s (_v 0) (_v 1)) (_m 2 (_v 2))))) (_B 2 (_L (_le (_n 0) (_g (_a (_s (_v 0) (_v 1)) (_m 2 (_v 2)))))) (_L (_le (_n 0) (_v 0))))) (_B 4 (_L (_le (_n 0) (_s (_n 1) (_v 0)))) (_B 5 (_L (_le (_n 0) (_s (_v 1) (_v 0)))) (_L (_le (_n 0) (_s (_s (_s (_m 2 (_v 3)) (_v 1)) (_v 4)) (_v 5))))))) (_B 9 (_B 7 (_L (_le (_n 0) (_g (_s (_s (_s (_m 2 (_v 3)) (_v 1)) (_v 4)) (_v 5))))) (_B 8 (_L (_le (_n 0) (_v 1))) (_L (_le (_n 0) (_v 6))))) (_B 10 (_L (_le (_n 0) (_v 7))) (_B 11 (_L (_le (_n 0) (_v 8))) (_L (_le (_n 0) (_s (_v 6) (_m 2 (_v 9))))))))) (_B 18 (_B 15 (_B 13 (_L (_le (_n 0) (_g (_s (_v 6) (_m 2 (_v 9)))))) (_B 14 (_L (_le (_n 0) (_s (_v 10) (_m 2 (_v 11))))) (_L (_le (_n 0) (_a (_s (_n 1) (_v 10)) (_m 2 (_v 11))))))) (_B 16 (_L (_le (_n 0) (_v 4))) (_B 17 (_L (_le (_n 0) (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))))) (_L (_le (_n 0) (_v 12)))))) (_B 21 (_B 19 (_L (_le (_n 0) (_a (_s (_v 12) (_v 6)) (_n 2)))) (_B 20 (_L (_le (_n 0) (_v 5))) (_L (_le (_n 0) (_s (_n 1) (_v 5)))))) (_B 23 (_B 22 (_L (_al (_le (_n 0) (_g (_v 6))) (_le (_n 0) (_g (_v 5))))) (_L (_al (_le (_n 0) (_a (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_v 1)) (_m 3 (_v 5)))) (_le (_n 0) (_a (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_m 4 (_v 1))) (_m 4 (_v 4))))))) (_B 24 (_L (_al (_le (_n 0) (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_n 1))) (_al (_le (_n 0) (_s (_v 6) (_n 1))) (_le (_n 0) (_g (_v 1)))))) (_L (_al (_le (_n 0) (_s (_s (_a (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_m 4 (_v 4))) (_m 4 (_v 1))) (_m 4 (_v 5)))) (_al (_le (_n 0) (_s (_s (_s (_a (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_m 3 (_v 5))) (_v 1)) (_m 16 (_v 6))) (_m 3 (_v 4)))) (_le (_n 0) (_s (_s (_a (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_m 5 (_v 5))) (_m 3 (_v 1))) (_m 32 (_v 6)))))))))))) (_B 37 (_B 31 (_B 28 (_B 26 (_L (_le (_n 0) (_s (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))) (_m 2 (_v 13))))) (_B 27 (_L (_le (_n 0) (_a (_s (_n 1) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6)))) (_m 2 (_v 13))))) (_L (_le (_n 0) (_s (_a (_v 14) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6)))) (_m 2 (_v 13))))))) (_B 29 (_L (_le (_n 0) (_a (_v 14) (_n 1)))) (_B 30 (_L (_al (_le (_n 0) (_g (_v 6))) (_al (_le (_n 0) (_s (_g (_v 3)) (_n 1))) (_al (_le (_n 0) (_s (_s (_s (_n 1) (_v 1)) (_v 10)) (_m 6 (_v 6)))) (_al (_le (_n 0) (_s (_g (_a (_a (_a (_m 4 (_v 1)) (_m 3 (_v 5))) (_m 4 (_v 10))) (_n 1))) (_n 1))) (_al (_le (_n 0) (_s (_g (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5))) (_n 1))) (_al (_le (_n 0) (_s (_g (_a (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5)) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))))) (_n 1))) (_al (_le (_n 0) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6)))) (_le (_n 0) (_s (_m 2 (_v 13)) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))))))))))))) (_L (_al (_le (_n 0) (_g (_v 6))) (_al (_le (_n 0) (_s (_g (_v 3)) (_n 1))) (_al (_le (_n 0) (_s (_s (_s (_n 1) (_v 1)) (_v 10)) (_m 6 (_v 6)))) (_al (_le (_n 0) (_s (_g (_a (_a (_a (_m 4 (_v 1)) (_m 3 (_v 5))) (_m 4 (_v 10))) (_n 1))) (_n 1))) (_al (_le (_n 0) (_s (_g (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5))) (_n 1))) (_al (_le (_n 0) (_s (_g (_a (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5)) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))))) (_n 1))) (_al (_le (_n 0) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6)))) (_al (_le (_n 0) (_a (_a (_v 14) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6)))) (_n 1))) (_le (_n 0) (_s (_a (_a (_m 2 (_v 14)) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6)))) (_n 2)) (_v 3))))))))))))))) (_B 34 (_B 32 (_L (_al (_le (_n 0) (_s (_n 3) (_v 6))) (_al (_le (_n 0) (_s (_v 6) (_n 5))) (_le (_n 0) (_s (_v 12) (_v 6)))))) (_B 33 (_L (_al (_le (_n 0) (_s (_n 7) (_v 6))) (_al (_le (_n 0) (_s (_v 6) (_n 9))) (_le (_n 0) (_s (_v 12) (_v 6)))))) (_L (_le (_n 0) (_s (_g (_n 1)) (_a (_s (_a (_a (_a (_a (_s (_a (_a (_m 319600 (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6)))) (_m 1443200 (_v 4))) (_m 139497 (_v 5))) (_m 1440824 (_v 6))) (_m 1440824 (_v 12))) (_m 414000 (_v 14))) (_m 56791 (_v 7))) (_m 224671 (_v 8))) (_m 1003588 (_v 0))) (_n 0))))))) (_B 35 (_L _0) (_B 36 (_L _0) (_L _0))))) (_B 43 (_B 40 (_B 38 (_L _0) (_B 39 (_L _0) (_L _0))) (_B 41 (_L _0) (_B 42 (_L _0) (_L _0)))) (_B 46 (_B 44 (_L _0) (_B 45 (_L _0) (_L _0))) (_B 48 (_B 47 (_L _0) (_L _0)) (_B 49 (_L _0) (_L _0))))))) (_E (_v 14) (-1) (_E (_v 13) (-1) (_J 29 (_V 6 0x28230c07201d141a14130110) (_J 29 (_V 5 0x1070105021d0113010f) (_J 29 (_V 6 0x20230c07041d101a10130110) (_J 29 (_V 6 0x8230c07041d041a10130110) (_J 29 (_V 8 0x282310070405081d141a10130110040f) (_J 29 (_V 8 0x182310070405081d0c1a10130110040f) (_J 29 (_V 3 0x223011d011a) (_V 3 0x122011d011b)))))))) (_E (_v 3) 0 (_V 13 0xbecfae0e930c46003a35b37900e8b775c2898611c80e20938a5c3875f67d70e143d41103836188c00e6c57f0e0391756d570e3c0db67c38a0121) (_J 23 (_E (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))) 1 (_E (_v 5) 0 (_J 22 (_J 24 (_V 12 _hL) (_J 24 (_V 12 (_x0 _hL 55 0x19a7000001e91400032727a0000c00000000a1a40000042fec80028b993a00300bf2c80020ef8ec001225301000f)) (_V 12 (_x0 _hL 146 0x237d600000b61b00007cfc60a2893307c1011fa61800380000000001e3300001c1d209)))) (_V 12 (_x2 _hL 406 0x11deb 131 0x7))) (_J 21 (_V 12 _hM) (_Z 21 38))) (_E (_v 13) 0 (_V 3 0x2260125011a) (_E (_v 11) (-1) (_E (_v 1) 3 (_V 12 (_x2 _hL 265 0x7a356e00779eaf0000a924d20000000000012e2d 72 0x1e7abc00005ccf8300300000000001161b)) (_E (_v 2) 1 (_V 4 0x229012801030100) (_J 22 (_E (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))) 3 (_J 24 (_V 13 0x44fbe0ea5b7b4603a7ddd70a2434a1943830651300e701605803980227df0e04087a5c39611caa40e4c57f0e039136f68c0e380db67c38a0121) (_J 24 (_V 12 0x6389ba04a9d0bc900ea82d0fac38902318ee81221487dc039c49d5840e631c4dd03810ee7d90e4c04773b6049101fbc80c123cb2444c38a0d21) (_V 12 0x1cb67f804a90120c61812a0115835204aa33fe640e2405ec1d0049c60b9930e600e5b3fc0481fb61570e58149c748049105294a00123f36c51038a3c21))) (_E (_v 13) 1 (_V 3 0x22b012a011a) (_E (_v 1) 6 (_V 13 (_x0 _hL 72 0x1ea0880ea53929cc00af3d5e00021249a40000000000025c5a000006ed88400605cc9d001a5ccf8300300000000001161b)) (_J 21 (_V 11 (_x2 _hs 145 0x2703807599cad9455bc6c982141202e800f8158a0006e000000001875047 1 0x5)) (_J 24 (_V 12 _hN) (_J 24 (_V 12 0x6188c004ab1ed2a00e885a1f58389018e26e8120f0c460039b10381b0e6193499439601ead956125408ee76c0491026d3751123d64889838a1a21) (_V 12 0x53580404ab2858480e8845533038901324550120e9ac02039b0568090e614f2c7439601928758125406ded18049101b86e00123d1241b038a1421))))))) (_V 13 (_x0 (_x0 (_x0 _hN 396 0x441d200ea400000000d) 300 0x26739) 74 0x9d9a640191b98090000524ef000100000000015de3))))) (_V 13 (_x0 _hL 55 0xea15001d3a4cc7b8001da26d45590aac87175b1b260850bab3c002850a78800d1e4053801e2ca8d800481fcdc003c7bc2e0001))))) (_J 23 (_J 21 (_Z 21 23) (_J 24 (_V 12 (_x2 _hr 130 0x645100c001b00000000795c3000b17327400606f299000412af1c0038477ac0025 1 0x5)) (_J 24 (_V 12 0x30c46003a30f69500e882d0fac389c713740e0d86230039b3a85400e600c9a4ca0497f56cab0e5404773b6049101cdd740123cb2444c38a0d21) (_V 12 (_x2 _hs 130 0x2703800e8c34c2403a2ce56ca2ade364c10a1cd184006016dfc003993edf000049b09f8001 1 0x5))))) (_V 13 0xb02c000e91b7b4603a303775c0e256058003863d41100e1065130039c36f68c0e66d945903978688e80e515fc38039110c2390e4036d9f038a0421))))) (_J 22 (_J 23 (_E (_v 1) 0 (_E (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))) (-1) (_E (_v 13) (-1) (_J 29 (_V 11 (_x2 _hL 330 0x79ff70e98fe509000014403 72 0x795c3000c1aac7c007872090000c0188bd002c0000000001161b)) (_J 29 (_V 5 0x1070105021d0113010f) (_J 29 (_V 6 0x20250c07041d101a01171013) (_J 29 (_V 6 0x8250c07041d041a01171013) (_J 29 (_V 8 0x282510070405081d141a01171013040f) (_J 29 (_V 8 0x182510070405081d0c1a01171013040f) (_J 29 (_Z 29 36) (_E (_v 10) 0 (_V 11 _hO) (_J 30 (_V 11 (_x0 _hO 170 0x15df930000231d4c00076e18e8a85de570438cebff001a08cfb3005)) (_J 30 (_V 5 0x1070105021e0113010f) (_J 30 (_V 11 _hP) (_J 30 (_V 4 0x4260407011e0313) (_J 30 (_V 12 (_x0 _hL 68 0x1985cdc00036955000073f1828abd8ee404385a62fc00d000000001c5d777800506d75a00300000000001ac147)) (_J 30 (_V 12 (_x2 _hO 145 0x10011381d31853de0009f136ec5733aab9f095bc472086000000000033c05600489a01f 69 0x19a077)) (_J 30 (_Z 30 36) (_J 30 (_E (_v 14) 1 (_J 21 (_V 11 (_x0 _hO 169 0x2bbf260000463a98000edc31d150bbcae087000000000e76c09e001)) (_V 11 (_x2 _hO 274 0xbb60800016644980014027640001 131 0xcf01580123cfc34003))) (_E (_s (_a (_m 2 (_v 1)) (_m 5 (_v 10))) (_m 2 (_v 6))) 1 (_E (_v 13) (-2) (_E (_v 6) 2 (_V 6 0x126022a02290107011d0113) (_E (_v 9) 1 (_V 3 0x22b012a010c) (_J 31 (_V 3 0x22b010b011f) (_J 31 (_V 11 (_x0 _hO 58 0x97b060005f89b762ab15854f87a48ce7045c2f7f4001303afb0000c5f734400103f9b8007870780001)) (_V 9 (_x0 (_x0 (_x0 (_x0 _hB 278 0x1) 131 0x1a00000001f) 54 0x35) 1 0x5)))))) (_J 21 (_V 11 (_x0 _hO 169 0x1853de0002898978002edc31d150bbcae087000000000e76c09e001)) (_V 12 (_x2 _hO 274 0x651300e9dd7f9a00002380dc0000eaba2000b 131 0xcf015801c3cfc34003)))) (_V 10 (_x2 _hO 168 0x36f68c0e988c75300040901740007395b28aa78d930434233ecc013 92 0x3)))) (_J 21 (_V 11 (_x0 _hO 169 0x2bbf260000463a98000edc31d150bbcae087000000000e76c09e001)) (_E (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5)) 6 (_V 12 (_x0 _hL 68 0x167ff7c0003d6fc200133f1828abe2916043865b55400d000000001c6d2aa000505e1600034000000000190bad)) (_E (_s (_a (_m 2 (_v 1)) (_m 5 (_v 10))) (_m 2 (_v 6))) 1 (_E (_v 14) 0 (_V 12 (_x0 _hL 69 0x892e2600003357400159f8c14555574c821c3c714c006800000000e0c3bd8002875ba8801a0000000001110af)) (_E (_v 13) (-2) (_E (_v 6) 2 (_V 6 0x126022b022a0107011d0113) (_E (_v 9) 1 (_V 3 0x22c012b010c) (_J 31 (_V 3 0x22c010b011f) (_J 31 (_E (_v 9) 2 (_V 3 0x22d010c011f) (_E (_v 10) 2 (_V 5 0x823142e102d0117080b) (_J 32 (_V 12 (_x0 _hO 54 0x5e60280e60ad6c12f33528c00901f15f0027d2874e2a2d4db258799136a04105f73440010265f40078dadf4002f)) (_J 32 (_E (_v 9) 4 (_V 3 0x22f010c0120) (_V 13 (_x0 _hL 56 0xfa1200e9257b23a59f19b704a84e1530027d2874e2a54118258b9154fc0c023fbab410816546c00280997d001e0269f0001))) (_V 10 _hQ))))) (_V 10 (_x0 _hQ 54 0x3f)))))) (_V 12 (_x2 _hO 274 0x4308e40e98c0e8b000519b3c4002400000000b 131 0xcf015801c3cfc34003)))) (_E (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))) (-3) (_E (_v 14) 0 (_V 7 _hR) (_V 10 (_x0 _hQ 54 0x3ce56ca2a9e364c10d0bb034004c00000000003f9b800740fe6e002f))) (_V 11 (_x0 _hO 131 0xebfcd000011c06e0000305dd8005edc31d155b1b260868467d980263cfc34003)))))))))))))))))))))) (_V 3 0x22501240119)) (_J 21 (_V 11 (_x0 _hO 169 0x1cd364000a463a98000edc31d155b1b2608685d81a002624c79e001)) (_V 11 (_x2 _hN 146 0x6ded180eacad1d000065d4c3800a89017400213581d00048e0a46401c1b98090004524ef 70 0x698f7)))) (_E (_v 3) 0 (_V 5 0x224012301050113010f) (_E (_v 5) 0 (_E (_v 6) 0 (_J 24 (_V 12 0x26796203a63511a10e96ac92003a42c38500e881843843895592400e19acc7703831125100e6043f80039699e5880e445ffd6438a0721) (_J 24 (_E (_v 2) 0 (_V 13 (_x2 _hM 364 0x2c0b000e9cfea4f40002ddd0b 92 0xdb863a2ad3615c10f1955c400088c13d001f031c9b0001be3860015)) (_E (_v 11) (-1) (_E (_v 3) 1 (_V 8 0x282810290808080501170813080f140e) (_V 12 (_x2 _hO 313 0x2bf8701d313cb2d8006591938005 72 0xbb0340008233ecc01406c099001400000000007209))) (_V 13 (_x2 _hD 74 0xb153090001784a2c8a2017993e2eb6364c10a763bfc00608d45c002038a5a900152a6fbc03503f9b80001de35 0 0x1)))) (_V 12 (_x0 _hL 146 0x237d60000cb61b0000714403000000000000971680000007c45000517327400601d209)))) (_E (_v 9) 0 (_V 3 0x2270126010c) (_J 30 (_Z 30 38) (_J 30 (_Z 30 36) (_J 30 (_V 5 0x4002a70c23141e0117800b) (_J 30 (_V 6 0x10270c23051e01170f13080b) (_J 30 (_V 5 0x82701250124011e040b) (_J 30 (_V 6 0x602714240c23141e0117300b) (_J 30 (_J 24 (_V 12 (_x2 _hL 330 0x2591670004dd6e5c00614403 56 0x2595e001600000000006f299000316546c00244a602001e166378001)) (_J 24 (_V 12 0x193499404a7f56cab0e95487dc03a20b43eb0e2586230039ec713740e0cea1500398011dced8124407375d0048f03269328122cb2444c38a0d21) (_V 12 (_x2 _hL 330 0x10bbc671c04509bdc00614403 56 0xa1a2001600000000006e13c000316546c00240fe6e001e8175f8001)))) (_J 30 (_E (_v 2) 0 (_E (_v 10) 0 (_V 7 _hS) (_J 31 (_V 12 (_x2 _hQ 293 0x346b8e1d296058007480bf9280002eb35 54 0x65571000202b140002435c2b401003f9b800743e746003f)) (_J 31 (_V 13 (_x0 (_xL _hM 38 402 0x672a9400e240c5b) 0 0x2405d001a2f7124007c0dcdfc000604448005400000000309761f005409327c38a0121)) (_V 12 (_x2 _hG 93 0x78adad38001e3b81455901e89f0b5b1b26085092bb8004e66a08800a8b8273800a25cbe0007 0 0x1))))) (_E (_v 10) 0 (_J 24 (_V 12 (_x0 _hM 71 0x1f8652801c59b4d800678ee05154519ce08b89537a000a15a24800e067ef0003a2c53a40023eece0000e08abb)) (_J 24 (_V 12 _hT) (_V 12 (_x2 _hO 313 0x3ec7120253890a0d80063f9278005 56 0x1c0149dc00f17dcd100080fe6e001eed19c8001)))) (_J 24 (_V 12 (_x2 _hO 149 0x4e07001d417d926001ff136ec552abb09f3b4dd956085860e300038283c6e00b05905 72 0x31ed17)) (_J 24 (_V 12 (_x0 _hP 70 0x9603e80ea555bd74703dd4070002c000000000776a000064c387900061d33f80019358d3c012000000000c2791b)) (_V 12 (_x0 _hO 92 0xeb316039ef1f065960009ec3a0af8ce704af6e18e8a915e51e61e14dc8c10f1f46c50048000000003)))))) (_E (_v 2) 0 (_E (_v 10) 0 (_V 7 _hS) (_E (_s (_a (_m 2 (_v 1)) (_m 5 (_v 10))) (_m 2 (_v 6))) 1 (_E (_v 9) 1 (_V 13 (_x0 _hL 54 0x4f925c3a52b94f7000880e9800006bee700026f17f28ab801193e2eb6364c10a0e67b0007433e04001b0000000000ee6e20003)) (_J 31 (_V 3 0x22b010b011f) (_J 31 (_E (_v 9) 2 (_V 3 0x22c010c011f) (_E (_v 11) 0 (_V 8 0x1028282d102c080301170800140e080b) (_E (_v 13) (-5) (_J 29 (_Z 29 38) (_J 29 (_Z 29 36) (_J 29 (_V 6 0xc23202e041d101a01171013) (_J 29 (_V 6 0xc23082e041d041a01171013) (_J 29 (_V 7 0x8240c23282e081d141a01170c13) (_J 29 (_V 7 0x8240c23182e081d0c1a01170c13) (_J 29 (_V 3 0x22e011d011a) (_E (_v 14) 4 (_V 5 0x124022f022e011e011d) (_E (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5)) 27 (_V 7 0x8240c230830282e141d01170c13) (_E (_v 9) 3 (_V 7 0xc234031282e141d01171413200c) (_V 14 0xbf55403a8170d2f0e94bcce603a40a1b800ec7775c2891605800e180ca26039e273aec0e0c12e00839717eaa80e0057f0e0392050dc00e2c0db67c38a0121))))))))))) (_V 15 (_x2 _hM 313 0x508ac00750eadaae1d296058007498677aa176d38312ce0e1254b460003 55 0xa11680003b3ecf8000aaeec5600bb63bd0000f13e47000d))))) (_V 12 (_x2 _hG 93 0x78adad38001e3b81455901e89f0b5b1b26085092bb8004e66a08800a8b8273800a25cbe0007 0 0x1))))) (_V 13 (_x2 _hQ 292 0x25b9d00ea05c34bc3a52f33980e907c25b00090af35 55 0x32ab8800103e4740012401b8a008026cb4001e000000019)))) (_E (_v 10) 0 (_J 24 (_V 13 (_x0 _hM 72 0x1baad00ea0f7d74400fe3ee962a92e11c386a7f54f045c5dfd700050ab63700702e116001d1fda820011fbc5a00071b7d7)) (_J 24 (_V 12 _hT) (_V 12 (_x2 _hO 313 0x3ec7120253890a0d80063f9278005 56 0x1c0149dc00f17dcd100080fe6e001eed19c8001)))) (_J 24 (_V 13 (_x2 _hO 148 0x2703800ea00ca2603a43a54ec003fe26dd8aa02ec93e769bb2ac10b0b460e00705078dc0160d719 71 0x62753b)) (_J 24 (_V 13 (_x0 _hP 69 0x4ef4b207501eb3d61d22531ea0e05b722400058000000000d9c0b000c867995000c34d32c003244b0480240000000018621ef)) (_V 13 (_x0 _hO 92 0x3f893c0ea01477e4393f5a496960409ec3a0af8ce704af7bfe48a914030541e153ad410f1de4770048000000003)))))))))))))))) (_E (_v 13) 0 (_J 21 (_V 6 0x282614250c23141a01172015) (_Z 21 37)) (_E (_v 1) 1 (_V 12 (_x0 _hO 130 0x3a85400e9fd79c30000231d4c00076e18e8a24cc1f04040000000076617370039751cf8007)) (_E (_v 2) 0 (_V 4 0x228012701030100) (_J 21 (_E (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))) 2 (_V 12 (_x0 _hP 131 0x2df0cc075223dc26381af3162001620d42a015b3800a801c7f0b5a00999c788003f7428e6003)) (_E (_v 11) (-1) (_E (_s (_a (_m 2 (_v 1)) (_m 5 (_v 10))) (_m 2 (_v 6))) 0 (_V 2 0x42b0117) (_V 10 (_x0 _hO 131 0x6ded181d313b64a800c2ba1e0004edc31d155b1b260868467d980282fb9a2003))) (_V 13 (_x2 _hO 312 0x1ea0880ea05eccf03a734d665000f9977f0009 55 0x29db02780042fb9a200101fcdc003cef1a80001)))) (_Z 21 37)))))))) (_J 23 (_E (_v 9) 0 (_V 3 0x2230117010c) (_J 30 (_Z 23 30) (_J 30 (_V 5 0x1070105021e0113010f) (_J 30 (_V 5 0x4002a30c07141e0110800b) (_J 30 (_V 6 _hU) (_J 30 (_V 7 0x102301070105021e0114010f080b) (_J 30 (_V 8 _hV) (_J 30 (_J 21 (_Z 21 23) (_J 24 (_V 12 (_x0 _hL 56 0x96459c00536955000073f1828ababfe7045c795c3000b0cf810006c7ff71c00e16546c00244a602001e166378001)) (_J 24 (_V 12 0x193499404a3521f700e882d0fac3896188c00e7b1c4dd03833a85400e63d5b2ac395011dced8124407375d0048f03269328122cb2444c38a0d21) (_V 12 (_x0 _hL 56 0x42ef19c70536955000073f1828ab15c17045c795c3000b0cb684006cf2029c00e16546c00240fe6e001e8175f8001))))) (_J 30 (_E (_v 13) (-2) (_J 29 (_Z 23 29) (_J 29 (_V 5 0x1070105021d0113010f) (_J 29 (_V 5 0x4002a30c07141d0110800b) (_J 29 (_V 6 (_x0 _hU 48 0x3)) (_J 29 (_V 7 _hW) (_J 29 (_V 8 (_x0 _hV 64 0x3)) (_J 29 (_V 3 0x224011d011a) (_E (_v 6) 2 (_V 6 0x202528240c07141d14130110) (_E (_v 9) 1 (_V 3 0x2260125010c) (_J 31 (_V 3 0x226010b011f) (_J 31 (_J 21 (_Z 21 23) (_J 24 (_E (_v 9) 2 (_V 3 0x227010c011f) (_V 12 (_x2 _hN 375 0x177d6c001833f93 56 0x1c880780005171d680000d8ee300056d11b4001d66c27001e63fe3c001))) (_J 24 (_V 11 (_xR _hE 38 2 0x2ec0d00000e3d2400882ec0d000e197c5f00185f7344003315ae800012b9dc001115681f001c093)) (_V 11 (_xR _hE 46 1 0xf88a0001554df4052f790253700a9766cb437f0c73a30e20f86c60985703f391af7351c4c611))))) (_V 12 (_x0 _hO 58 0x1437000e40ad6c12fe0087612955d84f9dad8d9304282f7f400121640f4000c5095a401c1fe7b800680fe6e001))))))))))))) (_J 21 (_Z 21 23) (_E (_v 3) 0 (_V 14 0x24eac203a5c311800e9004308e404a30651300e8b775c28949d5840e143d41103846188c00e6456494c39515fc380e457f6c1038f8611c80e2c0db67c38a0121) (_J 24 (_E (_v 13) (-1) (_E (_v 1) 1 (_V 14 (_x2 _hM 313 0x5816001d2e188c00748024ced2a382b0f14c000454b460003 55 0x33ecf8000ae52378001363bd0000927dbe000d)) (_J 29 (_Z 23 29) (_J 29 (_Z 29 37) (_J 29 (_V 5 0x4002a30c27141d0110800b) (_J 29 (_V 6 (_x0 _hU 48 0x200003)) (_J 29 (_V 5 0x1250823011d0115040b) (_J 29 (_V 6 0x142560230c27141d0110300b) (_J 29 (_V 3 0x226011d011a) (_E (_v 2) 0 (_V 4 0x228012701030100) (_V 13 (_x2 _hO 150 0x3289803a61ea0880ea0cb1fc0001f89b762a955d84f9da48ce704502ec0d001c08cfb300585e09 74 0xc5219))))))))))) (_V 12 (_x2 _hr 130 0x7000000001b00000000795c3000b17327400686f299000412af1c0038477ac0025 1 0x5))) (_J 24 (_V 12 (_x0 _hO 71 0xc544072656b6097f0043b0b4aaec27ced6c6c9821417bfa000e1d43bf800021095c003000000000069d6f)) (_V 12 (_x0 _hL 130 0x1add57000cda5540001cfc60a2ab1f21c10f1e570c002c2ec0d001b9e73f800309d2b0c00d))))))) (_E (_v 14) 0 (_J 21 (_Z 21 23) (_J 24 (_V 13 (_x0 _hP 56 0x1732f70129007b13ac04a24183991cbdcded40027c18805005d21a5700042910bc0071676e6400b479613000b478ca001eb437d8001)) (_J 24 (_V 13 (_x0 _hP 56 0xb01df00e9007b13ac04a24183991cbc88dfc0027631145005d21a57000424302c0071676e6400b479613000b478ca001eb437d8001)) (_V 13 0x6eb9500e9004308e404a3ddd70a24750a803853a85400e783d411038301f3600e60938a5c39515fc380e44cd208038f8611c80e2c0db67c38a0121)))) (_E (_v 13) (-2) (_J 29 (_Z 23 29) (_J 29 (_V 5 0x1070105021d0113010f) (_J 29 (_V 5 0x4002a30c07141d0110800b) (_J 29 (_V 6 (_x0 _hU 48 0x3)) (_J 29 (_V 7 _hW) (_J 29 (_V 8 (_x0 _hV 64 0x3)) (_J 29 (_V 3 0x225011d011a) (_E (_v 6) 2 (_V 6 0x202628250c07141d14130110) (_E (_v 9) 1 (_V 3 0x2270126010c) (_J 31 (_V 3 0x227010b011f) (_J 31 (_E (_v 9) 2 (_V 3 0x228010c011f) (_E (_v 10) 2 (_J 21 (_Z 21 23) (_J 24 (_E (_v 11) 0 (_V 14 (_x0 _hT 62 0x37423d812a806a1a1c0752ade0f393bcbcbc6a6e49edc26aac94d874a18539ac2b2bccf025980b17c0ca96c29f1b6192930e8b11fe2e3ca587007)) (_E (_v 13) (-5) (_V 13 0xd434380eac060a05404a90299850e2412f3903850979c80e79a8687039d2df0cc0e0c46cd6439815160c0e59cd2ccc39341f4a80e4829237438a0321) (_V 15 0x4ade680eadc787a03aa5458300ea3775c28901944c0e140ca26039e0f50440e0c95bcd039924e2970e5457f0e03921799cc0e3ce3c3d038d2a2c180e2c0db67c38a0121))) (_J 24 (_V 12 (_x2 _hT 146 0x2fc2fbfe831bbb90beaa04fffc01c04a8a2c402b6d213d002930c97001b4127a10034000000003 71 0x6d4dcf)) (_V 12 (_x0 _hL 56 0x1944de459f92370cac406048c444ab7f0add2e19050d1808fc2d04a6e9febd4f968eff905a463841f0d8c90167cb01c1))))) (_J 21 (_Z 21 23) (_J 32 (_V 12 (_x0 _hQ 71 0x2f30140753bbae1448ca75a00480f8af80166943a71516a6d92c3cd367682082fb9a200080ce2600006a9cd)) (_J 32 (_E (_v 9) 4 (_V 3 0x22a010c0120) (_J 24 (_V 13 (_x0 _hL 56 0xa1b800eab6923f4aa7a4886e1ab10954387a1f54f045c4a91080100e44bc00544eefb400816546c002873c67001e0269f0001)) (_J 24 (_V 13 (_x0 _hT 71 0x4b819403a838e325499e4463df37441e70d5552a6c3a50c1037e9315ea4f85fc05f9e8245b618f8db0c949f450320e0001a6a75)) (_V 13 0x5a2b3e012a875d8203a90455330e241f95f03854c91540e103f2be039e161ef00e61af6e7c3956ded180e49d803f038f02d159f0122c44906c38a0521)))) (_V 12 (_x0 _hQ 108 0x3289803a9ddd70a24066c71286abd57f3e1eabd53c117092d52001c03d8e80010996a8001806713))))))) (_J 21 (_Z 21 23) (_V 13 (_x0 _hL 58 0x286e003a7da48fd2a9e9221b86a775370e1e87d53c1171bee56002c2fa11801515f959003850c66001710f1f800684a602001)))))))))))))) (_J 21 (_Z 21 23) (_E (_v 3) 0 (_V 14 0x1d42a003a6c311800e941944c03a4010c2390128f775c2893a85400e143d41103836188c00e64938a5c39515fc380e45422b0038f8611c80e2c0db67c38a0121) (_J 24 (_E (_v 1) 1 (_V 14 (_x2 _hM 312 0xb02c003a6c311800e9419ed942e7a7321a0c1c19cf4010003 55 0x33ecf8000ae52378001363bd0000927dbe000d)) (_E (_v 2) 0 (_V 4 0x228012701030100) (_V 11 (_x2 _hO 150 0xc29ef00023becf4002c098130005000000002ec0d001c08cfb300585e09 74 0xc5219)))) (_J 24 (_V 12 (_x0 _hL 72 0x397c5c000369550001f3f1828aa63da7043c795c3000b0bb034006c81a3e000c12c883003400000000018a25)) (_V 12 (_x0 _hL 130 0x1add570000da5540007cfc60a2ab1f21c10f1e570c002c2ec0d001b9e73f800309d2b0c00d))))))))))))))))) (_E (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5)) 0 (_J 21 (_V 11 (_xR _hE 38 2 0xb02b400d86ab1f000317dcd100005f7344000111c48007c4b97c000115681f001c093)) (_V 12 (_x0 _hO 68 0x15fc38395f0dd3e961e46ac12a04eeb7009f4a1d38a8b5cd4b31e4005a410217dcd100084471200010ec087))) (_E (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))) (-1) (_E (_v 13) (-1) (_J 29 (_V 11 (_xR _hE 38 2 0x11aec800f000000000117dcd100005f7344000111c48007c4b97c000115681f001c093)) (_J 29 (_V 5 0x1070105021d0113010f) (_J 29 (_V 6 0x20250c07041d101a10130110) (_J 29 (_V 6 0x8250c07041d041a10130110) (_J 29 (_Z 29 35) (_J 29 (_V 8 0x182510070405081d0c1a10130110040f) (_J 29 (_Z 29 36) (_E (_v 10) 0 (_V 11 (_x0 _hO 92 0x8c7530001db863a2ab6364c10d2a1c38004c16fc7800417dcd10008498f3c001)) (_J 30 (_V 11 (_x0 _hO 170 0x15df930000231d4c00076e18e8a85de570438cebff001a08cfb3005)) (_J 30 (_V 5 0x1070105021e0113010f) (_J 30 (_V 11 _hP) (_J 30 (_V 4 0x4260407011e0313) (_J 30 (_Z 30 35) (_J 30 (_V 12 (_x2 _hO 145 0x10011381d31853de0009f136ec5733aab9f095bc472086000000000033c05600489a01f 69 0x19a077)) (_J 30 (_Z 30 36) (_J 30 (_E (_v 14) 1 (_J 21 (_V 11 (_x0 _hO 169 0x2bbf260000463a98000edc31d150bbcae087000000000e76c09e001)) (_V 11 (_x0 _hO 131 0x5db040000b3224c000bb70c74556c6c9821a225f3000d00a9ab80003cfc34003))) (_E (_s (_a (_m 2 (_v 1)) (_m 5 (_v 10))) (_m 2 (_v 6))) 1 (_E (_v 13) (-2) (_E (_v 6) 2 (_V 6 0x126022a02290107011d0113) (_E (_v 9) 1 (_V 3 0x22b012a010c) (_J 31 (_V 3 0x22b010b011f) (_J 31 (_J 21 (_Z 21 42) (_V 11 (_xL _hq 38 0 0x700000000fc147c5000c00d037003c00000000406af7d00100fe6e001e09761f0054091a7c38a0121))) (_V 10 (_x2 _hQ 130 0x9017400136e18e8aa68d93043400000001306c09900101b0264003 54 0x3f)))))) (_J 21 (_V 11 (_x0 _hO 169 0x1853de0002898978002edc31d150bbcae087000000000e76c09e001)) (_V 12 (_x0 _hO 131 0x32898074eebfcd00000cd9e20015b70c74556c6c9821a225f3000e80a9ab80003cfc34003)))) (_V 10 (_x0 (_x0 (_x0 _hO 275 0x6ded181d3118ea600082ba1e0005) 182 0x8cfb3) 92 0x3)))) (_J 21 (_V 11 (_x0 _hO 169 0x2bbf260000463a98000edc31d150bbcae087000000000e76c09e001)) (_E (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5)) 6 (_V 12 (_x2 _hL 330 0x6617370000ffee3800414403 68 0x3951ec00f08cfb300185cc9d001f06d75a00340000000001ac147)) (_E (_s (_a (_m 2 (_v 1)) (_m 5 (_v 10))) (_m 2 (_v 6))) 1 (_E (_v 14) 0 (_V 12 (_x0 _hL 68 0x2ed7e9c00f11401200133f1828a82dff00430795c3000c6ed8840074c6c5b400c1e496a0034000000000316397)) (_E (_v 13) (-2) (_E (_v 6) 2 (_V 6 0x126022b022a0107011d0113) (_E (_v 9) 1 (_V 3 0x22c012b010c) (_J 31 (_V 3 0x22c010b011f) (_J 31 (_E (_v 9) 2 (_V 3 0x22d010c011f) (_E (_v 10) 2 (_V 5 0x142e102d08170110080b) (_J 32 (_V 12 (_x0 _hQ 71 0x2f3014075dbbae1448ca75a00480f8af80166943a71516a6d92c3cd367682082fb9a200080ce2600006a9cd)) (_J 32 (_E (_v 9) 4 (_V 3 0x22f010c0120) (_V 13 (_x0 _hL 56 0xa1b800ea1088012f31502c0098750510026deff922a3c23a4b8b98dcd9044036782000907105600200997d001e0269f0001))) (_V 10 (_x0 _hQ 130 0x90174002b6e18e8aa68d93043400000001306c09900101b0264003)))))) (_V 10 (_x2 _hQ 130 0x90174002b6e18e8aa68d93043400000001306c09900101b0264003 54 0x3f)))))) (_V 12 (_x0 _hO 131 0x218472074c141268006118ea60015b70c74556c6c9821a225f3000e80a9ab80003cfc34003)))) (_E (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))) (-3) (_E (_v 14) 0 (_V 7 _hR) (_V 10 (_x0 (_x0 (_x0 _hO 275 0x6ded181d3118ea600122ba1e0005) 182 0x8cfb3) 92 0x3))) (_V 12 (_x2 _hL 330 0x661737003c45004800414403 68 0x715c400e000000001d0bd63400c4d0dca0034000000000022777)))))))))))))))))))))) (_V 3 0x22501240119)) (_J 21 (_V 11 (_xR _hE 38 2 0xb02b400d86ab1f000317dcd100005f7344000111c48007c4b97c000115681f001c093)) (_V 12 (_x2 _hL 330 0x661737000845004800014403 68 0x715c400e000000001d0bd63400c4d0dca0034000000000022777))))))) (_E (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5)) 0 (_J 21 (_V 11 (_xR _hE 38 2 0x786e100dc6ab1f000317dcd100005f734400014f067007c09553000115681f001c093)) (_V 12 (_x2 _hN 374 0x781120002013d43 70 0xdefc300060bb79c007c27e2d000e092048000db446d00045101e30005ca93d))) (_E (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))) (-1) (_E (_v 13) (-1) (_J 29 (_V 12 (_x0 _hP 92 0x2648aa03a451e98c1c1041a85402b2f6949003767bd6001a6161980079322f4c00d47961300094e0724001)) (_J 29 (_V 5 0x1070105021d0113010f) (_J 29 (_V 6 0x20250c07041d101a10130110) (_J 29 (_V 6 0x8250c07041d041a10130110) (_J 29 (_Z 29 35) (_J 29 (_V 8 0x182510070405081d0c1a10130110040f) (_J 29 (_Z 29 36) (_E (_v 10) 0 (_J 30 (_V 12 (_x0 _hP 92 0x2648aa03a451e98c1c1041a85402b2f6949003767bd600196161980065322f4c00d47961300094e0724001)) (_J 30 (_V 5 0x1070105021e0113010f) (_J 30 (_V 6 0xc260e25011e071d07130110) (_J 30 (_V 6 0xc260825011e041d07130110) (_J 30 (_Z 30 35) (_J 30 (_V 8 0x502640250405081e201d011624130510) (_J 30 (_Z 30 36) (_J 30 (_E (_v 2) 0 (_V 8 _hX) (_V 12 (_x2 _hL 330 0x2663f70004f15a8000514403 55 0x8557a00143f5c880010ef1a8001a03117a005828440000604c76000f))) (_E (_v 2) 0 (_V 8 _hX) (_V 12 (_x2 _hL 330 0x2663f70004f15a8000514403 55 0x8557a00143f5c880010ef1a8001a03117a005828440000604c76000f))))))))))) (_J 30 (_V 11 (_x0 _hO 170 0x15df930000231d4c00076e18e8a85de570438cebff001a08cfb3005)) (_J 30 (_V 5 0x1070105021e0113010f) (_J 30 (_V 11 _hP) (_J 30 (_V 4 0x4260407011e0313) (_J 30 (_Z 30 35) (_J 30 (_V 12 (_x2 _hO 145 0x10011381d31853de0009f136ec5733aab9f095bc472086000000000033c05600489a01f 69 0x19a077)) (_J 30 (_Z 30 36) (_J 30 (_E (_v 14) 1 (_J 21 (_V 11 (_x0 _hO 169 0x2bbf260000463a98000edc31d150bbcae087000000000e76c09e001)) (_V 11 (_x0 _hO 131 0x5db040000b3224c000bb70c745552f39821a225f3000d00a9ab80283cfc34003))) (_E (_s (_a (_m 2 (_v 1)) (_m 5 (_v 10))) (_m 2 (_v 6))) 1 (_E (_v 13) (-2) (_E (_v 6) 2 (_V 6 0x126022a02290107011d0113) (_E (_v 9) 1 (_V 3 0x22b012a010c) (_J 31 (_V 3 0x22b010b011f) (_J 31 (_J 21 (_Z 21 42) (_E (_v 9) 2 (_V 3 0x22c010c011f) (_V 12 (_x0 _hL 56 0xf4a8c000200190003f3f1828aad8d9304345d59e00160b08c700547149dc00e16546c0028457d3001e0f06c8001)))) (_V 10 (_x2 _hQ 108 0x2405d0004db863a2a9a364c10d0c845500481b0264004032cb6000c42c2f 54 0x3f)))))) (_J 21 (_V 11 (_x0 _hO 169 0x1853de0002898978002edc31d150bbcae087000000000e76c09e001)) (_V 12 (_x0 _hO 131 0x32898074eebfcd00000cd9e20015b70c745552f39821a1339c80038cf015801c3cfc34003)))) (_E (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))) (-3) (_E (_v 6) 2 (_V 5 0x128082a052903070513) (_J 21 (_Z 21 42) (_E (_v 9) 1 (_V 3 0x22b012a010c) (_V 12 (_x0 _hL 56 0x5f1b7c00e39bda800147acd80009000000005d59e001600000000007149dc00e16546c00280fe6e001e013500001))))) (_J 21 (_V 11 (_x0 _hO 169 0x1853de0002898978002edc31d150bbcae087000000000e76c09e001)) (_V 11 (_x0 _hO 131 0x614f78000b3224c000a305dd8005800000000fa7c000000a9ab80283cfc34003)))))) (_J 21 (_V 11 (_x0 _hO 169 0x2bbf260000463a98000edc31d150bbcae087000000000e76c09e001)) (_E (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5)) 6 (_V 12 (_x2 _hL 330 0x8a019000545328000514403 68 0x3951ec00f08cfb300185cc9d001f06d75a00340000000001ac147)) (_E (_s (_a (_m 2 (_v 1)) (_m 5 (_v 10))) (_m 2 (_v 6))) 1 (_E (_v 14) 0 (_V 12 (_x0 _hL 71 0x11ee180020e0038002af932c00160000000018b20001a00000000398d33a000a18b09600680000000005ee57)) (_E (_v 13) (-2) (_E (_v 6) 2 (_V 6 0x126022b022a0107011d0113) (_E (_v 9) 1 (_V 3 0x22c012b010c) (_J 31 (_V 3 0x22c010b011f) (_J 31 (_E (_v 9) 2 (_V 3 0x22d010c011f) (_E (_v 10) 2 (_E (_v 11) 0 (_V 13 0x6e1b800ebcb02c003ad0651300ea7775c2890f50440e0c1605803960220e90e4c57f0e0392021fc00e40dc370038e1605800e2c0db67c38a0121) (_E (_v 13) (-5) (_V 13 (_x2 _hO 146 0xe2b5803b064b8600ebbac8618aa7b100721a80bb24f9dbe8b67045000000000702798400047b0e9 54 0xc4d000c01f)) (_V 15 0x4ade680ec1c787a03af5458300eb7775c28901944c0e140ca26039e0f50440e0c95bcd039924e2970e5457f0e03921799cc0e3ce3c3d038d2a2c180e2c0db67c38a0121))) (_J 32 (_V 12 (_x0 _hQ 71 0x2f3014075dbbae1448ca75a00480f8af80166943a71516a6d92c3cd367682082fb9a200080ce2600006a9cd)) (_J 32 (_E (_v 9) 4 (_V 3 0x22f010c0120) (_V 13 (_x0 _hL 56 0xa1b8010c0ab664b9c5f442825c79412a159d422bc4a652f99a0cc6c893062ddf30d989167ee042048125001e0269f0001))) (_V 10 (_x2 _hQ 245 0x1202e80056dc31d155bd956087 112 0x100000000005219)))))) (_V 10 (_x2 _hQ 108 0x2405d000adb863a2a9a364c10d0c845500481b0264004032cb6000c42c2f 54 0x3f)))))) (_V 12 (_x0 _hO 131 0x218472074c141268006118ea60015b70c745552f39821a1339c80038cf015801c3cfc34003)))) (_E (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))) (-3) (_E (_v 14) 0 (_V 7 _hR) (_E (_v 13) (-2) (_J 31 (_E (_v 9) 1 (_V 7 0x126042c022b0107011d0113020c) (_V 3 0x22c010b011f)) (_J 31 (_E (_v 9) 2 (_V 3 0x22c010c011f) (_V 13 (_x0 _hL 56 0xca260a865a3b1a59cd6d79482eb335c12bdc43462a50118258b915f144a026fbab410816546c00280997d001e03d8d4001))) (_V 10 (_x2 _hQ 108 0x2405d0009db863a2a9a364c10d0c845500481b0264004032cb6000c42c2f 54 0x3f)))) (_V 12 (_x0 _hO 131 0x218472074c141268006918ea60013b70c745552f39821a1339c80038cf015801c3cfc34003)))) (_V 12 (_x0 _hL 70 0x4497130000ae4c9000acfc60a2a8d266c10c1b10b8003031e37001d1d5a640060658bcc00d000000000043f7f)))))))))))))))))))))) (_V 3 0x22501240119)) (_J 21 (_V 11 (_xR _hE 38 2 0x786e100dc6ab1f000317dcd100005f734400014f067007c09553000115681f001c093)) (_J 23 (_E (_v 1) 0 (_V 12 (_x2 _hO 327 0x2d4bde874aaefc98001026407 68 0x1f927d0008233ecc0134c857700180000000001346c7)) (_E (_v 3) 0 (_V 5 0x226012501050113010f) (_E (_v 6) 0 (_V 12 (_x2 _hM 264 0xfea4f4001283c1c000ca968c000600000000741d 106 0x7044ef0002c14f16c001716a4f)) (_V 11 (_x2 _hO 312 0x27f1c40004f4b930007 72 0x1c10de8c0011461ae00180000000001161b))))) (_J 23 (_V 11 (_x2 _hL 330 0x79ff70e98a2994000714403 130 0x1e570c002c795c300141bca64003457a44c00d)) (_V 12 (_x2 _hL 330 0x661737000845004800014403 68 0x715c400e000000001d0bd63400c4d0dca0034000000000022777))))))))) 34 ⟨⟨⟨⟨⟨f3.1,⟨f3.2,f4.1⟩⟩,⟨f4.2,⟨f5,f6.1⟩⟩⟩,⟨⟨f6.2,⟨f7,f8⟩⟩,⟨f9,⟨f10,f11.1⟩⟩⟩⟩,⟨⟨⟨f11.2,⟨f12.1,f12.2⟩⟩,⟨f13,⟨f14,f15⟩⟩⟩,⟨⟨f16,⟨f19.1,f19.2⟩⟩,⟨⟨f20,f22⟩,⟨f30,f31⟩⟩⟩⟩⟩,⟨⟨⟨⟨f33.1,⟨f33.2,f35⟩⟩,⟨f36,⟨f45,f48⟩⟩⟩,⟨⟨f104,⟨f108,bad⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)

theorem uBYX {j:ℕ} (lev:j=0) :
 uAC6 ⟨319600,1443200,0,139497,-1440824,1440824,414000⟩ ulU 2 5 j:=by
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
  by_cases ap : (1:ℤ) ≤ a <;> norm_num [ulU,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 ·have v:=uDJN s div info lev
  norm_num [ulU,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=uDJO s div info lev
  norm_num [ulU,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
end ProximityPrize.SubmissionBinaryLower.ufn.J60
end ProofsBetaTapeFirst70

namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
-- BPROWS77 {
def bpRfour0 : Rate:=⟨6509541,3641981,6519689,1414614,5679,38338,22467⟩
theorem bpLfour0k0 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 xC y ρ τ φ:ℤ) (hh:bpHfour0 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 xC y ρ τ φ) :
 0 ≤ 1810168*H+2189832*a+5679*i+22467*m-1414614*x1+2262710*xC-65680*y+5474580*ρ-3999997*τ+6509541:=by
 obtain ⟨_,_,_,⟨_,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,f15,f16,f17,⟨f18,f18_1⟩,f19,f20,_,⟨f24,f24_1⟩,⟨f25,f25_1⟩,⟨f26,f26_1⟩,⟨f27,f27_1⟩,_,_,_,_,_,_,_,_,⟨g2,g2_1⟩,_,_,_,_,_,_,_,⟨g10,g10_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0 ≤ -1810168*H-2189832*a-5679*i-22467*m+1414614*x1-2262710*xC+65680*y-5474580*ρ+3999997*τ-6509542 := by clear * - bad0;omega
 obtain f20|f20|f20|f20:=f20
 ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
  ·linarith only[bad,f10,f13,f14,f15,f19_1,f20,f4_1,f9]
  ·linarith only[f19,f20]
 ·obtain h1|h1:=lt_or_ge t 1
  ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
   ·linarith only[bad,f10,f13,f15,f19,f19_1,f20,f4_1,f5,f9]
   ·obtain h2|h2:=lt_or_ge x3 1
    ·obtain h3|h3:=lt_or_ge x7 (-1)
     ·linarith only[f12_1,f14,f19_1,f20,f27_1,f6,h2,h3]
     ·obtain h4|h4:=lt_or_ge ρ 1
      ·obtain h5|h5:=lt_or_ge x7 0
       ·linarith only[f14,f19_1,f20,f27_1,f6,h4,h5]
       ·linarith only[f13,f19,f27,f6,h1,h4,h5]
      ·obtain h6|h6:=lt_or_ge x2 2
       ·linarith only[bad,f10,f11_1,f13,f15,f18_1,f5,f7,f9,h4,h6]
       ·linarith only[f11,f12_1,f13,f27,f6,h1,h2,h3,h6]
    ·obtain h7|h7:=lt_or_ge x7 (-2)
     ·obtain f17|f17|f17:=f17
      ·linarith only[f13,f14,f17,f19_1,f27_1,f6,f7,h7]
      ·obtain h8|h8:=lt_or_ge x2 5
       ·linarith only[f11_1,f17,h8]
       ·obtain h9|h9:=lt_or_ge x4 3
        ·linarith only[f11,f24_1,h8,h9]
        ·obtain h10|h10:=lt_or_ge x3 2
         ·linarith only[f12_1,f19_1,f20,f24,f6,h1,h10,h9]
         ·obtain h11|h11:=lt_or_ge x5 (-9)
          ·obtain h12|h12:=lt_or_ge ρ 5
           ·linarith only[f14,f19_1,f20,f25_1,f6,h1,h11,h12]
           ·obtain h13|h13:=lt_or_ge x3 3
            ·obtain h14|h14:=lt_or_ge x4 4
             ·linarith only[f19_1,f24_1,f25_1,f7,h11,h12,h14]
             ·linarith only[f12_1,f19_1,f20,f24,f6,h1,h13,h14]
            ·obtain h15|h15:=lt_or_ge x7 (-6)
             ·linarith only[bad,f10,f13,f14,f16,f19_1,f27_1,f5,f6,f9,h1,h15]
             ·linarith only[bad,f10,f12,f13,f16,f18_1,f27,f5,f6,f9,h1,h13,h15]
          ·linarith only[bad,f10,f13,f16,f18_1,f24,f25,f5,f6,f9,h1,h11,h9]
      ·linarith only[bad,f10,f13,f14,f17,f19_1,f27_1,f5,f6,f9,h1,h7]
     ·obtain h16|h16:=lt_or_ge xC 2
      ·obtain h17|h17:=lt_or_ge x2 3
       ·obtain h18|h18:=lt_or_ge x5 (-2)
        ·linarith only[f11_1,f12,f19_1,f25_1,f7,h17,h18,h2]
        ·linarith only[bad,f10,f12,f13,f15,f18_1,f25,f5,f6,f9,h1,h18,h2]
       ·linarith only[f11,f16,h16,h17]
      ·obtain h19|h19:=lt_or_ge τ 6
       ·linarith only[bad,f10,f12,f13,f18_1,f5,f7,f9,h16,h19,h2]
       ·linarith only[bad,f10,f13,f16,f18_1,f27,f5,f6,f9,h1,h19,h7]
  ·obtain h20|h20:=lt_or_ge x6 1
   ·linarith only[f26_1,h1,h20]
   ·obtain h21|h21:=lt_or_ge x9 1
    ·obtain h22|h22:=lt_or_ge ρ 1
     ·linarith only[bad,f10,f14,f15,f18_1,f26,f4_1,f6_1,f9,g2_1,h20,h21,h22]
     ·obtain h23|h23:=lt_or_ge x2 3
      ·linarith only[bad,f10,f11_1,f15,f18_1,f26,f4_1,f5,f6_1,f9,h20,h22,h23]
      ·obtain h24|h24:=lt_or_ge x4 2
       ·linarith only[f11,f24_1,h23,h24]
       ·obtain f17|f17|f17:=f17
        ·linarith only[f17,f24,h24]
        ·linarith only[bad,f10,f14,f16,f17,f18_1,f26,f4_1,f6_1,f9,g2_1,h20,h21]
        ·linarith only[bad,f10,f14,f17,f18_1,f24,f26,f4_1,f6_1,f9,g2_1,h20,h21,h24]
    ·obtain h25|h25:=lt_or_ge x7 0
     ·obtain h26|h26:=lt_or_ge x3 1
      ·obtain h27|h27:=lt_or_ge xC 2
       ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
        ·linarith only[f14,f18,f19,f27_1,g10,h1,h21,h25]
        ·obtain h28|h28:=lt_or_ge x2 3
         ·linarith only[f11_1,f14,f19_1,f26,f27_1,g10,h20,h21,h25,h28]
         ·linarith only[f11,f16,h27,h28]
       ·obtain h29|h29:=lt_or_ge x4 2
        ·linarith only[f14,f18,f24_1,f26,f27_1,g10,h20,h21,h25,h29]
        ·linarith only[bad,f10,f12_1,f14,f16,f18_1,f20,f24,f4_1,f9,h26,h29]
      ·obtain f17|f17|f17:=f17
       ·linarith only[bad,f10,f12,f16,f17,f18_1,f26,f4_1,f6_1,f9,g2,h20,h21,h26]
       ·obtain h30|h30:=lt_or_ge x2 5
        ·linarith only[f11_1,f17,h30]
        ·obtain h31|h31:=lt_or_ge x4 3
         ·linarith only[f11,f24_1,h30,h31]
         ·linarith only[bad,f10,f16,f18_1,f20,f24,f26,f4_1,f6_1,f9,g2,h20,h21,h31]
       ·linarith only[bad,f10,f12,f17,f18_1,f20,f26,f4_1,f6_1,f9,g2,h20,h21,h26]
     ·obtain h32|h32:=lt_or_ge a 5
      ·obtain h33|h33:=lt_or_ge x9 2
       ·obtain h34|h34:=lt_or_ge x2 2
        ·linarith only[bad,f10,f11_1,f15,f18_1,f20,f26,f6_1,f9,g10_1,g2,h20,h21,h34]
        ·linarith only[bad,f10,f11,f14,f16,f18_1,f27,f6_1,f9,g10_1,g2,h25,h33,h34]
       ·obtain h35|h35:=lt_or_ge τ 4
        ·linarith only[bad,f10,f13,f15,f18_1,f20,f9,g2,h32,h33,h35]
        ·linarith only[bad,f10,f16,f18_1,f20,f27,f6_1,f9,g2,h25,h32,h33,h35]
      ·obtain h36|h36:=lt_or_ge t 3
       ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
        ·linarith only[bad,f10,f13,f15,f19,f19_1,f20,f9,g10_1,g2,h32]
        ·linarith only[f13,f19_1,f6,h32,h36]
       ·obtain h37|h37:=lt_or_ge x6 2
        ·linarith only[f26_1,h36,h37]
        ·linarith only[bad,f10,f15,f16,f18_1,f20,f26,f4_1,f6_1,f9,h32,h37]
 ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
  ·linarith only[bad,f10,f13,f14,f15,f19,f19_1,f4_1,f9]
  ·linarith only[bad,f10,f13,f15,f18_1,f19,f20,f4_1,f5,f9]
 ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
  ·linarith only[bad,f10,f13,f14,f15,f19,f19_1,f4_1,f9]
  ·linarith only[bad,f10,f13,f15,f18_1,f19,f20,f4_1,f5,f9]
theorem bpSfour0k0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3 ≤ l∧l ≤ 4) :
 0  ≤  273729*((8*a+20*ρ-8*τ))+1810168*(H)-65680*(y)-1810165*(τ)+2262710*(ucQ76 4 τ)+5679*(i)+22467*(m)-1414614*((a%2))+6509541:=by
 have hL:=bpLfour0k0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFfour0 s dv lev)
 linarith only[hL]
theorem bpLfour0k1 (H a i m t x0 x1 x10 x11 x2 x3 x4 x5 x6 x7 x8 x9 xC y ρ τ φ:ℤ) (hh:bpHfour1 H a i m t x0 x1 x10 x11 x2 x3 x4 x5 x6 x7 x8 x9 xC y ρ τ φ) :
 0 ≤ 1810168*H+2189832*a+5679*i+22467*m-1414614*x1+2262710*xC-65680*y+5474580*ρ-3999997*τ+3641981:=by
 obtain ⟨_,_,_,_,⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,f15,f16,f17,⟨f18,f18_1⟩,f19,f20,f21,f24,f25,⟨f30,f30_1⟩,⟨f31,f31_1⟩,⟨f32,f32_1⟩,⟨f33,f33_1⟩,⟨f34,f34_1⟩,f35,f36,_,⟨_,f111_1⟩,_,_,_,⟨gdv,_⟩,⟨gC,gC_1⟩,_,⟨g2,_⟩,⟨g3,g3_1⟩,_,⟨g5,g5_1⟩,_,⟨g7,_⟩,_,_,_,⟨g11,g11_1⟩,_⟩:=hh
 by_contra! bad0
 have bad : 0 ≤ -1810168*H-2189832*a-5679*i-22467*m+1414614*x1-2262710*xC+65680*y-5474580*ρ+3999997*τ-3641982 := by clear * - bad0;omega
 obtain f20|f20|f20|f20:=f20
 ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
  ·obtain f25|⟨f25,f25_1⟩:=f25
   ·obtain h1|h1:=lt_or_ge x4 0
    ·obtain f21|f21:=f21
     ·linarith only[f20,f21]
     ·obtain h2|h2:=lt_or_ge x9 1
      ·linarith only[f12_1,f13,f18,f20,f25,f34,f6,h1,h2]
      ·obtain h3|h3:=lt_or_ge x2 2
       ·obtain h4|h4:=lt_or_ge x7 1
        ·linarith only[f12_1,f13,f32_1,f34_1,f6,f8,h1,h2,h4]
        ·linarith only[bad,f10,f15,f19_1,f20,f25,f3,f32,f4_1,f6_1,f9,h3,h4]
       ·obtain h5|h5:=lt_or_ge x4 (-1)
        ·obtain h6|h6:=lt_or_ge x7 2
         ·linarith only[f12_1,f13,f18,f21,f32_1,f6,f8,h5,h6]
         ·obtain h7|h7:=lt_or_ge x10 2
          ·linarith only[f12_1,f18,f20,f21,f32,f34,g11_1,h5,h6,h7]
          ·obtain h8|h8:=lt_or_ge x4 (-2)
           ·linarith only[bad,f10,f12_1,f13,f15,f19_1,f20,f21,f4_1,f9,h8]
           ·obtain h9|h9:=lt_or_ge x6 3
            ·linarith only[bad,f10,f15,f18,f20,f21,f31_1,f34_1,f4_1,f6_1,f9,g11,h7,h9]
            ·linarith only[bad,f10,f13,f15,f19_1,f31,f4_1,f8,f9,g5,h8,h9]
        ·obtain h10|h10:=lt_or_ge t 2
         ·linarith only[f13,f18,f6,g3,h10,h3]
         ·linarith only[bad,f10,f15,f19_1,f20,f3_1,f4_1,f6_1,f9,g5,h10,h3,h5]
    ·linarith only[bad,f10,f12,f13,f15,f19_1,f20,f5,f7,f9,h1]
   ·linarith only[f20,f25_1]
  ·linarith only[f19,f20]
 ·obtain h11|h11:=lt_or_ge x4 1
  ·obtain h12|h12:=lt_or_ge x6 (-2)
   ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
    ·linarith only[f14,f18,f19,f31_1,f7,h12]
    ·obtain f25|⟨f25,f25_1⟩:=f25
     ·obtain h13|h13:=lt_or_ge x7 1
      ·linarith only[f12_1,f19_1,f20,f25,f31_1,f32_1,f6,h11,h12,h13]
      ·obtain f24|f24|f24|f24:=f24
       ·linarith only[f12_1,f19_1,f24,f25,f31_1,h11,h12]
       ·obtain h14|h14:=lt_or_ge xC 2
        ·linarith only[f16,f19_1,f20,f24,f31_1,f32,f6_1,h12,h13,h14]
        ·obtain h15|h15:=lt_or_ge τ 6
         ·linarith only[f19_1,f20,f24,f31_1,f32,f6_1,h12,h13,h15]
         ·obtain h16|h16:=lt_or_ge x5 2
          ·linarith only[f30_1,h15,h16]
          ·linarith only[bad,f10,f12_1,f16,f18_1,f20,f24,f30,f4_1,f9,h11,h16]
       ·linarith only[f19_1,f24,f25,f31_1,f7,h12]
       ·obtain h17|h17:=lt_or_ge x3 3
        ·linarith only[f11_1,f12_1,f19_1,f25,f31_1,h11,h12,h17]
        ·obtain h18|h18:=lt_or_ge x5 2
         ·linarith only[f11,f30_1,h17,h18]
         ·linarith only[bad,f10,f12_1,f16,f18_1,f20,f24,f25,f30,f4_1,h11,h18]
     ·obtain h19|h19:=lt_or_ge xC 1
      ·linarith only[f12_1,f14,f16,f19_1,f31_1,h11,h12,h19]
      ·obtain h20|h20:=lt_or_ge τ 5
       ·linarith only[f12_1,f14,f19_1,f31_1,h11,h12,h20]
       ·obtain f24|f24|f24|f24:=f24
        ·linarith only[f12_1,f14,f24,h11,h20]
        ·linarith only[f24,f25,f7]
        ·linarith only[f24,h20]
        ·obtain h21|h21:=lt_or_ge x3 3
         ·linarith only[f11_1,h20,h21]
         ·obtain h22|h22:=lt_or_ge x5 2
          ·linarith only[f11,f30_1,h21,h22]
          ·linarith only[bad,f10,f12_1,f14,f16,f18_1,f24,f25,f30,f4_1,h11,h22]
   ·obtain h23|h23:=lt_or_ge t 1
    ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
     ·obtain h24|h24:=lt_or_ge ρ 0
      ·linarith only[f18,f20,f6,f8,h23,h24]
      ·linarith only[bad,f10,f13,f15,f19,f19_1,f5,f7,f9,h24]
     ·obtain f25|⟨f25,f25_1⟩:=f25
      ·obtain h25|h25:=lt_or_ge x3 2
       ·obtain h26|h26:=lt_or_ge x5 1
        ·linarith only[f19,f30_1,h26]
        ·linarith only[f11_1,f30,h25,h26]
       ·linarith only[f11,f12_1,f13,f31,f6,h11,h12,h23,h25]
      ·linarith only[f19_1,f25,f6,f7,h23]
    ·obtain h27|h27:=lt_or_ge x2 1
     ·obtain f25|⟨f25,f25_1⟩:=f25
      ·obtain h28|h28:=lt_or_ge x7 1
       ·linarith only[f32_1,h23,h28]
       ·obtain h29|h29:=lt_or_ge x10 0
        ·linarith only[f31,f32,f34,g11_1,h12,h28,h29]
        ·obtain h30|h30:=lt_or_ge x8 0
         ·linarith only[f31,f32,f33_1,h12,h28,h30]
         ·linarith only[bad,f10,f15,f18_1,f25,f3,f32,f33,f4_1,f6_1,f9,h27,h28,h30]
      ·obtain h31|h31:=lt_or_ge x10 0
       ·linarith only[f31,f34,g11_1,h12,h23,h31]
       ·obtain h32|h32:=lt_or_ge x8 0
        ·linarith only[f31,f33_1,f34_1,g11,h12,h31,h32]
        ·obtain h33|h33:=lt_or_ge x4 0
         ·linarith only[f12_1,f14,f25_1,g3_1,h27,h33]
         ·obtain h34|h34:=lt_or_ge x10 1
          ·obtain h35|h35:=lt_or_ge x5 1
           ·linarith only[f25_1,f30_1,h35]
           ·linarith only[f12_1,f18_1,f30,f33,f34,g11_1,g3_1,h11,h27,h32,h34,h35]
          ·linarith only[bad,f10,f14,f15,f18_1,f34_1,f4_1,f6_1,f9,g11,g3_1,g5,h27,h33,h34]
     ·obtain h36|h36:=lt_or_ge t 2
      ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
       ·linarith only[bad,f10,f15,f19,f19_1,f20,f3_1,f4_1,f6_1,f9,h23,h27]
       ·obtain h37|h37:=lt_or_ge x7 1
        ·linarith only[f32_1,h23,h37]
        ·linarith only[f32,h36,h37]
      ·obtain h38|h38:=lt_or_ge x10 0
       ·linarith only[f31,f34,g11_1,h12,h36,h38]
       ·obtain h39|h39:=lt_or_ge x8 0
        ·linarith only[f31,f33_1,h12,h36,h39]
        ·obtain h40|h40:=lt_or_ge a 5
         ·obtain h41|h41:=lt_or_ge x2 2
          ·obtain h42|h42:=lt_or_ge x3 2
           ·obtain h43|h43:=lt_or_ge x5 1
            ·linarith only[bad,f10,f15,f18_1,f20,f3_1,f6_1,f9,g3_1,gdv,h27,h36,h43]
            ·linarith only[f11_1,f30,h42,h43]
           ·obtain f24|f24|f24|f24:=f24
            ·linarith only[f24,g3,h27]
            ·linarith only[f11,f12_1,f18_1,f24,f33,f6_1,g3_1,h11,h39,h41,h42]
            ·linarith only[f11,f24,h42]
            ·obtain f36|f36|f36|f36|f36|f36|f36|f36|f36:=f36
             ·linarith only[f12_1,f18_1,f31,f36,g3_1,h11,h12,h41]
             ·linarith only[f11,f36,h42]
             ·linarith only[f36,g3_1,h41]
             ·linarith only[bad,f10,f11,f16,f18_1,f24,f31,f33,f36,f6_1,g2,h12,h27,h39,h42]
             ·linarith only[bad,f10,f11,f16,f18_1,f24,f33,f36,f3_1,f6_1,g3_1,h39,h41,h42]
             ·linarith only[f11,f14,f36,g3_1,h41,h42]
             ·linarith only[bad,f10,f11,f16,f18_1,f24,f31,f36,f3_1,g3_1,h12,h41,h42]
             ·linarith only[bad,f10,f11,f16,f18_1,f24,f33,f36,f3_1,f6_1,g3_1,h39,h41,h42]
             ·linarith only[bad,f11,f16,f18_1,f24,f31,f33,f36,f3_1,f6_1,g3_1,h12,h39,h41,h42]
          ·obtain h44|h44:=lt_or_ge x4 0
           ·linarith only[bad,f10,f14,f15,f18_1,f20,f3_1,f9,g5_1,h40,h41,h44]
           ·obtain h45|h45:=lt_or_ge x10 1
            ·obtain h46|h46:=lt_or_ge τ 4
             ·obtain h47|h47:=lt_or_ge x3 2
              ·linarith only[bad,f10,f111_1,f11_1,f15,f34,f3_1,f4,f9,g11_1,g5,h36,h41,h44,h45,h47]
              ·linarith only[f11,h46,h47]
             ·obtain f24|f24|f24|f24:=f24
              ·linarith only[f24,g3,h41]
              ·obtain h48|h48:=lt_or_ge t 3
               ·linarith only[bad,f10,f13,f15,f18_1,f33,f3_1,f9,h39,h40,h41,h46,h48]
               ·linarith only[f18_1,f24,f6_1,h40,h48]
              ·linarith only[f24,h46]
              ·obtain h49|h49:=lt_or_ge x6 (-1)
               ·linarith only[f31_1,f33,f34,g11_1,h39,h45,h49]
               ·linarith only[bad,f10,f13,f15,f18_1,f24,f3_1,g7,h40,h41,h46,h49]
            ·linarith only[bad,f10,f15,f16,f18_1,f34_1,f3_1,f6_1,f9,g11,g5,h40,h41,h44,h45]
         ·obtain h50|h50:=lt_or_ge t 3
          ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
           ·linarith only[bad,f10,f13,f15,f19,f19_1,f20,f3_1,f9,g3_1,h40]
           ·linarith only[f13,f19_1,f6,h40,h50]
          ·obtain h51|h51:=lt_or_ge x4 0
           ·linarith only[bad,f10,f12_1,f14,f15,f18_1,f20,f4_1,f9,h40,h51]
           ·obtain h52|h52:=lt_or_ge x7 2
            ·linarith only[f32_1,h50,h52]
            ·obtain f24|f24|f24|f24:=f24
             ·linarith only[f24,h40]
             ·obtain h53|h53:=lt_or_ge x3 3
              ·linarith only[bad,f10,f11_1,f15,f18_1,f24,f32,f4_1,f6_1,f9,g5,h51,h52,h53]
              ·linarith only[bad,f10,f11,f16,f18_1,f20,f24,f32,f4_1,f6_1,f9,h52,h53]
             ·linarith only[bad,f10,f15,f18_1,f24,f32,f4_1,f6_1,f9,g5,h40,h51,h52]
             ·obtain h54|h54:=lt_or_ge x3 3
              ·linarith only[bad,f10,f11_1,f15,f18_1,f24,f32,f4_1,f6_1,g5,h40,h51,h52,h54]
              ·linarith only[bad,f10,f11,f16,f18_1,f20,f24,f31,f32,f4_1,f6_1,h12,h52,h54]
  ·obtain h55|h55:=lt_or_ge x6 (-4)
   ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
    ·linarith only[f14,f18,f19,f31_1,f7,h55]
    ·obtain f17|f17|f17:=f17
     ·obtain h56|h56:=lt_or_ge x3 4
      ·linarith only[f11_1,f14,f19_1,f31_1,f7,h55,h56]
      ·linarith only[f11,f17,h56]
     ·obtain h57|h57:=lt_or_ge x3 5
      ·linarith only[f11_1,f17,h57]
      ·obtain h58|h58:=lt_or_ge x5 3
       ·linarith only[f11,f30_1,h57,h58]
       ·obtain h59|h59:=lt_or_ge t 1
        ·obtain f25|⟨f25,f25_1⟩:=f25
         ·obtain h60|h60:=lt_or_ge ρ 5
          ·linarith only[f19_1,f20,f30,f6,h58,h59,h60]
          ·obtain h61|h61:=lt_or_ge x4 3
           ·obtain h62|h62:=lt_or_ge x6 (-10)
            ·linarith only[f12_1,f19_1,f20,f25,f31_1,f6,h59,h61,h62]
            ·obtain h63|h63:=lt_or_ge x3 7
             ·obtain h64|h64:=lt_or_ge x8 (-4)
              ·linarith only[f11_1,f13,f19_1,f33_1,f6,f7,h60,h63,h64]
              ·linarith only[f12_1,f13,f30,f33,f6,h58,h59,h61,h64]
             ·linarith only[f11,f12_1,f13,f31,f6,h59,h61,h62,h63]
           ·obtain h65|h65:=lt_or_ge x11 2
            ·linarith only[bad,f10,f12,f13,f16,f18_1,f5,f7,f9,gC,h61,h65]
            ·obtain h66|h66:=lt_or_ge ρ 8
             ·linarith only[bad,f10,f13,f19_1,f25,f5,f6,f9,gC_1,h59,h65,h66]
             ·linarith only[bad,f10,f13,f16,f19_1,f25,f5,f6,f9,h59,h66]
         ·linarith only[f19_1,f25,f6,f7,h59]
        ·obtain f25|⟨f25,f25_1⟩:=f25
         ·obtain h67|h67:=lt_or_ge x7 1
          ·linarith only[f32_1,h59,h67]
          ·obtain f24|f24|f24|f24:=f24
           ·linarith only[bad,f10,f16,f18_1,f24,f25,f30,f32,f5,f6_1,f9,h58,h67]
           ·obtain h68|h68:=lt_or_ge x8 (-3)
            ·obtain h69|h69:=lt_or_ge x3 7
             ·linarith only[f11_1,f19_1,f20,f24,f32,f33_1,f6_1,h67,h68,h69]
             ·obtain h70|h70:=lt_or_ge x5 4
              ·linarith only[f11,f30_1,h69,h70]
              ·linarith only[bad,f10,f16,f18_1,f20,f24,f30,f32,f4_1,f6_1,f9,h67,h70]
            ·linarith only[bad,f10,f13,f16,f18_1,f20,f30,f33,f4_1,f6_1,f9,h58,h68]
           ·linarith only[f17,f24]
           ·obtain h71|h71:=lt_or_ge x2 1
            ·linarith only[bad,f10,f16,f18_1,f24,f25,f30,f32,f4_1,f6_1,g3_1,h58,h67,h71]
            ·obtain h72|h72:=lt_or_ge x8 (-3)
             ·obtain h73|h73:=lt_or_ge x3 7
              ·linarith only[f11_1,f19_1,f25,f32,f33_1,g3,h67,h71,h72,h73]
              ·obtain h74|h74:=lt_or_ge x5 4
               ·linarith only[f11,f30_1,h73,h74]
               ·linarith only[bad,f10,f16,f18_1,f20,f24,f30,f32,f3_1,f4_1,f6_1,h67,h71,h74]
             ·linarith only[bad,f10,f13,f16,f18_1,f20,f24,f30,f33,f4_1,f6_1,h58,h72]
         ·obtain f35|f35|f35|⟨f35,f35_1⟩:=f35
          ·obtain h75|h75:=lt_or_ge x7 1
           ·linarith only[f32_1,h59,h75]
           ·linarith only[bad,f10,f16,f18_1,f25,f30,f32,f35,f5,f6_1,f9,h58,h75]
          ·linarith only[f17,f35]
          ·linarith only[bad,f10,f14,f16,f18_1,f25,f30,f34_1,f35,f4_1,f6_1,f9,h58]
          ·obtain h76|h76:=lt_or_ge x7 1
           ·linarith only[f32_1,h59,h76]
           ·obtain h77|h77:=lt_or_ge x10 (-1)
            ·linarith only[bad,f10,f14,f16,f18_1,f25,f32,f34,f35_1,f5,f6_1,f9,h76,h77]
            ·linarith only[bad,f10,f14,f16,f18_1,f25,f30,f34_1,f4_1,f6_1,f9,g11,h58,h77]
     ·linarith only[bad,f10,f13,f17,f19_1,f20,f31_1,f4_1,f5,f9,h55]
   ·obtain h78|h78:=lt_or_ge x5 2
    ·obtain h79|h79:=lt_or_ge x6 (-2)
     ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
      ·linarith only[f14,f18,f19,f31_1,f7,h79]
      ·linarith only[f12,f19_1,f30_1,f31_1,f7,h11,h78,h79]
     ·obtain h80|h80:=lt_or_ge t 1
      ·obtain h81|h81:=lt_or_ge τ 4
       ·linarith only[bad,f10,f12,f13,f15,f18_1,f5,f7,f9,h11,h81]
       ·linarith only[bad,f10,f13,f15,f18_1,f31,f5,f6,f9,h79,h80,h81]
      ·obtain h82|h82:=lt_or_ge x7 1
       ·linarith only[f32_1,h80,h82]
       ·linarith only[bad,f10,f12,f15,f18_1,f30_1,f31,f32,f4_1,f6_1,f9,h11,h78,h79,h82]
    ·obtain f17|f17|f17:=f17
     ·linarith only[f17,f30,h78]
     ·linarith only[bad,f10,f12,f13,f16,f17,f18_1,f31,f4_1,f9,h11,h55]
     ·linarith only[bad,f10,f12,f13,f17,f18_1,f30,f31,f4_1,f9,h11,h55,h78]
 ·obtain f25|⟨f25,f25_1⟩:=f25
  ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
   ·obtain h83|h83:=lt_or_ge x4 0
    ·obtain h84|h84:=lt_or_ge x9 1
     ·linarith only[f12_1,f13,f18,f19,f25,f34,f6,h83,h84]
     ·obtain f21|f21:=f21
      ·linarith only[f19,f21]
      ·obtain h85|h85:=lt_or_ge x8 1
       ·linarith only[f33_1,f34_1,h84,h85]
       ·obtain h86|h86:=lt_or_ge x4 (-1)
        ·obtain h87|h87:=lt_or_ge x7 2
         ·linarith only[f12_1,f13,f18,f21,f32_1,f6,f8,h86,h87]
         ·obtain h88|h88:=lt_or_ge x10 2
          ·linarith only[f12_1,f18,f20,f32,f34,f6_1,f8,g11_1,h86,h87,h88]
          ·obtain h89|h89:=lt_or_ge x4 (-2)
           ·linarith only[bad,f10,f12_1,f13,f15,f19,f19_1,f21,f4_1,f9,h89]
           ·obtain h90|h90:=lt_or_ge x6 3
            ·linarith only[f12_1,f18,f20,f31_1,f32,f6_1,f8,h86,h87,h90]
            ·linarith only[bad,f10,f13,f15,f19_1,f31,f4_1,f8,f9,g5,h89,h90]
        ·obtain h91|h91:=lt_or_ge x2 2
         ·linarith only[bad,f10,f15,f19_1,f20,f3,f33,f4_1,f6_1,f8,f9,h85,h91]
         ·obtain h92|h92:=lt_or_ge x1 1
          ·linarith only[bad,f10,f13,f15,f19,f19_1,f33,f6_1,f9,g5,h85,h86,h92]
          ·linarith only[bad,f10,f13,f15,f19,f19_1,f3_1,f9,g5,h86,h91,h92]
    ·linarith only[bad,f10,f12,f13,f15,f19,f19_1,f5,f7,f9,h83]
   ·obtain h93|h93:=lt_or_ge x3 1
    ·linarith only[f11_1,f19,h93]
    ·linarith only[bad,f10,f11,f13,f15,f18_1,f20,f4_1,f5,f9,h93]
  ·linarith only[bad,f10,f15,f18_1,f20,f25,f25_1,f5,f7,f9]
 ·obtain f25|⟨f25,f25_1⟩:=f25
  ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
   ·obtain h94|h94:=lt_or_ge x4 0
    ·obtain h95|h95:=lt_or_ge x8 1
     ·linarith only[f12_1,f13,f18,f19,f25,f33_1,f6,h94,h95]
     ·obtain h96|h96:=lt_or_ge x2 2
      ·linarith only[bad,f10,f15,f19_1,f20,f33,f4_1,f6_1,f8,f9,g3_1,h95,h96]
      ·linarith only[bad,f10,f13,f15,f19_1,f20,f3_1,f4_1,f8,f9,h96]
    ·linarith only[bad,f10,f12,f13,f15,f19,f19_1,f5,f7,f9,h94]
   ·linarith only[bad,f10,f13,f15,f18_1,f19,f20,f4_1,f5,f9]
  ·linarith only[bad,f10,f15,f18_1,f20,f25,f25_1,f5,f7,f9]
theorem bpSfour0k1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3 ≤ l∧l ≤ 4) :
 0  ≤  273729*((8*a+20*ρ-8*τ))+1810168*(H)-65680*(y)-1810165*(τ)+2262710*(ucQ76 4 τ)+5679*(i)+22467*(m)-1414614*((a%2))+3641981:=by
 have hL:=bpLfour0k1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFfour1 s dv lev)
 linarith only[hL]
theorem bpLfour0k2 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 xA xC y ρ τ φ:ℤ) (hh:bpHfour2 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 xA xC y ρ τ φ) :
 0 ≤ 1810168*H+2189832*a+5679*i+22467*m-1414614*x1-38338*xA+2262710*xC-65680*y+5474580*ρ-3999997*τ:=by
 obtain ⟨_,_,_,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,f15,f16,f17,⟨f18,f18_1⟩,f19,f20,f21,f25,f26,⟨f34,f34_1⟩,⟨f35,f35_1⟩,⟨f36,f36_1⟩,⟨f37,f37_1⟩,_,_,f112,_,_,_,_,_,_,⟨g2,g2_1⟩,_,_,_,_,_,_,_,⟨_,g10_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0 ≤ -1810168*H-2189832*a-5679*i-22467*m+1414614*x1+38338*xA-2262710*xC+65680*y-5474580*ρ+3999997*τ-1 := by clear * - bad0;omega
 obtain f20|f20|f20|f20:=f20
 ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
  ·obtain f21|f21:=f21
   ·linarith only[f20,f21]
   ·obtain h1|h1:=lt_or_ge t 1
    ·obtain ⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩:=f25
     ·linarith only[bad,f10,f13,f15,f19_1,f20,f21,f25,f25_1,f5,f9]
     ·linarith only[f13,f18,f25,f6,h1]
    ·obtain h2|h2:=lt_or_ge x6 1
     ·linarith only[f36_1,h1,h2]
     ·obtain h3|h3:=lt_or_ge x9 2
      ·linarith only[bad,f10,f15,f19_1,f20,f21,f26,f36,f4_1,f6_1,f9,g2_1,h2,h3]
      ·obtain h4|h4:=lt_or_ge t 3
       ·linarith only[bad,f10,f13,f15,f18,f20,f21,f26,f6,f9,g2,h3,h4]
       ·linarith only[bad,f10,f13,f15,f19_1,f20,f21,f26,f4_1,f6_1,f9,h4]
  ·linarith only[f19,f20]
 ·obtain h5|h5:=lt_or_ge x6 1
  ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
   ·linarith only[bad,f10,f13,f15,f18,f19,f20,f26,f36_1,f5,f6,f9,h5]
   ·linarith only[f13,f19_1,f36_1,f6,f7,h5]
  ·obtain h6|h6:=lt_or_ge x3 1
   ·obtain h7|h7:=lt_or_ge x7 0
    ·linarith only[f12_1,f14,f18,f20,f37_1,f6,h6,h7]
    ·obtain h8|h8:=lt_or_ge τ 4
     ·obtain h9|h9:=lt_or_ge x2 2
      ·obtain h10|h10:=lt_or_ge x4 1
       ·linarith only[bad,f10,f15,f18_1,f20,f26,f34_1,f36,f4_1,f5,f6_1,f9,h10,h5]
       ·linarith only[f11_1,f34,h10,h9]
      ·linarith only[f11,h8,h9]
     ·obtain h11|h11:=lt_or_ge a 4
      ·obtain h12|h12:=lt_or_ge x5 (-1)
       ·obtain h13|h13:=lt_or_ge ρ 1
        ·linarith only[f14,h11,h13,h8]
        ·linarith only[bad,f10,f16,f18_1,f26,f35_1,f37,f4_1,f6_1,f9,h11,h12,h13,h7]
       ·linarith only[f12_1,f18_1,f35,h11,h12,h6,h8]
      ·obtain h14|h14:=lt_or_ge x9 2
       ·linarith only[g10_1,h11,h14]
       ·obtain h15|h15:=lt_or_ge x6 2
        ·linarith only[f12_1,f13,f36_1,f37,f6,h15,h6,h7,h8]
        ·obtain h16|h16:=lt_or_ge x7 1
         ·obtain h17|h17:=lt_or_ge xC 2
          ·linarith only[bad,f10,f16,f20,f26,f36,f37_1,f4_1,f6_1,f9,g2,h14,h15,h16,h17]
          ·linarith only[bad,f10,f12_1,f18_1,f20,f26,f36,f37,f4_1,f6_1,f9,h15,h17,h6,h7]
         ·obtain h18|h18:=lt_or_ge H 1
          ·linarith only[bad,f10,f16,f18_1,f20,f26,f36,f4_1,f6_1,f9,h15,h18,h8]
          ·linarith only[bad,f10,f16,f18_1,f20,f26,f37,f4_1,f6_1,f9,h16,h18,h8]
   ·obtain h19|h19:=lt_or_ge x4 2
    ·obtain h20|h20:=lt_or_ge x7 0
     ·linarith only[bad,f10,f12,f15,f26,f34_1,f36,f37_1,f4,f5,f6_1,f9,h19,h20,h5,h6]
     ·linarith only[bad,f10,f12,f15,f18_1,f26,f34_1,f36,f37,f4_1,f6_1,f9,h19,h20,h5,h6]
    ·obtain f17|f17|f17:=f17
     ·linarith only[f17,f34,h19]
     ·obtain h21|h21:=lt_or_ge x2 5
      ·linarith only[f11_1,f17,h21]
      ·obtain h22|h22:=lt_or_ge x4 3
       ·linarith only[f11,f34_1,h21,h22]
       ·obtain h23|h23:=lt_or_ge ρ 5
        ·linarith only[bad,f10,f14,f16,f18_1,f20,f26,f34,f4_1,f9,h22,h23]
        ·obtain h24|h24:=lt_or_ge x3 3
         ·obtain h25|h25:=lt_or_ge x7 (-4)
          ·linarith only[f12_1,f14,f18,f20,f37_1,f6,h24,h25]
          ·obtain h26|h26:=lt_or_ge xC 10
           ·linarith only[bad,f10,f16,f18_1,f26,f36,f37,f4_1,f6_1,f9,h23,h25,h26,h5]
           ·linarith only[bad,f10,f12_1,f13,f18_1,f20,f26,f37,f4_1,f6_1,f9,h24,h25,h26]
         ·linarith only[bad,f10,f12,f16,f18_1,f20,f26,f36,f4_1,f5,f6_1,f9,h24,h5]
     ·linarith only[bad,f10,f17,f18_1,f20,f26,f34,f36,f4_1,f5,f6_1,f9,h19,h5]
 ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
  ·obtain f21|f21:=f21
   ·linarith only[f19,f21]
   ·obtain h27|h27:=lt_or_ge t 1
    ·obtain ⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩:=f25
     ·linarith only[bad,f10,f13,f15,f19,f19_1,f21,f25,f25_1,f5,f9]
     ·linarith only[f13,f18,f25,f6,h27]
    ·obtain h28|h28:=lt_or_ge x6 1
     ·linarith only[f36_1,h27,h28]
     ·obtain h29|h29:=lt_or_ge x9 2
      ·linarith only[bad,f10,f15,f19,f19_1,f21,f26,f36,f4_1,f6_1,f9,g2_1,h28,h29]
      ·obtain h30|h30:=lt_or_ge t 3
       ·linarith only[bad,f10,f13,f15,f18,f19,f21,f26,f6,f9,g2,h29,h30]
       ·linarith only[bad,f10,f13,f15,f19,f19_1,f21,f26,f4_1,f6_1,f9,h30]
  ·linarith only[bad,f10,f13,f15,f18_1,f19,f20,f26,f4_1,f5,f9]
 ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
  ·obtain f21|f21:=f21
   ·linarith only[f19,f21]
   ·obtain h31|h31:=lt_or_ge t 1
    ·obtain ⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩:=f25
     ·linarith only[bad,f10,f13,f15,f19,f19_1,f21,f25,f25_1,f5,f9]
     ·linarith only[f13,f18,f25,f6,h31]
    ·obtain h32|h32:=lt_or_ge x6 1
     ·linarith only[f36_1,h31,h32]
     ·linarith only[bad,f10,f112,f13,f15,f19_1,f20,f26,f36,f4_1,f6_1,f9,h32]
  ·linarith only[bad,f10,f13,f15,f18_1,f19,f20,f26,f4_1,f5,f9]
theorem bpSfour0k2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3 ≤ l∧l ≤ 4) :
 0  ≤  273729*((8*a+20*ρ-8*τ))+1810168*(H)-65680*(y)-1810165*(τ)+2262710*(ucQ76 4 τ)+5679*(i)+22467*(m)-1414614*((a%2))-38338*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0:=by
 have hL:=bpLfour0k2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFfour2 s dv lev)
 linarith only[hL]
theorem bpLfour0k3 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ:ℤ) (hh:bpHfour3 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ) :
 0 ≤ 1810168*H+2189832*a+5679*i+22467*m-1414614*x1+2262710*xC-65680*y+5474580*ρ-3999997*τ-6519689:=by
 obtain ⟨⟨hrz,_⟩,_,_,_,_,⟨f6,f6_1⟩,f8,f9,f10,⟨f11,f11_1⟩,f13,f14,f15,f16,f17,⟨f18,f18_1⟩,f19,⟨f21,f21_1⟩,⟨f23,f23_1⟩,⟨f24,f24_1⟩,⟨f25,f25_1⟩,⟨f26,f26_1⟩,_,⟨_,f111_1⟩,_,_,_,_,⟨gC,gC_1⟩,⟨_,g1_1⟩,⟨g2,_⟩,_,_,_,⟨g6,_⟩,_,_,⟨_,g9_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0 ≤ -1810168*H-2189832*a-5679*i-22467*m+1414614*x1-2262710*xC+65680*y-5474580*ρ+3999997*τ+6519688 := by clear * - bad0;omega
 obtain h1|h1:=lt_or_ge x5 1
 ·linarith only[f13,f18,f21,f25_1,f6,h1]
 ·obtain h2|h2:=lt_or_ge x6 0
  ·obtain h3|h3:=lt_or_ge ρ 3
   ·linarith only[f14,f18,f21_1,f25,f26_1,h1,h2,h3]
   ·obtain h4|h4:=lt_or_ge x6 (-1)
    ·obtain f17|f17|f17:=f17
     ·linarith only[f14,f17,f18,f21,f25,f26_1,h1,h4]
     ·obtain h5|h5:=lt_or_ge x2 5
      ·linarith only[f11_1,f17,h5]
      ·obtain h6|h6:=lt_or_ge x3 3
       ·linarith only[f11,f23_1,h5,h6]
       ·obtain h7|h7:=lt_or_ge x4 (-8)
        ·obtain h8|h8:=lt_or_ge ρ 6
         ·linarith only[f14,f18,f21_1,f24_1,h7,h8]
         ·obtain h9|h9:=lt_or_ge x3 4
          ·linarith only[f18,f21,f23_1,f24_1,h7,h8,h9]
          ·obtain h10|h10:=lt_or_ge x7 2
           ·linarith only[f16,f23,gC,h10,h9]
           ·linarith only[bad,f10,f14,f16,f18_1,f21_1,f25,f6_1,f9,g2,g9_1,gC_1,h1,h10]
        ·linarith only[bad,f10,f16,f18_1,f21_1,f23,f24,f25,f6_1,f9,g2,g9_1,h1,h6,h7]
     ·linarith only[bad,f10,f14,f17,f18_1,f21_1,f25,f26_1,f6_1,f9,g2,g9_1,h1,h4]
    ·obtain h11|h11:=lt_or_ge xC 2
     ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
      ·linarith only[f18,f19,f21,f25,f26_1,h1,h2,h3]
      ·linarith only[f16,f19_1,f21,f25,f26_1,h1,h11,h2,h3]
     ·obtain h12|h12:=lt_or_ge τ 6
      ·linarith only[bad,f10,f111_1,f21,f9,g1_1,g2,g6,g9_1,h1,h11,h12,h2,h3,hrz]
      ·obtain h13|h13:=lt_or_ge x3 2
       ·linarith only[f23_1,h12,h13]
       ·linarith only[bad,f10,f14,f16,f18_1,f21_1,f23,f26,f6_1,f9,g2,g9_1,h13,h4]
  ·obtain h14|h14:=lt_or_ge ρ 2
   ·obtain h15|h15:=lt_or_ge x6 1
    ·linarith only[f14,f18,f21_1,f25,f26_1,h1,h14,h15]
    ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
     ·linarith only[bad,f10,f14,f15,f19_1,f21_1,f26,f6_1,f8,f9,g2,g9_1,h15]
     ·linarith only[bad,f10,f14,f15,f18_1,f19,f21_1,f26,f6_1,f9,g2,g9_1,h15]
   ·obtain h16|h16:=lt_or_ge x2 2
    ·linarith only[bad,f10,f11_1,f15,f18_1,f21,f25,f6_1,f9,g2,g9_1,h1,h14,h16]
    ·linarith only[bad,f10,f11,f16,f18_1,f21_1,f26,f6_1,f9,g2,g9_1,h14,h16,h2]
theorem bpSfour0k3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3 ≤ l∧l ≤ 4) :
 0  ≤  273729*((8*a+20*ρ-8*τ))+1810168*(H)-65680*(y)-1810165*(τ)+2262710*(ucQ76 4 τ)+5679*(i)+22467*(m)-1414614*((a%2))-6519689:=by
 have hL:=bpLfour0k3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFfour3 s dv lev)
 linarith only[hL]
theorem bpLfour0k4 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 xC y ρ τ φ:ℤ) (hh:bpHfour4 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 xC y ρ τ φ) :
 0 ≤ 1810168*H+2189832*a+5679*i+22467*m-1414614*x1+2262710*xC-65680*y+5474580*ρ-3999997*τ:=by
 obtain ⟨_,_,_,_,⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,f15,f16,f17,⟨f18,f18_1⟩,f19,_,_,f30,⟨f32,f32_1⟩,⟨f33,f33_1⟩,⟨f34,f34_1⟩,⟨f35,f35_1⟩,_,⟨f111,_⟩,_,_,_,⟨gdv,_⟩,⟨gC,gC_1⟩,_,⟨g2,_⟩,⟨g3,g3_1⟩,_,_,_,_,_,_,⟨g10,_⟩⟩:=hh
 by_contra! bad0
 have bad : 0 ≤ -1810168*H-2189832*a-5679*i-22467*m+1414614*x1-2262710*xC+65680*y-5474580*ρ+3999997*τ-1 := by clear * - bad0;omega
 obtain f30|f30|f30:=f30
 ·obtain h1|h1:=lt_or_ge t 1
  ·obtain h2|h2:=lt_or_ge x8 (-1)
   ·obtain h3|h3:=lt_or_ge x3 3
    ·linarith only[f11_1,f13,f14,f18,f35_1,f6,f7,h2,h3]
    ·obtain h4|h4:=lt_or_ge x5 2
     ·linarith only[f11,f32_1,h3,h4]
     ·obtain f17|f17|f17:=f17
      ·linarith only[f17,f32,h4]
      ·obtain h5|h5:=lt_or_ge x3 5
       ·linarith only[f11_1,f17,h5]
       ·obtain h6|h6:=lt_or_ge x5 3
        ·linarith only[f11,f32_1,h5,h6]
        ·obtain h7|h7:=lt_or_ge x4 3
         ·obtain h8|h8:=lt_or_ge x6 (-9)
          ·obtain h9|h9:=lt_or_ge xC 9
           ·linarith only[f14,f16,f18,f33_1,f7,h8,h9]
           ·obtain h10|h10:=lt_or_ge τ 13
            ·linarith only[f14,f18,f33_1,f7,h10,h8]
            ·linarith only[f12_1,f18,f30,f6,h1,h10,h7]
          ·linarith only[f12_1,f13,f32,f33,f6,h1,h6,h7,h8]
         ·obtain h11|h11:=lt_or_ge x3 8
          ·obtain h12|h12:=lt_or_ge x5 4
           ·linarith only[bad,f10,f12,f13,f16,f5,f6,f7,f9,gdv,h1,h12,h7]
           ·linarith only[f11_1,f32,h11,h12]
          ·obtain h13|h13:=lt_or_ge x9 2
           ·linarith only[f11,f16,gC,h11,h13]
           ·linarith only[bad,f10,f13,f14,f16,f18,f5,f6,f9,gC_1,h1,h13]
      ·linarith only[bad,f10,f13,f14,f17,f18,f32,f5,f6,f9,h1,h4]
   ·obtain h14|h14:=lt_or_ge x4 1
    ·obtain h15|h15:=lt_or_ge τ 3
     ·obtain h16|h16:=lt_or_ge x5 1
      ·linarith only[bad,f10,f13,f15,f18,f30,f5,f6,f9,gdv,h1,h16]
      ·linarith only[f32,h15,h16]
     ·linarith only[f12_1,f13,f35,f6,h1,h14,h15,h2]
    ·obtain h17|h17:=lt_or_ge x3 2
     ·linarith only[bad,f10,f11_1,f12,f13,f15,f5,f6,f7,f9,h1,h14,h17]
     ·linarith only[bad,f10,f11,f13,f16,f35,f5,f6,f7,f9,h1,h17,h2]
  ·obtain h18|h18:=lt_or_ge x7 1
   ·linarith only[f34_1,h1,h18]
   ·obtain f19|f19:=f19
    ·linarith only[bad,f10,f14,f15,f19,f30,f34,f4_1,f5,f6_1,f9,h18]
    ·obtain h19|h19:=lt_or_ge x2 1
     ·obtain h20|h20:=lt_or_ge x4 1
      ·obtain h21|h21:=lt_or_ge x6 (-2)
       ·linarith only[f12_1,f14,f18,f33_1,g3_1,h19,h20,h21]
       ·obtain h22|h22:=lt_or_ge x8 0
        ·linarith only[f33,f34,f35_1,h18,h21,h22]
        ·linarith only[bad,f10,f14,f15,f19,f3,f34,f35,f4_1,f6_1,f9,h18,h19,h22]
      ·obtain h23|h23:=lt_or_ge x5 2
       ·linarith only[bad,f10,f12,f15,f19,f32_1,f34,f4_1,f5,f6_1,f9,h18,h20,h23]
       ·obtain f17|f17|f17:=f17
        ·linarith only[f17,f32,h23]
        ·obtain h24|h24:=lt_or_ge x3 5
         ·linarith only[f11_1,f17,h24]
         ·obtain h25|h25:=lt_or_ge x5 3
          ·linarith only[f11,f32_1,h24,h25]
          ·linarith only[bad,f10,f14,f16,f19,f32,f34,f4_1,f6_1,f9,g3_1,h18,h19,h25]
        ·linarith only[bad,f10,f14,f17,f19,f32,f34,f4_1,f6_1,f9,g3_1,h18,h19,h23]
     ·obtain h26|h26:=lt_or_ge x8 0
      ·obtain h27|h27:=lt_or_ge x3 3
       ·linarith only[f11_1,f14,f18,f34,f35_1,g3,h18,h19,h26,h27]
       ·obtain h28|h28:=lt_or_ge x5 2
        ·linarith only[f11,f32_1,h27,h28]
        ·obtain f17|f17|f17:=f17
         ·linarith only[f17,f32,h28]
         ·obtain h29|h29:=lt_or_ge x3 5
          ·linarith only[f11_1,f17,h29]
          ·obtain h30|h30:=lt_or_ge x5 3
           ·linarith only[f11,f32_1,h29,h30]
           ·obtain h31|h31:=lt_or_ge x6 (-8)
            ·obtain h32|h32:=lt_or_ge xC 9
             ·linarith only[bad,f10,f16,f18,f30,f33_1,f3_1,f4,f9,h19,h31,h32]
             ·obtain h33|h33:=lt_or_ge x3 7
              ·linarith only[bad,f10,f11_1,f18,f30,f33_1,f3_1,f4,f9,h19,h31,h32,h33]
              ·obtain h34|h34:=lt_or_ge x5 4
               ·linarith only[f11,f32_1,h33,h34]
               ·linarith only[bad,f10,f16,f18,f30,f32,f34,f3_1,f4_1,f6_1,f9,h18,h19,h34]
            ·obtain h35|h35:=lt_or_ge x8 (-3)
             ·linarith only[f33,f34,f35_1,h18,h31,h35]
             ·linarith only[bad,f10,f13,f16,f19,f30,f32,f35,f4_1,f6_1,f9,h30,h35]
         ·linarith only[bad,f10,f17,f18,f30,f32,f34,f3_1,f4_1,f6_1,f9,h18,h19,h28]
      ·obtain h36|h36:=lt_or_ge t 3
       ·obtain h37|h37:=lt_or_ge x2 2
        ·obtain h38|h38:=lt_or_ge τ 3
         ·obtain h39|h39:=lt_or_ge x5 1
          ·linarith only[bad,f10,f15,f18,f30,f34,f3_1,f6_1,f9,g3_1,gdv,h18,h19,h39]
          ·linarith only[f32,h38,h39]
         ·linarith only[bad,f10,f15,f19,f35,f3_1,f6_1,f9,g3_1,h26,h36,h37,h38]
        ·obtain h40|h40:=lt_or_ge ρ 1
         ·linarith only[bad,f10,f111,f13,f15,f18,f30,f9,g2,h36,h37,h40]
         ·linarith only[bad,f10,f111,f13,f15,f19,f35,f9,g2,h26,h36,h37,h40]
       ·obtain h41|h41:=lt_or_ge x6 (-1)
        ·obtain h42|h42:=lt_or_ge x2 2
         ·linarith only[bad,f10,f14,f15,f19,f33_1,f35,f3_1,f6_1,f9,g3_1,h26,h41,h42]
         ·obtain h43|h43:=lt_or_ge xC 1
          ·linarith only[bad,f10,f16,f18,f30,f33_1,f3_1,f4,f9,h41,h42,h43]
          ·obtain h44|h44:=lt_or_ge x3 3
           ·linarith only[bad,f10,f11_1,f18,f30,f33_1,f3_1,f4,f9,h41,h42,h43,h44]
           ·linarith only[bad,f10,f11,f16,f19,f30,f33_1,f35,f4_1,f6_1,f9,h26,h41,h44]
        ·obtain h45|h45:=lt_or_ge x7 2
         ·linarith only[f34_1,h36,h45]
         ·obtain h46|h46:=lt_or_ge x2 3
          ·linarith only[bad,f10,f15,f19,f30,f33,f34,f4_1,f6_1,f9,g3_1,h41,h45,h46]
          ·obtain h47|h47:=lt_or_ge x6 0
           ·linarith only[bad,f10,f16,f18,f30,f33_1,f34,f3_1,f4_1,f6_1,f9,h45,h46,h47]
           ·linarith only[bad,f10,f13,f15,f19,f30,f33,f34,f4_1,f6_1,f9,h45,h47]
 ·obtain f19|f19:=f19
  ·obtain h48|h48:=lt_or_ge x7 1
   ·linarith only[bad,f10,f111,f13,f14,f15,f18,f19,f34_1,f5,f9,h48]
   ·obtain h49|h49:=lt_or_ge x4 0
    ·obtain h50|h50:=lt_or_ge x6 2
     ·linarith only[f12_1,f18,f30,f33_1,f34,f6_1,f8,h48,h49,h50]
     ·obtain h51|h51:=lt_or_ge x7 2
      ·linarith only[f12_1,f13,f33,f34_1,f6,f8,h49,h50,h51]
      ·obtain h52|h52:=lt_or_ge ρ (-2)
       ·obtain h53|h53:=lt_or_ge x4 (-1)
        ·obtain h54|h54:=lt_or_ge x2 4
         ·linarith only[f13,f18_1,f30,f8,g3_1,h52,h54]
         ·linarith only[bad,f10,f13,f15,f18_1,f30,f3_1,f4_1,f8,f9,h54]
        ·linarith only[f12,h52,h53]
       ·linarith only[bad,f10,f15,f18_1,f19,f30,f34,f4_1,f6_1,f9,h51,h52]
    ·linarith only[bad,f10,f12,f15,f18_1,f19,f34,f4_1,f5,f6_1,f9,h48,h49]
  ·obtain h55|h55:=lt_or_ge t 1
   ·linarith only[bad,f10,f13,f14,f15,f18,f30,f5,f6,f9,h55]
   ·obtain h56|h56:=lt_or_ge x2 1
    ·linarith only[bad,f10,f15,f19,f30,f4_1,f6_1,f8,f9,g3_1,h55,h56]
    ·obtain h57|h57:=lt_or_ge t 2
     ·linarith only[bad,f10,f13,f15,f18,f30,f3_1,f6,f9,g10,gC,h56,h57]
     ·obtain h58|h58:=lt_or_ge x2 2
      ·linarith only[bad,f10,f15,f19,f30,f3_1,f6_1,f9,g10,g3_1,gC,h57,h58]
      ·obtain h59|h59:=lt_or_ge t 3
       ·linarith only[bad,f10,f111,f13,f15,f18,f30,f3_1,f9,g10,gC,h58,h59]
       ·linarith only[bad,f10,f13,f15,f19,f30,f4_1,f6_1,f8,f9,h59]
 ·obtain f19|f19:=f19
  ·obtain h60|h60:=lt_or_ge x7 1
   ·linarith only[bad,f10,f111,f13,f14,f15,f18,f19,f34_1,f5,f9,h60]
   ·obtain h61|h61:=lt_or_ge x4 0
    ·obtain h62|h62:=lt_or_ge x6 2
     ·linarith only[f12_1,f30,f33_1,f8,h61,h62]
     ·linarith only[bad,f10,f13,f15,f18_1,f30,f33,f4_1,f8,f9,h62]
    ·linarith only[bad,f10,f12,f15,f18_1,f19,f34,f4_1,f5,f6_1,f9,h60,h61]
  ·obtain h63|h63:=lt_or_ge t 1
   ·linarith only[bad,f10,f13,f14,f15,f30,f5,f6,f9,g10,gC,h63]
   ·linarith only[bad,f10,f13,f15,f19,f30,f4_1,f6_1,f9,g10,gC,h63]
theorem bpSfour0k4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3 ≤ l∧l ≤ 4) :
 0  ≤  273729*((8*a+20*ρ-8*τ))+1810168*(H)-65680*(y)-1810165*(τ)+2262710*(ucQ76 4 τ)+5679*(i)+22467*(m)-1414614*((a%2))+0:=by
 have hL:=bpLfour0k4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFfour4 s dv lev)
 linarith only[hL]
theorem bpCfour0 {h:ℤ} {l:ℕ} (level:h=4) (jl:3≤l∧l≤4):
 uik76 ⟨273729,1810168,0,-65680,-1810165,2262710,0⟩ bpRfour0 h l:=by
 subst h
 intro k a H ρ τ y t φ i m s dv
 have cap:=s.kind
 interval_cases k
 ·have v:=bpSfour0k0 s dv jl
  norm_num [bpRfour0,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=bpSfour0k1 s dv jl
  norm_num [bpRfour0,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=bpSfour0k2 s dv jl
  by_cases ap : (1:ℤ) ≤ a <;> norm_num [bpRfour0,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 ·have v:=bpSfour0k3 s dv jl
  norm_num [bpRfour0,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=bpSfour0k4 s dv jl
  norm_num [bpRfour0,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
theorem bpEfour0 {W A R H Y₀ S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Y₀ S U C B) (uc:4*U≤W+n0+n1) (sc:S≤2097152+8*U)
 (paid:bpRfour0.total
  ((⟨273729,1810168,0,-65680,-1810165,2262710,0⟩:Mix).eval
   (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m):
  boostedPaid76 bpRfour0
   3999996 0 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold boostedPaid76
 simp only[bpRfour0,Rate.total, Mix.eval] at paid ⊢
 norm_num
 rcases ha with ha|ha <;> linarith only[hm,hu,hy,he,hc,hn,hb,ha,paid,uc,sc]
def bpRfour1 : Rate:=⟨6775088,3406567,6278625,1665095,107903,38338,426875⟩
theorem bpLfour1k0 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 xC y ρ τ φ:ℤ) (hh:bpHfour0 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 xC y ρ τ φ) :
 0 ≤ 1780040*H+2219960*a+107903*i+426875*m-1665095*x1+2225044*xC-56263*y+5549900*ρ-3999992*τ+6775088:=by
 obtain ⟨_,_,_,⟨_,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,f15,f16,f17,⟨f18,f18_1⟩,f19,f20,_,⟨f24,f24_1⟩,⟨f25,f25_1⟩,⟨f26,f26_1⟩,⟨f27,f27_1⟩,_,_,_,_,_,_,_,_,⟨g2,g2_1⟩,_,_,_,_,_,_,_,⟨g10,g10_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0 ≤ -1780040*H-2219960*a-107903*i-426875*m+1665095*x1-2225044*xC+56263*y-5549900*ρ+3999992*τ-6775089 := by clear * - bad0;omega
 obtain f20|f20|f20|f20:=f20
 ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
  ·linarith only[bad,f10,f13,f14,f15,f19_1,f20,f4_1,f9]
  ·linarith only[f19,f20]
 ·obtain h1|h1:=lt_or_ge t 1
  ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
   ·linarith only[bad,f10,f13,f15,f19,f19_1,f20,f4_1,f5,f9]
   ·obtain h2|h2:=lt_or_ge x3 1
    ·obtain h3|h3:=lt_or_ge x7 (-1)
     ·linarith only[f12_1,f14,f19_1,f20,f27_1,f6,h2,h3]
     ·obtain h4|h4:=lt_or_ge ρ 1
      ·obtain h5|h5:=lt_or_ge x7 0
       ·linarith only[f14,f19_1,f20,f27_1,f6,h4,h5]
       ·linarith only[f13,f19,f27,f6,h1,h4,h5]
      ·obtain h6|h6:=lt_or_ge x2 2
       ·linarith only[bad,f10,f11_1,f13,f15,f18_1,f5,f7,f9,h4,h6]
       ·linarith only[f11,f12_1,f13,f27,f6,h1,h2,h3,h6]
    ·obtain h7|h7:=lt_or_ge x7 (-2)
     ·obtain f17|f17|f17:=f17
      ·linarith only[f13,f14,f17,f19_1,f27_1,f6,f7,h7]
      ·obtain h8|h8:=lt_or_ge x2 5
       ·linarith only[f11_1,f17,h8]
       ·obtain h9|h9:=lt_or_ge x4 3
        ·linarith only[f11,f24_1,h8,h9]
        ·obtain h10|h10:=lt_or_ge x3 2
         ·linarith only[f12_1,f19_1,f20,f24,f6,h1,h10,h9]
         ·obtain h11|h11:=lt_or_ge x5 (-9)
          ·obtain h12|h12:=lt_or_ge ρ 5
           ·linarith only[f14,f19_1,f20,f25_1,f6,h1,h11,h12]
           ·obtain h13|h13:=lt_or_ge x3 3
            ·obtain h14|h14:=lt_or_ge x4 4
             ·linarith only[f19_1,f24_1,f25_1,f7,h11,h12,h14]
             ·linarith only[f12_1,f19_1,f20,f24,f6,h1,h13,h14]
            ·linarith only[bad,f10,f12,f13,f14,f16,f19_1,f5,f6,f9,h1,h13]
          ·linarith only[bad,f10,f13,f16,f18_1,f24,f25,f5,f6,f9,h1,h11,h9]
      ·linarith only[bad,f10,f13,f14,f17,f19_1,f27_1,f5,f6,f9,h1,h7]
     ·obtain h15|h15:=lt_or_ge xC 2
      ·obtain h16|h16:=lt_or_ge x2 3
       ·linarith only[bad,f10,f11_1,f12,f13,f15,f18_1,f5,f7,f9,h16,h2]
       ·linarith only[f11,f16,h15,h16]
      ·obtain h17|h17:=lt_or_ge τ 6
       ·linarith only[bad,f10,f12,f13,f18_1,f5,f7,f9,h15,h17,h2]
       ·linarith only[bad,f10,f13,f16,f18_1,f27,f5,f6,f9,h1,h17,h7]
  ·obtain h18|h18:=lt_or_ge x6 1
   ·linarith only[f26_1,h1,h18]
   ·obtain h19|h19:=lt_or_ge x9 1
    ·obtain h20|h20:=lt_or_ge ρ 1
     ·linarith only[bad,f10,f14,f15,f18_1,f26,f4_1,f6_1,f9,g2_1,h18,h19,h20]
     ·obtain h21|h21:=lt_or_ge x2 3
      ·linarith only[bad,f10,f11_1,f15,f18_1,f26,f4_1,f5,f6_1,f9,h18,h20,h21]
      ·obtain h22|h22:=lt_or_ge x4 2
       ·linarith only[f11,f24_1,h21,h22]
       ·obtain f17|f17|f17:=f17
        ·linarith only[f17,f24,h22]
        ·linarith only[bad,f10,f14,f16,f17,f18_1,f26,f4_1,f6_1,f9,g2_1,h18,h19]
        ·linarith only[bad,f10,f14,f17,f18_1,f24,f26,f4_1,f6_1,f9,g2_1,h18,h19,h22]
    ·obtain h23|h23:=lt_or_ge x7 0
     ·obtain h24|h24:=lt_or_ge x3 1
      ·obtain h25|h25:=lt_or_ge xC 2
       ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
        ·linarith only[f14,f18,f19,f27_1,g10,h1,h19,h23]
        ·obtain h26|h26:=lt_or_ge x2 3
         ·linarith only[f11_1,f14,f19_1,f26,f27_1,g10,h18,h19,h23,h26]
         ·linarith only[f11,f16,h25,h26]
       ·obtain h27|h27:=lt_or_ge x4 2
        ·linarith only[f14,f18,f24_1,f26,f27_1,g10,h18,h19,h23,h27]
        ·linarith only[bad,f10,f12_1,f14,f16,f18_1,f20,f24,f4_1,f9,h24,h27]
      ·obtain f17|f17|f17:=f17
       ·linarith only[bad,f10,f12,f16,f17,f18_1,f26,f4_1,f6_1,f9,g2,h18,h19,h24]
       ·obtain h28|h28:=lt_or_ge x2 5
        ·linarith only[f11_1,f17,h28]
        ·obtain h29|h29:=lt_or_ge x4 3
         ·linarith only[f11,f24_1,h28,h29]
         ·linarith only[bad,f10,f16,f18_1,f20,f24,f26,f4_1,f6_1,f9,g2,h18,h19,h29]
       ·linarith only[bad,f10,f12,f17,f18_1,f20,f26,f4_1,f6_1,f9,g2,h18,h19,h24]
     ·obtain h30|h30:=lt_or_ge a 5
      ·obtain h31|h31:=lt_or_ge x9 2
       ·obtain h32|h32:=lt_or_ge x2 2
        ·linarith only[bad,f10,f11_1,f15,f18_1,f20,f26,f6_1,f9,g10_1,g2,h18,h19,h32]
        ·linarith only[bad,f10,f11,f14,f16,f18_1,f27,f6_1,f9,g10_1,g2,h23,h31,h32]
       ·obtain h33|h33:=lt_or_ge τ 4
        ·linarith only[bad,f10,f13,f15,f18_1,f20,f9,g2,h30,h31,h33]
        ·linarith only[bad,f10,f16,f18_1,f20,f27,f6_1,f9,g2,h23,h30,h31,h33]
      ·obtain h34|h34:=lt_or_ge t 3
       ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
        ·linarith only[bad,f10,f13,f15,f19,f19_1,f20,f9,g10_1,g2,h30]
        ·linarith only[f13,f19_1,f6,h30,h34]
       ·obtain h35|h35:=lt_or_ge x6 2
        ·linarith only[f26_1,h34,h35]
        ·linarith only[bad,f10,f15,f16,f18_1,f20,f26,f4_1,f6_1,f9,h30,h35]
 ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
  ·linarith only[bad,f10,f13,f14,f15,f19,f19_1,f4_1,f9]
  ·linarith only[bad,f10,f13,f15,f18_1,f19,f20,f4_1,f5,f9]
 ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
  ·linarith only[bad,f10,f13,f14,f15,f19,f19_1,f4_1,f9]
  ·linarith only[bad,f10,f13,f15,f18_1,f19,f20,f4_1,f5,f9]
theorem bpSfour1k0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3 ≤ l∧l ≤ 4) :
 0  ≤  277495*((8*a+20*ρ-8*τ))+1780040*(H)-56263*(y)-1780032*(τ)+2225044*(ucQ76 4 τ)+107903*(i)+426875*(m)-1665095*((a%2))+6775088:=by
 have hL:=bpLfour1k0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFfour0 s dv lev)
 linarith only[hL]
theorem bpLfour1k1 (H a i m t x0 x1 x10 x11 x2 x3 x4 x5 x6 x7 x8 x9 xC y ρ τ φ:ℤ) (hh:bpHfour1 H a i m t x0 x1 x10 x11 x2 x3 x4 x5 x6 x7 x8 x9 xC y ρ τ φ) :
 0 ≤ 1780040*H+2219960*a+107903*i+426875*m-1665095*x1+2225044*xC-56263*y+5549900*ρ-3999992*τ+3406567:=by
 obtain ⟨_,_,_,_,⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,f15,f16,f17,⟨f18,f18_1⟩,f19,f20,f21,f24,f25,⟨f30,f30_1⟩,⟨f31,f31_1⟩,⟨f32,f32_1⟩,⟨f33,f33_1⟩,⟨f34,f34_1⟩,f35,f36,_,⟨_,f111_1⟩,_,_,_,⟨gdv,_⟩,⟨gC,gC_1⟩,_,⟨g2,_⟩,⟨g3,g3_1⟩,_,⟨g5,g5_1⟩,_,⟨g7,_⟩,_,_,_,⟨g11,g11_1⟩,_⟩:=hh
 by_contra! bad0
 have bad : 0 ≤ -1780040*H-2219960*a-107903*i-426875*m+1665095*x1-2225044*xC+56263*y-5549900*ρ+3999992*τ-3406568 := by clear * - bad0;omega
 obtain f20|f20|f20|f20:=f20
 ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
  ·obtain f25|⟨f25,f25_1⟩:=f25
   ·obtain h1|h1:=lt_or_ge x4 0
    ·obtain f21|f21:=f21
     ·linarith only[f20,f21]
     ·obtain h2|h2:=lt_or_ge x9 1
      ·linarith only[f12_1,f13,f18,f20,f25,f34,f6,h1,h2]
      ·obtain h3|h3:=lt_or_ge x2 2
       ·obtain h4|h4:=lt_or_ge x7 1
        ·linarith only[f12_1,f13,f32_1,f34_1,f6,f8,h1,h2,h4]
        ·linarith only[bad,f10,f15,f19_1,f20,f25,f3,f32,f4_1,f6_1,f9,h3,h4]
       ·obtain h5|h5:=lt_or_ge x4 (-1)
        ·obtain h6|h6:=lt_or_ge x7 2
         ·linarith only[f12_1,f13,f18,f21,f32_1,f6,f8,h5,h6]
         ·obtain h7|h7:=lt_or_ge x10 2
          ·linarith only[f12_1,f18,f20,f21,f32,f34,g11_1,h5,h6,h7]
          ·obtain h8|h8:=lt_or_ge x4 (-2)
           ·linarith only[bad,f10,f12_1,f13,f15,f19_1,f20,f21,f4_1,f9,h8]
           ·obtain h9|h9:=lt_or_ge x6 3
            ·linarith only[bad,f10,f15,f18,f20,f21,f31_1,f34_1,f4_1,f6_1,f9,g11,h7,h9]
            ·obtain h10|h10:=lt_or_ge x2 5
             ·linarith only[bad,f10,f15,f19_1,f32,f4_1,f6_1,f8,f9,g3_1,g7,h10,h6,h9]
             ·linarith only[bad,f10,f13,f15,f19_1,f20,f3_1,f4,f9,g5,h10,h8]
        ·obtain h11|h11:=lt_or_ge t 2
         ·linarith only[f13,f18,f6,g3,h11,h3]
         ·obtain h12|h12:=lt_or_ge x6 2
          ·linarith only[f18,f20,f25,f31_1,g3,h12,h3]
          ·linarith only[bad,f10,f13,f15,f19_1,f31,f4_1,f8,f9,g5,h12,h5]
    ·linarith only[bad,f10,f12,f13,f15,f19_1,f20,f5,f7,f9,h1]
   ·linarith only[f20,f25_1]
  ·linarith only[f19,f20]
 ·obtain h13|h13:=lt_or_ge x4 1
  ·obtain h14|h14:=lt_or_ge x6 (-2)
   ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
    ·linarith only[f14,f18,f19,f31_1,f7,h14]
    ·obtain f25|⟨f25,f25_1⟩:=f25
     ·obtain h15|h15:=lt_or_ge x7 1
      ·linarith only[f12_1,f19_1,f20,f25,f31_1,f32_1,f6,h13,h14,h15]
      ·obtain f24|f24|f24|f24:=f24
       ·linarith only[f12_1,f19_1,f24,f25,f31_1,h13,h14]
       ·obtain h16|h16:=lt_or_ge xC 2
        ·linarith only[f16,f19_1,f20,f24,f31_1,f32,f6_1,h14,h15,h16]
        ·obtain h17|h17:=lt_or_ge τ 6
         ·linarith only[f19_1,f20,f24,f31_1,f32,f6_1,h14,h15,h17]
         ·obtain h18|h18:=lt_or_ge x5 2
          ·linarith only[f30_1,h17,h18]
          ·linarith only[bad,f10,f12_1,f16,f18_1,f20,f24,f30,f4_1,f9,h13,h18]
       ·linarith only[f19_1,f24,f25,f31_1,f7,h14]
       ·obtain h19|h19:=lt_or_ge x3 3
        ·linarith only[f11_1,f12_1,f19_1,f25,f31_1,h13,h14,h19]
        ·obtain h20|h20:=lt_or_ge x5 2
         ·linarith only[f11,f30_1,h19,h20]
         ·linarith only[bad,f10,f12_1,f16,f18_1,f20,f24,f25,f30,f4_1,h13,h20]
     ·obtain h21|h21:=lt_or_ge xC 1
      ·linarith only[f12_1,f14,f16,f19_1,f31_1,h13,h14,h21]
      ·obtain h22|h22:=lt_or_ge τ 5
       ·linarith only[f12_1,f14,f19_1,f31_1,h13,h14,h22]
       ·obtain f24|f24|f24|f24:=f24
        ·linarith only[f12_1,f14,f24,h13,h22]
        ·linarith only[f24,f25,f7]
        ·linarith only[f24,h22]
        ·obtain h23|h23:=lt_or_ge x3 3
         ·linarith only[f11_1,h22,h23]
         ·obtain h24|h24:=lt_or_ge x5 2
          ·linarith only[f11,f30_1,h23,h24]
          ·linarith only[bad,f10,f12_1,f14,f16,f18_1,f24,f25,f30,f4_1,h13,h24]
   ·obtain h25|h25:=lt_or_ge t 1
    ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
     ·obtain h26|h26:=lt_or_ge ρ 0
      ·linarith only[f18,f20,f6,f8,h25,h26]
      ·linarith only[bad,f10,f13,f15,f19,f19_1,f5,f7,f9,h26]
     ·obtain f25|⟨f25,f25_1⟩:=f25
      ·obtain h27|h27:=lt_or_ge x3 2
       ·obtain h28|h28:=lt_or_ge x5 1
        ·linarith only[f19,f30_1,h28]
        ·linarith only[f11_1,f30,h27,h28]
       ·linarith only[f11,f12_1,f13,f31,f6,h13,h14,h25,h27]
      ·linarith only[f19_1,f25,f6,f7,h25]
    ·obtain h29|h29:=lt_or_ge x2 1
     ·obtain f25|⟨f25,f25_1⟩:=f25
      ·obtain h30|h30:=lt_or_ge x7 1
       ·linarith only[f32_1,h25,h30]
       ·obtain h31|h31:=lt_or_ge x10 0
        ·linarith only[f31,f32,f34,g11_1,h14,h30,h31]
        ·obtain h32|h32:=lt_or_ge x8 0
         ·linarith only[f31,f32,f33_1,h14,h30,h32]
         ·obtain h33|h33:=lt_or_ge x5 1
          ·linarith only[bad,f10,f15,f18_1,f25,f3,f32,f4_1,f6_1,f9,gdv,h29,h30,h33]
          ·linarith only[f12_1,f18_1,f30,f31,g3_1,h13,h14,h29,h33]
      ·obtain h34|h34:=lt_or_ge x10 0
       ·linarith only[f31,f34,g11_1,h14,h25,h34]
       ·obtain h35|h35:=lt_or_ge x8 0
        ·linarith only[f31,f33_1,f34_1,g11,h14,h34,h35]
        ·obtain h36|h36:=lt_or_ge x4 0
         ·linarith only[f12_1,f14,f25_1,g3_1,h29,h36]
         ·obtain h37|h37:=lt_or_ge x10 1
          ·obtain h38|h38:=lt_or_ge x5 1
           ·linarith only[f25_1,f30_1,h38]
           ·linarith only[f12_1,f18_1,f30,f33,f34,g11_1,g3_1,h13,h29,h35,h37,h38]
          ·linarith only[bad,f10,f14,f15,f18_1,f34_1,f4_1,f6_1,f9,g11,g3_1,g5,h29,h36,h37]
     ·obtain h39|h39:=lt_or_ge t 2
      ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
       ·linarith only[bad,f10,f15,f19,f19_1,f20,f3_1,f4_1,f6_1,f9,h25,h29]
       ·obtain h40|h40:=lt_or_ge x7 1
        ·linarith only[f32_1,h25,h40]
        ·linarith only[f32,h39,h40]
      ·obtain h41|h41:=lt_or_ge x10 0
       ·linarith only[f31,f34,g11_1,h14,h39,h41]
       ·obtain h42|h42:=lt_or_ge x8 0
        ·linarith only[f31,f33_1,h14,h39,h42]
        ·obtain h43|h43:=lt_or_ge a 5
         ·obtain h44|h44:=lt_or_ge x2 2
          ·obtain h45|h45:=lt_or_ge x3 2
           ·obtain h46|h46:=lt_or_ge x5 1
            ·linarith only[bad,f10,f15,f18_1,f20,f3_1,f6_1,f9,g3_1,gdv,h29,h39,h46]
            ·linarith only[f11_1,f30,h45,h46]
           ·obtain f24|f24|f24|f24:=f24
            ·linarith only[f24,g3,h29]
            ·linarith only[f11,f12_1,f18_1,f24,f33,f6_1,g3_1,h13,h42,h44,h45]
            ·linarith only[f11,f24,h45]
            ·obtain f36|f36|f36|f36|f36|f36|f36|f36|f36:=f36
             ·linarith only[f12_1,f18_1,f31,f36,g3_1,h13,h14,h44]
             ·linarith only[f11,f36,h45]
             ·linarith only[f36,g3_1,h44]
             ·linarith only[bad,f10,f11,f16,f18_1,f24,f31,f33,f36,f6_1,g2,h14,h29,h42,h45]
             ·linarith only[bad,f10,f11,f16,f18_1,f24,f33,f36,f3_1,f6_1,g3_1,h42,h44,h45]
             ·linarith only[f11,f14,f36,g3_1,h44,h45]
             ·linarith only[bad,f10,f11,f16,f18_1,f24,f31,f36,f3_1,g3_1,h14,h44,h45]
             ·linarith only[bad,f10,f11,f16,f18_1,f24,f33,f36,f3_1,f6_1,g3_1,h42,h44,h45]
             ·linarith only[bad,f11,f16,f18_1,f24,f31,f33,f36,f3_1,f6_1,g3_1,h14,h42,h44,h45]
          ·obtain h47|h47:=lt_or_ge x4 0
           ·linarith only[bad,f10,f14,f15,f18_1,f20,f3_1,f9,g5_1,h43,h44,h47]
           ·obtain h48|h48:=lt_or_ge x10 1
            ·obtain h49|h49:=lt_or_ge τ 4
             ·obtain h50|h50:=lt_or_ge x3 2
              ·linarith only[bad,f10,f111_1,f11_1,f15,f34,f3_1,f4,f9,g11_1,g5,h39,h44,h47,h48,h50]
              ·linarith only[f11,h49,h50]
             ·obtain f24|f24|f24|f24:=f24
              ·linarith only[f24,g3,h44]
              ·obtain h51|h51:=lt_or_ge t 3
               ·linarith only[bad,f10,f13,f15,f18_1,f33,f3_1,f9,h42,h43,h44,h49,h51]
               ·linarith only[f18_1,f24,f6_1,h43,h51]
              ·linarith only[f24,h49]
              ·obtain h52|h52:=lt_or_ge x6 (-1)
               ·linarith only[f31_1,f33,f34,g11_1,h42,h48,h52]
               ·linarith only[bad,f10,f13,f15,f18_1,f24,f3_1,g7,h43,h44,h49,h52]
            ·linarith only[bad,f10,f15,f16,f18_1,f34_1,f3_1,f6_1,f9,g11,g5,h43,h44,h47,h48]
         ·obtain h53|h53:=lt_or_ge t 3
          ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
           ·linarith only[bad,f10,f13,f15,f19,f19_1,f20,f3_1,f9,g3_1,h43]
           ·linarith only[f13,f19_1,f6,h43,h53]
          ·obtain h54|h54:=lt_or_ge x4 0
           ·linarith only[bad,f10,f12_1,f14,f15,f18_1,f20,f4_1,f9,h43,h54]
           ·obtain h55|h55:=lt_or_ge x7 2
            ·linarith only[f32_1,h53,h55]
            ·obtain f24|f24|f24|f24:=f24
             ·linarith only[f24,h43]
             ·obtain h56|h56:=lt_or_ge x3 3
              ·linarith only[bad,f10,f11_1,f15,f18_1,f24,f32,f4_1,f6_1,f9,g5,h54,h55,h56]
              ·obtain h57|h57:=lt_or_ge x5 2
               ·linarith only[f11,f30_1,h56,h57]
               ·linarith only[bad,f10,f13,f16,f18_1,f20,f30,f31,f4_1,f9,h14,h57]
             ·linarith only[bad,f10,f15,f18_1,f24,f32,f4_1,f6_1,f9,g5,h43,h54,h55]
             ·obtain h58|h58:=lt_or_ge x3 3
              ·linarith only[bad,f10,f11_1,f15,f18_1,f24,f32,f4_1,f6_1,g5,h43,h54,h55,h58]
              ·obtain h59|h59:=lt_or_ge x5 2
               ·linarith only[f11,f30_1,h58,h59]
               ·linarith only[bad,f10,f13,f16,f18_1,f20,f24,f30,f31,f4_1,h14,h59]
  ·obtain h60|h60:=lt_or_ge x6 (-4)
   ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
    ·linarith only[f14,f18,f19,f31_1,f7,h60]
    ·obtain f17|f17|f17:=f17
     ·obtain h61|h61:=lt_or_ge x3 4
      ·linarith only[f11_1,f14,f19_1,f31_1,f7,h60,h61]
      ·linarith only[f11,f17,h61]
     ·obtain h62|h62:=lt_or_ge x3 5
      ·linarith only[f11_1,f17,h62]
      ·obtain h63|h63:=lt_or_ge x5 3
       ·linarith only[f11,f30_1,h62,h63]
       ·obtain h64|h64:=lt_or_ge t 1
        ·obtain f25|⟨f25,f25_1⟩:=f25
         ·obtain h65|h65:=lt_or_ge ρ 5
          ·linarith only[f19_1,f20,f30,f6,h63,h64,h65]
          ·obtain h66|h66:=lt_or_ge x4 3
           ·obtain h67|h67:=lt_or_ge x6 (-10)
            ·linarith only[f12_1,f19_1,f20,f25,f31_1,f6,h64,h66,h67]
            ·obtain h68|h68:=lt_or_ge x3 7
             ·obtain h69|h69:=lt_or_ge x8 (-4)
              ·linarith only[f11_1,f13,f19_1,f33_1,f6,f7,h65,h68,h69]
              ·linarith only[f12_1,f13,f30,f33,f6,h63,h64,h66,h69]
             ·linarith only[f11,f12_1,f13,f31,f6,h64,h66,h67,h68]
           ·obtain h70|h70:=lt_or_ge x11 2
            ·linarith only[bad,f10,f12,f13,f16,f18_1,f5,f7,f9,gC,h66,h70]
            ·obtain h71|h71:=lt_or_ge ρ 8
             ·linarith only[bad,f10,f13,f19_1,f25,f5,f6,f9,gC_1,h64,h70,h71]
             ·linarith only[bad,f10,f13,f16,f19_1,f25,f5,f6,f9,h64,h71]
         ·linarith only[f19_1,f25,f6,f7,h64]
        ·obtain f25|⟨f25,f25_1⟩:=f25
         ·obtain h72|h72:=lt_or_ge x7 1
          ·linarith only[f32_1,h64,h72]
          ·obtain f24|f24|f24|f24:=f24
           ·obtain h73|h73:=lt_or_ge x4 2
            ·linarith only[f12_1,f24,f25,f30,h63,h73]
            ·obtain h74|h74:=lt_or_ge x10 (-2)
             ·linarith only[bad,f10,f16,f18_1,f24,f25,f32,f34,f5,f6_1,f9,g11_1,h72,h74]
             ·obtain h75|h75:=lt_or_ge x10 (-1)
              ·obtain h76|h76:=lt_or_ge ρ 5
               ·linarith only[f24,f25,f30,h63,h76]
               ·linarith only[bad,f10,f16,f18_1,f24,f25,f32,f5,f6_1,f9,h72,h76]
              ·linarith only[bad,f10,f16,f18_1,f24,f25,f30,f34_1,f5,f6_1,f9,g11,h63,h75]
           ·obtain h77|h77:=lt_or_ge x8 (-3)
            ·obtain h78|h78:=lt_or_ge x3 7
             ·linarith only[f11_1,f19_1,f20,f24,f32,f33_1,f6_1,h72,h77,h78]
             ·obtain h79|h79:=lt_or_ge x5 4
              ·linarith only[f11,f30_1,h78,h79]
              ·obtain h80|h80:=lt_or_ge x11 2
               ·linarith only[f16,f30,gC,h79,h80]
               ·linarith only[bad,f10,f16,f18_1,f20,f24,f32,f4_1,f6_1,f9,gC_1,h72,h80]
            ·obtain h81|h81:=lt_or_ge t 3
             ·linarith only[bad,f10,f13,f16,f18_1,f30,f33,f4_1,f6,f9,h63,h77,h81]
             ·linarith only[bad,f10,f16,f18_1,f20,f24,f30,f4_1,f6_1,f9,h63,h81]
           ·linarith only[f17,f24]
           ·obtain h82|h82:=lt_or_ge x2 1
            ·obtain h83|h83:=lt_or_ge x4 2
             ·linarith only[f12_1,f25,f30,g3_1,h63,h82,h83]
             ·obtain h84|h84:=lt_or_ge x10 (-2)
              ·linarith only[bad,f10,f16,f18_1,f24,f25,f32,f34,f4_1,f6_1,g11_1,g3_1,h72,h82,h84]
              ·obtain h85|h85:=lt_or_ge ρ 5
               ·linarith only[f25,f30,g3_1,h63,h82,h85]
               ·linarith only[bad,f10,f16,f18_1,f24,f25,f32,f4_1,f6_1,g3_1,h72,h82,h85]
            ·obtain h86|h86:=lt_or_ge x8 (-3)
             ·obtain h87|h87:=lt_or_ge x3 7
              ·linarith only[f11_1,f19_1,f25,f32,f33_1,g3,h72,h82,h86,h87]
              ·obtain h88|h88:=lt_or_ge x5 4
               ·linarith only[f11,f30_1,h87,h88]
               ·linarith only[bad,f10,f16,f18_1,f20,f24,f30,f32,f3_1,f4_1,f6_1,h72,h82,h88]
             ·obtain h89|h89:=lt_or_ge t 3
              ·linarith only[bad,f10,f13,f16,f18_1,f24,f30,f33,f4_1,f6,h63,h86,h89]
              ·linarith only[bad,f10,f16,f18_1,f20,f24,f30,f33,f4_1,f6_1,h63,h86,h89]
         ·obtain f35|f35|f35|⟨f35,f35_1⟩:=f35
          ·obtain h90|h90:=lt_or_ge x7 1
           ·linarith only[f32_1,h64,h90]
           ·obtain h91|h91:=lt_or_ge x4 2
            ·linarith only[bad,f10,f16,f18_1,f25,f30,f35,f4_1,f9,g5_1,h63,h91]
            ·obtain h92|h92:=lt_or_ge x10 (-2)
             ·linarith only[bad,f10,f16,f19_1,f25,f32,f34,f35,f5,f6_1,f9,g11_1,h90,h92]
             ·obtain h93|h93:=lt_or_ge ρ 5
              ·obtain f24|f24|f24|f24:=f24
               ·linarith only[f24,f30,f35,h63,h93]
               ·linarith only[f24,f25,f7]
               ·linarith only[f17,f24]
               ·linarith only[bad,f10,f16,f18_1,f24,f25,f30,f35,f4_1,h63,h93]
              ·linarith only[bad,f10,f16,f18_1,f25,f32,f35,f5,f6_1,f9,h90,h93]
          ·linarith only[f17,f35]
          ·linarith only[bad,f10,f14,f16,f18_1,f25,f30,f34_1,f35,f4_1,f6_1,f9,h63]
          ·obtain h94|h94:=lt_or_ge x7 1
           ·linarith only[f32_1,h64,h94]
           ·obtain h95|h95:=lt_or_ge x10 (-1)
            ·linarith only[bad,f10,f14,f16,f19_1,f25,f32,f34,f35_1,f5,f6_1,f9,h94,h95]
            ·linarith only[bad,f10,f14,f16,f18_1,f25,f30,f34_1,f4_1,f6_1,f9,g11,h63,h95]
     ·linarith only[bad,f10,f13,f17,f19_1,f20,f31_1,f4_1,f5,f9,h60]
   ·obtain h96|h96:=lt_or_ge x5 2
    ·obtain h97|h97:=lt_or_ge x6 (-2)
     ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
      ·linarith only[f14,f18,f19,f31_1,f7,h97]
      ·linarith only[f12,f19_1,f30_1,f31_1,f7,h13,h96,h97]
     ·obtain h98|h98:=lt_or_ge t 1
      ·obtain h99|h99:=lt_or_ge τ 4
       ·linarith only[bad,f10,f12,f13,f15,f18_1,f5,f7,f9,h13,h99]
       ·linarith only[bad,f10,f13,f15,f18_1,f31,f5,f6,f9,h97,h98,h99]
      ·obtain h100|h100:=lt_or_ge x7 1
       ·linarith only[f32_1,h100,h98]
       ·linarith only[bad,f10,f12,f15,f18_1,f30_1,f31,f32,f4_1,f6_1,f9,h100,h13,h96,h97]
    ·obtain f17|f17|f17:=f17
     ·linarith only[f17,f30,h96]
     ·linarith only[bad,f10,f12,f13,f16,f17,f18_1,f31,f4_1,f9,h13,h60]
     ·linarith only[bad,f10,f12,f13,f17,f18_1,f30,f31,f4_1,f9,h13,h60,h96]
 ·obtain f25|⟨f25,f25_1⟩:=f25
  ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
   ·obtain h101|h101:=lt_or_ge x4 0
    ·obtain h102|h102:=lt_or_ge x9 1
     ·linarith only[f12_1,f13,f18,f19,f25,f34,f6,h101,h102]
     ·obtain f21|f21:=f21
      ·linarith only[f19,f21]
      ·obtain h103|h103:=lt_or_ge x8 1
       ·linarith only[f33_1,f34_1,h102,h103]
       ·obtain h104|h104:=lt_or_ge x4 (-1)
        ·obtain h105|h105:=lt_or_ge x7 2
         ·linarith only[f12_1,f13,f18,f21,f32_1,f6,f8,h104,h105]
         ·obtain h106|h106:=lt_or_ge x10 2
          ·linarith only[f12_1,f18,f20,f32,f34,f6_1,f8,g11_1,h104,h105,h106]
          ·obtain h107|h107:=lt_or_ge x4 (-2)
           ·linarith only[bad,f10,f12_1,f13,f15,f19,f19_1,f21,f4_1,f9,h107]
           ·obtain h108|h108:=lt_or_ge x6 3
            ·linarith only[f12_1,f18,f20,f31_1,f32,f6_1,f8,h104,h105,h108]
            ·obtain h109|h109:=lt_or_ge x2 5
             ·linarith only[bad,f10,f15,f19_1,f32,f4_1,f6_1,f8,f9,g3_1,g7,h105,h108,h109]
             ·linarith only[bad,f10,f13,f15,f19,f19_1,f3_1,f4,f9,g5,h107,h109]
        ·obtain h110|h110:=lt_or_ge x2 2
         ·linarith only[bad,f10,f15,f19_1,f20,f3,f33,f4_1,f6_1,f8,f9,h103,h110]
         ·obtain h111|h111:=lt_or_ge x1 1
          ·linarith only[bad,f10,f13,f15,f19,f19_1,f33,f6_1,f9,g5,h103,h104,h111]
          ·obtain h112|h112:=lt_or_ge x6 2
           ·linarith only[f18,f19,f21,f31_1,f3_1,h110,h111,h112]
           ·linarith only[bad,f10,f13,f15,f19_1,f31,f4_1,f8,f9,g5,h104,h112]
    ·linarith only[bad,f10,f12,f13,f15,f19,f19_1,f5,f7,f9,h101]
   ·obtain h113|h113:=lt_or_ge x3 1
    ·linarith only[f11_1,f19,h113]
    ·linarith only[bad,f10,f11,f13,f15,f18_1,f20,f4_1,f5,f9,h113]
  ·linarith only[bad,f10,f15,f18_1,f20,f25,f25_1,f5,f7,f9]
 ·obtain f25|⟨f25,f25_1⟩:=f25
  ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
   ·obtain h114|h114:=lt_or_ge x4 0
    ·obtain h115|h115:=lt_or_ge x8 1
     ·linarith only[f12_1,f13,f18,f19,f25,f33_1,f6,h114,h115]
     ·obtain h116|h116:=lt_or_ge x2 2
      ·linarith only[bad,f10,f15,f19_1,f20,f33,f4_1,f6_1,f8,f9,g3_1,h115,h116]
      ·obtain h117|h117:=lt_or_ge x4 (-1)
       ·linarith only[bad,f10,f12_1,f13,f15,f19_1,f20,f4_1,f8,f9,h117]
       ·obtain h118|h118:=lt_or_ge x6 2
        ·linarith only[f18,f20,f31_1,g3,h116,h118]
        ·linarith only[bad,f10,f13,f15,f19_1,f31,f4_1,f8,f9,g5,h117,h118]
    ·linarith only[bad,f10,f12,f13,f15,f19,f19_1,f5,f7,f9,h114]
   ·linarith only[bad,f10,f13,f15,f18_1,f19,f20,f4_1,f5,f9]
  ·linarith only[bad,f10,f15,f18_1,f20,f25,f25_1,f5,f7,f9]
theorem bpSfour1k1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3 ≤ l∧l ≤ 4) :
 0  ≤  277495*((8*a+20*ρ-8*τ))+1780040*(H)-56263*(y)-1780032*(τ)+2225044*(ucQ76 4 τ)+107903*(i)+426875*(m)-1665095*((a%2))+3406567:=by
 have hL:=bpLfour1k1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFfour1 s dv lev)
 linarith only[hL]
theorem bpLfour1k2 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 xA xC y ρ τ φ:ℤ) (hh:bpHfour2 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 xA xC y ρ τ φ) :
 0 ≤ 1780040*H+2219960*a+107903*i+426875*m-1665095*x1-38338*xA+2225044*xC-56263*y+5549900*ρ-3999992*τ:=by
 obtain ⟨_,_,_,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,f15,f16,f17,⟨f18,f18_1⟩,f19,f20,f21,f25,f26,⟨f34,f34_1⟩,⟨f35,f35_1⟩,⟨f36,f36_1⟩,⟨f37,f37_1⟩,_,_,f112,_,_,_,_,_,_,⟨g2,g2_1⟩,_,_,_,_,_,_,_,⟨_,g10_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0 ≤ -1780040*H-2219960*a-107903*i-426875*m+1665095*x1+38338*xA-2225044*xC+56263*y-5549900*ρ+3999992*τ-1 := by clear * - bad0;omega
 obtain f20|f20|f20|f20:=f20
 ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
  ·obtain f21|f21:=f21
   ·linarith only[f20,f21]
   ·obtain h1|h1:=lt_or_ge t 1
    ·obtain ⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩:=f25
     ·linarith only[bad,f10,f13,f15,f19_1,f20,f21,f25,f25_1,f5,f9]
     ·linarith only[f13,f18,f25,f6,h1]
    ·obtain h2|h2:=lt_or_ge x6 1
     ·linarith only[f36_1,h1,h2]
     ·obtain h3|h3:=lt_or_ge x9 2
      ·linarith only[bad,f10,f15,f19_1,f20,f21,f26,f36,f4_1,f6_1,f9,g2_1,h2,h3]
      ·obtain h4|h4:=lt_or_ge t 3
       ·linarith only[bad,f10,f13,f15,f18,f20,f21,f26,f6,f9,g2,h3,h4]
       ·obtain h5|h5:=lt_or_ge x6 2
        ·linarith only[f36_1,h4,h5]
        ·linarith only[bad,f10,f13,f15,f19_1,f20,f21,f26,f36,f4_1,f6_1,f9,h5]
  ·linarith only[f19,f20]
 ·obtain h6|h6:=lt_or_ge x6 1
  ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
   ·linarith only[bad,f10,f13,f15,f18,f19,f20,f26,f36_1,f5,f6,f9,h6]
   ·linarith only[f13,f19_1,f36_1,f6,f7,h6]
  ·obtain h7|h7:=lt_or_ge x3 1
   ·obtain h8|h8:=lt_or_ge x7 0
    ·linarith only[f12_1,f14,f18,f20,f37_1,f6,h7,h8]
    ·obtain h9|h9:=lt_or_ge τ 4
     ·obtain h10|h10:=lt_or_ge x2 2
      ·obtain h11|h11:=lt_or_ge x4 1
       ·linarith only[bad,f10,f15,f18_1,f20,f26,f34_1,f36,f4_1,f5,f6_1,f9,h11,h6]
       ·linarith only[f11_1,f34,h10,h11]
      ·linarith only[f11,h10,h9]
     ·obtain h12|h12:=lt_or_ge a 4
      ·obtain h13|h13:=lt_or_ge x5 (-1)
       ·obtain h14|h14:=lt_or_ge ρ 1
        ·linarith only[f14,h12,h14,h9]
        ·linarith only[bad,f10,f16,f18_1,f26,f35_1,f37,f4_1,f6_1,f9,h12,h13,h14,h8]
       ·linarith only[f12_1,f18_1,f35,h12,h13,h7,h9]
      ·obtain h15|h15:=lt_or_ge x9 2
       ·linarith only[g10_1,h12,h15]
       ·obtain h16|h16:=lt_or_ge x6 2
        ·linarith only[f12_1,f13,f36_1,f37,f6,h16,h7,h8,h9]
        ·obtain h17|h17:=lt_or_ge x7 1
         ·obtain h18|h18:=lt_or_ge xC 2
          ·linarith only[bad,f10,f16,f20,f26,f36,f37_1,f4_1,f6_1,f9,g2,h15,h16,h17,h18]
          ·linarith only[bad,f10,f12_1,f18_1,f20,f26,f36,f37,f4_1,f6_1,f9,h16,h18,h7,h8]
         ·obtain h19|h19:=lt_or_ge H 1
          ·linarith only[bad,f10,f16,f18_1,f20,f26,f36,f4_1,f6_1,f9,h16,h19,h9]
          ·linarith only[bad,f10,f16,f18_1,f20,f26,f37,f4_1,f6_1,f9,h17,h19,h9]
   ·obtain h20|h20:=lt_or_ge x4 2
    ·obtain h21|h21:=lt_or_ge x7 0
     ·linarith only[bad,f10,f12,f15,f26,f34_1,f36,f37_1,f4,f5,f6_1,f9,h20,h21,h6,h7]
     ·linarith only[bad,f10,f12,f15,f18_1,f26,f34_1,f36,f37,f4_1,f6_1,f9,h20,h21,h6,h7]
    ·obtain f17|f17|f17:=f17
     ·linarith only[f17,f34,h20]
     ·obtain h22|h22:=lt_or_ge x2 5
      ·linarith only[f11_1,f17,h22]
      ·obtain h23|h23:=lt_or_ge x4 3
       ·linarith only[f11,f34_1,h22,h23]
       ·obtain h24|h24:=lt_or_ge ρ 5
        ·linarith only[bad,f10,f14,f16,f18_1,f20,f26,f34,f4_1,f9,h23,h24]
        ·obtain h25|h25:=lt_or_ge x3 3
         ·obtain h26|h26:=lt_or_ge x7 (-4)
          ·linarith only[f12_1,f14,f18,f20,f37_1,f6,h25,h26]
          ·obtain h27|h27:=lt_or_ge xC 10
           ·linarith only[bad,f10,f16,f18_1,f26,f36,f37,f4_1,f6_1,f9,h24,h26,h27,h6]
           ·linarith only[bad,f10,f12_1,f13,f18_1,f20,f26,f37,f4_1,f6_1,f9,h25,h26,h27]
         ·linarith only[bad,f10,f12,f16,f18_1,f20,f26,f36,f4_1,f5,f6_1,f9,h25,h6]
     ·linarith only[bad,f10,f17,f18_1,f20,f26,f34,f36,f4_1,f5,f6_1,f9,h20,h6]
 ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
  ·obtain f21|f21:=f21
   ·linarith only[f19,f21]
   ·obtain h28|h28:=lt_or_ge t 1
    ·obtain ⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩:=f25
     ·linarith only[bad,f10,f13,f15,f19,f19_1,f21,f25,f25_1,f5,f9]
     ·linarith only[f13,f18,f25,f6,h28]
    ·obtain h29|h29:=lt_or_ge x6 1
     ·linarith only[f36_1,h28,h29]
     ·obtain h30|h30:=lt_or_ge x9 2
      ·linarith only[bad,f10,f15,f19,f19_1,f21,f26,f36,f4_1,f6_1,f9,g2_1,h29,h30]
      ·obtain h31|h31:=lt_or_ge t 3
       ·linarith only[bad,f10,f13,f15,f18,f19,f21,f26,f6,f9,g2,h30,h31]
       ·obtain h32|h32:=lt_or_ge x6 2
        ·linarith only[f36_1,h31,h32]
        ·linarith only[bad,f10,f13,f15,f19,f19_1,f21,f26,f36,f4_1,f6_1,f9,h32]
  ·linarith only[bad,f10,f13,f15,f18_1,f19,f20,f26,f4_1,f5,f9]
 ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
  ·obtain f21|f21:=f21
   ·linarith only[f19,f21]
   ·obtain h33|h33:=lt_or_ge t 1
    ·obtain ⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩:=f25
     ·linarith only[bad,f10,f13,f15,f19,f19_1,f21,f25,f25_1,f5,f9]
     ·linarith only[f13,f18,f25,f6,h33]
    ·obtain h34|h34:=lt_or_ge x6 1
     ·linarith only[f36_1,h33,h34]
     ·linarith only[bad,f10,f112,f13,f15,f19_1,f20,f26,f36,f4_1,f6_1,f9,h34]
  ·linarith only[bad,f10,f13,f15,f18_1,f19,f20,f26,f4_1,f5,f9]
theorem bpSfour1k2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3 ≤ l∧l ≤ 4) :
 0  ≤  277495*((8*a+20*ρ-8*τ))+1780040*(H)-56263*(y)-1780032*(τ)+2225044*(ucQ76 4 τ)+107903*(i)+426875*(m)-1665095*((a%2))-38338*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0:=by
 have hL:=bpLfour1k2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFfour2 s dv lev)
 linarith only[hL]
theorem bpLfour1k3 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ:ℤ) (hh:bpHfour3 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ) :
 0 ≤ 1780040*H+2219960*a+107903*i+426875*m-1665095*x1+2225044*xC-56263*y+5549900*ρ-3999992*τ-6278625:=by
 obtain ⟨⟨hrz,_⟩,_,_,_,_,⟨f6,f6_1⟩,f8,f9,f10,⟨f11,f11_1⟩,f13,f14,f15,f16,f17,⟨f18,f18_1⟩,f19,⟨f21,f21_1⟩,⟨f23,f23_1⟩,⟨f24,f24_1⟩,⟨f25,f25_1⟩,⟨f26,f26_1⟩,_,⟨_,f111_1⟩,_,_,_,_,⟨gC,gC_1⟩,⟨_,g1_1⟩,⟨g2,_⟩,_,_,_,⟨g6,_⟩,_,_,⟨_,g9_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0 ≤ -1780040*H-2219960*a-107903*i-426875*m+1665095*x1-2225044*xC+56263*y-5549900*ρ+3999992*τ+6278624 := by clear * - bad0;omega
 obtain h1|h1:=lt_or_ge x5 1
 ·linarith only[f13,f18,f21,f25_1,f6,h1]
 ·obtain h2|h2:=lt_or_ge x6 0
  ·obtain h3|h3:=lt_or_ge ρ 3
   ·linarith only[f14,f18,f21_1,f25,f26_1,h1,h2,h3]
   ·obtain h4|h4:=lt_or_ge x6 (-1)
    ·obtain f17|f17|f17:=f17
     ·linarith only[f14,f17,f18,f21,f25,f26_1,h1,h4]
     ·obtain h5|h5:=lt_or_ge x2 5
      ·linarith only[f11_1,f17,h5]
      ·obtain h6|h6:=lt_or_ge x3 3
       ·linarith only[f11,f23_1,h5,h6]
       ·obtain h7|h7:=lt_or_ge x4 (-8)
        ·obtain h8|h8:=lt_or_ge ρ 6
         ·linarith only[f14,f18,f21_1,f24_1,h7,h8]
         ·obtain h9|h9:=lt_or_ge x3 4
          ·linarith only[f18,f21,f23_1,f24_1,h7,h8,h9]
          ·obtain h10|h10:=lt_or_ge x7 2
           ·linarith only[f16,f23,gC,h10,h9]
           ·linarith only[bad,f10,f14,f16,f18_1,f21_1,f25,f6_1,f9,g2,g9_1,gC_1,h1,h10]
        ·linarith only[bad,f10,f16,f18_1,f21_1,f23,f24,f25,f6_1,f9,g2,g9_1,h1,h6,h7]
     ·linarith only[bad,f10,f14,f17,f18_1,f21_1,f25,f26_1,f6_1,f9,g2,g9_1,h1,h4]
    ·obtain h11|h11:=lt_or_ge xC 2
     ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
      ·linarith only[f18,f19,f21,f25,f26_1,h1,h2,h3]
      ·linarith only[f16,f19_1,f21,f25,f26_1,h1,h11,h2,h3]
     ·obtain h12|h12:=lt_or_ge τ 6
      ·linarith only[bad,f10,f111_1,f21,f9,g1_1,g2,g6,g9_1,h1,h11,h12,h2,h3,hrz]
      ·obtain h13|h13:=lt_or_ge x3 2
       ·linarith only[f23_1,h12,h13]
       ·linarith only[bad,f10,f14,f16,f18_1,f21_1,f23,f26,f6_1,f9,g2,g9_1,h13,h4]
  ·obtain h14|h14:=lt_or_ge ρ 2
   ·obtain h15|h15:=lt_or_ge x6 1
    ·linarith only[f14,f18,f21_1,f25,f26_1,h1,h14,h15]
    ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
     ·linarith only[bad,f10,f14,f15,f19_1,f21_1,f26,f6_1,f8,f9,g2,g9_1,h15]
     ·linarith only[bad,f10,f14,f15,f18_1,f19,f21_1,f26,f6_1,f9,g2,g9_1,h15]
   ·obtain h16|h16:=lt_or_ge x2 2
    ·linarith only[bad,f10,f11_1,f15,f18_1,f21,f25,f6_1,f9,g2,g9_1,h1,h14,h16]
    ·linarith only[bad,f10,f11,f16,f18_1,f21_1,f26,f6_1,f9,g2,g9_1,h14,h16,h2]
theorem bpSfour1k3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3 ≤ l∧l ≤ 4) :
 0  ≤  277495*((8*a+20*ρ-8*τ))+1780040*(H)-56263*(y)-1780032*(τ)+2225044*(ucQ76 4 τ)+107903*(i)+426875*(m)-1665095*((a%2))-6278625:=by
 have hL:=bpLfour1k3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFfour3 s dv lev)
 linarith only[hL]
theorem bpLfour1k4 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 xC y ρ τ φ:ℤ) (hh:bpHfour4 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 xC y ρ τ φ) :
 0 ≤ 1780040*H+2219960*a+107903*i+426875*m-1665095*x1+2225044*xC-56263*y+5549900*ρ-3999992*τ:=by
 obtain ⟨_,_,_,_,⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,f15,f16,f17,⟨f18,f18_1⟩,f19,_,_,f30,⟨f32,f32_1⟩,⟨f33,f33_1⟩,⟨f34,f34_1⟩,⟨f35,f35_1⟩,_,⟨f111,_⟩,_,_,_,⟨gdv,_⟩,⟨gC,gC_1⟩,_,⟨g2,_⟩,⟨g3,g3_1⟩,_,_,_,_,_,_,⟨g10,_⟩⟩:=hh
 by_contra! bad0
 have bad : 0 ≤ -1780040*H-2219960*a-107903*i-426875*m+1665095*x1-2225044*xC+56263*y-5549900*ρ+3999992*τ-1 := by clear * - bad0;omega
 obtain f30|f30|f30:=f30
 ·obtain h1|h1:=lt_or_ge t 1
  ·obtain h2|h2:=lt_or_ge x8 (-1)
   ·obtain h3|h3:=lt_or_ge x3 3
    ·linarith only[f11_1,f13,f14,f18,f35_1,f6,f7,h2,h3]
    ·obtain h4|h4:=lt_or_ge x5 2
     ·linarith only[f11,f32_1,h3,h4]
     ·obtain f17|f17|f17:=f17
      ·linarith only[f17,f32,h4]
      ·obtain h5|h5:=lt_or_ge x3 5
       ·linarith only[f11_1,f17,h5]
       ·obtain h6|h6:=lt_or_ge x5 3
        ·linarith only[f11,f32_1,h5,h6]
        ·obtain h7|h7:=lt_or_ge x4 3
         ·obtain h8|h8:=lt_or_ge x6 (-9)
          ·obtain h9|h9:=lt_or_ge xC 9
           ·linarith only[f14,f16,f18,f33_1,f7,h8,h9]
           ·obtain h10|h10:=lt_or_ge τ 13
            ·linarith only[f14,f18,f33_1,f7,h10,h8]
            ·linarith only[f12_1,f18,f30,f6,h1,h10,h7]
          ·linarith only[f12_1,f13,f32,f33,f6,h1,h6,h7,h8]
         ·obtain h11|h11:=lt_or_ge x3 8
          ·obtain h12|h12:=lt_or_ge x5 4
           ·linarith only[bad,f10,f12,f13,f16,f5,f6,f7,f9,gdv,h1,h12,h7]
           ·linarith only[f11_1,f32,h11,h12]
          ·obtain h13|h13:=lt_or_ge x9 2
           ·linarith only[f11,f16,gC,h11,h13]
           ·linarith only[bad,f10,f13,f14,f16,f18,f5,f6,f9,gC_1,h1,h13]
      ·linarith only[bad,f10,f13,f14,f17,f18,f32,f5,f6,f9,h1,h4]
   ·obtain h14|h14:=lt_or_ge x4 1
    ·obtain h15|h15:=lt_or_ge τ 3
     ·obtain h16|h16:=lt_or_ge x5 1
      ·linarith only[bad,f10,f13,f15,f18,f30,f5,f6,f9,gdv,h1,h16]
      ·linarith only[f32,h15,h16]
     ·linarith only[f12_1,f13,f35,f6,h1,h14,h15,h2]
    ·obtain h17|h17:=lt_or_ge x3 2
     ·linarith only[bad,f10,f11_1,f12,f13,f15,f5,f6,f7,f9,h1,h14,h17]
     ·linarith only[bad,f10,f11,f13,f16,f35,f5,f6,f7,f9,h1,h17,h2]
  ·obtain h18|h18:=lt_or_ge x7 1
   ·linarith only[f34_1,h1,h18]
   ·obtain f19|f19:=f19
    ·linarith only[bad,f10,f14,f15,f19,f30,f34,f4_1,f5,f6_1,f9,h18]
    ·obtain h19|h19:=lt_or_ge x2 1
     ·obtain h20|h20:=lt_or_ge x4 1
      ·obtain h21|h21:=lt_or_ge x6 (-2)
       ·linarith only[f12_1,f14,f18,f33_1,g3_1,h19,h20,h21]
       ·obtain h22|h22:=lt_or_ge x8 0
        ·linarith only[f33,f34,f35_1,h18,h21,h22]
        ·linarith only[bad,f10,f14,f15,f19,f3,f34,f35,f4_1,f6_1,f9,h18,h19,h22]
      ·obtain h23|h23:=lt_or_ge x5 2
       ·linarith only[bad,f10,f12,f15,f19,f32_1,f34,f4_1,f5,f6_1,f9,h18,h20,h23]
       ·obtain f17|f17|f17:=f17
        ·linarith only[f17,f32,h23]
        ·obtain h24|h24:=lt_or_ge x3 5
         ·linarith only[f11_1,f17,h24]
         ·obtain h25|h25:=lt_or_ge x5 3
          ·linarith only[f11,f32_1,h24,h25]
          ·linarith only[bad,f10,f14,f16,f19,f32,f34,f4_1,f6_1,f9,g3_1,h18,h19,h25]
        ·linarith only[bad,f10,f14,f17,f19,f32,f34,f4_1,f6_1,f9,g3_1,h18,h19,h23]
     ·obtain h26|h26:=lt_or_ge x8 0
      ·obtain h27|h27:=lt_or_ge x3 3
       ·linarith only[f11_1,f14,f18,f34,f35_1,g3,h18,h19,h26,h27]
       ·obtain h28|h28:=lt_or_ge x5 2
        ·linarith only[f11,f32_1,h27,h28]
        ·obtain f17|f17|f17:=f17
         ·linarith only[f17,f32,h28]
         ·obtain h29|h29:=lt_or_ge x3 5
          ·linarith only[f11_1,f17,h29]
          ·obtain h30|h30:=lt_or_ge x5 3
           ·linarith only[f11,f32_1,h29,h30]
           ·obtain h31|h31:=lt_or_ge x6 (-8)
            ·obtain h32|h32:=lt_or_ge xC 9
             ·linarith only[bad,f10,f16,f18,f30,f33_1,f3_1,f4,f9,h19,h31,h32]
             ·obtain h33|h33:=lt_or_ge x3 7
              ·linarith only[bad,f10,f11_1,f18,f30,f33_1,f3_1,f4,f9,h19,h31,h32,h33]
              ·obtain h34|h34:=lt_or_ge x5 4
               ·linarith only[f11,f32_1,h33,h34]
               ·linarith only[bad,f10,f16,f18,f30,f32,f34,f3_1,f4_1,f6_1,f9,h18,h19,h34]
            ·obtain h35|h35:=lt_or_ge x8 (-3)
             ·linarith only[f33,f34,f35_1,h18,h31,h35]
             ·linarith only[bad,f10,f13,f16,f19,f30,f32,f35,f4_1,f6_1,f9,h30,h35]
         ·linarith only[bad,f10,f17,f18,f30,f32,f34,f3_1,f4_1,f6_1,f9,h18,h19,h28]
      ·obtain h36|h36:=lt_or_ge t 3
       ·obtain h37|h37:=lt_or_ge x2 2
        ·obtain h38|h38:=lt_or_ge τ 3
         ·obtain h39|h39:=lt_or_ge x5 1
          ·linarith only[bad,f10,f15,f18,f30,f34,f3_1,f6_1,f9,g3_1,gdv,h18,h19,h39]
          ·linarith only[f32,h38,h39]
         ·linarith only[bad,f10,f15,f19,f35,f3_1,f6_1,f9,g3_1,h26,h36,h37,h38]
        ·obtain h40|h40:=lt_or_ge ρ 1
         ·linarith only[bad,f10,f111,f13,f15,f18,f30,f9,g2,h36,h37,h40]
         ·linarith only[bad,f10,f111,f13,f15,f19,f35,f9,g2,h26,h36,h37,h40]
       ·obtain h41|h41:=lt_or_ge x6 (-1)
        ·obtain h42|h42:=lt_or_ge x2 2
         ·linarith only[bad,f10,f14,f15,f19,f33_1,f35,f3_1,f6_1,f9,g3_1,h26,h41,h42]
         ·obtain h43|h43:=lt_or_ge xC 1
          ·linarith only[bad,f10,f16,f18,f30,f33_1,f3_1,f4,f9,h41,h42,h43]
          ·obtain h44|h44:=lt_or_ge x3 3
           ·linarith only[bad,f10,f11_1,f18,f30,f33_1,f3_1,f4,f9,h41,h42,h43,h44]
           ·linarith only[bad,f10,f11,f16,f19,f30,f33_1,f35,f4_1,f6_1,f9,h26,h41,h44]
        ·obtain h45|h45:=lt_or_ge x7 2
         ·linarith only[f34_1,h36,h45]
         ·obtain h46|h46:=lt_or_ge x2 3
          ·obtain h47|h47:=lt_or_ge x8 1
           ·linarith only[f33,f34,f35_1,h41,h45,h47]
           ·linarith only[bad,f10,f15,f19,f30,f34,f35,f4_1,f6_1,f9,g3_1,h45,h46,h47]
          ·obtain h48|h48:=lt_or_ge x6 0
           ·obtain h49|h49:=lt_or_ge x8 1
            ·linarith only[f33,f34,f35_1,h41,h45,h49]
            ·linarith only[bad,f10,f16,f18,f30,f33_1,f35,f3_1,f4_1,f6_1,f9,h46,h48,h49]
           ·linarith only[bad,f10,f13,f15,f19,f30,f33,f34,f4_1,f6_1,f9,h45,h48]
 ·obtain f19|f19:=f19
  ·obtain h50|h50:=lt_or_ge x7 1
   ·linarith only[bad,f10,f111,f13,f14,f15,f18,f19,f34_1,f5,f9,h50]
   ·obtain h51|h51:=lt_or_ge x4 0
    ·obtain h52|h52:=lt_or_ge x6 2
     ·linarith only[f12_1,f18,f30,f33_1,f34,f6_1,f8,h50,h51,h52]
     ·obtain h53|h53:=lt_or_ge x7 2
      ·linarith only[f12_1,f13,f33,f34_1,f6,f8,h51,h52,h53]
      ·obtain h54|h54:=lt_or_ge ρ (-2)
       ·obtain h55|h55:=lt_or_ge x4 (-1)
        ·obtain h56|h56:=lt_or_ge x2 4
         ·linarith only[f13,f18_1,f30,f8,g3_1,h54,h56]
         ·obtain h57|h57:=lt_or_ge x7 3
          ·linarith only[f13,f18,f30,f34_1,f6,f8,h54,h57]
          ·linarith only[bad,f10,f13,f15,f18_1,f30,f34,f4_1,f6_1,f8,f9,h57]
        ·linarith only[f12,h54,h55]
       ·linarith only[bad,f10,f15,f18_1,f19,f30,f34,f4_1,f6_1,f9,h53,h54]
    ·linarith only[bad,f10,f12,f15,f18_1,f19,f34,f4_1,f5,f6_1,f9,h50,h51]
  ·obtain h58|h58:=lt_or_ge t 1
   ·linarith only[bad,f10,f13,f14,f15,f18,f30,f5,f6,f9,h58]
   ·obtain h59|h59:=lt_or_ge x2 1
    ·linarith only[bad,f10,f15,f19,f30,f4_1,f6_1,f8,f9,g3_1,h58,h59]
    ·obtain h60|h60:=lt_or_ge t 2
     ·linarith only[bad,f10,f111,f13,f15,f18,f30,f3_1,f9,g10,gC,h59,h60]
     ·obtain h61|h61:=lt_or_ge x2 2
      ·linarith only[bad,f10,f15,f19,f30,f3_1,f6_1,f9,g10,g3_1,gC,h60,h61]
      ·obtain h62|h62:=lt_or_ge t 3
       ·linarith only[bad,f10,f111,f13,f15,f18,f30,f3_1,f9,g10,gC,h61,h62]
       ·obtain h63|h63:=lt_or_ge x2 3
        ·linarith only[bad,f10,f15,f19,f30,f3_1,f6_1,f9,g10,g3_1,gC,h62,h63]
        ·linarith only[bad,f10,f13,f15,f19,f30,f3_1,f4_1,f8,f9,h63]
 ·obtain f19|f19:=f19
  ·obtain h64|h64:=lt_or_ge x7 1
   ·linarith only[bad,f10,f111,f13,f14,f15,f18,f19,f34_1,f5,f9,h64]
   ·obtain h65|h65:=lt_or_ge x4 0
    ·obtain h66|h66:=lt_or_ge x6 2
     ·linarith only[f12_1,f30,f33_1,f8,h65,h66]
     ·linarith only[bad,f10,f13,f15,f18_1,f30,f33,f4_1,f8,f9,h66]
    ·linarith only[bad,f10,f12,f15,f18_1,f19,f34,f4_1,f5,f6_1,f9,h64,h65]
  ·obtain h67|h67:=lt_or_ge t 1
   ·linarith only[bad,f10,f13,f14,f15,f30,f5,f6,f9,g10,gC,h67]
   ·obtain h68|h68:=lt_or_ge x2 1
    ·linarith only[bad,f10,f15,f19,f3,f30,f4_1,f6_1,f9,g10,gC,h67,h68]
    ·linarith only[bad,f10,f13,f15,f19,f30,f3_1,f4_1,f9,g10,gC,h68]
theorem bpSfour1k4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3 ≤ l∧l ≤ 4) :
 0  ≤  277495*((8*a+20*ρ-8*τ))+1780040*(H)-56263*(y)-1780032*(τ)+2225044*(ucQ76 4 τ)+107903*(i)+426875*(m)-1665095*((a%2))+0:=by
 have hL:=bpLfour1k4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFfour4 s dv lev)
 linarith only[hL]
theorem bpCfour1 {h:ℤ} {l:ℕ} (level:h=4) (jl:3≤l∧l≤4):
 uik76 ⟨277495,1780040,0,-56263,-1780032,2225044,0⟩ bpRfour1 h l:=by
 subst h
 intro k a H ρ τ y t φ i m s dv
 have cap:=s.kind
 interval_cases k
 ·have v:=bpSfour1k0 s dv jl
  norm_num [bpRfour1,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=bpSfour1k1 s dv jl
  norm_num [bpRfour1,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=bpSfour1k2 s dv jl
  by_cases ap : (1:ℤ) ≤ a <;> norm_num [bpRfour1,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 ·have v:=bpSfour1k3 s dv jl
  norm_num [bpRfour1,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=bpSfour1k4 s dv jl
  norm_num [bpRfour1,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
theorem bpEfour1 {W A R H Y₀ S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Y₀ S U C B) (uc:4*U≤W+n0+n1) (sc:S≤2097152+8*U)
 (paid:bpRfour1.total
  ((⟨277495,1780040,0,-56263,-1780032,2225044,0⟩:Mix).eval
   (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m):
  boostedPaid76 bpRfour1
   3999992 0 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold boostedPaid76
 simp only[bpRfour1,Rate.total, Mix.eval] at paid ⊢
 norm_num
 rcases ha with ha|ha <;> linarith only[hm,hu,hy,he,hc,hn,hb,ha,paid,uc,sc]
-- BPROWS77 }
end ProximityPrize.SubmissionBinaryLower.ufn.J60
