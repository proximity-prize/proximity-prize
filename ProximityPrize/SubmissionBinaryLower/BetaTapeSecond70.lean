import ProximityPrize.SubmissionBinaryLower.BetaReceiptDefs76
import ProximityPrize.SubmissionBinaryLower.TerminalCompanion6407
import ProximityPrize.SubmissionBinaryLower.BetaLocal0Step63
import ProximityPrize.SubmissionBinaryLower.BPFix77b
set_option Elab.async false
set_option linter.all false
private def _x0 (a s d:Nat):Nat:=Nat.xor a (Nat.shiftLeft d s)
private def _x2 (a s1 d1 s2 d2:Nat):Nat:=Nat.xor (Nat.xor a (Nat.shiftLeft d1 s1)) (Nat.shiftLeft d2 s2)
private def _xL (a k s d:Nat):Nat:=Nat.xor (Nat.shiftLeft a k) (Nat.shiftLeft d s)
private def _xR (a k s d:Nat):Nat:=Nat.xor (Nat.shiftRight a k) (Nat.shiftLeft d s)
private def _h0:=0x19a288fb24b82a055436c23c057fb6e05c03d743719386da3235db36d5246e7ae0a6613d7a5be197ed9
private def _h1:=0x59c7288fb24b8303d0ff6c4d7613fb6c62a65b1b421c457eda9ebaeb86d0b2444bb61687d5d7ac71373ed9
private def _h2:=0x902e01ae84303d0eb817d58f5d9cf16a684d2e7d74ff20e99102e015c1b6cf2637758fbea08699
private def _h3:=0x10e4c0f43eb8d55e2f5d9cf16fae7e3b56571047ceeba123c6bf6d1648892e2d0fa93b8e26e6b9
private def _h4:=0x9671bfae1671bfd717c5437bd76233daeb911671bfaf134b9d382cd27ab88e6db3c98ddd63d0b38dfae897080d742ce37eb8
private def _h5:=0x2117d58f5e8b38dfae134b9d362cd27ab94d2e74f1b6cf2637758fbea0869b
private def _h6:=0x2c0f43eb9119ed75c1671bfae022fab1eb8ae7a00fab88e6db3c98ddd63c8812bfae059c6fd75ea0869b
private def _h7:=0xb9e2dfae041f9e0db40607a1f5c0beac7ae2f90e22bae941527d7707e782b836d9e4c6eeb1ece78b7d73ea0869b
private def _h8:=0x4992057db03d410fed92fab1ff6e0d0e01c6b5c8beac7fb623a0fcf02e47d66ed75a59156bc36d9ef5c6eeb7a6dce50bd77ea087eb9
private def _h9:=0x33a7926bb482fab1f5c3f6aaae4e3ddadfae8a86f7d79b6cf6983775b4c93e33bae0beac7d727a821ebc
private def _ha:=0x7787c0d76017d58f5c3f1671bf5e156c1bae4e874d38de1f02b836d9e4c6eeb1e60933d37ea0869b
private def _hb:=0x7dc372574ee579eb8159eaf5c34f038bfae2be72d3a6450dd24db6271176edd11241a5c22a99269c0e2fd729922a6bc
open ProximityPrize.SubmissionBinaryLower.CutSumF
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 12500000
private theorem uDJg {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
 0  <=  316136*((8*a+20*ρ-8*τ))+1470912*(H)+316136*(y)-1468734*(τ)+1562000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+6291243:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol⟩:=s.z rfl
 have floor0:=info.floor.second lev
 have f0 : 0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ /\ 0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f1 : 0 <= (a+y+ρ-2*τ)-a-y-ρ+2*τ /\ 0 <= -((a+y+ρ-2*τ)-a-y-ρ+2*τ) := by omega
 have f2 : 0 <= (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ) /\ 0 <= -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)) := by omega
 have f4 : 0 <= (a%2) /\ 0 <= 1-(a%2) := by omega
 have f5 : 0 <= a-(a%2) := by clear * - ha;omega
 have f6 : 0 <= 2*t-a-H-y /\ 0 <= -(2*t-a-H-y) := by clear * - tt0;omega
 have f7 : 0 <= a := by clear * - ha;omega
 have f8 : 0 <= τ := by clear * - ht;omega
 have f9 : 0 <= i := by clear * - hn;omega
 have f10 : 0 <= m := by clear * - mn;omega
 have f11 : 0 <= τ-2*(τ/2) /\ 0 <= -(τ-2*(τ/2)) := by clear * - dv;omega
 have f13 : 0 <= H+1 := by clear * - mh;omega
 have f14 : 0 <= (8*a+20*ρ-8*τ)+12 := by clear * - d;omega
 have f15 : 0 <= (ucQ 2 τ) := by unfold ucQ;split_ifs <;> omega
 have f16 : 0 <= (ucQ 2 τ)-τ+2 := by unfold ucQ;split_ifs <;> omega
 have f19 : 0 <= y /\ 0 <= 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 <= -τ /\ 0 <= -y \/ 0 <= τ-1 /\ 0 <= y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f22 : 0 <= τ-1 \/ 0 <= (8*a+20*ρ-8*τ)-a+13 := by clear * - pol;omega
 have f23 : 0 <= -τ \/ 0 <= (8*a+20*ρ-8*τ)-a \/ 0 <= (8*a+20*ρ-8*τ)-4*a+4*H+(16) := by clear * - pol;omega
 have f26 : 0 <= (t)-2*(t/2) /\ 0 <= 1-(t)+2*(t/2) := by omega
 have f27 : 0 <= φ+t-2*(t/2) := by clear * - floor0;omega
 have f28 : 0 <= φ+1 := by clear * - floor0;omega
 have f33 : 0 <= (3*a+1)-(3*a+1) /\ 0 <= -((3*a+1)-(3*a+1)) := by omega
 have f34 : 0 <= (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1) /\ 0 <= -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)) := by omega
 have f35 : 0 <= (t+4*τ-y)-(t+4*τ-y) /\ 0 <= -((t+4*τ-y)-(t+4*τ-y)) := by omega
 have f36 : 0 <= (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ)) /\ 0 <= -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))) := by omega
 have f39 : 0 <= -τ \/ 0 <= -t-1 \/ 0 <= 1-a-ρ-6*τ \/ 0 <= -(4*a+3*y+4*ρ+1)-1 \/ 0 <= -(t+4*τ-y)-1 \/ 0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1 \/ 0 <= (a+y+ρ-2*τ) \/ 0 <= 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1) \/ 0 <= 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1) \/ 0 <= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y) \/ 0 <= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ)) \/ 0 <= φ+(a+y+ρ-2*τ) := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  .have law:=(info.law eq).second lev
   simp only[zz,root1,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98 : 0 <= (ucQ 2 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f110 : 0 <= τ-2*(τ/2) /\ 0 <= 2*(τ/2)-τ := by clear * - dv; omega
 have f111 : 0 <= 2*t-a-H-y /\ 0 <= a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 <= τ := by exact s.ht
 have f113 : 0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) /\ 0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear * - xx;omega
 have f116 : 0 <= -τ \/ 0 <= (8*a+20*ρ-8*τ)+4*H-4*a+16 \/ 0 <= (8*a+20*ρ-8*τ)-a-16*τ-3*H+13 \/ 0 <= (8*a+20*ρ-8*τ)-3*a-32*τ+20 := by
  have hp0 (h:0<τ):=s.uv5 (by decide) h
  norm_num [ubQ.uhx,ubQ.ufX] at hp0
  clear * - hp0;omega
 have f104 : 0 <= 3-τ \/ 0 <= τ-5 \/ 0 <= (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f108 : 0 <= 7-τ \/ 0 <= τ-9 \/ 0 <= (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 <= -1-(316136*((8*a+20*ρ-8*τ))+1470912*(H)+316136*(y)-1468734*(τ)+1562000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+6291243) := by clear * - bad64;omega
 exact _goL 120 5 [(a%2),(a),(t),(H),(y),(τ),(i),(m),(τ/2),(ρ),(t/2),(φ),(((ucQ 2 τ)))] [(_le (_n 0) (_v 0)),(_le (_n 0) (_s (_n 1) (_v 0))),(_le (_n 0) (_s (_v 1) (_v 0))),(_le (_n 0) (_s (_s (_s (_m 2 (_v 2)) (_v 1)) (_v 3)) (_v 4))),(_le (_n 0) (_g (_s (_s (_s (_m 2 (_v 2)) (_v 1)) (_v 3)) (_v 4)))),(_le (_n 0) (_v 1)),(_le (_n 0) (_v 5)),(_le (_n 0) (_v 6)),(_le (_n 0) (_v 7)),(_le (_n 0) (_s (_v 5) (_m 2 (_v 8)))),(_le (_n 0) (_g (_s (_v 5) (_m 2 (_v 8))))),(_le (_n 0) (_a (_v 3) (_n 1))),(_le (_n 0) (_a (_s (_a (_m 8 (_v 1)) (_m 20 (_v 9))) (_m 8 (_v 5))) (_n 12))),(_le (_n 0) (_v 4)),(_le (_n 0) (_s (_n 1) (_v 4))),(_al (_bo (_le (_n 0) (_g (_v 5))) (_le (_n 0) (_g (_v 4)))) (_bo (_le (_n 0) (_s (_v 5) (_n 1))) (_le (_n 0) (_s (_v 4) (_n 1))))),(_al (_le (_n 0) (_s (_v 5) (_n 1))) (_le (_n 0) (_a (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 9))) (_m 8 (_v 5))) (_v 1)) (_n 13)))),(_al (_le (_n 0) (_g (_v 5))) (_al (_le (_n 0) (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 9))) (_m 8 (_v 5))) (_v 1))) (_le (_n 0) (_a (_a (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 9))) (_m 8 (_v 5))) (_m 4 (_v 1))) (_m 4 (_v 3))) (_n 16))))),(_le (_n 0) (_s (_v 2) (_m 2 (_v 10)))),(_le (_n 0) (_a (_s (_n 1) (_v 2)) (_m 2 (_v 10)))),(_le (_n 0) (_s (_a (_v 11) (_v 2)) (_m 2 (_v 10)))),(_le (_n 0) (_a (_v 11) (_n 1))),(_al (_le (_n 0) (_g (_v 5))) (_al (_le (_n 0) (_s (_g (_v 2)) (_n 1))) (_al (_le (_n 0) (_s (_s (_s (_n 1) (_v 1)) (_v 9)) (_m 6 (_v 5)))) (_al (_le (_n 0) (_s (_g (_a (_a (_a (_m 4 (_v 1)) (_m 3 (_v 4))) (_m 4 (_v 9))) (_n 1))) (_n 1))) (_al (_le (_n 0) (_s (_g (_s (_a (_v 2) (_m 4 (_v 5))) (_v 4))) (_n 1))) (_al (_le (_n 0) (_s (_g (_a (_s (_a (_v 2) (_m 4 (_v 5))) (_v 4)) (_s (_a (_a (_v 1) (_v 4)) (_v 9)) (_m 2 (_v 5))))) (_n 1))) (_al (_le (_n 0) (_s (_a (_a (_v 1) (_v 4)) (_v 9)) (_m 2 (_v 5)))) (_al (_le (_n 0) (_s (_a (_a (_a (_m 2 (_v 11)) (_m 2 (_s (_a (_a (_v 1) (_v 4)) (_v 9)) (_m 2 (_v 5))))) (_m 2 (_v 2))) (_n 3)) (_a (_m 3 (_v 1)) (_n 1)))) (_al (_le (_n 0) (_s (_a (_a (_a (_m 2 (_v 11)) (_m 2 (_s (_a (_a (_v 1) (_v 4)) (_v 9)) (_m 2 (_v 5))))) (_m 2 (_v 2))) (_n 3)) (_a (_a (_a (_m 4 (_v 1)) (_m 3 (_v 4))) (_m 4 (_v 9))) (_n 1)))) (_al (_le (_n 0) (_s (_a (_a (_a (_v 11) (_s (_a (_a (_v 1) (_v 4)) (_v 9)) (_m 2 (_v 5)))) (_v 2)) (_n 1)) (_s (_a (_v 2) (_m 4 (_v 5))) (_v 4)))) (_al (_le (_n 0) (_s (_a (_a (_a (_v 11) (_s (_a (_a (_v 1) (_v 4)) (_v 9)) (_m 2 (_v 5)))) (_v 2)) (_n 1)) (_a (_s (_a (_v 2) (_m 4 (_v 5))) (_v 4)) (_s (_a (_a (_v 1) (_v 4)) (_v 9)) (_m 2 (_v 5)))))) (_le (_n 0) (_a (_v 11) (_s (_a (_a (_v 1) (_v 4)) (_v 9)) (_m 2 (_v 5)))))))))))))))),(_al (_le (_n 0) (_g (_v 5))) (_al (_le (_n 0) (_a (_s (_a (_s (_a (_m 8 (_v 1)) (_m 20 (_v 9))) (_m 8 (_v 5))) (_m 4 (_v 3))) (_m 4 (_v 1))) (_n 16))) (_al (_le (_n 0) (_a (_s (_s (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 9))) (_m 8 (_v 5))) (_v 1)) (_m 16 (_v 5))) (_m 3 (_v 3))) (_n 13))) (_le (_n 0) (_a (_s (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 9))) (_m 8 (_v 5))) (_m 3 (_v 1))) (_m 32 (_v 5))) (_n 20)))))),(_al (_le (_n 0) (_s (_n 3) (_v 5))) (_al (_le (_n 0) (_s (_v 5) (_n 5))) (_le (_n 0) (_s (_v 12) (_v 5))))),(_le (_n 0) (_s (_g (_n 1)) (_a (_s (_a (_a (_a (_s (_a (_a (_m 316136 (_s (_a (_m 8 (_v 1)) (_m 20 (_v 9))) (_m 8 (_v 5)))) (_m 1470912 (_v 3))) (_m 316136 (_v 4))) (_m 1468734 (_v 5))) (_m 1562000 (_v 11))) (_m 56791 (_v 6))) (_m 224671 (_v 7))) (_m 1003588 (_v 0))) (_n 6291243))))] (_E (_v 10) (-1) (_W 0x14e0d09423) (_J 15 (_J 16 (_Z 15 16) (_E (_v 9) (-2) (_E (_v 2) 1 (_W 0x468150ef900cccacb) (_E (_v 10) 0 (_W 0x10804f09f) (_W 0x89a5cfaf07c5f7e989a5cf4da6973a6059a4f576233daeba36d9e4c6eeb1e934b9d35ea08699))) (_W 0xc4139dae38befd30beac7eb80c2fab1f5e31a449ae8b5c31302a1bdeba6db3d4c0ddd6a685f563d723d410eba))) (_J 22 (_Z 15 22) (_J 22 (_W 0x9022b9423) (_J 22 (_W 0x12acfe3a3055) (_J 22 (_W 0x8b46eca3055) (_J 22 (_W 0x10ec811423) (_J 22 (_W 0x8142ad3480054c8813) (_J 22 (_E (_v 8) 0 (_W 0x108ce4057) (_J 17 (_Z 15 17) (_J 17 (_J 23 (_Z 23 15) (_J 23 (_W _h0) (_J 23 (_W _h1) (_W (_x0 _h0 114 0x66ecad35c9c6ae2c2b06b87f14a1363d2ed578d8f0d5a181c58393))))) (_W _h2)))) (_J 22 (_J 17 (_Z 15 17) (_J 17 (_W 0x8afab1d38743a699fb9414c0f76b7aeaa1bdd346db3c98ddd63d5f563a674a9cd3044b9e99) (_W 0x8afab1d382e3d099fb9414c0f76b7ae48bfa93097ea69a36d9e4c6eeb1eafab1d33ea0869a))) (_J 22 (_W 0xa6973a6457d58e9e22ca815d301fda62a1bdd346db3c98ddd63d5f563a649889d319dc3699) (_J 22 (_J 17 (_Z 15 17) (_J 17 (_W _h3) (_W 0x442fab1ebc3933b4cb787c0ae0ab60dd73d2e58824cf4d1b6cf2637758fbea08699))) (_J 22 (_W 0x2217d58f5f247680ae04c0a9d729a5ce981671bf5d1b6cf2637758fbea08699) (_J 17 (_Z 15 17) (_J 17 (_J 24 (_W (_x0 _h3 146 0x174409d006d490c007d979e002c10f860151fd1)) (_J 24 (_J 23 (_Z 23 15) (_J 23 (_W 0x2505e578ab8aab1b4c23c057af0e97cf4720feeba18a8cf5d5246e260a66113a5be196b9) (_J 23 (_W (_x0 _h3 109 0x8f717548c630765e7800d666300025b66ec06a3fa200007954f)) (_W 0x2d05278592d8134b9f5c303d0fae05ac6bd7c90b72eba7038bf5d08920d2e1154c93a9922a6b9)))) (_J 23 (_Z 23 15) (_J 23 (_W (_x0 _h0 221 0x16befd1)) (_J 23 (_W (_x0 _h1 235 0xf0433)) (_W (_x0 _h0 114 0x66ecad35c9c6ae2c2b06b8ad207e363d2ed578d8f0d5a181c58393))))))) (_W 0x442fab1ebc3a1d34cfdca0a604c0a9d74fd4de9a36d9e4c6eeb1f0e97cf1e2bc699)))))))))))))))) 26 ⟨f4.1,f4.2,f5,f6.1,f6.2,f7,f8,f9,f10,f11.1,f11.2,f13,f14,f19.1,f19.2,f20,f22,f23,f26.1,f26.2,f27,f28,f39,f116,f104,bad⟩ (by decide +kernel)
private theorem uDJh {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
 0  <=  316136*((8*a+20*ρ-8*τ))+1470912*(H)+316136*(y)-1468734*(τ)+1562000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+3002490:=by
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
 have floor0:=info.floor.second lev
 have ze:=info.floor.firstEven (by omega)
 unfold zz at ze
 have f0 : 0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ /\ 0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f1 : 0 <= (a+y+ρ-2*τ)-a-y-ρ+2*τ /\ 0 <= -((a+y+ρ-2*τ)-a-y-ρ+2*τ) := by omega
 have f2 : 0 <= (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ) /\ 0 <= -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)) := by omega
 have f3 : 0 <= (a%2)-a+2*(a/2) /\ 0 <= -((a%2)-a+2*(a/2)) := by omega
 have f4 : 0 <= (a%2) /\ 0 <= 1-(a%2) := by omega
 have f5 : 0 <= a-(a%2) := by clear * - ha;omega
 have f6 : 0 <= 2*t-a-H-y /\ 0 <= -(2*t-a-H-y) := by clear * - tt0;omega
 have f7 : 0 <= a := by clear * - ha;omega
 have f8 : 0 <= τ := by clear * - ht;omega
 have f9 : 0 <= i := by clear * - hn;omega
 have f10 : 0 <= m := by clear * - mn;omega
 have f11 : 0 <= τ-2*(τ/2) /\ 0 <= -(τ-2*(τ/2)) := by clear * - dv;omega
 have f12 : 0 <= (ρ)-2*(ρ/2) /\ 0 <= 1-(ρ)+2*(ρ/2) := by omega
 have f13 : 0 <= H+1 := by clear * - mh;omega
 have f14 : 0 <= (8*a+20*ρ-8*τ)+8 := by clear * - d;omega
 have f15 : 0 <= (ucQ 2 τ) := by unfold ucQ;split_ifs <;> omega
 have f16 : 0 <= (ucQ 2 τ)-τ+2 := by unfold ucQ;split_ifs <;> omega
 have f19 : 0 <= y /\ 0 <= 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 <= -τ /\ 0 <= -y \/ 0 <= τ-1 /\ 0 <= y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0 <= -τ \/ 0 <= (8*a+20*ρ-8*τ)+4*H-4*a+12 \/ 0 <= (8*a+20*ρ-8*τ)-a-16*τ-3*H+11 \/ 0 <= (8*a+20*ρ-8*τ)-3*a-32*τ+15 := by clear * - hp;omega
 have f23 : 0 <= -τ \/ 0 <= (8*a+20*ρ-8*τ)-a \/ 0 <= (8*a+20*ρ-8*τ)-4*a+4*H+(12) := by clear * - pol;omega
 have f24 : 0 <= (8*a+20*ρ-8*τ)-a+11 \/ 0 <= (8*a+20*ρ-8*τ)-4*a+4*H+(12) := by clear * - pol;omega
 have f26 : 0 <= (8*a+20*ρ-8*τ)+7 \/ 0 <= H-a-1 /\ 0 <= τ-1 := by clear * - d pos;omega
 have f27 : 0 <= (8*a+20*ρ-8*τ)-(-3) \/ 0 <= (-5)-(8*a+20*ρ-8*τ) \/ 0 <= τ-(1) \/ 0 <= (-1)-τ \/ 0 <= a-(8) \/ 0 <= (6)-a \/ 0 <= H-5 := by clear * - first;omega
 have f31 : 0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) /\ 0 <= -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * - ze;omega
 have f32 : 0 <= (t)-2*(t/2) /\ 0 <= 1-(t)+2*(t/2) := by omega
 have f33 : 0 <= φ+t-2*(t/2) := by clear * - floor0;omega
 have f34 : 0 <= φ+1 := by clear * - floor0;omega
 have f39 : 0 <= (3*a+1)-(3*a+1) /\ 0 <= -((3*a+1)-(3*a+1)) := by omega
 have f40 : 0 <= (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1) /\ 0 <= -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)) := by omega
 have f41 : 0 <= (t+4*τ-y)-(t+4*τ-y) /\ 0 <= -((t+4*τ-y)-(t+4*τ-y)) := by omega
 have f42 : 0 <= (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ)) /\ 0 <= -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))) := by omega
 have f45 : 0 <= -τ \/ 0 <= -t-1 \/ 0 <= 1-a-ρ-6*τ \/ 0 <= -(4*a+3*y+4*ρ+1)-1 \/ 0 <= -(t+4*τ-y)-1 \/ 0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1 \/ 0 <= (a+y+ρ-2*τ) \/ 0 <= 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1) \/ 0 <= 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1) \/ 0 <= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y) \/ 0 <= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ)) \/ 0 <= φ+(a+y+ρ-2*τ) := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  .have law:=(info.law eq).second lev
   simp only[zz,root1,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98 : 0 <= (ucQ 2 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f110 : 0 <= τ-2*(τ/2) /\ 0 <= 2*(τ/2)-τ := by clear * - dv; omega
 have f111 : 0 <= 2*t-a-H-y /\ 0 <= a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 <= τ := by exact s.ht
 have f113 : 0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) /\ 0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear * - xx;omega
 have f104 : 0 <= 3-τ \/ 0 <= τ-5 \/ 0 <= (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f108 : 0 <= 7-τ \/ 0 <= τ-9 \/ 0 <= (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 <= -1-(316136*((8*a+20*ρ-8*τ))+1470912*(H)+316136*(y)-1468734*(τ)+1562000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+3002490) := by clear * - bad64;omega
 exact _goL 120 6 [(a%2),(a),(a/2),(t),(H),(y),(τ),(i),(m),(τ/2),(ρ),(ρ/2),((a+y+ρ-2*τ)/2),(t/2),(φ)] [(_le (_n 0) (_a (_s (_v 0) (_v 1)) (_m 2 (_v 2)))),(_le (_n 0) (_g (_a (_s (_v 0) (_v 1)) (_m 2 (_v 2))))),(_le (_n 0) (_v 0)),(_le (_n 0) (_s (_n 1) (_v 0))),(_le (_n 0) (_s (_v 1) (_v 0))),(_le (_n 0) (_s (_s (_s (_m 2 (_v 3)) (_v 1)) (_v 4)) (_v 5))),(_le (_n 0) (_g (_s (_s (_s (_m 2 (_v 3)) (_v 1)) (_v 4)) (_v 5)))),(_le (_n 0) (_v 1)),(_le (_n 0) (_v 6)),(_le (_n 0) (_v 7)),(_le (_n 0) (_v 8)),(_le (_n 0) (_s (_v 6) (_m 2 (_v 9)))),(_le (_n 0) (_g (_s (_v 6) (_m 2 (_v 9))))),(_le (_n 0) (_s (_v 10) (_m 2 (_v 11)))),(_le (_n 0) (_a (_s (_n 1) (_v 10)) (_m 2 (_v 11)))),(_le (_n 0) (_a (_v 4) (_n 1))),(_le (_n 0) (_a (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_n 8))),(_le (_n 0) (_v 5)),(_le (_n 0) (_s (_n 1) (_v 5))),(_al (_bo (_le (_n 0) (_g (_v 6))) (_le (_n 0) (_g (_v 5)))) (_bo (_le (_n 0) (_s (_v 6) (_n 1))) (_le (_n 0) (_s (_v 5) (_n 1))))),(_al (_le (_n 0) (_g (_v 6))) (_al (_le (_n 0) (_a (_s (_a (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_m 4 (_v 4))) (_m 4 (_v 1))) (_n 12))) (_al (_le (_n 0) (_a (_s (_s (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_v 1)) (_m 16 (_v 6))) (_m 3 (_v 4))) (_n 11))) (_le (_n 0) (_a (_s (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_m 3 (_v 1))) (_m 32 (_v 6))) (_n 15)))))),(_al (_le (_n 0) (_g (_v 6))) (_al (_le (_n 0) (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_v 1))) (_le (_n 0) (_a (_a (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_m 4 (_v 1))) (_m 4 (_v 4))) (_n 12))))),(_al (_le (_n 0) (_a (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_v 1)) (_n 11))) (_le (_n 0) (_a (_a (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_m 4 (_v 1))) (_m 4 (_v 4))) (_n 12)))),(_al (_le (_n 0) (_a (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_n 7))) (_bo (_le (_n 0) (_s (_s (_v 4) (_v 1)) (_n 1))) (_le (_n 0) (_s (_v 6) (_n 1))))),(_al (_le (_n 0) (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_g (_n 3)))) (_al (_le (_n 0) (_s (_g (_n 5)) (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))))) (_al (_le (_n 0) (_s (_v 6) (_n 1))) (_al (_le (_n 0) (_s (_g (_n 1)) (_v 6))) (_al (_le (_n 0) (_s (_v 1) (_n 8))) (_al (_le (_n 0) (_s (_n 6) (_v 1))) (_le (_n 0) (_s (_v 4) (_n 5))))))))),(_le (_n 0) (_s (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))) (_m 2 (_v 12)))),(_le (_n 0) (_g (_s (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))) (_m 2 (_v 12))))),(_le (_n 0) (_s (_v 3) (_m 2 (_v 13)))),(_le (_n 0) (_a (_s (_n 1) (_v 3)) (_m 2 (_v 13)))),(_le (_n 0) (_s (_a (_v 14) (_v 3)) (_m 2 (_v 13)))),(_le (_n 0) (_a (_v 14) (_n 1))),(_al (_le (_n 0) (_g (_v 6))) (_al (_le (_n 0) (_s (_g (_v 3)) (_n 1))) (_al (_le (_n 0) (_s (_s (_s (_n 1) (_v 1)) (_v 10)) (_m 6 (_v 6)))) (_al (_le (_n 0) (_s (_g (_a (_a (_a (_m 4 (_v 1)) (_m 3 (_v 5))) (_m 4 (_v 10))) (_n 1))) (_n 1))) (_al (_le (_n 0) (_s (_g (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5))) (_n 1))) (_al (_le (_n 0) (_s (_g (_a (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5)) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))))) (_n 1))) (_al (_le (_n 0) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6)))) (_al (_le (_n 0) (_s (_a (_a (_a (_m 2 (_v 14)) (_m 2 (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))))) (_m 2 (_v 3))) (_n 3)) (_a (_m 3 (_v 1)) (_n 1)))) (_al (_le (_n 0) (_s (_a (_a (_a (_m 2 (_v 14)) (_m 2 (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))))) (_m 2 (_v 3))) (_n 3)) (_a (_a (_a (_m 4 (_v 1)) (_m 3 (_v 5))) (_m 4 (_v 10))) (_n 1)))) (_al (_le (_n 0) (_s (_a (_a (_a (_v 14) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6)))) (_v 3)) (_n 1)) (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5)))) (_al (_le (_n 0) (_s (_a (_a (_a (_v 14) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6)))) (_v 3)) (_n 1)) (_a (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5)) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6)))))) (_le (_n 0) (_a (_v 14) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6)))))))))))))))),(_le (_n 0) (_s (_g (_n 1)) (_a (_s (_a (_a (_a (_s (_a (_a (_m 316136 (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6)))) (_m 1470912 (_v 4))) (_m 316136 (_v 5))) (_m 1468734 (_v 6))) (_m 1562000 (_v 14))) (_m 56791 (_v 7))) (_m 224671 (_v 8))) (_m 1003588 (_v 0))) (_n 3002490))))] (_E (_v 3) (-1) (_W 0x423f840fc25) (_J 19 (_E (_v 13) (-1) (_W 0x21240e7) (_J 23 (_E (_v 10) (-1) (_E (_v 11) (-1) (_E (_v 14) (-1) (_E (_v 1) 1 (_W 0x394543383be447) (_E (_v 12) 0 (_W 0x5e8050ce5486b44a88f) (_E (_s (_a (_m 2 (_v 1)) (_m 5 (_v 10))) (_m 2 (_v 6))) 0 (_E (_v 10) (-2) (_J 22 (_E (_v 3) 1 (_W 0x4681512e5c9cecacd) (_E (_v 13) 0 (_W 0x1080770e7) (_E (_s (_a (_m 2 (_v 1)) (_m 5 (_v 10))) (_m 2 (_v 6))) (-2) (_W 0xa4af0bf) (_E (_v 12) 1 (_W 0x234c287fca1e4e48f) (_E (_v 11) (-2) (_J 24 (_E (_v 2) 3 (_W 0x11a0f45b827955cccac8) (_E (_v 3) 3 (_W 0x8404f708278801) (_E (_v 13) 1 (_W 0x1080a70e7) (_E (_v 2) 4 (_W _h4) (_E (_v 4) (-1) (_E (_v 2) 5 (_E (_v 10) (-5) (_W 0x254068e707fcccac8) (_W 0x581e87d73aa76781ea0875c2e8df7ae2f8b5c33aec49d04d7222e8df75c4f3d007d5c4736d9e4c6eeb1e85d1bed79ea08699)) (_W 0x108be925c27c01)) (_W 0x22ce37eb89a5cf4c9708beac7ae1fa6973a6859a4f5729a5ce9e36d9e4c6eeb1f69f56d329a5ce99)))))) (_J 24 (_W 0xa4a70c7) (_J 24 (_Z 19 24) (_J 24 (_Z 24 8) (_J 24 (_E (_v 2) 3 (_W 0x212fc29c40) (_E (_v 13) 1 (_W 0x52538598209e5) (_E (_v 10) (-5) (_W 0x1688f525c2378447) (_W (_x0 (_x0 (_xR _h4 37 292 0x7aed8000000000001) 138 0x134e4c018f395) 4 0x1a18c6f))))) (_J 24 (_W 0x17a2df2011caae447) (_W _h5))))))) (_W 0x5cf16fd709a5cfeb8be4388aeb908beac7af09a5cfd713c59c6fd7273c5beba36d9e4c6eeb1e040b80579ea0869b)))))) (_W 0x27038beb89e117d58f5f10257a61671bd389a5ce9e36d9e4c6eeb1e2204b9ea0869b)) (_W 0x4e78b7d729a5cfebd21c4575c845f563d784d2e7eb89e2ce37ebc36d9e4c6eeb1e040b80579ea0869b)) (_W (_x0 _h5 84 0x89a5eeb9f60b01dd05aef24aef6844b68e93282a35811))))) (_E (_v 1) 1 (_W 0x394543383be447) (_E (_v 3) 0 (_W 0x4202bc209e5) (_E (_v 2) 0 (_W 0x42447c40) (_E (_v 12) 0 (_W 0x117994276c2df0cbae21aa9fd728f015ebd2dbcca135d0bf49c2ec5c52f65b30fdb16bea48dc4c14cc22690d54fd785be196b9) (_E (_v 2) 1 (_W 0xb9e2dfae303d0fd762fab1ebb5ba7375c9981e87d713c59c6fd786db3c98ddd63c41f9e0af124cc8d7473c5beb8) (_E (_v 3) 1 (_W 0x8404cf08278801) (_J 22 (_E (_v 13) 0 (_W 0x10807f0e7) (_E (_v 1) 4 (_W (_x0 (_xR _h4 37 156 0x2485f002ea4b0000a08a9c80b0fb597998ef065addf60000007) 1 0x6d0c6379)) (_E (_v 12) 1 (_W 0x5e80513e5486b44a88f) (_E (_s (_a (_m 2 (_v 1)) (_m 5 (_v 10))) (_m 2 (_v 6))) (-1) (_J 24 (_W 0xa4bf0c7) (_J 24 (_W 0x5e8672a11ca80710a1bd6847) (_J 24 (_Z 19 24) (_J 24 (_Z 24 8) (_J 24 (_W 0x1497e10b7) (_J 24 (_W 0x381e87eb88e2fab1ebb5ba7375c9981e87d7073c5beb88e2ce37ebc36d9e4c6eeb1e20fcf0579ea0869b) (_W (_x0 _h5 208 0x115c4f206741)))))))) (_W (_x0 _h5 84 0x89a5eeb9f204b44c979e324aef6844b68e93282a35811)))))) (_W 0x790bdd307a821ebc2fab1f5e8447354e3c4b840268b349ed72508a69e6db3d4c0ddd6a69c85ed383d410eb9))))))))) (_W 0x1080b706f)) (_W _h6)) (_Z 19 36))) (_J 23 (_E (_v 9) 0 (_W 0x108fe6067) (_J 31 (_Z 19 31) (_J 31 (_Z 31 33) (_J 31 (_W 0x7fc76541f82fbf8ec283f) (_J 31 (_W 0x8d0164d0fc17f2c283f) (_J 31 (_W 0x39210673245f) (_J 31 (_W 0xaf8e4a89507e0bf34c283f) (_J 31 (_E (_v 3) 1 (_W _h7) (_E (_v 13) 0 (_W 0x10803f0e7) (_J 21 (_Z 19 21) (_J 21 (_E (_v 1) 3 (_W (_x2 _h7 149 0xa82a4fae571ba80000ae72ed5b04e45397e1debe4003532c0fe5da4498d005 29 0x25f26c003)) (_E (_v 2) 1 (_W 0x42045c40) (_J 20 (_Z 19 20) (_J 20 (_E (_v 3) 2 (_W _h8) (_E (_v 12) 0 (_E (_v 3) 3 (_E (_v 10) (-1) (_W 0x4684467543f4c2944f2d) (_W 0x283f3c0ba102e015c3f00f401f2e05f563d717c87115d75cb57c9c36d9e4c6eeb1ea05c0135ea0869b)) (_W 0x1646bb676c4f6f1c3106379b629b5bbfdb11c88ee4d703573324d9727df276c3f17ff58f6c308707ae8c8d76cdb4d663b7edb)) (_W (_x0 _h5 84 0x1303d0f5e902e01ae822fab1e9d0fcb080097c9b5ca5e65e042d3f293084fce613)))) (_J 20 (_W 0x89a5cfae5b62a0d741e2fbf4c4d2e7a623a6973a70805e3d766d8a82b836d9e4c6eeb1e934b9d35ea0869b) (_W 0x2a37be992fab1f5c883f3c1b6842fab1eb88e9a5ce99717df4d5437ba6e0fcf05706db3c98ddd63d5f563a6b3094d3251bde99)))))) (_E (_v 1) 3 (_W (_x2 _h7 149 0xa82a4fae571ba80000ae72ed5b04e45397e1debe4003532c0fe5da4498d005 29 0x25f26c003)) (_E (_v 2) 1 (_W 0x42045c40) (_E (_v 3) 2 (_W (_x0 _h8 194 0xf000000003)) (_E (_v 12) 0 (_E (_v 6) 2 (_W 0x4be68f5703efa7eb91ea0875c0849edaec52461d72117d58f5dfdf4fa71671bd315cdb67931bbac787fea08699) (_E (_v 9) 1 (_W 0x1080ef067) (_W (_x0 (_x0 (_x0 _h2 209 0x12058822c5a74e175d2959fe8910bf) 117 0x1) 1 0x1)))) (_W (_x0 _h5 84 0x1303d0f5e902e01ae822fab1e9d0fcb080317c9b5c65e65e042d3f293084fce613)))))))))) (_J 31 (_E (_v 10) 0 (_J 21 (_Z 19 21) (_J 21 (_W 0x441d443db035d91b6daa8536b775c4f26973f5d6c3f07ae926c31d77aec8dab817ff585c308702694daddd74d663b6bb) (_E (_v 14) 1 (_W (_x0 _h6 63 0x1150deaddfe0ccd8d1c0058fba3692dbb0369705f2815f5e7cbe5d610966bd774588f8a961)) (_W (_x0 _h5 83 0x22fab1ebc1ae6eeb777f02191d3a1611bf729c2beb124e2d9))))) (_W _h9)) (_J 31 (_W 0x516540d704e17e984c44f4c02fab1d30fd80fed30fe0933d36459502b836d9e4c6eeb1eb933bd35ea0869b) (_J 31 (_J 22 (_J 21 (_Z 19 21) (_J 21 (_W 0x11f1dab36d070607a1f5c6aaf17ae239cf16faea08f9dd742478d7edbf8ed595c1648892e2d0fa93b8e26e6bb) (_W 0x2534ba16da284780af5c473a5f3c5558da6a02229d7431519ebb14d2e856c5246e260a66113a5be196bb))) (_W (_x0 _h5 84 0x7787c0d74017d58d4d42b187297a105c2b82b4043284b930fbdd6613))) (_J 31 (_W (_x0 _h5 84 0x323b406ba009fbbaf6ea4e24b78aad3e24a74e2e5910dc3fe613)) (_J 21 (_Z 19 21) (_J 21 (_E (_s (_a (_m 2 (_v 1)) (_m 5 (_v 10))) (_m 2 (_v 6))) 0 (_W (_x0 _h5 84 0x4aab1bd703ee506ba02afd122179795fa5c65f41004200310402b6ba603)) (_J 20 (_Z 19 20) (_J 20 (_E (_v 2) 1 (_E (_v 3) 1 (_W 0x8e4cefae7a1d3d303ee506ba00beac7ae33a5adba6892fabd77f72829836d9e4c6eeb1ef933bd33ea0869b) (_W (_x2 _h4 153 0x4b31b8ccf1d9d70d56909f58ed0b1953d9b269410f3e2f2f9385c1b64fdedf 11 0xad78e000ddb59))) (_E (_v 10) (-1) (_W (_x0 _h5 84 0x27bc13eba4ae034c2486473cd71202667205a8474b3b0bd36fe685e603)) (_W 0x33a7926b818b7ed5e242fab1fae27b5557269302a7d74b38dfebcdb67b4c1bbada74c39461738b7ec99))) (_J 20 (_W 0x162a65b36d070607a1f5c6aaf17ae279cf16fae487115d743a2debedb31532d96c1648892e2d0fa93b8e26e6bb) (_W 0x2a4f0b26da68607a1f5c0b58d7ae2789a5cfae5216e5d74e0717ebb293c2c96c08920d2e1154c93a9922a6bb))))) (_E (_v 4) (-1) (_E (_v 1) 0 (_W 0x47674cd723ee506ba00beac7ae1f9d0e9a704c0a9d742ce37ebbfb9414c1b6cf2637758f9ea0869c) (_E (_v 3) 0 (_W 0x420412e09e5) (_E (_v 2) 0 (_W 0x840484782f8840) (_E (_v 1) 2 (_W 0x7c578d303d410ebb1f72835d005f563d713ce874d3426054eba7ea6f4dfdca0a60db67931bbac787fea08699) (_E (_v 3) 1 (_W 0x420a12e09e5) (_E (_v 2) 1 (_W 0x840604782f8840) (_E (_v 3) 2 (_W 0x11e2bc75c0f5043af87dca0d74017d58f5c4f3a1d34d1f661a685c014d77f72829836d9e4c6eeb1efc578d37ea08699) (_W 0x881700fb7888ee4d763438071ad713a7926b88e83f3c0ba1145dfb6c3f36d9ef5c6eeb7a6a05c03d75ea087ebb)))))))) (_E (_s (_a (_m 2 (_v 1)) (_m 5 (_v 10))) (_m 2 (_v 6))) (-2) (_W 0xa46f0bf) (_E (_v 2) 0 (_W 0x8e4cefae459c6fd703ee506ba00beac7ae1f9d0e9a704c0a9d7df72829836d9e4c6eeb1f47674cd75c99de98) (_W 0xba5f9e5fa9bd303ee506ba00beac7ae279d0e9a684c0a9d7df72829836d9e4c6eeb1f7c578d3274be79)))))))))))))))))) (_E (_v 9) 0 (_W 0x1090e6067) (_J 31 (_Z 19 31) (_J 31 (_Z 31 33) (_J 31 (_W 0xff8f0a87723f8ec283f) (_J 31 (_W 0x11a22c9a3b932c283f) (_J 31 (_W 0x235021f90d96125) (_J 31 (_W 0xaf8e4091507e058934d68815) (_J 31 (_W (_x0 _h5 84 0xa570c1aec04ad07eba06a8d7aae38b5255e911ec0447250937b1a22613)) (_J 31 (_W 0x8fb941aec17d58e987f50dee9c1eed6f5c9d0e9a73ee505306db3c98ddd63ca5fa9a62fab1d33ea0869c) (_J 31 (_W 0xa2ca81ae534b9d320beac74c3fa86f74f301fda708b2a05706db3c98ddd63ce748fa62fab1d35ea0869b) (_J 31 (_W _ha) (_J 31 (_W (_x0 (_x0 (_xL _ha 4 306 0x4fc5) 132 0x1ced48001dccd0004fc5) 0 0x250f52e094a8ef2b)) (_W (_x0 _ha 117 0x39fd056d0b0b546bd4fe738b5255fafa074a55379cf5a0b6c01))))))))))))))))) 33 ⟨f3.1,f3.2,f4.1,f4.2,f5,f6.1,f6.2,f7,f8,f9,f10,f11.1,f11.2,f12.1,f12.2,f13,f14,f19.1,f19.2,f20,f21,f23,f24,f26,f27,f31.1,f31.2,f32.1,f32.2,f33,f34,f45,bad⟩ (by decide +kernel)
private theorem uDJi {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
 0  <=  316136*((8*a+20*ρ-8*τ))+1470912*(H)+316136*(y)-1468734*(τ)+1562000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))-283376*(if (1:ℤ) <= a then (1:ℤ) else 0)+0:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl
 have hp:=s.umi
 have floor0:=info.floor.second lev
 have ze:=info.floor.firstEven (by omega)
 unfold zz at ze
 have f0 : 0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ /\ 0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f1 : 0 <= (a+y+ρ-2*τ)-a-y-ρ+2*τ /\ 0 <= -((a+y+ρ-2*τ)-a-y-ρ+2*τ) := by omega
 have f2 : 0 <= (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ) /\ 0 <= -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)) := by omega
 have f3 : 0 <= (a%2)-a+2*(a/2) /\ 0 <= -((a%2)-a+2*(a/2)) := by omega
 have f4 : 0 <= (a%2) /\ 0 <= 1-(a%2) := by omega
 have f5 : 0 <= a-(a%2) := by clear * - ha;omega
 have f6 : 0 <= 2*t-a-H-y /\ 0 <= -(2*t-a-H-y) := by clear * - tt0;omega
 have f7 : 0 <= a := by clear * - ha;omega
 have f8 : 0 <= τ := by clear * - ht;omega
 have f9 : 0 <= i := by clear * - hn;omega
 have f10 : 0 <= m := by clear * - mn;omega
 have f11 : 0 <= τ-2*(τ/2) /\ 0 <= -(τ-2*(τ/2)) := by clear * - dv;omega
 have f13 : 0 <= H := by clear * - mh;omega
 have f14 : 0 <= (8*a+20*ρ-8*τ) := by clear * - d;omega
 have f15 : 0 <= (ucQ 2 τ) := by unfold ucQ;split_ifs <;> omega
 have f16 : 0 <= (ucQ 2 τ)-τ+2 := by unfold ucQ;split_ifs <;> omega
 have f19 : 0 <= y /\ 0 <= 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 <= -τ /\ 0 <= -y \/ 0 <= τ-1 /\ 0 <= y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0 <= -τ \/ 0 <= (8*a+20*ρ-8*τ)+4*H-4*a+(-4) \/ 0 <= (8*a+20*ρ-8*τ)-a-16*τ-3*H+3 \/ 0 <= (8*a+20*ρ-8*τ)-3*a-32*τ+5 := by clear * - hp;omega
 have f22 : 0 <= τ-1 \/ 0 <= (8*a+20*ρ-8*τ)-a+0 := by clear * - pol;omega
 have f26 : 0 <= -a /\ 0 <= -(if (1:ℤ) <= a then (1:ℤ) else 0) \/ 0 <= a-1 /\ 0 <= (if (1:ℤ) <= a then (1:ℤ) else 0)-1 /\ 0 <= 1-(if (1:ℤ) <= a then (1:ℤ) else 0) := by split_ifs <;> omega
 have f27 : 0 <= 1-(if (1:ℤ) <= a then (1:ℤ) else 0) := by split_ifs <;> omega
 have f28 : 0 <= (8*a+20*ρ-8*τ)-1 \/ 0 <= -τ \/ 0 <= H-a-1 := by clear * - pos d;omega
 have f35 : 0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) /\ 0 <= -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * - ze;omega
 have f36 : 0 <= (t)-2*(t/2) /\ 0 <= 1-(t)+2*(t/2) := by omega
 have f37 : 0 <= φ+t-2*(t/2) := by clear * - floor0;omega
 have f38 : 0 <= φ+1 := by clear * - floor0;omega
 have f39 : 0 <= ((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2) /\ 0 <= 1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2) := by omega
 have f40 : 0 <= ((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2) /\ 0 <= -(((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)) := by omega
 have f42 : 0 <= (((a+y+ρ-2*τ+t)/2)+t)-2*(((a+y+ρ-2*τ+t)/2+t)/2) /\ 0 <= 1-(((a+y+ρ-2*τ+t)/2)+t)+2*(((a+y+ρ-2*τ+t)/2+t)/2) := by omega
 have f43 : 0 <= (3*a+1)-(3*a+1) /\ 0 <= -((3*a+1)-(3*a+1)) := by omega
 have f44 : 0 <= (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1) /\ 0 <= -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)) := by omega
 have f45 : 0 <= (t+4*τ-y)-(t+4*τ-y) /\ 0 <= -((t+4*τ-y)-(t+4*τ-y)) := by omega
 have f46 : 0 <= (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ)) /\ 0 <= -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))) := by omega
 have f48 : 0 <= -τ \/ 0 <= -t-1 \/ 0 <= 1-a-ρ-6*τ \/ 0 <= -(4*a+3*y+4*ρ+1)-1 \/ 0 <= -(t+4*τ-y)-1 \/ 0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1 \/ 0 <= (a+y+ρ-2*τ)+t \/ 0 <= 2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  .have law:=(info.law eq).parity.2
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f49 : 0 <= -τ \/ 0 <= -t-1 \/ 0 <= 1-a-ρ-6*τ \/ 0 <= -(4*a+3*y+4*ρ+1)-1 \/ 0 <= -(t+4*τ-y)-1 \/ 0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1 \/ 0 <= (a+y+ρ-2*τ) \/ 0 <= 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1) \/ 0 <= 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1) \/ 0 <= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y) \/ 0 <= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ)) \/ 0 <= φ+(a+y+ρ-2*τ) := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  .have law:=(info.law eq).second lev
   simp only[zz,root1,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98 : 0 <= (ucQ 2 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f110 : 0 <= τ-2*(τ/2) /\ 0 <= 2*(τ/2)-τ := by clear * - dv; omega
 have f111 : 0 <= 2*t-a-H-y /\ 0 <= a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 <= τ := by exact s.ht
 have f113 : 0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) /\ 0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear * - xx;omega
 have f104 : 0 <= 3-τ \/ 0 <= τ-5 \/ 0 <= (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f108 : 0 <= 7-τ \/ 0 <= τ-9 \/ 0 <= (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 <= -1-(316136*((8*a+20*ρ-8*τ))+1470912*(H)+316136*(y)-1468734*(τ)+1562000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))-283376*(if (1:ℤ) <= a then (1:ℤ) else 0)+0) := by clear * - bad64;omega
 exact _goL 120 6 [(a%2),(a),(a/2),(t),(H),(y),(τ),(i),(m),(τ/2),(ρ),(((if (1:ℤ) <= a then (1:ℤ) else 0))),((a+y+ρ-2*τ)/2),(t/2),(φ),((a+y+ρ-2*τ+t)/2),(((a+y+ρ-2*τ+t)/2+t)/2)] [(_le (_n 0) (_a (_s (_v 0) (_v 1)) (_m 2 (_v 2)))),(_le (_n 0) (_g (_a (_s (_v 0) (_v 1)) (_m 2 (_v 2))))),(_le (_n 0) (_v 0)),(_le (_n 0) (_s (_n 1) (_v 0))),(_le (_n 0) (_s (_v 1) (_v 0))),(_le (_n 0) (_s (_s (_s (_m 2 (_v 3)) (_v 1)) (_v 4)) (_v 5))),(_le (_n 0) (_g (_s (_s (_s (_m 2 (_v 3)) (_v 1)) (_v 4)) (_v 5)))),(_le (_n 0) (_v 1)),(_le (_n 0) (_v 6)),(_le (_n 0) (_v 7)),(_le (_n 0) (_v 8)),(_le (_n 0) (_s (_v 6) (_m 2 (_v 9)))),(_le (_n 0) (_g (_s (_v 6) (_m 2 (_v 9))))),(_le (_n 0) (_v 4)),(_le (_n 0) (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6)))),(_le (_n 0) (_v 5)),(_le (_n 0) (_s (_n 1) (_v 5))),(_al (_bo (_le (_n 0) (_g (_v 6))) (_le (_n 0) (_g (_v 5)))) (_bo (_le (_n 0) (_s (_v 6) (_n 1))) (_le (_n 0) (_s (_v 5) (_n 1))))),(_al (_le (_n 0) (_g (_v 6))) (_al (_le (_n 0) (_a (_s (_a (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_m 4 (_v 4))) (_m 4 (_v 1))) (_g (_n 4)))) (_al (_le (_n 0) (_a (_s (_s (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_v 1)) (_m 16 (_v 6))) (_m 3 (_v 4))) (_n 3))) (_le (_n 0) (_a (_s (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_m 3 (_v 1))) (_m 32 (_v 6))) (_n 5)))))),(_al (_le (_n 0) (_s (_v 6) (_n 1))) (_le (_n 0) (_a (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_v 1)) (_n 0)))),(_al (_bo (_le (_n 0) (_g (_v 1))) (_le (_n 0) (_g (_v 11)))) (_bo (_le (_n 0) (_s (_v 1) (_n 1))) (_bo (_le (_n 0) (_s (_v 11) (_n 1))) (_le (_n 0) (_s (_n 1) (_v 11)))))),(_le (_n 0) (_s (_n 1) (_v 11))),(_al (_le (_n 0) (_s (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6))) (_n 1))) (_al (_le (_n 0) (_g (_v 6))) (_le (_n 0) (_s (_s (_v 4) (_v 1)) (_n 1))))),(_le (_n 0) (_s (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))) (_m 2 (_v 12)))),(_le (_n 0) (_g (_s (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))) (_m 2 (_v 12))))),(_le (_n 0) (_s (_v 3) (_m 2 (_v 13)))),(_le (_n 0) (_a (_s (_n 1) (_v 3)) (_m 2 (_v 13)))),(_le (_n 0) (_s (_a (_v 14) (_v 3)) (_m 2 (_v 13)))),(_le (_n 0) (_a (_v 14) (_n 1))),(_le (_n 0) (_s (_a (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))) (_v 3)) (_m 2 (_v 15)))),(_le (_n 0) (_a (_s (_n 1) (_a (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))) (_v 3))) (_m 2 (_v 15)))),(_le (_n 0) (_s (_a (_v 15) (_v 3)) (_m 2 (_v 16)))),(_le (_n 0) (_a (_s (_n 1) (_a (_v 15) (_v 3))) (_m 2 (_v 16)))),(_al (_le (_n 0) (_g (_v 6))) (_al (_le (_n 0) (_s (_g (_v 3)) (_n 1))) (_al (_le (_n 0) (_s (_s (_s (_n 1) (_v 1)) (_v 10)) (_m 6 (_v 6)))) (_al (_le (_n 0) (_s (_g (_a (_a (_a (_m 4 (_v 1)) (_m 3 (_v 5))) (_m 4 (_v 10))) (_n 1))) (_n 1))) (_al (_le (_n 0) (_s (_g (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5))) (_n 1))) (_al (_le (_n 0) (_s (_g (_a (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5)) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))))) (_n 1))) (_al (_le (_n 0) (_a (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))) (_v 3))) (_le (_n 0) (_s (_s (_m 2 (_v 15)) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6)))) (_v 3)))))))))),(_al (_le (_n 0) (_g (_v 6))) (_al (_le (_n 0) (_s (_g (_v 3)) (_n 1))) (_al (_le (_n 0) (_s (_s (_s (_n 1) (_v 1)) (_v 10)) (_m 6 (_v 6)))) (_al (_le (_n 0) (_s (_g (_a (_a (_a (_m 4 (_v 1)) (_m 3 (_v 5))) (_m 4 (_v 10))) (_n 1))) (_n 1))) (_al (_le (_n 0) (_s (_g (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5))) (_n 1))) (_al (_le (_n 0) (_s (_g (_a (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5)) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))))) (_n 1))) (_al (_le (_n 0) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6)))) (_al (_le (_n 0) (_s (_a (_a (_a (_m 2 (_v 14)) (_m 2 (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))))) (_m 2 (_v 3))) (_n 3)) (_a (_m 3 (_v 1)) (_n 1)))) (_al (_le (_n 0) (_s (_a (_a (_a (_m 2 (_v 14)) (_m 2 (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))))) (_m 2 (_v 3))) (_n 3)) (_a (_a (_a (_m 4 (_v 1)) (_m 3 (_v 5))) (_m 4 (_v 10))) (_n 1)))) (_al (_le (_n 0) (_s (_a (_a (_a (_v 14) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6)))) (_v 3)) (_n 1)) (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5)))) (_al (_le (_n 0) (_s (_a (_a (_a (_v 14) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6)))) (_v 3)) (_n 1)) (_a (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5)) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6)))))) (_le (_n 0) (_a (_v 14) (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6)))))))))))))))),(_le (_n 0) (_s (_g (_n 1)) (_a (_s (_s (_a (_a (_a (_s (_a (_a (_m 316136 (_s (_a (_m 8 (_v 1)) (_m 20 (_v 10))) (_m 8 (_v 6)))) (_m 1470912 (_v 4))) (_m 316136 (_v 5))) (_m 1468734 (_v 6))) (_m 1562000 (_v 14))) (_m 56791 (_v 7))) (_m 224671 (_v 8))) (_m 1003588 (_v 0))) (_m 283376 (_v 11))) (_n 0))))] (_J 20 (_E (_v 14) (-1) (_E (_v 13) (-1) (_W 0x522f845709425) (_J 17 (_W 0x1119ed75c2ce37fae05437bd708a5de9803f2ce37f5f12e101ae859a4f5749a5ce9b36d9e4c6eeb1e859c6fd73ea0869c) (_E (_v 9) 0 (_W 0x1096e4067) (_J 34 (_Z 17 34) (_J 34 (_W 0x902539425) (_J 34 (_W 0xff8f4a89f13f8ec283f) (_J 34 (_W 0x11a02d1a4f8b2c283f) (_J 34 (_W 0x72420460572245f) (_J 34 (_W 0x57c72f40a91562a19c534c283f) (_J 34 (_W (_x2 _h7 149 0x220fcf06d959c6a3ad6551f5a1de4d673305d75b15ae31268b85c64320024498d007 29 0x25f26c003)) (_J 34 (_W 0x8f70dc9b69a516bd702b3d5eb8687038bf5c8f1388bb76ce72d3a6bdc372570224834b8455324ce9ad5a61c0e2fd729922a6bc) (_J 34 (_W 0x9aa9bc9b60607a1d72d28b5eb8159eaf5c34381c5fae4f91abb3ae86aa6f25b0224834b8455324c8b38dfae1c0e2fd749922a6bb) (_J 34 (_W (_x0 _h6 63 0xa05dc41b65671bfd70eb1046a6c2f9d6f3c2f50519f269afae10669ee011d487ede14cc1696abd774588f8a961)) (_J 34 (_W 0x394208f2245f) (_W (_x2 _h7 149 0x220fcf06d959c6a3ad551305a1de4d673305d75b15ae31268b85c64320024498d007 29 0x25f26c003)))))))))))))))) (_J 17 (_W 0x45f563d708a5de98077f50434d0b349eae534b9d309a5ce981671bf5d1b6cf2637758f9ea0869c) (_J 22 (_J 18 (_Z 17 18) (_J 18 (_E (_v 3) 0 (_W 0x840639425) (_E (_v 6) 1 (_W 0x8b349eae0b38dfd722fab1eb8452ef4c033a6973a6497080d76233daebd36d9e4c6eeb1e859c6fd73ea0869c) (_J 34 (_Z 17 34) (_J 34 (_Z 34 39) (_J 34 (_W 0x2fe3d2a17c1dc283f) (_J 34 (_W 0x1c9166d17c1dc283f) (_J 34 (_W 0x290408f087) (_J 34 (_W 0x6681542a17c1dc283f) (_J 34 (_W (_x0 _h6 63 0x183f3c4ddfe0ccd8d785bdbfbebda829c5c55ed8bbf8e83518bf113044e61d774588f8a961)) (_J 34 (_E (_v 15) (-1) (_J 33 (_Z 17 33) (_J 33 (_Z 33 39) (_J 33 (_W 0x2fe3e2a15c1dc283f) (_J 33 (_W 0x1c9168d15c1dc283f) (_J 33 (_W 0x2905087087) (_J 33 (_W 0x6681552a15c1dc283f) (_J 33 (_W _hb) (_E (_v 12) (-2) (_W 0x44e9e49db42a1bdfeda452eff5c0d0beac7f5c4f9d3c935ca0fcf02e69a48cd763f413d6dd36d9ef5c6eeb7a6859c6ffdb3ea087ebc) (_W 0x1c0f43f5cc1f9e0ae0b38dfd722fab1eb8452ef4c02fb03d0fae97e938d76e431eebd36d9e4c6eeb1e859c6fd73ea0869c))))))))) (_W (_x0 _hb 231 0x2381c5fe2371e967c0f16630acb6b2405193bb19da2e9))) (_J 34 (_W (_x0 _h6 63 0x1274b692178a5ca0029675e4f57ee981a62116340cde716ba0db7ae21d774588f8a961)) (_J 34 (_W (_x0 _h6 63 0x16f0fd94291a69d9d4ba03ffe368898b0309076c683d24000bf1de404e61d774588f8a961)) (_J 34 (_W (_x0 _h6 63 0x148ed594291a69d9d4ba03ffe368898b0309705f283cb2788bf07eb60e61d774588f8a961)) (_W (_x0 _h6 63 0x1fb9195291a69d9d4ba03ffe368898b0309076c683d24000bf07eb60e61d774588f8a961))))))))))))))) (_J 18 (_W (_x2 _ha 113 0x3bea45a5281c3f48f23d1c42bf8ed9fd90e74ac924274be5f601 41 0x19ec5)) (_W (_x2 _ha 113 0x3bea45a5281c3f48f23d1c42bf8ed9fd90e620a42427797e3e01 41 0xcb8f))))) (_J 22 (_Z 17 22) (_E (_v 10) 0 (_W 0x4a897caca077) (_J 34 (_Z 17 34) (_J 34 (_W 0x8c2539425) (_J 34 (_W 0x12043c44f03f) (_J 34 (_W 0xa41586ba43f) (_J 34 (_W (_x2 _h9 157 0x2303d0fed8c26aac01acb20a21bc10f54a256630c732e3e25e8221 33 0x35094680262564201)) (_J 34 (_W 0x210308be4489e925) (_J 34 (_W 0x507e781722fab1eb8452ef4c007a00f9717c59c6fd7a335aacbd36d9e4c6eeb1e7ce1f135ea0869c) (_J 34 (_E (_s (_a (_v 3) (_m 4 (_v 6))) (_v 5)) 8 (_W (_x2 _h9 157 0x3aaaba9813b41f658d2e4a2f6e8ea11928030d2dccc40f50f76201 42 0x16696b40006ab6f)) (_E (_v 14) 0 (_W 0x7555753307e782ba8a5df4c040f401f2e2ff31a0275476bb17adb67a981bbad4c9e789c2e07a00f9723d410ebc) (_E (_v 6) 2 (_W 0x4f401f5702fab1eb9607a1f5c26973a6514bbd3015e2ce37eba36d9e4c6eeb1e45d1bed75ea0869c) (_W 0xfdca0a7514bbd300beac74c5fa86f74e8f76b7ae4e874d366db3c98ddd63ca5fa9a62fab1d33ea0869c)))) (_J 34 (_W (_x2 _h9 157 0x115be9136c0838f33d19f6f80286abead6bef994adad16f3b962e227 83 0xa64b)) (_J 34 (_W 0x2205dc40d92900705c67c67a60a07a00f9717d0d54fd7a5d0f8abda48dc4c14cc2265aaa7d1745be196bc) (_J 34 (_W 0x381e87eb9112ae05c452efa60207a00f9717cb38dfd7a29b4dcbd6db3d4c0ddd6a656dc5dd743d410ebc) (_W (_x0 _h9 33 0xacb20a21bc0860daa56638a742a3fdb6ed574dcd1a8c561e7c292c4b0421b385003)))))))))))))))))) (_E (_v 3) 0 (_W 0x424790207e5) (_J 17 (_E (_v 12) 0 (_W 0x5e87f2a614968950077) (_E (_v 1) 2 (_W (_x2 _h6 153 0xa82a4fae303d0eb7745c42634da599fee95a2262c059801fbca95292101 62 0x327ad7c01)) (_E (_v 3) 1 (_W 0x42033c207e5) (_E (_v 13) 0 (_W 0x10807f0d7) (_J 19 (_Z 17 19) (_E (_v 2) 1 (_W (_x0 _h4 155 0x4b38defbe68a3fc7622f70da5a0a01142868702241fb4bda80bd81534d0482624b7)) (_E (_s (_a (_a (_v 1) (_v 5)) (_v 10)) (_m 2 (_v 6))) 3 (_W 0x47008b3db031c4dced826bb09f6c3f0e0fc4d7613dba706c5eb9551deb5c9f82e52b6458fb1bdb311b52eba2c91125c5a1f526a6bb09d798e26e6b9) (_E (_s (_a (_m 2 (_v 1)) (_m 5 (_v 10))) (_m 2 (_v 6))) 1 (_W 0x10e0dad27ca2be447) (_E (_v 16) 2 (_W 0x245cda7ed91ad09af6cc780afaed95341d765422e6d3ed98b9b4f5d23c057af73e33d30ffc3f77d75491b898299844c0c5eda2b6ab6a27d725be196bb) (_E (_v 2) 2 (_W 0x4a65df9db034a2d7edb2cb06df6d8b8ca2bb6c59e945afae5a516bd722cb06dedd40dc0f5ca18c0dae69eec857c66d8a0b8cff984d0a8551fb688c9bfbdb429977e6d8) (_E (_v 3) 3 (_W 0x114fab75c0f5043ae33985f563d7c8a5de994d2e74c8b349eae7d410d3241de36ba36d9e4c6eeb1ee9f56d37ea08699) (_E (_v 2) 3 (_W 0x1233daf5c1671bfae2788cf6baecc2fab1ebe452ef4ca6973a6459a4f57c6db3c98ddd63d0b38dfae883bc6d74233daeb8) (_E (_v 3) 4 (_W 0x114fab75c0f5043ae3b985f563d7c8a5de994d2e74c8b349eae7d410d3241de36ba36d9e4c6eeb1ee9f56d37ea08699) (_W 0x66973d31fcc2fab1ebe452ef4ca6973a6459a4f576233daeba36d9e4c6eeb1e934b9d35ea0869b)))))))))))))) (_J 22 (_J 18 (_Z 17 18) (_J 18 (_E (_v 9) 0 (_W 0x1096e4067) (_J 34 (_Z 17 34) (_J 34 (_Z 34 38) (_J 34 (_W 0x7fc7a542f8428477f1c5f) (_J 34 (_W 0x8d0168d17c21423e45f) (_J 34 (_W 0x392308f2245f) (_J 34 (_W 0x15f1c0142a1bd0892266a815) (_J 34 (_E (_v 2) 0 (_W 0x2e78b7eb8107e7836e0181e87d7a2fab1ebe452ef4e2dd39bae859c6fd7307e782b836d9e4c6eeb1f524cc8d7473c5beb8) (_E (_v 16) 0 (_W 0x72224b02524243943f2a2829) (_E (_v 1) 2 (_W 0x14933235c8f5043ae041f9e0db80607a1f5e8beac7af914bbd38b74e6eba1671bf5cc1f9e0ae0db67931bbac787fea08699) (_E (_v 13) 0 (_W 0x290306708ce07e5) (_W 0x45f347bdb0447726b87e3438071ad7b7de00eb8be68f75ea2977fae907e78173e444cebd36d9ef5c6eeb7a697cd1ed75ea087ebb))))) (_J 34 (_E (_v 16) 0 (_J 33 (_Z 17 33) (_J 33 (_Z 33 38) (_J 33 (_W 0x2b44aad501a3913f289409f962f855) (_J 33 (_W 0x11a265523252279912043f8d) (_J 33 (_W 0x39240872245f) (_J 33 (_W 0x40a950ce844134e21f815) (_J 33 (_E (_v 3) 1 (_W (_x2 _h7 150 0x632fcbf95ab82487dbe2760ea793c15ea7387a550586c881f0007cc0d801 41 0x5f80b)) (_W 0x9944a5db609d3c93db68a5dfeb91a17d58feb913a79276cce9e49ae1fa0fcf02e539c82d763f413d6dd36d9ef5c6eeb7a6859c6ffdb5ea087ebb)) (_E (_v 6) 2 (_E (_v 12) (-1) (_W 0x5e82d22a1dca88428a7) (_W (_x2 _h7 215 0x221c457ed99a5cff5c083f3c1b7024d3942e3b8eefcae4a5c476fd5faefc0fd2a82c3 150 0x1))) (_W 0xc6316cae28036fd76706c5eb90e135d84eb828036f5c28036fae2f8ca6b8bb64c4dfbd7225c0c2edd2c91125c5a1f52697b9bfd758e26e6bb))))))))) (_E (_v 10) 0 (_W 0x13226fb5ca3c8d9af017d58e98be7041098452ef4d150dea647bb5bd784791b2b836d9e4c6eeb1eafab1d35ea0869b) (_W 0x1107e7836c398d03aec452efd72905d3a78ba398d035c8e6340ae086f1530fd49b2e97780f8b6bddb67b4c1bbada69671bfd747a821ebb))) (_J 34 (_W (_x2 _ha 129 0xa2ca81ae1348210c8ce6e92ef32cdb9a4a3ce456d8c4a040200dc024dc5 29 0x679c1001)) (_J 34 (_W (_x0 _h5 84 0xef0f81af002fab1eb8ce8a5ff8fefd062163645cab82b4042d19f932fbdd6613)) (_J 34 (_W (_x0 _h5 84 0xc8ed01af002fab1eb8ce8a5deb9049e10022dafe5ca5f4100424811932dc3fe613)) (_W (_x0 _h5 84 0x8fb941af002fab1eb8ce8a7cfe562aad42e83608578b34e16306a420b6ba603)))))))))))))) (_J 18 (_W (_x0 _h5 85 0x534b9d36617d58e579c3b00956d7f2e593f927187a3d288581c4809)) (_W (_x0 _h5 85 0x534b9d36617d58e579c3b0097c7eb2e593f9271329552884151ac09))))) (_J 22 (_Z 17 22) (_E (_v 9) 0 (_W 0x1096e4067) (_J 34 (_Z 17 34) (_J 34 (_Z 34 38) (_J 34 (_W 0xff8f4a86f0aa27f1c5f) (_J 34 (_W 0x11a02d1a378551645f) (_J 34 (_W 0x235422f842c99a5) (_J 34 (_W 0xaf8e00a150be0456a8a6a815) (_J 34 (_W (_x0 _h5 84 0x14ae1835e0095a0fd7a2fab1e9c01a43002a9afa5de911ec0447250931b1a22613)) (_J 34 (_E (_v 10) 0 (_W 0x13226fb5c23c8d9af017d58e98bf50dee98452ef4e0f76b7ae588f19344791b2b836d9e4c6eeb1eafab1d35ea0869b) (_W 0x674f24d7622977eb9482fab1f5c5f2a1bdf5cc791b3aedeed6fd72d555c9bdb67b4c1bbada68beac7d747a821ebb)) (_J 34 (_W (_x2 _ha 129 0xa2ca81ae134821080d51c7f2f3d28e8c71a48d5698c4a048b4450064dc5 29 0x679c1001)) (_J 34 (_W (_x0 _h5 84 0xef0f81ae914bbd32017d58f5c7e01a430024a1ea5c2b82b404458e8131fbdd6613)) (_J 34 (_W (_x0 _h5 84 0xc8ed01af002fab1eb8be2ce37e9952fb7b9e38b525425f410044b68e931dc3fe613)) (_W (_x0 _h5 84 0x8fb941ae914bbd32017d58f5e4e6b294ab472ab808d78b34e10b91dc23b6ba603))))))))))))))))))) 36 ⟨f3.1,f3.2,f4.1,f4.2,f5,f6.1,f6.2,f7,f8,f9,f10,f11.1,f11.2,f13,f14,f19.1,f19.2,f20,f21,f22,f26,f27,f28,f35.1,f35.2,f36.1,f36.2,f37,f38,f39.1,f39.2,f42.1,f42.2,f48,f49,bad⟩ (by decide +kernel)
private theorem uDJj {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
 0  <=  316136*((8*a+20*ρ-8*τ))+1470912*(H)+316136*(y)-1468734*(τ)+1562000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))-3936928:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have floor0:=info.floor.second lev
 have f0 : 0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ /\ 0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f1 : 0 <= (a+y+ρ-2*τ)-a-y-ρ+2*τ /\ 0 <= -((a+y+ρ-2*τ)-a-y-ρ+2*τ) := by omega
 have f4 : 0 <= (a%2) /\ 0 <= 1-(a%2) := by omega
 have f5 : 0 <= a-(a%2) := by clear * - ha;omega
 have f6 : 0 <= 2*t-a-H-y /\ 0 <= -(2*t-a-H-y) := by clear * - tt0;omega
 have f9 : 0 <= i := by clear * - hn;omega
 have f10 : 0 <= m := by clear * - mn;omega
 have f11 : 0 <= τ-2*(τ/2) /\ 0 <= -(τ-2*(τ/2)) := by clear * - dv;omega
 have f13 : 0 <= H := by clear * - mh;omega
 have f14 : 0 <= (8*a+20*ρ-8*τ)-16 := by clear * - d;omega
 have f15 : 0 <= (ucQ 2 τ) := by unfold ucQ;split_ifs <;> omega
 have f16 : 0 <= (ucQ 2 τ)-τ+2 := by unfold ucQ;split_ifs <;> omega
 have f19 : 0 <= y /\ 0 <= 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 <= -τ /\ 0 <= -y \/ 0 <= τ-1 /\ 0 <= y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f22 : 0 <= a-1 /\ 0 <= -(a-1) := by clear * - sim;omega
 have f27 : 0 <= φ+1 := by clear * - floor0;omega
 have f32 : 0 <= (3*a+1)-(3*a+1) /\ 0 <= -((3*a+1)-(3*a+1)) := by omega
 have f33 : 0 <= (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1) /\ 0 <= -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)) := by omega
 have f34 : 0 <= (t+4*τ-y)-(t+4*τ-y) /\ 0 <= -((t+4*τ-y)-(t+4*τ-y)) := by omega
 have f35 : 0 <= (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ)) /\ 0 <= -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))) := by omega
 have f38 : 0 <= -τ \/ 0 <= -t-1 \/ 0 <= 1-a-ρ-6*τ \/ 0 <= -(4*a+3*y+4*ρ+1)-1 \/ 0 <= -(t+4*τ-y)-1 \/ 0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1 \/ 0 <= (a+y+ρ-2*τ) \/ 0 <= 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1) \/ 0 <= 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1) \/ 0 <= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y) \/ 0 <= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ)) \/ 0 <= φ+(a+y+ρ-2*τ) := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  .have law:=(info.law eq).second lev
   simp only[zz,root1,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98 : 0 <= (ucQ 2 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f110 : 0 <= τ-2*(τ/2) /\ 0 <= 2*(τ/2)-τ := by clear * - dv; omega
 have f111 : 0 <= 2*t-a-H-y /\ 0 <= a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 <= τ := by exact s.ht
 have f113 : 0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) /\ 0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear * - xx;omega
 have f104 : 0 <= 3-τ \/ 0 <= τ-5 \/ 0 <= (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f108 : 0 <= 7-τ \/ 0 <= τ-9 \/ 0 <= (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 <= -1-(316136*((8*a+20*ρ-8*τ))+1470912*(H)+316136*(y)-1468734*(τ)+1562000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))-3936928) := by clear * - bad64;omega
 exact _goL 120 5 [(a%2),(t),(a),(H),(y),(i),(m),(τ),(τ/2),(ρ),(φ),((a+y+ρ-2*τ)/2)] [(_le (_n 0) (_v 0)),(_le (_n 0) (_s (_n 1) (_v 0))),(_le (_n 0) (_s (_s (_s (_m 2 (_v 1)) (_v 2)) (_v 3)) (_v 4))),(_le (_n 0) (_g (_s (_s (_s (_m 2 (_v 1)) (_v 2)) (_v 3)) (_v 4)))),(_le (_n 0) (_v 5)),(_le (_n 0) (_v 6)),(_le (_n 0) (_s (_v 7) (_m 2 (_v 8)))),(_le (_n 0) (_g (_s (_v 7) (_m 2 (_v 8))))),(_le (_n 0) (_v 3)),(_le (_n 0) (_s (_s (_a (_m 8 (_v 2)) (_m 20 (_v 9))) (_m 8 (_v 7))) (_n 16))),(_le (_n 0) (_v 4)),(_le (_n 0) (_s (_n 1) (_v 4))),(_al (_bo (_le (_n 0) (_g (_v 7))) (_le (_n 0) (_g (_v 4)))) (_bo (_le (_n 0) (_s (_v 7) (_n 1))) (_le (_n 0) (_s (_v 4) (_n 1))))),(_le (_n 0) (_s (_v 2) (_n 1))),(_le (_n 0) (_g (_s (_v 2) (_n 1)))),(_le (_n 0) (_a (_v 10) (_n 1))),(_al (_le (_n 0) (_g (_v 7))) (_al (_le (_n 0) (_s (_g (_v 1)) (_n 1))) (_al (_le (_n 0) (_s (_s (_s (_n 1) (_v 2)) (_v 9)) (_m 6 (_v 7)))) (_al (_le (_n 0) (_s (_g (_a (_a (_a (_m 4 (_v 2)) (_m 3 (_v 4))) (_m 4 (_v 9))) (_n 1))) (_n 1))) (_al (_le (_n 0) (_s (_g (_s (_a (_v 1) (_m 4 (_v 7))) (_v 4))) (_n 1))) (_al (_le (_n 0) (_s (_g (_a (_s (_a (_v 1) (_m 4 (_v 7))) (_v 4)) (_s (_a (_a (_v 2) (_v 4)) (_v 9)) (_m 2 (_v 7))))) (_n 1))) (_al (_le (_n 0) (_s (_a (_a (_v 2) (_v 4)) (_v 9)) (_m 2 (_v 7)))) (_al (_le (_n 0) (_s (_a (_a (_a (_m 2 (_v 10)) (_m 2 (_s (_a (_a (_v 2) (_v 4)) (_v 9)) (_m 2 (_v 7))))) (_m 2 (_v 1))) (_n 3)) (_a (_m 3 (_v 2)) (_n 1)))) (_al (_le (_n 0) (_s (_a (_a (_a (_m 2 (_v 10)) (_m 2 (_s (_a (_a (_v 2) (_v 4)) (_v 9)) (_m 2 (_v 7))))) (_m 2 (_v 1))) (_n 3)) (_a (_a (_a (_m 4 (_v 2)) (_m 3 (_v 4))) (_m 4 (_v 9))) (_n 1)))) (_al (_le (_n 0) (_s (_a (_a (_a (_v 10) (_s (_a (_a (_v 2) (_v 4)) (_v 9)) (_m 2 (_v 7)))) (_v 1)) (_n 1)) (_s (_a (_v 1) (_m 4 (_v 7))) (_v 4)))) (_al (_le (_n 0) (_s (_a (_a (_a (_v 10) (_s (_a (_a (_v 2) (_v 4)) (_v 9)) (_m 2 (_v 7)))) (_v 1)) (_n 1)) (_a (_s (_a (_v 1) (_m 4 (_v 7))) (_v 4)) (_s (_a (_a (_v 2) (_v 4)) (_v 9)) (_m 2 (_v 7)))))) (_le (_n 0) (_a (_v 10) (_s (_a (_a (_v 2) (_v 4)) (_v 9)) (_m 2 (_v 7)))))))))))))))),(_le (_n 0) (_s (_s (_a (_a (_v 2) (_v 4)) (_v 9)) (_m 2 (_v 7))) (_m 2 (_v 11)))),(_le (_n 0) (_s (_m 2 (_v 11)) (_s (_a (_a (_v 2) (_v 4)) (_v 9)) (_m 2 (_v 7))))),(_le (_n 0) (_s (_g (_n 1)) (_s (_s (_a (_a (_a (_s (_a (_a (_m 316136 (_s (_a (_m 8 (_v 2)) (_m 20 (_v 9))) (_m 8 (_v 7)))) (_m 1470912 (_v 3))) (_m 316136 (_v 4))) (_m 1468734 (_v 7))) (_m 1562000 (_v 10))) (_m 56791 (_v 5))) (_m 224671 (_v 6))) (_m 1003588 (_v 0))) (_n 3936928))))] (_E (_v 1) 0 (_W 0x10e104a2) (_J 12 (_W 0x88cf6bae0b38dfd70317d58f5c0b38dfae459a4f5749a5ce9b36d9e4c6eeb1e059c6fd73ea08699) (_E (_v 8) 0 (_W 0x1089e403f) (_J 16 (_Z 12 16) (_J 16 (_Z 16 20) (_J 16 (_W 0x3fe3d2a414c4fe3e) (_J 16 (_W 0x4680b46a0a62ce) (_J 16 (_W 0xe48c844e) (_J 16 (_W 0x57c7254ca905314d6) (_J 16 (_W (_x2 _h2 98 0x220d8fbedca913100edabf096b4d05b67b13fa938ea8d8c45c0824f77 29 0x7)) (_J 16 (_E (_v 3) 0 (_E (_v 11) (-1) (_E (_v 9) 1 (_W 0x4a90d07f982ce) (_W 0x674f24d7a945f563eba6507875cbddadfae5aaab9305437bebadb67b4c1bbada60beac7d727a821eb9)) (_W (_x2 _h2 98 0x703d0fd7220d8fbedcb113100edebf096b4d05b67b13fa938ea8d8c45c0824f77 29 0x7))) (_E (_v 1) 1 (_W 0x420207e0ae2) (_E (_v 11) (-1) (_W 0x44e9e49db02a1bdfedc1a13a7926b9beac7f5d273905ae47e827adb283f3c0bb36d9ef5c6eeb7a6059c6ffdb3ea087eb9) (_W 0x381e87eb82ce37f5c883f3c1b682c0f43eb917d58f5c282a4fae9c863dd7907e782b836d9e4c6eeb1e059c6fd73ea08699)))) (_J 16 (_W 0x14595035c26973a6457d58e9a262274db01fda62a1bdd32459502b836d9e4c6eeb1e2fab1d33ea08699) (_J 16 (_W (_x2 _h2 99 0xfe430000003f2c2003e636f7199461a1194ab55cec622e040fe43 29 0x7)) (_J 16 (_W 0x647680d74217d58f5e098153ae534b9d302ce37eb948ed015c1b6cf2637758f5ea08699) (_E (_v 11) (-1) (_E (_v 9) 1 (_W 0x4a88d07f982ce) (_W 0x33a7926bc4a5f563f5d2d8a3a65302a7d72d555c9859c6ff5d6db3da60ddd6d347a821eb9)) (_W (_x2 _h2 98 0x703d0fd7020d8fbedcb113100edebf096b4d05b67b13fa938ea8d8c45c0824f77 29 0x7))))))))))))))))) 20 ⟨f4.1,f4.2,f6.1,f6.2,f9,f10,f11.1,f11.2,f13,f14,f19.1,f19.2,f20,f22.1,f22.2,f27,f38,f113.1,f113.2,bad⟩ (by decide +kernel)
private theorem uDJk {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
 0  <=  316136*((8*a+20*ρ-8*τ))+1470912*(H)+316136*(y)-1468734*(τ)+1562000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+0:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have ext0:=s.uuO
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have floor0:=info.floor.second lev
 have ze:=info.floor.firstEven (by omega)
 unfold zz at ze
 have f0 : 0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ /\ 0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f1 : 0 <= (a+y+ρ-2*τ)-a-y-ρ+2*τ /\ 0 <= -((a+y+ρ-2*τ)-a-y-ρ+2*τ) := by omega
 have f2 : 0 <= (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ) /\ 0 <= -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)) := by omega
 have f3 : 0 <= (a%2)-a+2*(a/2) /\ 0 <= -((a%2)-a+2*(a/2)) := by omega
 have f4 : 0 <= (a%2) /\ 0 <= 1-(a%2) := by omega
 have f5 : 0 <= a-(a%2) := by clear * - ha;omega
 have f6 : 0 <= 2*t-a-H-y /\ 0 <= -(2*t-a-H-y) := by clear * - tt0;omega
 have f7 : 0 <= a := by clear * - ha;omega
 have f8 : 0 <= τ := by clear * - ht;omega
 have f9 : 0 <= i := by clear * - hn;omega
 have f10 : 0 <= m := by clear * - mn;omega
 have f11 : 0 <= τ-2*(τ/2) /\ 0 <= -(τ-2*(τ/2)) := by clear * - dv;omega
 have f12 : 0 <= (ρ)-2*(ρ/2) /\ 0 <= 1-(ρ)+2*(ρ/2) := by omega
 have f13 : 0 <= H := by clear * - mh;omega
 have f14 : 0 <= (8*a+20*ρ-8*τ) := by clear * - d;omega
 have f15 : 0 <= (ucQ 2 τ) := by unfold ucQ;split_ifs <;> omega
 have f16 : 0 <= (ucQ 2 τ)-τ+2 := by unfold ucQ;split_ifs <;> omega
 have f19 : 0 <= y /\ 0 <= 1-y := by clear * - yl yh;omega
 have f20 : 0 <= -τ \/ 0 <= -y := by clear * - yu;omega
 have f22 : 0 <= (8*a+20*ρ-8*τ)-a+3*y \/ 0 <= (8*a+20*ρ-8*τ)-4*a+4*H := by clear * - pol;omega
 have f24 : 0 <= -τ \/ 0 <= (8*a+20*ρ-8*τ)-1 \/ 0 <= -(a%2) \/ 0 <= -ρ-2 /\ 0 <= 3*a-8*τ := by clear * - pos d;omega
 have f28 : 0 <= τ-(2) \/ 0 <= (0)-τ \/ 0 <= (8*a+20*ρ-8*τ)-(5) \/ 0 <= (3)-(8*a+20*ρ-8*τ) \/ 0 <= H-1 := by clear * - e1 mh;omega
 have f30 : 0 <= (8*a+20*ρ-8*τ)-1 \/ 0 <= τ-1 \/ 0 <= -a := by have hn70:=s.ht;clear * - d e0 hn70;omega
 have f31 : 0 <= (8*a+20*ρ-8*τ)+4*H-4*a-4*y \/ 0 <= (8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H \/ 0 <= (8*a+20*ρ-8*τ)+5*y-3*a-32*τ := by clear * - ext0;omega
 have f33 : 0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) /\ 0 <= -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * - ze;omega
 have f34 : 0 <= (t)-2*(t/2) /\ 0 <= 1-(t)+2*(t/2) := by omega
 have f35 : 0 <= φ+t-2*(t/2) := by clear * - floor0;omega
 have f36 : 0 <= φ+1 := by clear * - floor0;omega
 have f37 : 0 <= ((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2) /\ 0 <= 1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2) := by omega
 have f41 : 0 <= (3*a+1)-(3*a+1) /\ 0 <= -((3*a+1)-(3*a+1)) := by omega
 have f42 : 0 <= (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1) /\ 0 <= -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)) := by omega
 have f43 : 0 <= (t+4*τ-y)-(t+4*τ-y) /\ 0 <= -((t+4*τ-y)-(t+4*τ-y)) := by omega
 have f44 : 0 <= (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ)) /\ 0 <= -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))) := by omega
 have f47 : 0 <= -τ \/ 0 <= -t-1 \/ 0 <= 1-a-ρ-6*τ \/ 0 <= -(4*a+3*y+4*ρ+1)-1 \/ 0 <= -(t+4*τ-y)-1 \/ 0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1 \/ 0 <= (a+y+ρ-2*τ) \/ 0 <= 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1) \/ 0 <= 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1) \/ 0 <= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y) \/ 0 <= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ)) \/ 0 <= φ+(a+y+ρ-2*τ) := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  .have law:=(info.law eq).second lev
   simp only[zz,root1,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98 : 0 <= (ucQ 2 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f110 : 0 <= τ-2*(τ/2) /\ 0 <= 2*(τ/2)-τ := by clear * - dv; omega
 have f111 : 0 <= 2*t-a-H-y /\ 0 <= a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 <= τ := by exact s.ht
 have f113 : 0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) /\ 0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear * - xx;omega
 have f104 : 0 <= 3-τ \/ 0 <= τ-5 \/ 0 <= (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f108 : 0 <= 7-τ \/ 0 <= τ-9 \/ 0 <= (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 <= -1-(316136*((8*a+20*ρ-8*τ))+1470912*(H)+316136*(y)-1468734*(τ)+1562000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+0) := by clear * - bad64;omega
 obtain hh0|hh0:=lt_or_ge φ 0
 .obtain hh1|hh1:=lt_or_ge (t/2) 0
  .linarith only[f13,f19,f34,f6,f7,hh1]
  .obtain f30|f30|f30:=f30
   .obtain hh3|hh3:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
    .obtain hh4|hh4:=lt_or_ge (2*a+5*ρ-2*τ) 2
     .obtain hh5|hh5:=lt_or_ge τ 1
      .linarith only[f19,f30,f33,f7,hh3,hh5]
      .obtain f20|f20:=f20
       .linarith only[f20,hh5]
       .obtain f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47:=f47
        .linarith only[f47,hh5]
        .linarith only[f13,f19,f47,f6,f7]
        .linarith only[bad,f10,f20,f30,f35,f47,f5,f6,f9,hh0,hh1,hh5]
        .linarith only[bad,f10,f19,f30,f35,f47,f5,f6,f9,hh0,hh1,hh5]
        .linarith only[f20,f35,f47,hh0,hh1,hh5]
        .linarith only[bad,f10,f20,f30,f35,f47,f5,f6,f9,hh0,hh1,hh5]
        .obtain f22|f22:=f22
         .obtain f31|f31|f31:=f31
          .obtain hh10|hh10:=lt_or_ge (τ/2) 1
           .linarith only[f11,hh10,hh5]
           .linarith only[f11,f20,f22,f47,hh10,hh4]
          .linarith only[bad,f10,f13,f20,f31,f36,f4,f47,f9,hh5]
          .linarith only[bad,f10,f13,f20,f31,f36,f4,f47,f9,hh5]
         .obtain hh9|hh9:=lt_or_ge (τ/2) 1
          .linarith only[f11,hh5,hh9]
          .linarith only[bad,f10,f11,f20,f22,f36,f4,f47,f9,hh4,hh9]
        .linarith only[bad,f10,f20,f30,f35,f47,f5,f6,f9,hh0,hh1,hh5]
        .linarith only[bad,f10,f19,f30,f4,f47,f5,f6,f9,hh0,hh5]
        .linarith only[f20,f33,f47,hh0,hh3,hh5]
        .linarith only[f20,f47,hh0,hh5]
        .linarith only[f33,f47,hh0,hh3]
     .obtain f20|f20:=f20
      .linarith only[f19,f20,f30,f33,f7,hh3]
      .obtain f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47:=f47
       .linarith only[f19,f30,f33,f47,f7,hh3]
       .linarith only[f13,f19,f47,f6,f7]
       .linarith only[bad,f10,f13,f19,f35,f36,f4,f47,f6,f9,hh1,hh4]
       .linarith only[bad,f10,f19,f35,f4,f47,f5,f6,f9,hh0,hh1,hh4]
       .linarith only[bad,f10,f13,f20,f35,f36,f4,f47,f9,hh1,hh4]
       .linarith only[bad,f10,f13,f20,f35,f36,f4,f47,f6,f9,hh1,hh4]
       .obtain hh7|hh7:=lt_or_ge (τ/2) 1
        .linarith only[f11,f19,f30,f33,f7,hh3,hh7]
        .obtain f31|f31|f31:=f31
         .obtain hh9|hh9:=lt_or_ge t 3
          .obtain hh10|hh10:=lt_or_ge (a/2) 2
           .linarith only[bad,f10,f11,f13,f20,f3,f36,f4,f47,f9,hh10,hh7]
           .linarith only[bad,f10,f11,f13,f20,f3,f36,f47,f6,f9,hh10,hh7,hh9]
          .linarith only[bad,f10,f11,f20,f31,f36,f4,f47,f6,f9,hh7,hh9]
         .linarith only[bad,f10,f11,f13,f20,f31,f36,f4,f47,f9,hh7]
         .linarith only[bad,f10,f11,f13,f20,f31,f36,f4,f47,f9,hh7]
       .linarith only[bad,f10,f13,f20,f35,f4,f47,f6,f9,hh0,hh1,hh4]
       .linarith only[bad,f10,f13,f19,f35,f36,f4,f47,f6,f9,hh1,hh4]
       .linarith only[bad,f10,f20,f33,f35,f4,f47,f6,f9,hh0,hh1,hh3,hh4]
       .linarith only[bad,f10,f20,f33,f35,f4,f47,f6,f9,hh0,hh1,hh3,hh4]
       .linarith only[f33,f47,hh0,hh3]
    .obtain hh4|hh4:=lt_or_ge (2*a+5*ρ-2*τ) 2
     .obtain hh5|hh5:=lt_or_ge t 2
      .linarith only[bad,f10,f13,f19,f33,f36,f4,f6,f8,f9,hh3,hh5]
      .obtain hh6|hh6:=lt_or_ge (t/2) 1
       .linarith only[f34,hh5,hh6]
       .obtain f31|f31|f31:=f31
        .linarith only[bad,f10,f30,f31,f33,f35,f36,f4,f6,f7,f9,hh3,hh6]
        .obtain hh8|hh8:=lt_or_ge (2*a+5*ρ-2*τ) 1
         .linarith only[f30,hh8]
         .obtain hh9|hh9:=lt_or_ge ρ (-1)
          .obtain hh10|hh10:=lt_or_ge a 6
           .linarith only[f30,f8,hh10,hh9]
           .obtain hh11|hh11:=lt_or_ge (a+y+ρ-2*τ) 5
            .linarith only[f13,f31,f8,hh10,hh11,hh4]
            .obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ)/2) 3
             .linarith only[f13,f31,f33,f8,hh10,hh12,hh4]
             .linarith only[f13,f19,f31,f33,f8,hh12,hh4]
          .linarith only[bad,f10,f19,f31,f35,f4,f6,f9,hh0,hh4,hh6,hh9]
        .linarith only[bad,f10,f13,f19,f31,f35,f4,f6,f8,f9,hh0,hh6]
     .obtain hh5|hh5:=lt_or_ge ρ 0
      .obtain hh6|hh6:=lt_or_ge a 4
       .linarith only[f8,hh4,hh5,hh6]
       .obtain hh7|hh7:=lt_or_ge (a/2) 2
        .linarith only[f3,f4,hh6,hh7]
        .obtain hh8|hh8:=lt_or_ge t 3
         .linarith only[bad,f10,f13,f19,f3,f36,f6,f9,hh4,hh5,hh7,hh8]
         .obtain hh9|hh9:=lt_or_ge (a/2) 3
          .obtain f20|f20:=f20
           .linarith only[bad,f10,f13,f20,f3,f36,f4,f6,f9,hh4,hh8,hh9]
           .linarith only[bad,f10,f20,f3,f33,f36,f4,f6,f9,hh3,hh4,hh8,hh9]
          .obtain hh10|hh10:=lt_or_ge t 4
           .obtain f31|f31|f31:=f31
            .linarith only[bad,f10,f19,f3,f31,f36,f6,f9,hh10,hh5,hh6,hh9]
            .linarith only[bad,f10,f13,f19,f3,f31,f36,f6,f9,hh10,hh4,hh9]
            .linarith only[bad,f10,f13,f19,f3,f31,f36,f6,f9,hh10,hh4,hh9]
           .obtain hh11|hh11:=lt_or_ge (a/2) 4
            .obtain f20|f20:=f20
             .linarith only[bad,f10,f13,f20,f3,f36,f4,f6,f9,hh10,hh11,hh4]
             .obtain f31|f31|f31:=f31
              .linarith only[bad,f10,f19,f3,f30,f31,f36,f4,f9,hh5,hh9]
              .linarith only[bad,f10,f20,f3,f31,f36,f4,f6,f9,hh10,hh11,hh4]
              .linarith only[bad,f10,f20,f3,f31,f36,f4,f6,f9,hh10,hh11,hh4]
            .obtain f22|f22:=f22
             .obtain f20|f20:=f20
              .linarith only[bad,f10,f13,f20,f22,f3,f36,f4,f9,hh11,hh4]
              .obtain f31|f31|f31:=f31
               .linarith only[bad,f10,f19,f3,f30,f31,f36,f4,f9,hh11,hh5]
               .linarith only[bad,f10,f13,f20,f22,f3,f31,f36,f4,f9,hh11]
               .linarith only[bad,f10,f13,f20,f22,f3,f31,f36,f4,f9,hh11]
             .linarith only[bad,f10,f19,f22,f3,f30,f36,f4,f9,hh11,hh5]
      .linarith only[bad,f10,f13,f19,f33,f36,f4,f8,f9,hh3,hh5]
   .obtain f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47:=f47
    .linarith only[f30,f47]
    .linarith only[f13,f19,f47,f6,f7]
    .linarith only[f14,f30,f47,f7]
    .linarith only[f14,f19,f30,f47,f7]
    .linarith only[f13,f19,f30,f47,f6,f7]
    .linarith only[f14,f30,f35,f47,f7,hh0,hh1]
    .obtain f20|f20:=f20
     .linarith only[f20,f30]
     .obtain hh5|hh5:=lt_or_ge (τ/2) 1
      .linarith only[f11,f30,hh5]
      .obtain hh6|hh6:=lt_or_ge (t/2) 1
       .linarith only[bad,f10,f11,f13,f20,f34,f36,f4,f47,f6,f9,hh5,hh6]
       .obtain f22|f22:=f22
        .obtain f31|f31|f31:=f31
         .linarith only[bad,f10,f11,f20,f31,f35,f36,f4,f47,f6,f9,hh5,hh6]
         .linarith only[bad,f10,f11,f13,f20,f31,f36,f4,f47,f9,hh5]
         .linarith only[bad,f10,f11,f13,f20,f31,f36,f4,f47,f9,hh5]
        .linarith only[bad,f10,f11,f20,f22,f35,f36,f4,f47,f6,f9,hh5,hh6]
    .obtain f20|f20:=f20
     .linarith only[f20,f30]
     .linarith only[bad,f10,f14,f20,f30,f4,f47,f6,f7,f9,hh0]
    .linarith only[bad,f10,f14,f19,f30,f4,f47,f6,f7,f9,hh0]
    .obtain f20|f20:=f20
     .linarith only[f20,f30]
     .obtain f31|f31|f31:=f31
      .linarith only[bad,f10,f13,f20,f30,f31,f4,f47,f9,hh0]
      .linarith only[bad,f10,f13,f20,f30,f31,f36,f4,f47,f9]
      .linarith only[bad,f10,f13,f20,f30,f31,f36,f4,f47,f9]
    .linarith only[f19,f30,f47,hh0]
    .obtain f20|f20:=f20
     .linarith only[f20,f30]
     .obtain f31|f31|f31:=f31
      .linarith only[bad,f10,f13,f20,f30,f31,f4,f47,f9,hh0]
      .linarith only[bad,f10,f13,f20,f30,f31,f36,f4,f47,f9]
      .linarith only[bad,f10,f13,f20,f30,f31,f36,f4,f47,f9]
   .obtain f20|f20:=f20
    .linarith only[bad,f10,f14,f19,f20,f30,f35,f5,f6,f9,hh0,hh1]
    .obtain f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47:=f47
     .linarith only[bad,f10,f14,f20,f30,f35,f47,f5,f6,f9,hh0,hh1]
     .linarith only[f13,f19,f47,f6,f7]
     .linarith only[bad,f10,f14,f20,f30,f35,f47,f5,f6,f9,hh0,hh1]
     .linarith only[bad,f10,f14,f19,f30,f35,f47,f5,f6,f9,hh0,hh1]
     .linarith only[bad,f10,f14,f20,f30,f35,f47,f5,f6,f9,hh0,hh1]
     .linarith only[bad,f10,f14,f20,f30,f35,f47,f5,f6,f9,hh0,hh1]
     .linarith only[bad,f10,f14,f20,f30,f35,f47,f5,f6,f9,hh0,hh1]
     .linarith only[bad,f10,f14,f20,f30,f35,f47,f5,f6,f9,hh0,hh1]
     .linarith only[bad,f10,f14,f20,f30,f35,f47,f5,f6,f9,hh0,hh1]
     .linarith only[bad,f10,f14,f20,f30,f35,f47,f5,f6,f9,hh0,hh1]
     .linarith only[bad,f10,f14,f20,f30,f35,f47,f5,f6,f9,hh0,hh1]
     .linarith only[bad,f10,f14,f20,f30,f35,f47,f5,f6,f9,hh0,hh1]
 .obtain f22|f22:=f22
  .obtain f30|f30|f30:=f30
   .obtain hh3|hh3:=lt_or_ge a 1
    .obtain hh4|hh4:=lt_or_ge (a+y+ρ-2*τ) 0
     .obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
      .obtain f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47:=f47
       .linarith only[bad,f10,f13,f19,f30,f47,f5,f9,hh0,hh3]
       .linarith only[f13,f19,f47,f6,f7]
       .linarith only[f19,f30,f33,f47,f7,hh5]
       .linarith only[f19,f30,f33,f47,f7,hh5]
       .linarith only[f13,f19,f30,f33,f47,f6,f7,hh5]
       .linarith only[f13,f19,f30,f33,f47,f6,f7,hh5]
       .linarith only[f47,hh4]
       .obtain f20|f20:=f20
        .linarith only[bad,f10,f13,f19,f20,f30,f5,f9,hh0,hh3]
        .clear * - bad ha ht mn hn tt0 mh yl yh yu dv d mi hh0 hh3 hh4 hh5 f20 f30 f47 ze; omega
       .linarith only[bad,f10,f13,f19,f30,f33,f47,f5,f6,f7,f9,hh5]
       .linarith only[bad,f10,f13,f19,f30,f33,f47,f5,f7,f9,hh5]
       .linarith only[bad,f10,f13,f19,f30,f33,f47,f5,f7,f9,hh5]
       .linarith only[bad,f10,f13,f19,f30,f33,f47,f5,f9,hh3,hh5]
      .linarith only[f33,hh4,hh5]
     .obtain f20|f20:=f20
      .linarith only[bad,f10,f13,f19,f20,f30,f5,f9,hh0,hh3]
      .linarith only[bad,f10,f13,f20,f30,f5,f9,hh0,hh3,hh4]
    .obtain hh4|hh4:=lt_or_ge t 1
     .linarith only[f13,f19,f6,hh3,hh4]
     .obtain hh5|hh5:=lt_or_ge ρ 0
      .obtain hh6|hh6:=lt_or_ge (ρ/2) 0
       .obtain hh7|hh7:=lt_or_ge (a%2) 1
        .obtain f20|f20:=f20
         .linarith only[bad,f10,f13,f19,f20,f30,f9,hh0,hh7]
         .obtain f31|f31|f31:=f31
          .linarith only[bad,f10,f13,f19,f22,f31,f9,hh0,hh5,hh7]
          .linarith only[bad,f10,f13,f20,f22,f31,f9,hh0,hh5,hh7]
          .linarith only[bad,f10,f13,f20,f22,f31,f9,hh0,hh5,hh7]
        .obtain hh8|hh8:=lt_or_ge y 1
         .obtain hh9|hh9:=lt_or_ge t 2
          .linarith only[f13,f19,f30,f6,f8,hh5,hh9]
          .obtain f31|f31|f31:=f31
           .linarith only[bad,f10,f19,f30,f31,f4,f9,hh0,hh3,hh5]
           .linarith only[bad,f10,f13,f22,f31,f4,f6,f9,hh0,hh8,hh9]
           .linarith only[bad,f10,f13,f22,f31,f4,f6,f9,hh0,hh8,hh9]
         .obtain hh9|hh9:=lt_or_ge (t/2) 1
          .linarith only[f13,f30,f34,f6,f8,hh5,hh8,hh9]
          .obtain hh10|hh10:=lt_or_ge ((a+y+ρ-2*τ)/2) 2
           .obtain f20|f20:=f20
            .linarith only[f20,f30,f33,hh10,hh5,hh8]
            .linarith only[f20,hh8]
           .obtain hh11|hh11:=lt_or_ge (2*a+5*ρ-2*τ) 1
            .linarith only[f19,f22,f33,f8,hh10,hh11]
            .obtain f20|f20:=f20
             .linarith only[bad,f10,f13,f20,f4,f9,hh0,hh11,hh8]
             .linarith only[f20,hh8]
       .linarith only[f12,hh5,hh6]
      .obtain f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47:=f47
       .linarith only[bad,f10,f13,f19,f4,f47,f9,hh0,hh3,hh5]
       .linarith only[f47,hh4]
       .linarith only[bad,f10,f13,f4,f47,f6,f9,hh0,hh3,hh4,hh5]
       .linarith only[f19,f47,hh3,hh5]
       .linarith only[bad,f10,f13,f19,f4,f47,f6,f9,hh0,hh3,hh5]
       .linarith only[bad,f10,f13,f4,f47,f6,f9,hh0,hh3,hh4,hh5]
       .obtain f20|f20:=f20
        .linarith only[bad,f10,f13,f19,f20,f4,f9,hh0,hh3,hh5]
        .linarith only[bad,f10,f13,f20,f4,f47,f6,f9,hh0,hh4,hh5]
       .obtain f20|f20:=f20
        .linarith only[bad,f10,f13,f19,f20,f4,f9,hh0,hh3,hh5]
        .obtain hh8|hh8:=lt_or_ge (2*a+5*ρ-2*τ) 1
         .linarith only[f30,hh8]
         .linarith only[bad,f10,f20,f4,f47,f6,f9,hh3,hh4,hh5,hh8]
       .linarith only[bad,f10,f13,f30,f4,f47,f6,f9,hh3,hh4,hh5]
       .obtain f20|f20:=f20
        .linarith only[bad,f10,f13,f19,f20,f4,f9,hh0,hh3,hh5]
        .linarith only[bad,f10,f20,f4,f47,f6,f9,hh0,hh3,hh4,hh5]
       .obtain f20|f20:=f20
        .linarith only[bad,f10,f13,f19,f20,f4,f9,hh0,hh3,hh5]
        .linarith only[bad,f10,f20,f4,f47,f6,f9,hh0,hh3,hh4,hh5]
       .obtain f20|f20:=f20
        .linarith only[bad,f10,f13,f19,f20,f4,f9,hh0,hh3,hh5]
        .obtain f31|f31|f31:=f31
         .linarith only[bad,f10,f13,f20,f31,f4,f47,f6,f9,hh4,hh5]
         .linarith only[bad,f10,f13,f20,f31,f4,f47,f6,f9,hh4,hh5]
         .linarith only[bad,f10,f13,f20,f31,f4,f47,f6,f9,hh4,hh5]
   .obtain f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47:=f47
    .linarith only[f30,f47]
    .linarith only[f13,f19,f47,f6,f7]
    .linarith only[f14,f30,f47,f7]
    .linarith only[f14,f19,f30,f47,f7]
    .linarith only[f13,f19,f30,f47,f6,f7]
    .linarith only[f13,f14,f19,f30,f47,f6,f7]
    .obtain f20|f20:=f20
     .linarith only[f20,f30]
     .obtain f31|f31|f31:=f31
      .linarith only[bad,f10,f13,f20,f30,f31,f4,f47,f9,hh0]
      .linarith only[bad,f10,f13,f20,f30,f31,f4,f47,f9,hh0]
      .linarith only[bad,f10,f13,f20,f30,f31,f4,f47,f9,hh0]
    .obtain hh4|hh4:=lt_or_ge (τ/2) 1
     .linarith only[f11,f30,hh4]
     .obtain f20|f20:=f20
      .linarith only[f20,f30]
      .linarith only[bad,f10,f11,f13,f14,f20,f4,f47,f5,f6,f9,hh4]
    .obtain f20|f20:=f20
     .linarith only[f20,f30]
     .linarith only[bad,f10,f13,f20,f22,f30,f4,f47,f5,f6,f9]
    .obtain f20|f20:=f20
     .linarith only[f20,f30]
     .obtain f31|f31|f31:=f31
      .linarith only[bad,f10,f13,f20,f22,f30,f31,f4,f47,f9]
      .linarith only[bad,f10,f13,f20,f30,f31,f4,f47,f9,hh0]
      .linarith only[bad,f10,f13,f20,f30,f31,f4,f47,f9,hh0]
    .linarith only[bad,f10,f13,f14,f19,f30,f4,f47,f9]
    .obtain f20|f20:=f20
     .linarith only[f20,f30]
     .obtain f31|f31|f31:=f31
      .linarith only[bad,f10,f13,f20,f30,f31,f4,f47,f5,f9]
      .linarith only[bad,f10,f13,f20,f30,f31,f4,f5,f9,hh0]
      .linarith only[bad,f10,f13,f20,f30,f31,f4,f5,f9,hh0]
   .obtain hh3|hh3:=lt_or_ge (t+4*τ-y) 1
    .linarith only[bad,f10,f13,f14,f19,f30,f5,f6,f9,hh0,hh3]
    .obtain hh4|hh4:=lt_or_ge (a+y+ρ-2*τ) 0
     .obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
      .obtain f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47:=f47
       .linarith only[bad,f10,f13,f14,f19,f30,f47,f5,f9,hh0]
       .linarith only[f13,f19,f47,f6,f7]
       .linarith only[f14,f19,f33,f47,f7,hh5]
       .linarith only[f14,f19,f33,f47,f7,hh5]
       .linarith only[f47,hh3]
       .linarith only[f13,f14,f19,f33,f47,f6,f7,hh5]
       .linarith only[f47,hh4]
       .obtain hh7|hh7:=lt_or_ge ρ 1
        .linarith only[bad,f10,f13,f14,f19,f30,f5,f9,hh0,hh7]
        .obtain f20|f20:=f20
         .linarith only[bad,f10,f13,f19,f20,f4,f7,f9,hh0,hh7]
         .linarith only[bad,f10,f13,f14,f20,f47,f5,f6,f7,f9,hh7]
       .linarith only[bad,f10,f13,f14,f19,f33,f47,f5,f6,f7,f9,hh5]
       .linarith only[bad,f10,f13,f14,f19,f33,f47,f5,f7,f9,hh5]
       .linarith only[bad,f10,f13,f14,f19,f33,f47,f5,f7,f9,hh5]
       .linarith only[bad,f10,f13,f14,f19,f30,f33,f47,f5,f9,hh5]
      .linarith only[f33,hh4,hh5]
     .obtain f20|f20:=f20
      .linarith only[bad,f10,f13,f14,f19,f20,f30,f5,f9,hh0]
      .linarith only[bad,f10,f13,f20,f30,f5,f6,f9,hh0,hh3,hh4]
  .obtain hh2|hh2:=lt_or_ge (t+4*τ-y) 1
   .linarith only[bad,f10,f13,f14,f19,f22,f5,f6,f9,hh0,hh2]
   .obtain hh3|hh3:=lt_or_ge (a+y+ρ-2*τ) 0
    .obtain hh4|hh4:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
     .obtain f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47:=f47
      .linarith only[bad,f10,f13,f14,f19,f33,f47,f5,f9,hh0,hh4]
      .linarith only[f13,f19,f47,f6,f7]
      .linarith only[f14,f19,f33,f47,f7,hh4]
      .linarith only[f14,f19,f33,f47,f7,hh4]
      .linarith only[f47,hh2]
      .linarith only[f13,f14,f19,f33,f47,f6,f7,hh4]
      .linarith only[f47,hh3]
      .obtain hh6|hh6:=lt_or_ge ρ 1
       .linarith only[bad,f10,f14,f19,f22,f33,f4,f47,f6,f9,hh4,hh6]
       .obtain f20|f20:=f20
        .linarith only[bad,f10,f13,f19,f20,f4,f7,f9,hh0,hh6]
        .linarith only[bad,f10,f13,f14,f20,f47,f5,f6,f7,f9,hh6]
      .linarith only[bad,f10,f13,f14,f19,f33,f47,f5,f6,f7,f9,hh4]
      .linarith only[bad,f10,f13,f14,f19,f33,f47,f5,f7,f9,hh4]
      .linarith only[bad,f10,f13,f14,f19,f33,f47,f5,f7,f9,hh4]
      .linarith only[bad,f10,f13,f19,f22,f33,f4,f47,f5,f9,hh4]
     .linarith only[f33,hh3,hh4]
    .obtain f20|f20:=f20
     .linarith only[bad,f10,f13,f14,f19,f20,f22,f5,f9,hh0]
     .obtain f30|f30|f30:=f30
      .obtain hh6|hh6:=lt_or_ge a 1
       .linarith only[bad,f10,f13,f20,f5,f6,f9,hh0,hh2,hh3,hh6]
       .obtain f28|f28|f28|f28|f28:=f28
        .linarith only[bad,f10,f13,f20,f22,f28,f4,f9,hh0,hh3]
        .linarith only[bad,f10,f13,f19,f22,f28,f4,f9,hh0,hh6]
        .obtain hh8|hh8:=lt_or_ge t 1
         .linarith only[f13,f19,f6,hh6,hh8]
         .linarith only[bad,f10,f20,f22,f28,f4,f6,f9,hh0,hh3,hh8]
        .obtain hh8|hh8:=lt_or_ge (t+4*τ-y) 2
         .linarith only[bad,f10,f19,f22,f28,f4,f6,f9,hh0,hh6,hh8]
         .obtain hh9|hh9:=lt_or_ge t 1
          .linarith only[f13,f19,f6,hh6,hh9]
          .obtain hh10|hh10:=lt_or_ge τ 1
           .linarith only[bad,f10,f20,f22,f30,f4,f6,f9,hh0,hh10,hh9]
           .linarith only[bad,f10,f20,f22,f28,f4,f9,hh0,hh10,hh3]
        .linarith only[bad,f10,f20,f22,f28,f30,f4,f9,hh0,hh3]
      .linarith only[bad,f10,f13,f20,f22,f30,f4,f9,hh0,hh3]
      .linarith only[bad,f10,f13,f20,f30,f5,f6,f9,hh0,hh2,hh3]
theorem uBYi {j:ℕ} (lev:j=1) :
 uAC6 ⟨316136,1470912,0,316136,-1468734,0,1562000⟩ ulU 2 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have cap:=s.kind
 interval_cases k
 .have v:=uDJg s div info lev
  norm_num [ulU,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 .have v:=uDJh s div info lev
  norm_num [ulU,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 .have v:=uDJi s div info lev
  by_cases ap : (1:ℤ) <= a <;> norm_num [ulU,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 .have v:=uDJj s div info lev
  norm_num [ulU,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 .have v:=uDJk s div info lev
  norm_num [ulU,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
end ProximityPrize.SubmissionBinaryLower.ufn.J60
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
def bpRfour2 : Rate:=⟨7072859,3725355,6071933,1906817,107903,728414,426875⟩
theorem bpLfour2k0 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 xC y ρ τ φ:ℤ) (hh:bpHfour0 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 xC y ρ τ φ) :
 0<=1667944*H+2332056*a+107903*i+426875*m-1906817*x1+2084921*xC-21233*y+5830140*ρ-3999992*τ+7072859:=by
 obtain ⟨⟨_,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,f15,f16,f17,⟨f18,f18_1⟩,f19,f20,_,⟨f24,f24_1⟩,⟨f25,f25_1⟩,⟨f26,f26_1⟩,⟨f27,f27_1⟩,⟨g2,g2_1⟩,_,⟨g10,g10_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0<=-1667944*H-2332056*a-107903*i-426875*m+1906817*x1-2084921*xC+21233*y-5830140*ρ+3999992*τ-7072860:=by clear * - bad0;omega
 rcases f20 with f20|f20|f20|f20<;>[(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>linarith);(cases bpT t 1<;>[(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>[linarith;(cases bpT x3 1<;>[(cases bpT x7 (-1)<;>[linarith;(cases bpT ρ 1<;>[(cases bpT x7 0<;>linarith);(cases bpT x2 2<;>linarith)])]);(cases bpT x7 (-2)<;>[(rcases f17 with f17|f17|f17<;>[linarith;(cases bpT x2 5<;>[linarith;(cases bpT x4 3<;>[linarith;(cases bpT x3 2<;>[linarith;(cases bpT x5 (-9)<;>[(cases bpT ρ 5<;>[linarith;(cases bpT x3 3<;>[(cases bpT x4 4<;>linarith);linarith])]);linarith])])])]);linarith]);(cases bpT xC 2<;>[(cases bpT x2 3<;>linarith);(cases bpT τ 6<;>linarith)])])])]);(cases bpT x6 1<;>[linarith;(cases bpT x9 1<;>[(cases bpT ρ 1<;>[linarith;(cases bpT x2 3<;>[linarith;(cases bpT x4 2<;>[linarith;(rcases f17 with f17|f17|f17<;>linarith)])])]);(cases bpT x7 0<;>[(cases bpT x3 1<;>[(cases bpT xC 2<;>[(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>[linarith;(cases bpT x2 3<;>linarith)]);(cases bpT x4 2<;>linarith)]);(rcases f17 with f17|f17|f17<;>[linarith;(cases bpT x2 5<;>[linarith;(cases bpT x4 3<;>linarith)]);linarith])]);(cases bpT a 5<;>[(cases bpT x9 2<;>[(cases bpT x2 2<;>linarith);linarith]);(cases bpT t 3<;>[linarith;(cases bpT x6 2<;>linarith)])])])])])]);(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>linarith);(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>linarith)]
theorem bpSfour2k0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3<= l/\l<=4) :
 0<=291507*((8*a+20*ρ-8*τ))+1667944*(H)-21233*(y)-1667936*(τ)+2084921*(ucQ76 4 τ)+107903*(i)+426875*(m)-1906817*((a%2))+7072859:=by
 have hL:=bpLfour2k0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFfour0 s dv lev)
 linarith only[hL]
theorem bpLfour2k1 (H a i m t x0 x1 x10 x11 x2 x3 x4 x5 x6 x7 x8 x9 xC y ρ τ φ:ℤ) (hh:bpHfour1 H a i m t x0 x1 x10 x11 x2 x3 x4 x5 x6 x7 x8 x9 xC y ρ τ φ) :
 0<=1667944*H+2332056*a+107903*i+426875*m-1906817*x1+2084921*xC-21233*y+5830140*ρ-3999992*τ+3725355:=by
 obtain ⟨⟨f3,f3_1⟩,⟨_,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,f15,f16,f17,⟨f18,f18_1⟩,f19,f20,f21,f24,f25,⟨f30,f30_1⟩,⟨f31,f31_1⟩,⟨f32,f32_1⟩,⟨f33,f33_1⟩,⟨f34,f34_1⟩,f35,f36,_,⟨_,f111_1⟩,⟨gdv,_⟩,⟨gC,gC_1⟩,⟨g2,_⟩,⟨g3,g3_1⟩,⟨g5,g5_1⟩,⟨g7,_⟩,⟨g11,g11_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0<=-1667944*H-2332056*a-107903*i-426875*m+1906817*x1-2084921*xC+21233*y-5830140*ρ+3999992*τ-3725356:=by clear * - bad0;omega
 rcases f20 with f20|f20|f20|f20<;>[(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>[(rcases f25 with f25|⟨f25,f25_1⟩<;>[(cases bpT x4 0<;>[(rcases f21 with f21|f21<;>[linarith;(cases bpT x9 1<;>[linarith;(cases bpT x2 2<;>[(cases bpT x8 1<;>linarith);(cases bpT x4 (-1)<;>[(cases bpT x7 2<;>[linarith;(cases bpT x10 2<;>[linarith;(cases bpT x4 (-2)<;>[linarith;(cases bpT x6 3<;>linarith)])])]);(cases bpT t 2<;>linarith)])])])]);linarith]);linarith]);linarith]);(cases bpT x4 1<;>[(cases bpT x6 (-2)<;>[(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>[linarith;(rcases f25 with f25|⟨f25,f25_1⟩<;>[(cases bpT x7 1<;>[linarith;(rcases f24 with f24|f24|f24|f24<;>[linarith;(cases bpT xC 2<;>[linarith;(cases bpT τ 6<;>[linarith;(cases bpT x5 2<;>linarith)])]);linarith;(cases bpT x3 3<;>[linarith;(cases bpT x5 2<;>linarith)])])]);(cases bpT xC 1<;>[linarith;(cases bpT τ 5<;>[linarith;(rcases f24 with f24|f24|f24|f24<;>[linarith;linarith;linarith;(cases bpT x3 3<;>[linarith;(cases bpT x5 2<;>linarith)])])])])])]);(cases bpT t 1<;>[(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>[(cases bpT ρ 0<;>linarith);(rcases f25 with f25|⟨f25,f25_1⟩<;>[(cases bpT x3 2<;>[(cases bpT x5 1<;>linarith);linarith]);linarith])]);(cases bpT x2 1<;>[(rcases f25 with f25|⟨f25,f25_1⟩<;>[(cases bpT x7 1<;>[linarith;(cases bpT x10 0<;>[linarith;(cases bpT x8 0<;>[linarith;(cases bpT x5 1<;>linarith)])])]);(cases bpT x10 0<;>[linarith;(cases bpT x8 0<;>[linarith;(cases bpT x4 0<;>[linarith;(cases bpT x10 1<;>[(cases bpT x5 1<;>linarith);linarith])])])])]);(cases bpT t 2<;>[(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>[linarith;(cases bpT x7 1<;>linarith)]);(cases bpT x10 0<;>[linarith;(cases bpT x8 0<;>[linarith;(cases bpT a 5<;>[(cases bpT x2 2<;>[(cases bpT x3 2<;>[(cases bpT x5 1<;>linarith);(rcases f24 with f24|f24|f24|f24<;>[linarith;linarith;linarith;(rcases f36 with f36|f36|f36|f36|f36|f36|f36|f36|f36<;>linarith)])]);(cases bpT x4 0<;>[linarith;(cases bpT x10 1<;>[(cases bpT τ 4<;>[(cases bpT x3 2<;>linarith);(rcases f24 with f24|f24|f24|f24<;>[linarith;(cases bpT t 3<;>linarith);linarith;(cases bpT x6 (-1)<;>linarith)])]);linarith])])]);(cases bpT t 3<;>[(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>linarith);(cases bpT x4 0<;>[linarith;(cases bpT x7 2<;>[linarith;(rcases f24 with f24|f24|f24|f24<;>[linarith;linarith;linarith;(cases bpT x3 3<;>linarith)])])])])])])])])])])]);(cases bpT x6 (-4)<;>[(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>[linarith;(rcases f17 with f17|f17|f17<;>[(cases bpT x3 4<;>linarith);(cases bpT x3 5<;>[linarith;(cases bpT x5 3<;>[linarith;(cases bpT t 1<;>[(rcases f25 with f25|⟨f25,f25_1⟩<;>[(cases bpT ρ 5<;>[linarith;(cases bpT x4 3<;>[(cases bpT x6 (-10)<;>[linarith;(cases bpT x3 7<;>[(cases bpT x8 (-4)<;>linarith);linarith])]);(cases bpT x11 2<;>[linarith;(cases bpT ρ 8<;>linarith)])])]);linarith]);(rcases f25 with f25|⟨f25,f25_1⟩<;>[(cases bpT x7 1<;>[linarith;(rcases f24 with f24|f24|f24|f24<;>[(cases bpT x4 2<;>[linarith;(cases bpT x10 (-2)<;>[linarith;(cases bpT x10 (-1)<;>[(cases bpT ρ 5<;>linarith);linarith])])]);(cases bpT x8 (-3)<;>[(cases bpT x3 7<;>[linarith;(cases bpT x5 4<;>linarith)]);linarith]);linarith;(cases bpT x2 1<;>[(cases bpT x4 2<;>[linarith;(cases bpT x10 (-2)<;>[linarith;(cases bpT ρ 5<;>linarith)])]);(cases bpT x8 (-3)<;>[(cases bpT x3 7<;>[linarith;(cases bpT x5 4<;>linarith)]);linarith])])])]);(rcases f35 with f35|f35|f35|⟨f35,f35_1⟩<;>[(cases bpT x4 2<;>[linarith;(cases bpT x10 (-2)<;>[linarith;(cases bpT ρ 5<;>[(rcases f24 with f24|f24|f24|f24<;>linarith);linarith])])]);linarith;linarith;(cases bpT x10 (-1)<;>[(cases bpT x6 (-9)<;>linarith);linarith])])])])])]);linarith])]);(cases bpT x5 2<;>[(cases bpT x6 (-2)<;>[(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>linarith);(cases bpT t 1<;>[(cases bpT τ 4<;>linarith);(cases bpT x7 1<;>linarith)])]);(rcases f17 with f17|f17|f17<;>linarith)])])]);(rcases f25 with f25|⟨f25,f25_1⟩<;>[(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>[(cases bpT x4 0<;>[(cases bpT x9 1<;>[linarith;(cases bpT x8 1<;>[linarith;(rcases f21 with f21|f21<;>[linarith;(cases bpT x4 (-1)<;>[(cases bpT x7 2<;>[linarith;(cases bpT x10 2<;>[linarith;(cases bpT x4 (-2)<;>[linarith;(cases bpT x6 3<;>linarith)])])]);(cases bpT x2 2<;>[linarith;(cases bpT x1 1<;>linarith)])])])])]);linarith]);(cases bpT x3 1<;>linarith)]);linarith]);(rcases f25 with f25|⟨f25,f25_1⟩<;>[(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>[(cases bpT x4 0<;>[(cases bpT x8 1<;>[linarith;(cases bpT x2 2<;>linarith)]);linarith]);linarith]);linarith])]
theorem bpSfour2k1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3<= l/\l<=4) :
 0<=291507*((8*a+20*ρ-8*τ))+1667944*(H)-21233*(y)-1667936*(τ)+2084921*(ucQ76 4 τ)+107903*(i)+426875*(m)-1906817*((a%2))+3725355:=by
 have hL:=bpLfour2k1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFfour1 s dv lev)
 linarith only[hL]
theorem bpLfour2k2 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 xA xC y ρ τ φ:ℤ) (hh:bpHfour2 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 xA xC y ρ τ φ) :
 0<=1667944*H+2332056*a+107903*i+426875*m-1906817*x1-728414*xA+2084921*xC-21233*y+5830140*ρ-3999992*τ:=by
 obtain ⟨⟨_,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,f15,f16,f17,⟨f18,f18_1⟩,f19,f20,f21,f25,f26,⟨f34,f34_1⟩,⟨f35,f35_1⟩,⟨f36,f36_1⟩,⟨f37,f37_1⟩,⟨f111,_⟩,f112,⟨gdv,_⟩,⟨g2,g2_1⟩,⟨g4,g4_1⟩,_,⟨_,g10_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0<=-1667944*H-2332056*a-107903*i-426875*m+1906817*x1+728414*xA-2084921*xC+21233*y-5830140*ρ+3999992*τ-1:=by clear * - bad0;omega
 rcases f20 with f20|f20|f20|f20<;>[(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>[(rcases f21 with f21|f21<;>[linarith;(cases bpT t 1<;>[(rcases f25 with ⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩<;>linarith);(cases bpT x6 1<;>[linarith;(cases bpT x9 2<;>[(cases bpT x3 0<;>[(cases bpT ρ (-1)<;>linarith);linarith]);(cases bpT t 3<;>[linarith;(cases bpT x6 2<;>[linarith;(cases bpT x9 4<;>[linarith;(cases bpT t 5<;>linarith)])])])])])])]);linarith]);(cases bpT x6 1<;>[(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>linarith);(cases bpT x3 1<;>[(cases bpT x7 0<;>[linarith;(cases bpT τ 4<;>[(cases bpT x2 2<;>[(cases bpT x4 1<;>linarith);linarith]);(cases bpT a 4<;>[(cases bpT x5 (-1)<;>[(cases bpT ρ 1<;>[linarith;(cases bpT xC 1<;>linarith)]);linarith]);(cases bpT x9 2<;>[linarith;(cases bpT x6 2<;>[linarith;(cases bpT x7 1<;>[(cases bpT xC 2<;>[(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>linarith);linarith]);(cases bpT H 1<;>[linarith;(cases bpT a 7<;>linarith)])])])])])])]);(cases bpT x4 2<;>[(cases bpT x7 0<;>linarith);(rcases f17 with f17|f17|f17<;>[linarith;(cases bpT x2 5<;>[linarith;(cases bpT x4 3<;>[linarith;(cases bpT ρ 5<;>[(cases bpT x3 2<;>[linarith;(cases bpT x5 (-8)<;>[(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>linarith);(cases bpT x6 2<;>linarith)])]);(cases bpT x3 3<;>[(cases bpT x7 (-4)<;>[linarith;(cases bpT xC 10<;>[(cases bpT x2 7<;>linarith);linarith])]);(cases bpT x7 (-5)<;>[(cases bpT ρ 7<;>linarith);linarith])])])])]);linarith])])])]);(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>[(rcases f21 with f21|f21<;>[linarith;(cases bpT t 1<;>[(rcases f25 with ⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩<;>linarith);(cases bpT x6 1<;>[linarith;(cases bpT x9 2<;>[(cases bpT x3 0<;>[(cases bpT ρ (-1)<;>linarith);linarith]);(cases bpT t 3<;>[linarith;(cases bpT x6 2<;>[linarith;(cases bpT x9 4<;>[linarith;(cases bpT t 5<;>linarith)])])])])])])]);(cases bpT x2 1<;>linarith)]);(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>[(rcases f21 with f21|f21<;>[linarith;(cases bpT t 1<;>[(rcases f25 with ⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩<;>linarith);(cases bpT x6 1<;>[linarith;(cases bpT x9 2<;>linarith)])])]);linarith])]
theorem bpSfour2k2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3<= l/\l<=4) :
 0<=291507*((8*a+20*ρ-8*τ))+1667944*(H)-21233*(y)-1667936*(τ)+2084921*(ucQ76 4 τ)+107903*(i)+426875*(m)-1906817*((a%2))-728414*(if (1:ℤ)<= a then (1:ℤ) else 0)+0:=by
 have hL:=bpLfour2k2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFfour2 s dv lev)
 linarith only[hL]
theorem bpLfour2k3 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ:ℤ) (hh:bpHfour3 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ) :
 0<=1667944*H+2332056*a+107903*i+426875*m-1906817*x1+2084921*xC-21233*y+5830140*ρ-3999992*τ-6071933:=by
 obtain ⟨⟨hrz,_⟩,⟨f6,f6_1⟩,f8,f9,f10,⟨f11,f11_1⟩,f13,f14,f15,f16,f17,⟨f18,f18_1⟩,f19,⟨f21,f21_1⟩,⟨f23,f23_1⟩,⟨f24,f24_1⟩,⟨f25,f25_1⟩,⟨f26,f26_1⟩,⟨_,f111_1⟩,⟨gC,gC_1⟩,⟨_,g1_1⟩,⟨g2,_⟩,⟨g6,_⟩,⟨_,g9_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0<=-1667944*H-2332056*a-107903*i-426875*m+1906817*x1-2084921*xC+21233*y-5830140*ρ+3999992*τ+6071932:=by clear * - bad0;omega
 cases bpT x5 1<;>[linarith;(cases bpT x6 0<;>[(cases bpT ρ 3<;>[linarith;(cases bpT x6 (-1)<;>[(rcases f17 with f17|f17|f17<;>[linarith;(cases bpT x2 5<;>[linarith;(cases bpT x3 3<;>[linarith;(cases bpT x4 (-8)<;>[(cases bpT ρ 6<;>[linarith;(cases bpT x3 4<;>[linarith;(cases bpT x7 2<;>linarith)])]);linarith])])]);linarith]);(cases bpT xC 2<;>[(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>linarith);(cases bpT τ 6<;>[linarith;(cases bpT x3 2<;>linarith)])])])]);(cases bpT ρ 2<;>[(cases bpT x6 1<;>[linarith;(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>linarith)]);(cases bpT x2 2<;>linarith)])])]
theorem bpSfour2k3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3<= l/\l<=4) :
 0<=291507*((8*a+20*ρ-8*τ))+1667944*(H)-21233*(y)-1667936*(τ)+2084921*(ucQ76 4 τ)+107903*(i)+426875*(m)-1906817*((a%2))-6071933:=by
 have hL:=bpLfour2k3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFfour3 s dv lev)
 linarith only[hL]
theorem bpLfour2k4 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 xC y ρ τ φ:ℤ) (hh:bpHfour4 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 xC y ρ τ φ) :
 0<=1667944*H+2332056*a+107903*i+426875*m-1906817*x1+2084921*xC-21233*y+5830140*ρ-3999992*τ:=by
 obtain ⟨⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,f15,f16,f17,⟨f18,f18_1⟩,f19,f30,⟨f32,f32_1⟩,⟨f33,f33_1⟩,⟨f34,f34_1⟩,⟨f35,f35_1⟩,⟨f111,_⟩,⟨gdv,_⟩,⟨gC,gC_1⟩,⟨g2,_⟩,⟨g3,g3_1⟩,⟨g8,_⟩,⟨g10,_⟩⟩:=hh
 by_contra! bad0
 have bad : 0<=-1667944*H-2332056*a-107903*i-426875*m+1906817*x1-2084921*xC+21233*y-5830140*ρ+3999992*τ-1:=by clear * - bad0;omega
 rcases f30 with f30|f30|f30<;>[(cases bpT t 1<;>[(cases bpT x8 (-1)<;>[(cases bpT x3 3<;>[linarith;(cases bpT x5 2<;>[linarith;(rcases f17 with f17|f17|f17<;>[linarith;(cases bpT x3 5<;>[linarith;(cases bpT x5 3<;>[linarith;(cases bpT x4 3<;>[(cases bpT x6 (-9)<;>[(cases bpT xC 9<;>[linarith;(cases bpT τ 13<;>linarith)]);linarith]);(cases bpT x3 8<;>[(cases bpT x5 4<;>linarith);(cases bpT x9 2<;>linarith)])])])]);linarith])])]);(cases bpT x4 1<;>[(cases bpT τ 3<;>[(cases bpT x5 1<;>linarith);linarith]);(cases bpT x3 2<;>linarith)])]);(cases bpT x7 1<;>[linarith;(rcases f19 with f19|f19<;>[linarith;(cases bpT x2 1<;>[(cases bpT x4 1<;>[(cases bpT x6 (-2)<;>[linarith;(cases bpT x8 0<;>linarith)]);(cases bpT x5 2<;>[linarith;(rcases f17 with f17|f17|f17<;>[linarith;(cases bpT x3 5<;>[linarith;(cases bpT x5 3<;>[linarith;(cases bpT ρ 5<;>linarith)])]);linarith])])]);(cases bpT x8 0<;>[(cases bpT x3 3<;>[linarith;(cases bpT x5 2<;>[linarith;(rcases f17 with f17|f17|f17<;>[linarith;(cases bpT x3 5<;>[linarith;(cases bpT x5 3<;>[linarith;(cases bpT x6 (-8)<;>[(cases bpT xC 9<;>[linarith;(cases bpT x3 7<;>[linarith;(cases bpT x5 4<;>linarith)])]);(cases bpT x8 (-3)<;>linarith)])])]);linarith])])]);(cases bpT t 3<;>[(cases bpT x2 2<;>[(cases bpT τ 3<;>[(cases bpT x5 1<;>linarith);linarith]);(cases bpT ρ 1<;>linarith)]);(cases bpT x6 (-1)<;>[(cases bpT x2 2<;>[linarith;(cases bpT xC 1<;>[linarith;(cases bpT x3 3<;>linarith)])]);(cases bpT x7 2<;>[linarith;(cases bpT x2 3<;>[(cases bpT x8 1<;>linarith);linarith])])])])])])])])]);(rcases f19 with f19|f19<;>[(cases bpT x7 1<;>[linarith;(cases bpT x4 0<;>[(cases bpT x6 2<;>[linarith;(cases bpT x7 2<;>[linarith;(cases bpT ρ (-2)<;>[(cases bpT x4 (-1)<;>[(cases bpT x2 4<;>[linarith;(cases bpT x7 3<;>linarith)]);linarith]);linarith])])]);linarith])]);(cases bpT t 1<;>[linarith;(cases bpT x2 1<;>[linarith;(cases bpT t 2<;>[linarith;(cases bpT x2 2<;>[linarith;(cases bpT t 3<;>[linarith;(cases bpT x2 3<;>linarith)])])])])])]);(rcases f19 with f19|f19<;>[(cases bpT x7 1<;>[linarith;(cases bpT x4 0<;>[(cases bpT x6 2<;>linarith);linarith])]);(cases bpT t 1<;>[linarith;(cases bpT x2 1<;>linarith)])])]
theorem bpSfour2k4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3<= l/\l<=4) :
 0<=291507*((8*a+20*ρ-8*τ))+1667944*(H)-21233*(y)-1667936*(τ)+2084921*(ucQ76 4 τ)+107903*(i)+426875*(m)-1906817*((a%2))+0:=by
 have hL:=bpLfour2k4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFfour4 s dv lev)
 linarith only[hL]
theorem bpCfour2 {h:ℤ} {l:ℕ} (level:h=4) (jl:3<=l/\l<=4):
 uik76 ⟨291507,1667944,0,-21233,-1667936,2084921,0⟩ bpRfour2 h l:=by
 subst h
 intro k a H ρ τ y t φ i m s dv
 have cap:=s.kind
 interval_cases k
 .have v:=bpSfour2k0 s dv jl
  norm_num [bpRfour2,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 .have v:=bpSfour2k1 s dv jl
  norm_num [bpRfour2,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 .have v:=bpSfour2k2 s dv jl
  by_cases ap : (1:ℤ)<= a <;> norm_num [bpRfour2,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 .have v:=bpSfour2k3 s dv jl
  norm_num [bpRfour2,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 .have v:=bpSfour2k4 s dv jl
  norm_num [bpRfour2,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
theorem bpEfour2 {W A R H Y₀ S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Y₀ S U C B) (uc:4*U<=W+n0+n1) (sc:S<=2097152+8*U)
 (paid:bpRfour2.total
  ((⟨291507,1667944,0,-21233,-1667936,2084921,0⟩:Mix).eval
   (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m):
  boostedPaid76 bpRfour2
   3999993 0 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold boostedPaid76
 simp only[bpRfour2,Rate.total, Mix.eval] at paid ⊢
 norm_num
 rcases ha with ha|ha <;> linarith only[hm,hu,hy,he,hc,hn,hb,ha,paid,uc,sc]
def bpRfour3 : Rate:=⟨6717445,3439292,393693,1274872,5679,728414,22467⟩
theorem bpLfour3k0 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 xC y ρ τ φ:ℤ) (hh:bpHfour0 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 xC y ρ τ φ) :
 0<=1836160*H+2163840*a+5679*i+22467*m-1274872*x1+2114873*xC-28720*y+5770240*ρ-3999993*τ+6717445:=by
 obtain ⟨⟨_,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,f15,f16,f17,⟨f18,f18_1⟩,f19,f20,f21,⟨f24,f24_1⟩,⟨f25,f25_1⟩,⟨f26,f26_1⟩,⟨f27,f27_1⟩,⟨g2,g2_1⟩,_,⟨g10,g10_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0<=-1836160*H-2163840*a-5679*i-22467*m+1274872*x1-2114873*xC+28720*y-5770240*ρ+3999993*τ-6717446:=by clear * - bad0;omega
 rcases f20 with f20|f20|f20|f20<;>[(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>[(rcases f21 with f21|f21<;>linarith);linarith]);(cases bpT t 1<;>[(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>[linarith;(cases bpT x3 1<;>[(cases bpT x7 (-1)<;>[linarith;(cases bpT ρ 1<;>[(cases bpT x7 0<;>linarith);(cases bpT x2 2<;>linarith)])]);(cases bpT x7 (-2)<;>[(rcases f17 with f17|f17|f17<;>[linarith;(cases bpT x2 5<;>[linarith;(cases bpT x4 3<;>[linarith;(cases bpT x3 2<;>[linarith;(cases bpT x5 (-9)<;>[(cases bpT ρ 5<;>[linarith;(cases bpT x3 3<;>[(cases bpT x4 4<;>linarith);(cases bpT x7 (-6)<;>linarith)])]);linarith])])])]);linarith]);(cases bpT xC 2<;>[(cases bpT x2 3<;>linarith);(cases bpT τ 6<;>linarith)])])])]);(cases bpT x6 1<;>[linarith;(cases bpT x9 1<;>[(cases bpT ρ 1<;>[linarith;(cases bpT x2 3<;>[linarith;(cases bpT x4 2<;>linarith)])]);(cases bpT x7 0<;>[(cases bpT x3 1<;>[(cases bpT xC 2<;>[(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>[linarith;(cases bpT x2 3<;>linarith)]);(cases bpT x4 2<;>linarith)]);(rcases f17 with f17|f17|f17<;>[linarith;(cases bpT x2 5<;>[linarith;(cases bpT x4 3<;>linarith)]);linarith])]);(cases bpT a 5<;>[(cases bpT x9 2<;>[(cases bpT x2 2<;>linarith);(cases bpT τ 4<;>linarith)]);(cases bpT t 3<;>[(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>linarith);(cases bpT x6 2<;>linarith)])])])])])]);(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>[(rcases f21 with f21|f21<;>linarith);linarith]);(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>[(rcases f21 with f21|f21<;>linarith);linarith])]
theorem bpSfour3k0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3<= l/\l<=4) :
 0<=288512*((8*a+20*ρ-8*τ))+1836160*(H)-144256*(a)-28720*(y)-1691897*(τ)+2114873*(ucQ76 4 τ)+5679*(i)+22467*(m)-1274872*((a%2))+6717445:=by
 have hL:=bpLfour3k0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFfour0 s dv lev)
 linarith only[hL]
theorem bpLfour3k1 (H a i m t x0 x1 x10 x11 x2 x3 x4 x5 x6 x7 x8 x9 xC y ρ τ φ:ℤ) (hh:bpHfour1 H a i m t x0 x1 x10 x11 x2 x3 x4 x5 x6 x7 x8 x9 xC y ρ τ φ) :
 0<=1836160*H+2163840*a+5679*i+22467*m-1274872*x1+2114873*xC-28720*y+5770240*ρ-3999993*τ+3439292:=by
 obtain ⟨⟨f3,f3_1⟩,⟨_,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,f15,f16,f17,⟨f18,f18_1⟩,f19,f20,f21,f24,f25,⟨f30,f30_1⟩,⟨f31,f31_1⟩,⟨f32,f32_1⟩,⟨f33,f33_1⟩,⟨f34,f34_1⟩,f35,f36,_,⟨_,f111_1⟩,⟨gdv,_⟩,⟨gC,gC_1⟩,⟨g2,_⟩,⟨g3,g3_1⟩,⟨g5,g5_1⟩,⟨g7,_⟩,⟨g11,g11_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0<=-1836160*H-2163840*a-5679*i-22467*m+1274872*x1-2114873*xC+28720*y-5770240*ρ+3999993*τ-3439293:=by clear * - bad0;omega
 rcases f20 with f20|f20|f20|f20<;>[(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>[(rcases f21 with f21|f21<;>[linarith;(rcases f25 with f25|⟨f25,f25_1⟩<;>[(cases bpT x2 2<;>[(cases bpT x7 1<;>[(cases bpT x4 0<;>linarith);linarith]);(cases bpT x6 2<;>[linarith;(cases bpT x9 4<;>[linarith;(cases bpT x2 4<;>[linarith;(cases bpT x10 2<;>[linarith;(cases bpT x6 3<;>[linarith;(cases bpT x2 5<;>[linarith;(cases bpT x7 3<;>[linarith;(cases bpT x8 4<;>[linarith;(cases bpT x7 4<;>[linarith;(cases bpT ρ (-6)<;>[(cases bpT x4 (-3)<;>[(cases bpT a 19<;>[linarith;(cases bpT x7 5<;>linarith)]);linarith]);linarith])])])])])])])])])])]);linarith])]);linarith]);(cases bpT x4 1<;>[(cases bpT x6 (-2)<;>[(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>[linarith;(rcases f25 with f25|⟨f25,f25_1⟩<;>[(cases bpT x7 1<;>[linarith;(rcases f24 with f24|f24|f24|f24<;>[linarith;(cases bpT xC 2<;>[linarith;(cases bpT τ 6<;>[linarith;(cases bpT x5 2<;>linarith)])]);linarith;(cases bpT x3 3<;>[linarith;(cases bpT x5 2<;>linarith)])])]);(cases bpT xC 1<;>[linarith;(cases bpT τ 5<;>[linarith;(rcases f24 with f24|f24|f24|f24<;>[linarith;linarith;linarith;(cases bpT x3 3<;>[linarith;(cases bpT x5 2<;>linarith)])])])])])]);(cases bpT t 1<;>[(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>[(cases bpT ρ 0<;>linarith);(rcases f25 with f25|⟨f25,f25_1⟩<;>[(cases bpT x3 2<;>[(cases bpT x5 1<;>linarith);linarith]);linarith])]);(cases bpT x2 1<;>[(rcases f25 with f25|⟨f25,f25_1⟩<;>[(cases bpT x7 1<;>[linarith;(cases bpT x10 0<;>[linarith;(cases bpT x8 0<;>linarith)])]);(cases bpT x10 0<;>[linarith;(cases bpT x8 0<;>[linarith;(cases bpT x4 0<;>[linarith;(cases bpT x10 1<;>[(cases bpT x5 1<;>linarith);linarith])])])])]);(cases bpT t 2<;>[(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>[linarith;(cases bpT x7 1<;>linarith)]);(cases bpT x10 0<;>[linarith;(cases bpT x8 0<;>[linarith;(cases bpT a 5<;>[(cases bpT x2 2<;>[(cases bpT x3 2<;>[(cases bpT x5 1<;>linarith);(rcases f24 with f24|f24|f24|f24<;>[linarith;linarith;linarith;(rcases f36 with f36|f36|f36|f36|f36|f36|f36|f36|f36<;>linarith)])]);(cases bpT x4 0<;>[linarith;(cases bpT x10 1<;>[(cases bpT τ 4<;>[(cases bpT x3 2<;>linarith);(rcases f24 with f24|f24|f24|f24<;>[linarith;(cases bpT t 3<;>linarith);linarith;(cases bpT x6 (-1)<;>linarith)])]);linarith])])]);(cases bpT t 3<;>[(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>linarith);(cases bpT x4 0<;>[linarith;(cases bpT x7 2<;>[linarith;(rcases f24 with f24|f24|f24|f24<;>[linarith;(cases bpT x3 3<;>[linarith;(cases bpT x5 2<;>linarith)]);linarith;(cases bpT x3 3<;>[linarith;(cases bpT x5 2<;>linarith)])])])])])])])])])])])]);(cases bpT x6 (-4)<;>[(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>[linarith;(rcases f17 with f17|f17|f17<;>[(cases bpT x3 4<;>linarith);(cases bpT x3 5<;>[linarith;(cases bpT x5 3<;>[linarith;(cases bpT t 1<;>[(rcases f25 with f25|⟨f25,f25_1⟩<;>[(cases bpT ρ 5<;>[linarith;(cases bpT x4 3<;>[(cases bpT x6 (-10)<;>[linarith;(cases bpT x3 7<;>[(cases bpT x8 (-4)<;>linarith);linarith])]);(cases bpT x11 2<;>[linarith;(cases bpT ρ 8<;>[linarith;(cases bpT x3 11<;>linarith)])])])]);linarith]);(rcases f25 with f25|⟨f25,f25_1⟩<;>[(cases bpT x7 1<;>[linarith;(rcases f24 with f24|f24|f24|f24<;>[linarith;(cases bpT x8 (-3)<;>[(cases bpT x3 7<;>[linarith;(cases bpT x5 4<;>linarith)]);(cases bpT t 3<;>linarith)]);linarith;(cases bpT x2 1<;>[linarith;(cases bpT x8 (-3)<;>[(cases bpT x3 7<;>[linarith;(cases bpT x5 4<;>linarith)]);(cases bpT t 3<;>linarith)])])])]);(rcases f35 with f35|f35|f35|⟨f35,f35_1⟩<;>[(cases bpT x7 1<;>linarith);linarith;linarith;(cases bpT x7 1<;>[linarith;(cases bpT x10 (-1)<;>linarith)])])])])])]);linarith])]);(cases bpT x5 2<;>[(cases bpT x6 (-2)<;>[(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>linarith);(cases bpT t 1<;>[(cases bpT τ 4<;>linarith);(cases bpT x7 1<;>linarith)])]);(rcases f17 with f17|f17|f17<;>linarith)])])]);(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>[(rcases f21 with f21|f21<;>[linarith;(rcases f25 with f25|⟨f25,f25_1⟩<;>[(cases bpT x2 2<;>[(cases bpT x7 1<;>[(cases bpT x4 0<;>linarith);linarith]);(cases bpT x6 2<;>[linarith;(cases bpT x9 4<;>[linarith;(cases bpT x2 4<;>[linarith;(cases bpT x10 2<;>[linarith;(cases bpT x6 3<;>[linarith;(cases bpT x2 5<;>[linarith;(cases bpT x7 3<;>[linarith;(cases bpT x8 4<;>[linarith;(cases bpT x7 4<;>[linarith;(cases bpT ρ (-6)<;>[(cases bpT x4 (-3)<;>[(cases bpT a 19<;>[linarith;(cases bpT x7 5<;>linarith)]);linarith]);linarith])])])])])])])])])])]);linarith])]);(cases bpT x3 1<;>linarith)]);(rcases f25 with f25|⟨f25,f25_1⟩<;>[(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>[(cases bpT x8 1<;>[(cases bpT ρ 0<;>linarith);(cases bpT x2 2<;>[linarith;(cases bpT x6 2<;>linarith)])]);linarith]);linarith])]
theorem bpSfour3k1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3<= l/\l<=4) :
 0<=288512*((8*a+20*ρ-8*τ))+1836160*(H)-144256*(a)-28720*(y)-1691897*(τ)+2114873*(ucQ76 4 τ)+5679*(i)+22467*(m)-1274872*((a%2))+3439292:=by
 have hL:=bpLfour3k1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFfour1 s dv lev)
 linarith only[hL]
theorem bpLfour3k2 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 xA xC y ρ τ φ:ℤ) (hh:bpHfour2 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 xA xC y ρ τ φ) :
 0<=1836160*H+2163840*a+5679*i+22467*m-1274872*x1-728414*xA+2114873*xC-28720*y+5770240*ρ-3999993*τ:=by
 obtain ⟨⟨_,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,f15,f16,f17,⟨f18,f18_1⟩,f19,f20,f21,f25,f26,⟨f34,f34_1⟩,⟨f35,f35_1⟩,⟨f36,f36_1⟩,⟨f37,f37_1⟩,⟨f111,_⟩,f112,⟨gdv,_⟩,⟨g2,g2_1⟩,⟨_,g4_1⟩,⟨g7,_⟩,⟨_,g10_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0<=-1836160*H-2163840*a-5679*i-22467*m+1274872*x1+728414*xA-2114873*xC+28720*y-5770240*ρ+3999993*τ-1:=by clear * - bad0;omega
 rcases f20 with f20|f20|f20|f20<;>[(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>[(rcases f21 with f21|f21<;>[linarith;(cases bpT t 1<;>[(rcases f25 with ⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩<;>linarith);(cases bpT x6 1<;>[linarith;(cases bpT x9 2<;>[linarith;(cases bpT t 3<;>[(cases bpT ρ (-1)<;>linarith);(cases bpT x6 2<;>[linarith;(cases bpT x9 4<;>[linarith;(cases bpT t 5<;>[linarith;(cases bpT x6 3<;>[linarith;(cases bpT x9 6<;>[linarith;(cases bpT t 7<;>linarith)])])])])])])])])])]);linarith]);(cases bpT x6 1<;>[(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>linarith);(cases bpT x3 1<;>[(cases bpT x7 0<;>[linarith;(cases bpT τ 4<;>[(cases bpT x2 2<;>[(cases bpT x4 1<;>linarith);linarith]);(cases bpT a 4<;>[(cases bpT x5 (-1)<;>[(cases bpT ρ 1<;>linarith);linarith]);(cases bpT x9 2<;>[linarith;(cases bpT x6 2<;>[linarith;(cases bpT x7 1<;>[(cases bpT xC 2<;>[(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>[linarith;(cases bpT x2 3<;>linarith)]);linarith]);(cases bpT H 1<;>[(cases bpT ρ 1<;>linarith);(cases bpT a 7<;>linarith)])])])])])])]);(cases bpT x4 2<;>[(cases bpT x7 0<;>linarith);(rcases f17 with f17|f17|f17<;>[linarith;(cases bpT x2 5<;>[linarith;(cases bpT x4 3<;>[linarith;(cases bpT ρ 5<;>[(cases bpT x3 2<;>[linarith;(cases bpT x5 (-8)<;>[(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>linarith);linarith])]);(cases bpT x3 3<;>[(cases bpT x7 (-4)<;>[linarith;(cases bpT xC 10<;>linarith)]);(cases bpT x7 (-5)<;>linarith)])])])]);linarith])])])]);(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>[(rcases f21 with f21|f21<;>[linarith;(cases bpT t 1<;>[(rcases f25 with ⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩<;>linarith);(cases bpT x6 1<;>[linarith;(cases bpT x9 2<;>[linarith;(cases bpT t 3<;>[(cases bpT ρ (-1)<;>linarith);(cases bpT x6 2<;>[linarith;(cases bpT x9 4<;>[linarith;(cases bpT t 5<;>[linarith;(cases bpT x6 3<;>[linarith;(cases bpT x9 6<;>[linarith;(cases bpT t 7<;>linarith)])])])])])])])])])]);linarith]);(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>[(rcases f21 with f21|f21<;>[linarith;(cases bpT t 1<;>[(rcases f25 with ⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩<;>linarith);(cases bpT x6 1<;>[linarith;(cases bpT x9 2<;>linarith)])])]);linarith])]
theorem bpSfour3k2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3<= l/\l<=4) :
 0<=288512*((8*a+20*ρ-8*τ))+1836160*(H)-144256*(a)-28720*(y)-1691897*(τ)+2114873*(ucQ76 4 τ)+5679*(i)+22467*(m)-1274872*((a%2))-728414*(if (1:ℤ)<= a then (1:ℤ) else 0)+0:=by
 have hL:=bpLfour3k2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFfour2 s dv lev)
 linarith only[hL]
theorem bpLfour3k3 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ:ℤ) (hh:bpHfour3 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ) :
 0<=1836160*H+2163840*a+5679*i+22467*m-1274872*x1+2114873*xC-28720*y+5770240*ρ-3999993*τ-393693:=by
 obtain ⟨_,⟨f6,f6_1⟩,_,f9,f10,_,f13,f14,f15,f16,_,⟨f18,f18_1⟩,_,⟨f21,f21_1⟩,_,_,⟨f25,f25_1⟩,⟨f26,f26_1⟩,_,_,_,⟨g2,_⟩,_,⟨_,g9_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0<=-1836160*H-2163840*a-5679*i-22467*m+1274872*x1-2114873*xC+28720*y-5770240*ρ+3999993*τ+393692:=by clear * - bad0;omega
 cases bpT x5 1<;>[linarith;(cases bpT x6 0<;>linarith)]
theorem bpSfour3k3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3<= l/\l<=4) :
 0<=288512*((8*a+20*ρ-8*τ))+1836160*(H)-144256*(a)-28720*(y)-1691897*(τ)+2114873*(ucQ76 4 τ)+5679*(i)+22467*(m)-1274872*((a%2))-393693:=by
 have hL:=bpLfour3k3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFfour3 s dv lev)
 linarith only[hL]
theorem bpLfour3k4 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 xC y ρ τ φ:ℤ) (hh:bpHfour4 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 xC y ρ τ φ) :
 0<=1836160*H+2163840*a+5679*i+22467*m-1274872*x1+2114873*xC-28720*y+5770240*ρ-3999993*τ:=by
 obtain ⟨⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,f15,f16,f17,⟨f18,f18_1⟩,f19,f30,⟨f32,f32_1⟩,⟨f33,f33_1⟩,⟨f34,f34_1⟩,⟨f35,f35_1⟩,⟨f111,_⟩,⟨gdv,_⟩,⟨gC,gC_1⟩,⟨g2,_⟩,⟨g3,g3_1⟩,⟨g8,_⟩,⟨g10,_⟩⟩:=hh
 by_contra! bad0
 have bad : 0<=-1836160*H-2163840*a-5679*i-22467*m+1274872*x1-2114873*xC+28720*y-5770240*ρ+3999993*τ-1:=by clear * - bad0;omega
 rcases f30 with f30|f30|f30<;>[(cases bpT t 1<;>[(cases bpT x8 (-1)<;>[(cases bpT x3 3<;>[linarith;(cases bpT x5 2<;>[linarith;(rcases f17 with f17|f17|f17<;>[linarith;(cases bpT x3 5<;>[linarith;(cases bpT x5 3<;>[linarith;(cases bpT x4 3<;>[(cases bpT x6 (-9)<;>[(cases bpT xC 9<;>[linarith;(cases bpT τ 13<;>linarith)]);linarith]);(cases bpT x3 8<;>[(cases bpT x5 4<;>linarith);(cases bpT x9 2<;>linarith)])])])]);linarith])])]);(cases bpT x4 1<;>[(cases bpT τ 3<;>[(cases bpT x5 1<;>linarith);linarith]);(cases bpT x3 2<;>linarith)])]);(cases bpT x7 1<;>[linarith;(cases bpT x2 1<;>[(rcases f19 with f19|f19<;>[linarith;(cases bpT x4 1<;>[(cases bpT x6 (-2)<;>[linarith;(cases bpT x8 0<;>linarith)]);(cases bpT x5 2<;>[linarith;(rcases f17 with f17|f17|f17<;>[linarith;(cases bpT x3 5<;>[linarith;(cases bpT x5 3<;>linarith)]);linarith])])])]);(cases bpT x8 0<;>[(cases bpT x3 3<;>[linarith;(cases bpT x5 2<;>[linarith;(rcases f17 with f17|f17|f17<;>[linarith;(cases bpT x3 5<;>[linarith;(cases bpT x5 3<;>[linarith;(cases bpT x6 (-8)<;>[(cases bpT xC 9<;>[linarith;(cases bpT x3 7<;>[linarith;(cases bpT x5 4<;>linarith)])]);(rcases f19 with f19|f19<;>[linarith;(cases bpT x8 (-3)<;>linarith)])])])]);linarith])])]);(rcases f19 with f19|f19<;>[linarith;(cases bpT t 3<;>[(cases bpT x2 2<;>[(cases bpT τ 3<;>[(cases bpT x5 1<;>linarith);linarith]);(cases bpT ρ 1<;>linarith)]);(cases bpT x6 (-1)<;>[(cases bpT x2 2<;>[linarith;(cases bpT xC 1<;>[linarith;(cases bpT x3 3<;>linarith)])]);(cases bpT x7 2<;>[linarith;(cases bpT x2 3<;>[linarith;(cases bpT x6 0<;>[(cases bpT x8 1<;>linarith);linarith])])])])])])])])])]);(cases bpT x4 0<;>[(cases bpT x6 2<;>[(cases bpT t 2<;>linarith);(cases bpT x7 2<;>[linarith;(cases bpT ρ (-2)<;>[(cases bpT x4 (-1)<;>[(cases bpT x2 4<;>[linarith;(cases bpT x7 3<;>[linarith;(cases bpT x8 4<;>[linarith;(cases bpT x7 4<;>[linarith;(cases bpT ρ (-5)<;>linarith)])])])]);linarith]);linarith])])]);(rcases f19 with f19|f19<;>[(cases bpT x6 1<;>linarith);(cases bpT t 1<;>linarith)])]);(rcases f19 with f19|f19<;>[(cases bpT x7 1<;>[linarith;(cases bpT x4 0<;>[(cases bpT x6 2<;>linarith);linarith])]);(cases bpT t 1<;>linarith)])]
theorem bpSfour3k4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3<= l/\l<=4) :
 0<=288512*((8*a+20*ρ-8*τ))+1836160*(H)-144256*(a)-28720*(y)-1691897*(τ)+2114873*(ucQ76 4 τ)+5679*(i)+22467*(m)-1274872*((a%2))+0:=by
 have hL:=bpLfour3k4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFfour4 s dv lev)
 linarith only[hL]
theorem bpCfour3 {h:ℤ} {l:ℕ} (level:h=4) (jl:3<=l/\l<=4):
 uik76 ⟨288512,1836160,-144256,-28720,-1691897,2114873,0⟩ bpRfour3 h l:=by
 subst h
 intro k a H ρ τ y t φ i m s dv
 have cap:=s.kind
 interval_cases k
 .have v:=bpSfour3k0 s dv jl
  norm_num [bpRfour3,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 .have v:=bpSfour3k1 s dv jl
  norm_num [bpRfour3,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 .have v:=bpSfour3k2 s dv jl
  by_cases ap : (1:ℤ)<= a <;> norm_num [bpRfour3,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 .have v:=bpSfour3k3 s dv jl
  norm_num [bpRfour3,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 .have v:=bpSfour3k4 s dv jl
  norm_num [bpRfour3,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
theorem bpEfour3 {W A R H Y₀ S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Y₀ S U C B) (uc:4*U<=W+n0+n1) (sc:S<=2097152+8*U)
 (paid:bpRfour3.total
  ((⟨288512,1836160,-144256,-28720,-1691897,2114873,0⟩:Mix).eval
   (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m):
  boostedPaid76 bpRfour3
   3999990 0 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold boostedPaid76
 simp only[bpRfour3,Rate.total, Mix.eval] at paid ⊢
 norm_num
 rcases ha with ha|ha <;> linarith only[hm,hu,hy,he,hc,hn,hb,ha,paid,uc,sc]
end ProximityPrize.SubmissionBinaryLower.ufn.J60
