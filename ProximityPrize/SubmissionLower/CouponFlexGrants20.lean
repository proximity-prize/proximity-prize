import ProximityPrize.SubmissionLower.CouponPanel20
import ProximityPrize.SubmissionLower.LaneMoments20
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 48000
set_option synthInstance.maxHeartbeats 180000
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.ahm.ahl.dZv
open Finset baw.avW baw.avW.Mixed.dQE ProximityPrize.Benchmark
open scoped Classical
def hIX(e i:ℕ):=
 (if e=3 then d32.hIW.lower (88021-5*i) (28892-i)
  else hIW.lower (88021-5*i) (28892-i))*(2127239393-80*i)
def hHW(e u v:ℕ):Prop:=
 blocks (hIX e) 17605=u∧blocks (fun i=>hIX e i*i) 17605=v
theorem hHW.aid{e u v b B R:ℕ}(h:hHW e u v)(he:(7-e)*R+v*b≤u*B):
  (7-e)*R≤blocks (fun i=>hIX e i*(B-b*i)) 17605:=by
 have hh:u*B≤blocks (fun i=>hIX e i*(B-b*i)) 17605+v*b:=by
  rcases h with ⟨rfl,rfl⟩
  rw[dQM,dQM,dQM,sum_mul,sum_mul, ←sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw[Nat.mul_assoc _ i b, ←Nat.mul_add,Nat.mul_comm i b]
  apply Nat.mul_le_mul_left
  omega
 exact Nat.le_of_add_le_add_right (he.trans hh)
theorem hHW.valid{e u v b B R a:ℕ}(h:hHW e u v)
  (he:(7-e)*R+v*b≤u*B)(k:e=3∨e=4)(ha:a≤80)
  (hp:1≤b)(hb:b≤19)(hB:430000≤B):
  R≤a4T e (tagged a b B) 17605:=by
 have hmin:min 17605 ((B-1)/b+1)=17605:=
  min_eq_left (Nat.le_succ_of_le ((Nat.le_div_iff_mul_le hp).mpr (by omega)))
 have t:=h.aid he
 rcases k with rfl|rfl
 · have hs:=d32.hIW.hIY (D:=88021) (W:=28892) (A:=2127239393)
    (B:=B) (n:=17605) ha (le_refl b) hp
   rw[hmin] at hs
   have h₀:4*R≤4*a4T 3 (tagged a b B) 17605:=le_trans t hs
   omega
 · have hs:=hIW.hIY (D:=88021) (W:=28892) (A:=2127239393)
    (B:=B) (n:=17605) ha (le_refl b) hp
   rw[hmin] at hs
   have h₀:3*R≤3*a4T 4 (tagged a b B) 17605:=le_trans t hs
   omega
theorem hHZ{a b B F:ℕ}(ha:1≤a)
  (hf:aaE 88021 28892 2127239393 B 5 1 b 17605=F):
  dQW (tagged a b B) 17605≤F:=by
 rw[←hf,aaE,dQM]
 unfold dQW
 apply sum_le_sum
 intro i _
 simp only[dQO,tagged,one_mul,Nat.sub_zero,mul_zero]
 exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left
  (by simpa using Nat.mul_le_mul_right (i+1) ha) _))
theorem hH3(a b B:ℕ):
  dRd (tagged a b B)=443663901883923216*2127239393*B:=by
 rw[←hIU.bGD,dQV,dQM]
 simp only[dRd,limit,baG.depth,baG.agE,tagged,dQO,mul_zero,Nat.sub_zero,sum_mul]
end ahk.Geo.ahm.ahl.dZv
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.ahm.ahl.dZv
open Finset baw.avW baw.avW.Mixed.dQE ProximityPrize.Benchmark
open scoped Classical
theorem hIR:hHW 3 0x49409d23a1ced6671c6e40 0x5d0db493f4445fdf7bc500ef4:=
 ⟨by decide+kernel,by decide+kernel⟩
end ahk.Geo.ahm.ahl.dZv
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.ahm.ahl.dZv
open Finset baw.avW baw.avW.Mixed.dQE ProximityPrize.Benchmark
open scoped Classical
theorem hIO:hHW 4 0x3f45f722ea2fbc9699ff6c 0x45e04afc4e966079866a874a8:=
 ⟨by decide+kernel,by decide+kernel⟩
end ahk.Geo.ahm.ahl.dZv
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.ahm.ahl.dZv
open Finset baw.avW baw.avW.Mixed.dQE ProximityPrize.Benchmark
open scoped Classical
def dQ7(B F R V s v:ℕ)(h:ℤ):ℤ:=
 6*dRD.dQK 4776 2127239393 B h -
  36*(2*h*F+3*(h-v)*(443663901883923216*(2127239393:ℤ)*B-6*R)+
   6*bb9*(47207+h-2*s)*V)
def dOm(B F R V s v:ℕ):Prop:=
 0<dQ7 B F R V s v 1097∧0<dQ7 B F R V s v 1144
instance (B F R V s v:ℕ):Decidable (dOm B F R V s v):=by unfold dOm;infer_instance
theorem dOm.positive{B F R V h s v:ℕ}(ok:dOm B F R V s v)
  (hl:1097≤h)(hu:h≤1144):0<dQ7 B F R V s v h:=by
 let d:=dQ7 B F R V s v
 have hlin:47*d h=(1144-h)*d 1097+((h:ℤ)-1097)*d 1144:=by
  unfold d dQ7 cfs.dQK
  ring
 have hlo:0≤(h:ℤ)-1097:=by omega
 have hhi:0≤1144-(h:ℤ):=by omega
 have hm:0<47*d h:=by
  rw[hlin]
  rcases lt_or_eq_of_le hlo with hx|hx
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hhi ok.1.le) (mul_pos hx ok.2)
  · exact add_pos_of_pos_of_nonneg (mul_pos (by omega) ok.1) (mul_nonneg hlo ok.2.le)
 exact pos_of_mul_pos_right hm (by decide)
def safe(B F R V:ℕ):Prop:=
 dOm B F R V 1086 0∧dOm B F R V 1000 3∧dOm B F R V 0 20
instance (B F R V:ℕ):Decidable (safe B F R V):=by unfold safe;infer_instance
theorem safe.apply{B F R V h s v:ℕ}(ok:safe B F R V)
  (k:d0m s v)(hl:1097≤h)(hu:h≤1144)(hB:430000≤B):
  36*((2*(h:ℚ))*F+3*↑(h-v:ℕ)*(443663901883923216*2127239393*B-6*R)+
   6*bb9*↑(47207+h-2*s:ℕ)*V) <
    6*(Mixed.aaP 64468 88021 28892 4776 2127239392 (B-1) h:ℚ):=by
 have endp:dOm B F R V s v:=by
  rcases k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ok.1
  · exact ok.2.1
  · exact ok.2.2
 have hv:v≤h:=by unfold d0m at k;omega
 have hs:2*s≤47207+h:=by unfold d0m at k;omega
 have hs₁:=cfs.hHX dRC 4776 2127239393 B h (by decide) (by omega) (by omega)
 change dRD.dQK 4776 2127239393 B h ≤
  Mixed.aaP 64468 88021 28892 4776 2127239392 (B-1) h at hs₁
 have ineq:=sub_pos.mp (endp.positive hl hu)
 have z:=lt_of_lt_of_le ineq (mul_le_mul_of_nonneg_left hs₁ (show(0:ℤ)≤6 by decide))
 rw[Nat.cast_sub hv,Nat.cast_sub hs]
 push_cast
 exact_mod_cast z
theorem cfu{e b B V F R u v:ℕ}
  (k:e=3∨e=4)(hb:1≤b)(hb':b≤19)(hB:430000≤B)
  (hf:aaE 88021 28892 2127239393 B 5 1 b 17605=F)
  (hr:hHW e u v)(pay:(7-e)*R+v*b≤u*B)(ok:safe B F R V):
  c6z e b B V:=by
 intro a h s w ha ha' hl hu ht
 have hs:=ok.apply ht hl hu hB
 let q:=tagged a b B
 have hx:6 * ∑i∈range 17605,dZJ q (i+1) 0≤(F:ℚ):=by
  have H:(dQW q 17605:ℚ)=6 * ∑i∈range 17605,dZJ q (i+1) 0:=by
   simp only[dQW,Nat.cast_sum,hHY,mul_sum]
  rw[←H]
  exact_mod_cast hHZ ha hf
 have hy:6 * ∑j∈range (limit q 0),dZJ q 0 (j+1) =
   443663901883923216*(2127239393:ℚ)*B:=by
  have H:(dRd q:ℚ)=6 * ∑j∈range (limit q 0),dZJ q 0 (j+1):=by
   simp only[dRd,Nat.cast_sum,hHY,mul_sum]
  rw[←H]
  exact_mod_cast hH3 a b B
 have hz:(R:ℚ)≤a4T e q 17605:=by exact_mod_cast hr.valid pay k ha' hb hb' hB
 have hu₁:=mul_le_mul_of_nonneg_left hx (show(0:ℚ)≤2*h by positivity)
 have hu₂:=mul_le_mul_of_nonneg_left hz (show(0:ℚ)≤3*↑(h-w:ℕ) by positivity)
 have hu₃:=congrArg (fun z:ℚ=>3*↑(h-w:ℕ)*z) hy
 unfold dZD
 unfold q at *
 push_cast at hs ⊢
 linarith only[hs,hu₁,hu₂,hu₃]
end ahk.Geo.ahm.ahl.dZv
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.ahm.ahl.dZv
open Finset baw.avW baw.avW.Mixed.dQE ProximityPrize.Benchmark
open scoped Classical
theorem hH4:hIS 88021 28892 2127239393 5 1 17605 0x3805e3ffbf70e292bd6f1c8 0x3a8410d87d687e2a609df0fae8:=
 ⟨by decide+kernel,by decide+kernel⟩
end ahk.Geo.ahm.ahl.dZv
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.ahm.ahl.dZv
open Finset baw.avW baw.avW.Mixed.dQE ProximityPrize.Benchmark
open scoped Classical
theorem hH5:c6z 3 1 690000 746271655917224623324:=
 cfu (F:=0x24a2f44031072ac9af00e08b0b98) (R:=0xbf5b4fca7e11af6f21324d8943) Dp Dp Dp Dp
  (hH4.close Kq) hIR Kq Kq
theorem hIi:c6z 3 2 680000 743794527318570192320:=
 cfu (F:=0x23dfa9cdb5275fb25c5fc6557c30) (R:=0xbb1bbdf99e487609dc5194dc86) Dp Dp Dp Dp
  (hH4.close Kq) hIR Kq Kq
theorem hIj:c6z 3 3 670000 741317398719915761316:=
 cfu (F:=0x231c5f5b3947949b09beac1fecc8) (R:=0xb6dc2c28be7f3ca49770dc2fc9) Dp Dp Dp Dp
  (hH4.close Kq) hIR Kq Kq
theorem hIk:c6z 3 4 660000 738840270121261330312:=
 cfu (F:=0x225914e8bd67c983b71d91ea5d60) (R:=0xb29c9a57deb6033f529023830c) Dp Dp Dp Dp
  (hH4.close Kq) hIR Kq Kq
theorem hIl:c6z 3 5 650000 736363141522606899308:=
 cfu (F:=0x2195ca764187fe6c647c77b4cdf8) (R:=0xae5d0886feecc9da0daf6ad64f) Dp Dp Dp Dp
  (hH4.close Kq) hIR Kq Kq
theorem hIo:c6z 3 6 640000 733886012923952468304:=
 cfu (F:=0x20d28003c5a8335511db5d7f3e90) (R:=0xaa1d76b61f239074c8ceb22992) Dp Dp Dp Dp
  (hH4.close Kq) hIR Kq Kq
theorem hIp:c6z 3 7 630000 731408884325298037300:=
 cfu (F:=0x200f359149c8683dbf3a4349af28) (R:=0xa5dde4e53f5a570f83edf97cd5) Dp Dp Dp Dp
  (hH4.close Kq) hIR Kq Kq
theorem hIq:c6z 3 8 620000 728931755726643606296:=
 cfu (F:=0x1f4beb1ecde89d266c9929141fc0) (R:=0xa19e53145f911daa3f0d40d018) Dp Dp Dp Dp
  (hH4.close Kq) hIR Kq Kq
theorem hIr:c6z 3 9 600000 710587393705420427586:=
 cfu (F:=0x1dffda4aaea66f75f1b79299fbd8) (R:=0x9a936644efcfbc5f333ae37a5b) Dp Dp Dp Dp
  (hH4.close Kq) hIR Kq Kq
theorem hH6:c6z 3 10 590000 708110265106765996582:=
 cfu (F:=0x1d3c8fd832c6a45e9f1678646c70) (R:=0x9653d474100682f9ee5a2acd9e) Dp Dp Dp Dp
  (hH4.close Kq) hIR Kq Kq
theorem hH7:c6z 3 11 570000 689765903085542817871:=
 cfu (F:=0x1bf07f04138476ae2434e1ea4888) (R:=0x8f48e7a4a04521aee287cd77e1) Dp Dp Dp Dp
  (hH4.close Kq) hIR Kq Kq
theorem hH8:c6z 3 12 560000 687288774486888386867:=
 cfu (F:=0x1b2d349197a4ab96d193c7b4b920) (R:=0x8b0955d3c07be8499da714cb24) Dp Dp Dp Dp
  (hH4.close Kq) hIR Kq Kq
theorem hH9:c6z 3 13 540000 668944412465665208157:=
 cfu (F:=0x19e123bd78627de656b2313a9538) (R:=0x83fe690450ba86fe91d4b77567) Dp Dp Dp Dp
  (hH4.close Kq) hIR Kq Kq
theorem hIa:c6z 3 14 520000 650600050444442029446:=
 cfu (F:=0x189512e959205035dbd09ac07150) (R:=0x7cf37c34e0f925b386025a1faa) Dp Dp Dp Dp
  (hH4.close Kq) hIR Kq Kq
theorem hIb:c6z 3 15 510000 648122921845787598442:=
 cfu (F:=0x17d1c876dd40851e892f808ae1e8) (R:=0x78b3ea64012fec4e4121a172ed) Dp Dp Dp Dp
  (hH4.close Kq) hIR Kq Kq
theorem hIc:c6z 3 16 490000 629778559824564419731:=
 cfu (F:=0x1685b7a2bdfe576e0e4dea10be00) (R:=0x71a8fd94916e8b03354f441d30) Dp Dp Dp Dp
  (hH4.close Kq) hIR Kq Kq
theorem hIf:c6z 3 17 470000 611434197803341241021:=
 cfu (F:=0x1539a6ce9ebc29bd936c53969a18) (R:=0x6a9e10c521ad29b8297ce6c773) Dp Dp Dp Dp
  (hH4.close Kq) hIR Kq Kq
theorem hIg:c6z 3 18 450000 593089835782118062310:=
 cfu (F:=0x13ed95fa7f79fc0d188abd1c7630) (R:=0x639323f5b1ebc86d1daa8971b6) Dp Dp Dp Dp
  (hH4.close Kq) hIR Kq Kq
theorem hIh:c6z 3 19 430000 574745473760894883600:=
 cfu (F:=0x12a185266037ce5c9da926a25248) (R:=0x5c883726422a672211d82c1bf9) Dp Dp Dp Dp
  (hH4.close Kq) hIR Kq Kq
theorem hIs:c6z 4 1 690000 823852869777889594834:=
 cfu (F:=0x24a2f44031072ac9af00e08b0b98) (R:=0xdc9a6f4a01c97112ec9dcb1b08) Dp Dp Dp Dp
  (hH4.close Kq) hIO Kq Kq
theorem hID:c6z 4 2 680000 820246554664546372090:=
 cfu (F:=0x23dfa9cdb5275fb25c5fc6557c30) (R:=0xd7ede40d7edd017e26310fd090) Dp Dp Dp Dp
  (hH4.close Kq) hIO Kq Kq
theorem hIE:c6z 4 3 670000 816640239551203149347:=
 cfu (F:=0x231c5f5b3947949b09beac1fecc8) (R:=0xd34158d0fbf091e95fc4548618) Dp Dp Dp Dp
  (hH4.close Kq) hIO Kq Kq
theorem hIF:c6z 4 4 660000 813033924437859926604:=
 cfu (F:=0x225914e8bd67c983b71d91ea5d60) (R:=0xce94cd94790422549957993ba0) Dp Dp Dp Dp
  (hH4.close Kq) hIO Kq Kq
theorem hIG:c6z 4 5 650000 809427609324516703861:=
 cfu (F:=0x2195ca764187fe6c647c77b4cdf8) (R:=0xc9e84257f617b2bfd2eaddf128) Dp Dp Dp Dp
  (hH4.close Kq) hIO Kq Kq
theorem hIH:c6z 4 6 640000 805821294211173481118:=
 cfu (F:=0x20d28003c5a8335511db5d7f3e90) (R:=0xc53bb71b732b432b0c7e22a6b0) Dp Dp Dp Dp
  (hH4.close Kq) hIO Kq Kq
theorem hII:c6z 4 7 630000 802214979097830258375:=
 cfu (F:=0x200f359149c8683dbf3a4349af28) (R:=0xc08f2bdef03ed3964611675c38) Dp Dp Dp Dp
  (hH4.close Kq) hIO Kq Kq
theorem hIK:c6z 4 8 620000 798608663984487035632:=
 cfu (F:=0x1f4beb1ecde89d266c9929141fc0) (R:=0xbbe2a0a26d5264017fa4ac11c0) Dp Dp Dp Dp
  (hH4.close Kq) hIO Kq Kq
theorem hIM:c6z 4 9 600000 778010681157498582850:=
 cfu (F:=0x1dffda4aaea66f75f1b79299fbd8) (R:=0xb3fe3663fe71fc2fd042c2f908) Dp Dp Dp Dp
  (hH4.close Kq) hIO Kq Kq
theorem hIt:c6z 4 10 590000 774404366044155360107:=
 cfu (F:=0x1d3c8fd832c6a45e9f1678646c70) (R:=0xaf51ab277b858c9b09d607ae90) Dp Dp Dp Dp
  (hH4.close Kq) hIO Kq Kq
theorem hIu:c6z 4 11 570000 753806383217166907325:=
 cfu (F:=0x1bf07f04138476ae2434e1ea4888) (R:=0xa76d40e90ca524c95a741e95d8) Dp Dp Dp Dp
  (hH4.close Kq) hIO Kq Kq
theorem hIv:c6z 4 12 560000 750200068103823684582:=
 cfu (F:=0x1b2d349197a4ab96d193c7b4b920) (R:=0xa2c0b5ac89b8b5349407634b60) Dp Dp Dp Dp
  (hH4.close Kq) hIO Kq Kq
theorem hIw:c6z 4 13 540000 729602085276835231800:=
 cfu (F:=0x19e123bd78627de656b2313a9538) (R:=0x9adc4b6e1ad84d62e4a57a32a8) Dp Dp Dp Dp
  (hH4.close Kq) hIO Kq Kq
theorem hIx:c6z 4 14 520000 709004102449846779018:=
 cfu (F:=0x189512e959205035dbd09ac07150) (R:=0x92f7e12fabf7e59135439119f0) Dp Dp Dp Dp
  (hH4.close Kq) hIO Kq Kq
theorem hIy:c6z 4 15 510000 705397787336503556275:=
 cfu (F:=0x17d1c876dd40851e892f808ae1e8) (R:=0x8e4b55f3290b75fc6ed6d5cf78) Dp Dp Dp Dp
  (hH4.close Kq) hIO Kq Kq
theorem hIz:c6z 4 16 490000 684799804509515103493:=
 cfu (F:=0x1685b7a2bdfe576e0e4dea10be00) (R:=0x8666ebb4ba2b0e2abf74ecb6c0) Dp Dp Dp Dp
  (hH4.close Kq) hIO Kq Kq
theorem hIA:c6z 4 17 470000 664201821682526650711:=
 cfu (F:=0x1539a6ce9ebc29bd936c53969a18) (R:=0x7e8281764b4aa6591013039e08) Dp Dp Dp Dp
  (hH4.close Kq) hIO Kq Kq
theorem hIB:c6z 4 18 450000 643603838855538197929:=
 cfu (F:=0x13ed95fa7f79fc0d188abd1c7630) (R:=0x769e1737dc6a3e8760b11a8550) Dp Dp Dp Dp
  (hH4.close Kq) hIO Kq Kq
theorem hIC:c6z 4 19 430000 623005856028549745148:=
 cfu (F:=0x12a185266037ce5c9da926a25248) (R:=0x6eb9acf96d89d6b5b14f316c98) Dp Dp Dp Dp
  (hH4.close Kq) hIO Kq Kq
theorem d5n:ajS:=by
 intro e b hk hl hu
 have hb:b=1∨b=2∨b=3∨b=4∨b=5∨b=6∨b=7∨b=8∨b=9∨b=10∨b=11∨b=12∨b=13∨b=14∨b=15∨b=16∨b=17∨b=18∨b=19:=by omega
 rcases hk with rfl|rfl
 · rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
   · exact hH5
   · exact hIi
   · exact hIj
   · exact hIk
   · exact hIl
   · exact hIo
   · exact hIp
   · exact hIq
   · exact hIr
   · exact hH6
   · exact hH7
   · exact hH8
   · exact hH9
   · exact hIa
   · exact hIb
   · exact hIc
   · exact hIf
   · exact hIg
   · exact hIh
 · rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
   · exact hIs
   · exact hID
   · exact hIE
   · exact hIF
   · exact hIG
   · exact hIH
   · exact hII
   · exact hIK
   · exact hIM
   · exact hIt
   · exact hIu
   · exact hIv
   · exact hIw
   · exact hIx
   · exact hIy
   · exact hIz
   · exact hIA
   · exact hIB
   · exact hIC
end ahk.Geo.ahm.ahl.dZv
end
end
end
