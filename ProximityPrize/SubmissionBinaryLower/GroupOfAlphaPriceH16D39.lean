import ProximityPrize.SubmissionBinaryLower.PriceFacts50
import ProximityPrize.SubmissionBinaryLower.GroupOfAlphaCost39
set_option autoImplicit false
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5000
open Point39

section
theorem Point39.validH16E:Valid .h16 eSpec ⟨120,129,73,72,48,14,10,8,2,0,291,652,331,0,0⟩:=by
  constructor
  · intro K r w e v i a H c L X Y b z q range b0 bi so src hz hsp mod16 hw hn hv3 cost
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Window.bound,Weight.localPrice] at range ⊢
    simp only [Point39.Zero,eSpec,zero_mul,zero_add] at cost
    clear hsp
    rcases cost with h|h|h|h|h|h|h|h <;> first | omega | grind (splits:=12) -ring
  · intro K r w G e v i a H c L X Y b z q range b0 bi so src hz evenH hG hw hcase parity hY
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Window.bound,Weight.localPrice] at range ⊢
    simp only [eSpec,zero_mul,add_zero,one_mul] at hY
    obtain ⟨va,residual,rG,re⟩:=numFar50 qn50 b0 bi so evenH hG hw hcase
    clear qn50
    have lo:16≤H:=by clear * - range;omega
    have hiH:H≤16:=by clear * - range;omega
    rcases hcase with h|h
    · first | linarith | omega
    · rcases parity with pa|pa|pa <;> first | linarith | omega
  · intro K r w G e v i a H c L X Y b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Window.bound,Weight.localPrice] at range ⊢
    simp only [Near,eSpec] at hN
    obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩:=hN
    obtain ⟨hre,hir,hrv,hw1⟩:=numNear50 qn50 src hs3 hv3
    clear qn50
    have lo:16≤H:=by clear * - range;omega
    have hiH:H≤16:=by clear * - range;omega
    have hf:0≤120*K+129*r-73*w-48*e-291*v+652*i-331*b:=by
      clear * - hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
      by_cases sm:r≤1
      · by_cases rr:r=1
        · have:=hw1 rr
          omega
        omega
      by_cases odd:e=1
      · have ge:3≤ r:=by omega
        first | linarith | omega
      have even:e=0:=by omega
      first | linarith | omega
    rcases hG with h|h|h
    · have hd:=hY1 h
      clear hY0 hY1 hhi
      rcases hd with u|u|u|u
      · rcases hM with hm|hm <;> first | linarith | omega
      · rcases hM with hm|hm <;> first | linarith | omega
      · rcases hM with hm|hm <;> first | linarith | omega
      · linarith
    · have hY:=hY0 (by clear * - h hH;omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big:4*G-H < M
      · have hh:=hhi big
        first | linarith | omega
      · first | linarith | omega
      · have hh:=hhi big
        first | linarith | omega
      · first | linarith | omega
    · have hY:=hY0 (by clear * - h hH;omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big:4*G-H < M
      · have hh:=hhi big
        first | linarith | omega
      · first | linarith | omega
      · have hh:=hhi big
        first | linarith | omega
      · first | linarith | omega
  · intro K r w G e v i a H c L X Y b z q range b0 bi so src hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Window.bound,Weight.localPrice] at range ⊢
    simp only [Main,eSpec] at hmt ht
    have rlo:16≤ H:=by clear * - range;omega
    have rhi:H≤16:=by clear * - range;omega
    let s:=2*K-w+3*i-4*v-b
    let y:=3*r-2*G
    have hs0:0≤s:=by unfold s;linarith
    have hy:a-i+4*v≤y:=by unfold y;linarith
    have hy':5*a+2*e-5*i-2≤3*y:=by unfold y;linarith
    have py:(y-e)%2=0:=by unfold y;clear * - hp;omega
    have hy3:3*(a-i)+e≤2*y:=by
      clear * - py hy hy' ha hi hv he src
      clear_value y
      by_cases h:i=1
      · have:=src h
        rcases numA4 ha with av|av|av|av|av <;> omega
      have iz:i=0:=by omega
      omega
    have ext:e+b≤s+a+i:=by
      have par:(s-e-a-i-b)%2=0:=by unfold s;clear * - hwr hp;omega
      clear * - par hs0 ha hi hv he b0 bi
      clear_value s
      omega
    have va:v=1→a=1:=fun h=> (hv1 h).1
    have cutY: -4 ≤ -78*a+2832*i-306*v-1626*b-288*e+284*y:=by
      clear * - hy hy3 hy' py ha hi hv he b0 bi src va
      clear_value y
      by_cases v1:v=1
      · have:=va v1
        omega
      have vz:v=0:=by omega
      by_cases i1:i=1
      · have:=src i1
        omega
      have iz:i=0:=by omega
      have hye:e≤y:=by omega
      have ev:e=0∨e=1:=by omega
      rcases ev with ev | ev <;> omega
    unfold y at cutY
    have cutU:0≤2166*a+11604*i+1878*v-7278*b-1440*e+2652*s:=by
      clear * - hs0 ext ha hi hv he b0 bi src va
      clear_value s
      by_cases iv:i=1
      · have:=src iv
        omega
      have iz:i=0:=by omega
      omega
    unfold s at cutU
    have cutW:0 ≤ -3474*a+11736*i-5238*v-5958*b-864*e+2652*y:=by
      clear * - hy hy3 hy' py ha hi hv he b0 bi src va
      clear_value y
      by_cases v1:v=1
      · have:=va v1
        omega
      have vz:v=0:=by omega
      by_cases i1:i=1
      · have:=src i1
        omega
      have iz:i=0:=by omega
      have hye:e≤y:=by omega
      have ev:e=0∨e=1:=by omega
      rcases ev with ev | ev <;> omega
    unfold y at cutW
    rcases hmc with h|h|h|h
    · obtain u|u|u|u|u|u|u|u:=ht h
      · linarith
      · linarith
      · linarith
      · have residue:(2*s+6*a+9*H-6*i+8*v+2*b-10*e)%20=0:=by
          have rr:2*s+6*a+9*H-6*i+8*v+2*b-10*e=10*(r-e):=by
            unfold s
            linarith
          rw [rr]
          clear * - hp
          omega
        have sharp:12*H≤4332*a+23208*i+3756*v-14556*b-2880*e+5304*s:=by
          clear * - residue hs0 ha hi hv he b0 bi src va range ext
          clear_value s
          by_cases v1:v=1
          · have:=va v1
            have vv:i=0:=by omega
            have bb:b=0:=by omega
            have ev:e=0∨e=1:=by omega
            rcases ev with ev|ev <;> omega
          have vz:v=0:=by omega
          by_cases i1:i=1
          · have:=src i1
            have hb:b=0∨b=1:=by omega
            rcases hb with hb | hb <;> omega
          have iz:i=0:=by omega
          have bz:b=0:=by omega
          have ev:e=0∨e=1:=by omega
          by_contra bad
          have av:a=0∨a=1∨a=2∨a=3∨a=4∨a=5∨a=6∨a=7∨a=8∨a=9:=by
            clear residue
            omega
          clear * - av ev residue range bad bz iz vz hs0
          rcases av with av|av|av|av|av|av|av|av|av|av <;> rcases ev with ev|ev <;> omega
        unfold s at sharp
        linarith
      · have residue:(2*s+6*a+8*H-6*i+8*v+2*b-10*e)%20=0:=by
          have rr:2*s+6*a+8*H-6*i+8*v+2*b-10*e=10*(r-e):=by
            unfold s
            linarith
          rw [rr]
          clear * - hp
          omega
        have sharp:24*H≤4332*a+23208*i+3756*v-14556*b-2880*e+5304*s:=by
          clear * - residue hs0 ha hi hv he b0 bi src va range ext
          clear_value s
          by_cases v1:v=1
          · have:=va v1
            have vv:i=0:=by omega
            have bb:b=0:=by omega
            have ev:e=0∨e=1:=by omega
            rcases ev with ev|ev <;> omega
          have vz:v=0:=by omega
          by_cases i1:i=1
          · have:=src i1
            have hb:b=0∨b=1:=by omega
            rcases hb with hb | hb <;> omega
          have iz:i=0:=by omega
          have bz:b=0:=by omega
          have ev:e=0∨e=1:=by omega
          by_contra bad
          have av:a=0∨a=1∨a=2∨a=3∨a=4∨a=5∨a=6∨a=7∨a=8∨a=9:=by
            clear residue
            omega
          clear * - av ev residue range bad bz iz vz hs0
          rcases av with av|av|av|av|av|av|av|av|av|av <;> rcases ev with ev|ev <;> omega
        unfold s at sharp
        linarith
      · have residue:(2*s+6*a+7*H-6*i+8*v+2*b-10*e)%20=0:=by
          have rr:2*s+6*a+7*H-6*i+8*v+2*b-10*e=10*(r-e):=by
            unfold s
            linarith
          rw [rr]
          clear * - hp
          omega
        have sharp:516*H≤4332*a+23208*i+3756*v-14556*b-2880*e+5304*s:=by
          clear * - residue hs0 ha hi hv he b0 bi src va range ext
          clear_value s
          by_cases v1:v=1
          · have:=va v1
            have vv:i=0:=by omega
            have bb:b=0:=by omega
            have ev:e=0∨e=1:=by omega
            rcases ev with ev|ev <;> omega
          have vz:v=0:=by omega
          by_cases i1:i=1
          · have:=src i1
            have hb:b=0∨b=1:=by omega
            rcases hb with hb | hb <;> omega
          have iz:i=0:=by omega
          have bz:b=0:=by omega
          have ev:e=0∨e=1:=by omega
          by_contra bad
          have av:a=0∨a=1∨a=2∨a=3∨a=4∨a=5∨a=6∨a=7∨a=8∨a=9:=by
            clear residue
            omega
          clear * - av ev residue range bad bz iz vz hs0
          rcases av with av|av|av|av|av|av|av|av|av|av <;> rcases ev with ev|ev <;> omega
        unfold s at sharp
        linarith
      · have res:(y-H)%3=0:=by
          unfold y
          clear * - h
          omega
        have sharp:120*H ≤ -6948*a+23472*i-10476*v-11916*b-1728*e+5304*y:=by
          clear * - hy hy3 hy' py ha hi hv he b0 bi src va res range
          clear_value y
          by_cases v1:v=1
          · have:=va v1
            have vv:i=0:=by omega
            have bb:b=0:=by omega
            have ev:e=0∨e=1:=by omega
            rcases ev with ev|ev <;> omega
          have vz:v=0:=by omega
          by_cases i1:i=1
          · have:=src i1
            have hb:b=0∨b=1:=by omega
            rcases hb with hb|hb <;> omega
          have iz:i=0:=by omega
          have bz:b=0:=by omega
          have ev:e=0∨e=1:=by omega
          by_contra bad
          have ay:a=0∨a=1∨a=2∨a=3∨a=4∨a=5∨a=6∨a=7∨a=8∨a=9:=by
            clear res
            omega
          rcases ay with ay|ay|ay|ay|ay|ay|ay|ay|ay|ay <;> rcases ev with ev|ev <;> omega
        unfold y at sharp
        linarith
      · linarith
    · have vm:=hmt (by linarith)
      obtain u|u|u:=hmt2 h.1
      · linarith
      · linarith
      · linarith
    · have vm:=hmt (by linarith)
      obtain u|u|u:=hmt3 h.1
      · linarith
      · linarith
      · linarith
    · have vm:=hmt (by linarith)
      linarith

end
section
theorem Point39.validH16D:Valid .h16 dSpec ⟨120,127,76,66,50,14,9,10,0,0,291,652,331,0,0⟩:=by
  constructor
  · intro K r w e v i a H c L X Y b z q range b0 bi so src hz hsp mod16 hw hn hv3 cost
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Window.bound,Weight.localPrice] at range ⊢
    simp only [Point39.Zero,dSpec,zero_mul,zero_add] at cost
    clear hsp
    rcases cost with h|h|h|h|h|h|h|h <;> first | omega | grind (splits:=12) -ring
  · intro K r w G e v i a H c L X Y b z q range b0 bi so src hz evenH hG hw hcase parity hY
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Window.bound,Weight.localPrice] at range ⊢
    simp only [dSpec,zero_mul,add_zero,one_mul] at hY
    obtain ⟨va,residual,rG,re⟩:=numFar50 qn50 b0 bi so evenH hG hw hcase
    clear qn50
    have lo:16≤H:=by clear * - range;omega
    have hiH:H≤16:=by clear * - range;omega
    rcases hcase with h|h
    · first | linarith | omega
    · rcases parity with pa|pa|pa <;> first | linarith | omega
  · intro K r w G e v i a H c L X Y b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Window.bound,Weight.localPrice] at range ⊢
    simp only [Near,dSpec] at hN
    obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩:=hN
    obtain ⟨hre,hir,hrv,hw1⟩:=numNear50 qn50 src hs3 hv3
    clear qn50
    have lo:16≤H:=by clear * - range;omega
    have hiH:H≤16:=by clear * - range;omega
    have hf:0≤120*K+127*r-76*w-50*e-291*v+652*i-331*b:=by
      clear * - hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
      by_cases sm:r≤1
      · by_cases rr:r=1
        · have:=hw1 rr
          omega
        omega
      by_cases odd:e=1
      · have ge:3≤ r:=by omega
        first | linarith | omega
      have even:e=0:=by omega
      first | linarith | omega
    rcases hG with h|h|h
    · have hd:=hY1 h
      clear hY0 hY1 hhi
      rcases hd with u|u|u|u
      · rcases hM with hm|hm <;> first | linarith | omega
      · rcases hM with hm|hm <;> first | linarith | omega
      · rcases hM with hm|hm <;> first | linarith | omega
      · linarith
    · have hY:=hY0 (by clear * - h hH;omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big:4*G-H < M
      · have hh:=hhi big
        first | linarith | omega
      · first | linarith | omega
      · have hh:=hhi big
        first | linarith | omega
      · first | linarith | omega
    · have hY:=hY0 (by clear * - h hH;omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big:4*G-H < M
      · have hh:=hhi big
        first | linarith | omega
      · first | linarith | omega
      · have hh:=hhi big
        first | linarith | omega
      · first | linarith | omega
  · intro K r w G e v i a H c L X Y b z q range b0 bi so src hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Window.bound,Weight.localPrice] at range ⊢
    simp only [Main,dSpec] at hmt ht
    have rlo:16≤ H:=by clear * - range;omega
    have rhi:H≤16:=by clear * - range;omega
    let s:=2*K-w+3*i-4*v-b
    let y:=3*r-2*G
    have hs0:0≤s:=by unfold s;linarith
    have hy:a-i+4*v≤y:=by unfold y;linarith
    have hy':5*a+2*e-5*i-2≤3*y:=by unfold y;linarith
    have py:(y-e)%2=0:=by unfold y;clear * - hp;omega
    have hy3:3*(a-i)+e≤2*y:=by
      clear * - py hy hy' ha hi hv he src
      clear_value y
      by_cases h:i=1
      · have:=src h
        rcases numA4 ha with av|av|av|av|av <;> omega
      have iz:i=0:=by omega
      omega
    have ext:e+b≤s+a+i:=by
      have par:(s-e-a-i-b)%2=0:=by unfold s;clear * - hwr hp;omega
      clear * - par hs0 ha hi hv he b0 bi
      clear_value s
      omega
    have va:v=1→a=1:=fun h=> (hv1 h).1
    have cutY: -14 ≤ -96*a+2832*i-306*v-1626*b-300*e+286*y:=by
      clear * - hy hy3 hy' py ha hi hv he b0 bi src va
      clear_value y
      by_cases v1:v=1
      · have:=va v1
        omega
      have vz:v=0:=by omega
      by_cases i1:i=1
      · have:=src i1
        omega
      have iz:i=0:=by omega
      have hye:e≤y:=by omega
      have ev:e=0∨e=1:=by omega
      rcases ev with ev | ev <;> omega
    unfold y at cutY
    have cutU:0≤2094*a+11586*i+1902*v-7272*b-1500*e+2658*s:=by
      clear * - hs0 ext ha hi hv he b0 bi src va
      clear_value s
      by_cases iv:i=1
      · have:=src iv
        omega
      have iz:i=0:=by omega
      omega
    unfold s at cutU
    have cutW:0 ≤ -3528*a+11736*i-5238*v-5958*b-900*e+2658*y:=by
      clear * - hy hy3 hy' py ha hi hv he b0 bi src va
      clear_value y
      by_cases v1:v=1
      · have:=va v1
        omega
      have vz:v=0:=by omega
      by_cases i1:i=1
      · have:=src i1
        omega
      have iz:i=0:=by omega
      have hye:e≤y:=by omega
      have ev:e=0∨e=1:=by omega
      rcases ev with ev | ev <;> omega
    unfold y at cutW
    rcases hmc with h|h|h|h
    · obtain u|u|u|u|u|u|u|u:=ht h
      · linarith
      · linarith
      · linarith
      · linarith
      · linarith
      · have residue:(2*s+6*a+7*H-6*i+8*v+2*b-10*e)%20=0:=by
          have rr:2*s+6*a+7*H-6*i+8*v+2*b-10*e=10*(r-e):=by
            unfold s
            linarith
          rw [rr]
          clear * - hp
          omega
        have sharp:414*H≤4188*a+23172*i+3804*v-14544*b-3000*e+5316*s:=by
          clear * - residue hs0 ha hi hv he b0 bi src va range ext
          clear_value s
          by_cases v1:v=1
          · have:=va v1
            have vv:i=0:=by omega
            have bb:b=0:=by omega
            have ev:e=0∨e=1:=by omega
            rcases ev with ev|ev <;> omega
          have vz:v=0:=by omega
          by_cases i1:i=1
          · have:=src i1
            have hb:b=0∨b=1:=by omega
            rcases hb with hb | hb <;> omega
          have iz:i=0:=by omega
          have bz:b=0:=by omega
          have ev:e=0∨e=1:=by omega
          by_contra bad
          have av:a=0∨a=1∨a=2∨a=3∨a=4∨a=5∨a=6∨a=7∨a=8∨a=9:=by
            clear residue
            omega
          clear * - av ev residue range bad bz iz vz hs0
          rcases av with av|av|av|av|av|av|av|av|av|av <;> rcases ev with ev|ev <;> omega
        unfold s at sharp
        linarith
      · have res:(y-H)%3=0:=by
          unfold y
          clear * - h
          omega
        have sharp:96*H ≤ -7056*a+23472*i-10476*v-11916*b-1800*e+5316*y:=by
          clear * - hy hy3 hy' py ha hi hv he b0 bi src va res range
          clear_value y
          by_cases v1:v=1
          · have:=va v1
            have vv:i=0:=by omega
            have bb:b=0:=by omega
            have ev:e=0∨e=1:=by omega
            rcases ev with ev|ev <;> omega
          have vz:v=0:=by omega
          by_cases i1:i=1
          · have:=src i1
            have hb:b=0∨b=1:=by omega
            rcases hb with hb|hb <;> omega
          have iz:i=0:=by omega
          have bz:b=0:=by omega
          have ev:e=0∨e=1:=by omega
          by_contra bad
          have ay:a=0∨a=1∨a=2∨a=3∨a=4∨a=5∨a=6∨a=7∨a=8∨a=9:=by
            clear res
            omega
          rcases ay with ay|ay|ay|ay|ay|ay|ay|ay|ay|ay <;> rcases ev with ev|ev <;> omega
        unfold y at sharp
        linarith
      · linarith
    · have vm:=hmt (by linarith)
      obtain u|u|u:=hmt2 h.1
      · linarith
      · linarith
      · linarith
    · have vm:=hmt (by linarith)
      obtain u|u|u:=hmt3 h.1
      · linarith
      · linarith
      · linarith
    · have vm:=hmt (by linarith)
      linarith

end
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end
