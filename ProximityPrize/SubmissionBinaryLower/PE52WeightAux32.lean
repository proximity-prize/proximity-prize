import ProximityPrize.SubmissionBinaryLower.PriceFacts50
import ProximityPrize.SubmissionBinaryLower.PackOfJEApply45
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
open Point39
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option maxRecDepth 6500

theorem Point39.pePay52a_32_32C : ValidE50 32 auxSpecE45 ⟨24,25,6,23,42,13,2,0,0,6,60,41,0,79,1⟩ 0 := by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost ρ qn qh
    obtain ⟨qh,_⟩:=qh
    obtain ⟨vre,vrw,vk,_⟩ := numZero50 q hw gap hn hv3
    rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    have lo : 32 ≤ H := by omega
    have up : H ≤ 32 := by omega
    have re : e ≤ r := by clear * - en eu hr hp; omega
    have ze : e+i+v ≤ 1 := by clear * - en eu hi vn iv hv3 src; by_cases vv:v=1 <;> by_cases iz:i=1 <;> omega
    have vw : v-i ≤ K+w := by clear * - hi vn iv hv3 hn vk; by_cases vv:v=1 <;> by_cases neg:w<0 <;> omega
    simp only [Zero,auxSpecE45] at cost
    rcases cost with ⟨ct,l1,x1,y1⟩|⟨ct,l1,x1,z1,y1⟩|⟨ct,y1⟩|⟨ct,z1,y1⟩|⟨ct,y1⟩|⟨ct,x1,y1⟩|⟨ct,z1,y1⟩|⟨ct,y1⟩
    · linarith only [hc,hi,hs,hz,re,vrw,vw,ct,l1,y1]
    · linarith only [hc,hi,hs,re,vrw,vw,ct,l1,z1,y1]
    · linarith only [hc,hL,hi,hr,hz,re,vrw,ct,y1]
    · linarith only [lo,hc,hL,eu,hs,hz,re,vrw,vw,ct,z1,y1]
    · linarith only [lo,hc,hL,eu,hi,hs,hz,re,vrw,vw,ct,y1]
    · have zk : e+2*v ≤ K+i := by
        clear * - en eu hp hi vn iv vk so hn src hv3 mod16 ct b0
        by_cases iz : i=1 <;> by_cases vv : v=1 <;> by_cases neg : w<0 <;> omega
      have zw : e ≤ K+w+i := by clear * - en eu hp hi vw mod16 ct src lo hr vn iv; omega
      linarith only [lo,hc,hL,hK,hz,ze,vk,ct,y1,zk,zw]
    · linarith only [lo,hc,hL,eu,hs,ze,vre,vk,vw,ct,z1,y1]
    · linarith only [lo,hc,hL,eu,hs,b0,so,hz,ze,vrw,vw,ct,y1]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity fy
    obtain ⟨va,residual,rG,reH⟩ := numFar50 q b0 bi so evenH hG hw hcase
    rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    have lo : 32 ≤ H := by omega
    have up : H ≤ 32 := by omega
    have ie : i+v ≤ e := by clear * - vn iv hi en src sv; by_cases vv : v=1 <;> by_cases iz : i=1 <;> omega
    simp only [auxSpecE45,zero_mul,add_zero] at fy
    rcases hcase with alt|alt <;> rcases parity with arg|⟨arg,argL⟩|arg
    · linarith only [hc,hL,en,hi,hr,hK,b0,so,hz,ie,hG,fy,alt]
    · linarith only [hc,en,hi,hr,b0,so,hz,ie,hG,fy,alt,arg,argL]
    · linarith only [hc,hL,en,hi,hr,b0,so,hz,ie,hG,fy,alt,arg]
    · linarith only [hc,hL,en,hs,b0,so,hz,va,ie,reH,fy,alt,arg]
    · linarith only [hc,en,hs,b0,so,hz,va,ie,hG,reH,fy,alt,arg,argL]
    · linarith only [hc,hL,en,b0,so,hz,va,ie,residual,reH,fy,alt]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG ke ww hv3 l0 x0 hN
    rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    have lo : 32 ≤ H := by omega
    have up : H ≤ 32 := by omega
    have va : v ≤ a := by clear * - vn iv hi ha hv1; by_cases vv : v=1 <;> omega
    have ie : i+v ≤ e := by clear * - vn iv hi en src hv3; by_cases vv : v=1 <;> by_cases iz : i=1 <;> omega
    have reV : e+2*v ≤ r := by clear * - hr en eu hi vn iv hp hv3; by_cases vv : v=1 <;> omega
    simp only [Near,auxSpecE45] at hN
    obtain ⟨M,hm,me,mx,large,rest,near⟩ := hN
    rcases hG with ge|⟨ge,gc⟩|⟨ge,gc⟩
    · rcases near ge with ⟨mt,ny⟩|⟨mt,nl,nx,ny⟩|⟨mt,nl,nx,ny⟩|⟨nl,nx,ny⟩ <;> rcases hm with mb|mb
      · linarith only [hc,en,hs,b0,so,hz,va,ie,ww,reV,me,ge,mb,mt,ny]
      · linarith only [hc,en,hs,b0,so,hz,ie,ke,reV,me,ge,mb,mt,ny]
      · linarith only [hc,en,hs,b0,so,hz,va,ie,ww,reV,me,ge,mb,mt,ny]
      · linarith only [hc,en,hs,b0,so,hz,ie,ke,reV,ge,mb,mt,nl,ny]
      · linarith only [hc,hL,en,hs,b0,so,hz,va,ie,ww,reV,me,mb,mt,ny]
      · linarith only [hc,en,hs,b0,so,hz,ie,ke,reV,me,ge,mb,mt,ny]
      · linarith only [hc,hL,en,hi,hs,b0,so,hz,va,ke,reV,me,ge,mb,ny]
      · linarith only [hc,en,hi,hs,b0,so,hz,ke,reV,ge,nl,ny]
    · have ny := rest (by omega)
      rcases hm with mb|mb <;> rcases le_or_gt M (4*G-H) with mG|mG
      · linarith only [hc,en,hs,b0,so,hz,va,ie,ww,l0,me,ge,mb,ny,mG]
      · obtain ⟨mL,mG⟩ := large mG
        linarith only [hc,en,hs,b0,so,hz,va,ie,ww,l0,reV,me,ge,mb,ny]
      · linarith only [hc,en,b0,so,hz,ie,ke,reV,me,ge,gc,mb,ny,mG]
      · obtain ⟨mL,mG⟩ := large mG
        linarith only [hc,en,hi,hs,b0,so,hz,ke,reV,me,ge,gc,mb,ny]
    · have ny := rest (by omega)
      rcases hm with mb|mb <;> rcases le_or_gt M (4*G-H) with mG|mG
      · linarith only [hc,hL,en,hs,b0,so,hz,va,ie,ww,ge,gc,mb,ny,mG]
      · obtain ⟨mL,mG⟩ := large mG
        linarith only [hc,hL,en,hs,b0,so,hz,va,ww,reV,me,ge,gc,mb,ny]
      · linarith only [hL,en,hs,b0,so,hz,ie,ke,reV,me,gc,mb,ny,mG]
      · obtain ⟨mL,mG⟩ := large mG
        linarith only [en,hi,hs,b0,so,hz,ke,reV,me,ge,gc,mb,ny,mL]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw geq h2r h5 hmt hmt2 hmt3 ht ρ qn qh
    obtain ⟨_,k1,k2,_,k3,k4,vK,_,_,ie⟩ := numMain50 q b0 bi so src sv geq h2r h5 _ _ rfl rfl
    rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    have lo : 32 ≤ H := by omega
    have up : H ≤ 32 := by omega
    have va : v ≤ a := by clear * - vn iv hi ha hv1; by_cases vv : v=1 <;> omega
    have wr : r+1 ≤ w := by omega
    rcases hmc with ge|⟨ge,gc⟩|⟨ge,gc⟩|⟨ge,gc,gc2⟩
    · have mh := ht ge
      simp only [Main,auxSpecE45] at mh
      rcases mh with ⟨arg,nl,nx,ny⟩|⟨arg,nx,ny⟩|⟨arg,nl,ny⟩|⟨arg,ny⟩|⟨arg,nl,nx,ny⟩|⟨arg,nx,ny⟩|⟨arg,nl,ny,_⟩|⟨arg,ny⟩
      · linarith only [hc,en,hs,b0,so,hz,va,ie,geq,k1,ge,arg,ny,nl]
      · linarith only [hc,hL,en,ha,hs,b0,so,hz,va,ie,geq,ge,arg,ny]
      · linarith only [hc,en,ha,hs,b0,so,hz,va,ie,geq,ge,arg,ny,nl]
      · linarith only [hc,hL,en,hs,b0,so,hz,va,ie,geq,k1,ge,arg,ny]
      · linarith only [hc,hL,en,hs,b0,so,hz,va,up,ie,wr,geq,k1,ge,ny]
      · have choices := numOpt50 ⟨en,eu⟩ hi ⟨vn,iv⟩ b0 bi ie vK
        have mc5 : 0 ≤ 4*r+3*e-a+i-b-8*v-94 := by
          clear * - choices up lo so wr geq k1 k2 hp ha ge arg
          rcases choices with a0|a0|a0|a0|a0 <;> omega
        have mc6 : 0 ≤ 3*r+3*e-6*v-72 := by
          clear * - choices up lo so wr geq k1 k2 hp ha ge arg
          rcases choices with a0|a0|a0|a0|a0 <;> omega
        linarith only [hc,hL,hi,vn,b0,so,hz,up,geq,ge,arg,ny,mc5,mc6]
      · have choices := numOpt50 ⟨en,eu⟩ hi ⟨vn,iv⟩ b0 bi ie vK
        have mc6 : 0 ≤ 3*r-3*e+6*i-66 := by
          clear * - choices up lo so wr geq k1 k2 hp ha ge arg
          rcases choices with a0|a0|a0|a0|a0 <;> omega
        linarith only [hc,en,hi,hz,up,ie,geq,k1,k3,ge,arg,ny,nl,mc6]
      · linarith only [lo,hc,hL,en,hi,b0,so,hz,va,geq,k1,k2,ge,arg,ny]
    · have ny := hmt (by omega)
      simp only [auxSpecE45] at ny
      rcases hmt2 ge with arg|⟨arg,nl⟩|arg
      · linarith only [hc,hL,en,hs,b0,so,hz,va,ie,geq,k1,ny,ge,gc]
      · linarith only [hc,hL,en,hi,hs,b0,so,hz,va,geq,k1,ny,gc,arg]
      · linarith only [hc,hL,en,hi,hs,b0,so,hz,va,geq,k1,ny,gc,arg]
    · have ny := hmt (by omega)
      simp only [auxSpecE45] at ny
      rcases hmt3 ge with ⟨_,arg|arg⟩|⟨arg,nl,nx⟩|arg
      · linarith only [hc,hL,en,hs,b0,so,hz,va,up,ie,wr,k1,ny,ge,gc]
      · linarith only [hc,hL,en,hr,hs,b0,so,hz,va,up,wr,k1,ny,gc,arg]
      · linarith only [hc,hL,en,hr,hs,b0,so,hz,va,up,wr,k1,ny,gc,arg]
      · linarith only [hc,hL,en,hs,b0,so,hz,va,up,ie,wr,k1,ny,gc,arg]
    · have ny := hmt (by omega)
      simp only [auxSpecE45] at ny
      linarith only [hc,hL,en,hs,b0,so,hz,va,ie,geq,k1,ny,gc,gc2]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
